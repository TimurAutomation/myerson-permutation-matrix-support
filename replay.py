#!/usr/bin/env python3
"""Replay pinned Lean sources with dependency-aware, checkpointed compilation.

--jobs controls Lean threads per process; --parallel controls independent modules.
--seed-from copies validated objects from another build without changing it.
A seeded run is a continuation, not a second from-scratch reproduction.
Adapted from the earlier checkpointed replay tool by the same research project;
adds the exact-support negative statement control.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parent
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
CORE = "propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam".split()

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def load(p):
    return json.loads(p.read_text(encoding="utf-8"))

def save(p, data):
    tmp = p.with_suffix(p.suffix + ".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(p)

def get(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()

def run(args, cwd, env=None, stdout=None):
    subprocess.run(args, cwd=cwd, env=env, stdout=stdout, check=True)

def ordered_closure(roots, deps):
    out, visiting, done = [], set(), set()
    def visit(m):
        if m in done:
            return
        if m in visiting or m not in deps or not re.fullmatch(r"[A-Za-z0-9_]+", m):
            raise ValueError("Invalid dependency/cycle: " + m)
        visiting.add(m)
        for d in deps[m]:
            visit(d)
        visiting.remove(m)
        done.add(m)
        out.append(m)
    for m in roots:
        visit(m)
    return out

def memory_mib():
    data = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        name, _, value = line.partition(":")
        if name in ("MemTotal", "MemAvailable"):
            data[name] = int(value.split()[0]) // 1024
    return data["MemTotal"], data["MemAvailable"]

def estimated_mib(m):
    # Conservative initial estimates, NOT hard process limits. The expensive
    # ordinary strip transitions have been observed at ~2.8 GiB RSS.
    if m.startswith("StripIndexed3OStep"):
        return 3328
    if m in ("ChallengeFrontier", "SolutionFrontier"):
        return 2048
    return 2048

def validate_receipt(source_dir, state, provenance, order, deps, lock):
    if state["provenance"] != provenance:
        raise ValueError("Build provenance changed")
    good = {}
    for m in order:
        if any(d not in good for d in deps[m]):
            continue
        old = state["modules"].get(m)
        obj = source_dir / (m + ".olean")
        expected_deps = {d: good[d]["olean"] for d in deps[m]}
        if (old and old.get("source") == lock[m+".lean"]
                and old.get("dependencies") == expected_deps
                and obj.is_file() and old.get("olean") == sha(obj)):
            good[m] = old
    return good

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mathlib", type=Path)
    p.add_argument("packets", nargs="*", default=["all"])
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--resume", action="store_true")
    p.add_argument("--seed-from", type=Path)
    p.add_argument("--only-modules", nargs="+")
    p.add_argument("--plan", action="store_true", help="Validate sources/checkpoints and show ready work, without writing")
    p.add_argument("--verify", action="store_true")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--parallel", type=int, default=1)
    p.add_argument("--reserve-mib", type=int, default=768)
    a = p.parse_args()
    if min(a.jobs,a.parallel) < 1 or a.reserve_mib < 384:
        p.error("positive threads/workers; reserve at least 384 MiB")
    if a.seed_from and a.resume:
        p.error("--seed-from and --resume are mutually exclusive")
    if a.only_modules and a.verify:
        p.error("Use complete named packets for Comparator replay")
    if not Path("/proc/meminfo").is_file():
        p.error("Run inside Linux/WSL")
    orders, deps, lock = (load(ROOT/f) for f in ("build-order.json","dependencies.json","source-lock.json"))
    if set(lock) != {m+".lean" for m in deps}:
        raise ValueError("Source/dependency inventory mismatch")
    for f,h in lock.items():
        if sha(ROOT/f) != h:
            raise ValueError("Source hash mismatch: "+f)
    # Detect missing local edges before any parallel job is admitted.
    for mod, direct in deps.items():
        imports = set()
        for line in (ROOT/(mod+".lean")).read_text(encoding="utf-8").splitlines():
            match = re.match(r"^\s*import\s+(.+)$", line)
            if match:
                imports.update(x for x in match.group(1).split() if x in deps)
        if imports != set(direct):
            raise ValueError("Local import/dependency mismatch: "+mod)
    keys = list(orders) if a.packets == ["all"] else a.packets
    order = ordered_closure(a.only_modules or [m for key in keys for m in orders[key]], deps)
    m = a.mathlib.resolve()
    if get(["git","rev-parse","HEAD"],m) != REV:
        raise ValueError("mathlib revision mismatch")
    version = get(["lake","env","lean","--version"],m)
    if "4.36.0" not in version:
        raise ValueError("Lean version mismatch")
    lp = get(["lake","env","printenv","LEAN_PATH"],m)
    lp = os.pathsep.join(str((m/x).resolve()) if not Path(x).is_absolute() else x for x in lp.split(os.pathsep) if x)
    b = a.out.resolve()
    if b.exists() and not a.resume and not a.plan:
        raise ValueError("Use a new --out directory for a clean or seeded build")
    origin = a.seed_from.resolve() if a.seed_from else (b if a.resume else None)
    if a.seed_from and origin == b:
        raise ValueError("Seed and output must be separate")
    provenance = {"lean":version,"mathlib":REV,"source_lock":sha(ROOT/"source-lock.json"),"mathlib_path":str(m)}
    prior = load(origin/"build-receipt.json") if origin else {"provenance":provenance,"modules":{}}
    good = validate_receipt(origin or b,prior,provenance,order,deps,lock)
    total, avail = memory_mib()
    cpu = len(os.sched_getaffinity(0))
    slots = max(1,min(a.parallel,cpu//a.jobs))
    ready = [n for n in order if n not in good and all(d in good for d in deps[n])]
    print("PLAN",json.dumps({"selected":len(order),"validated_objects":len(good),"remaining":len(order)-len(good),"ready":ready,"workers":slots,"threads_per_lean":a.jobs,"memory_total_mib":total,"memory_available_mib":avail,"reserve_mib":a.reserve_mib}),flush=True)
    if a.plan:
        return
    b.mkdir(parents=True,exist_ok=True)
    import fcntl
    # All callers of this runner cooperate; never point it at a live legacy writer.
    guard = (b/".replay.lock").open("a")
    fcntl.flock(guard,fcntl.LOCK_EX|fcntl.LOCK_NB)
    if a.resume:
        # Validate again under the writer lock.
        prior = load(b/"build-receipt.json")
        if set(prior["modules"]) - set(order):
            raise ValueError("Resume scope must preserve all previously recorded modules")
        good = validate_receipt(b,prior,provenance,order,deps,lock)
    if a.seed_from:
        for n, item in good.items():
            dest = b/(n+".olean")
            shutil.copyfile(origin/(n+".olean"),dest)
            if sha(dest) != item["olean"]:
                raise ValueError("Seed object changed while copying: "+n)
    state = {"provenance":provenance,"modules":dict(good)}
    receipt = b/"build-receipt.json"
    save(receipt,state)
    env = dict(os.environ,LEAN_PATH=str(b)+os.pathsep+lp)
    logs = b/"module-logs"
    logs.mkdir(exist_ok=True)
    temp = b/".partial"
    temp.mkdir(exist_ok=True)
    pending = set(order)-set(good)
    # Prioritize the longest remaining dependency chains, not the input order.
    ranks = {n:1 for n in order}
    for n in reversed(order):
        for d in deps[n]:
            ranks[d] = max(ranks[d],ranks[n]+1)
    def compile_one(n):
        partial = temp/(n+".olean")
        if partial.exists():
            partial.unlink()
        timing = logs/(n+".time")
        timing.unlink(missing_ok=True)
        cmd = ["lean","-j",str(a.jobs),"-o",str(partial),n+".lean"]
        if Path("/usr/bin/time").is_file():
            cmd = ["/usr/bin/time","-f","%e %M","-o",str(timing),*cmd]
        began = time.monotonic()
        with (logs/(n+".log")).open("wb") as stream:
            subprocess.run(cmd,cwd=ROOT,env=env,stdout=stream,stderr=subprocess.STDOUT,check=True)
        elapsed = time.monotonic()-began
        peak = int(timing.read_text().split()[1]) if timing.exists() else None
        return partial,sha(partial),round(elapsed,3),peak
    running = {}
    failed = []
    with ThreadPoolExecutor(max_workers=slots) as ex:
        while pending or running:
            if not failed:
                candidates = sorted((n for n in pending if all(d in state["modules"] for d in deps[n])),key=lambda n:(-ranks[n],order.index(n)))
                for n in candidates:
                    if len(running) >= slots:
                        break
                    estimate = estimated_mib(n)
                    total,avail = memory_mib()
                    reserved = sum(v[1] for v in running.values())
                    # Admit new work only if the guest can fit the forecast.
                    # Never terminate an already started Lean process on pressure.
                    if running and (reserved+estimate+a.reserve_mib>total or estimate+a.reserve_mib>avail):
                        continue
                    if not running and estimate+a.reserve_mib>avail:
                        # Keep serial compatibility when the estimate is above the
                        # currently available amount; the kernel owns allocation.
                        print("SERIAL_MEMORY_ESTIMATE",n,estimate,avail,flush=True)
                    dh = {d:state["modules"][d]["olean"] for d in deps[n]}
                    print("BUILD",len(state["modules"]),"/",len(order),n,flush=True)
                    running[ex.submit(compile_one,n)] = (n,estimate,dh)
                    pending.remove(n)
            if not running:
                if failed:
                    break
                if pending:
                    raise RuntimeError("No schedulable module; dependency deadlock")
                break
            done,_ = wait(running,return_when=FIRST_COMPLETED)
            for future in done:
                n,_,dh = running.pop(future)
                try:
                    partial,h,elapsed,peak = future.result()
                    partial.replace(b/(n+".olean"))
                    # Single writer commits only successful objects; prior valid
                    # checkpoints remain readable even if another module fails.
                    state["modules"][n] = {"source":lock[n+".lean"],"dependencies":dh,"olean":h}
                    save(receipt,state)
                    print("DONE",len(state["modules"]),"/",len(order),n,"seconds",elapsed,"peak_rss_kib",peak,flush=True)
                except Exception as e:
                    failed.append((n,str(e)))
                    print("FAILED",n,str(e),flush=True)
    if failed:
        raise RuntimeError("Build failed; valid checkpoints retained: "+str(failed))
    if len(state["modules"]) != len(order):
        raise RuntimeError("Incomplete checkpoint")
    print("LEAN_BUILD_PASS",len(order),flush=True)
    if a.verify:
        for key in keys:
            cfg = ROOT/"verification"/("comparator.json" if key=="original" else "comparator-"+key+".json")
            c=load(cfg)
            files=[]
            for field in ("challenge_module","solution_module"):
                dest=b/(key+"-"+field+".ndjson")
                with dest.open("wb") as stream:
                    run(["leanexport",c[field],"--",*c["theorem_names"],*CORE],b,env,stream)
                files.append(dest)
            run(["lake","comparator","--config",str(cfg),"--challenge-from-export",str(files[0]),"--solution-from-export",str(files[1])],m,env)
            print("COMPARATOR_PASS",key,flush=True)
            if key == "exact-support":
                neg_cfg = ROOT/"verification"/"comparator-exact-support-negative.json"
                neg = load(neg_cfg)
                neg_export = b/"exact-support-negative.ndjson"
                with neg_export.open("wb") as stream:
                    run(["leanexport",neg["challenge_module"],"--",*neg["theorem_names"],*CORE],b,env,stream)
                result = subprocess.run(["lake","comparator","--config",str(neg_cfg),"--challenge-from-export",str(neg_export),"--solution-from-export",str(files[1])],cwd=m,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                (b/"negative-control.log").write_text(result.stdout,encoding="utf-8")
                if result.returncode != 1 or "theorem statement do not match" not in result.stdout:
                    raise RuntimeError("Negative statement control was not rejected as expected")
                print("NEGATIVE_CONTROL_PASS",flush=True)

if __name__=="__main__":
    main()
