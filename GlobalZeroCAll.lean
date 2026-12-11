module
public import GlobalZeroC
public import ZeroCOneAll
namespace MyersonSupportGlobalFrontier
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportModOne MyersonSupportAReserve
variable {n : ℕ}

@[expose] public def ZeroC (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : Prop :=
  ∀ i,i∉MyersonSupportNested.ordRows A r c → ∀ j,c j=2 → A i j=0

theorem actual_zeroC (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m)
    (ha : Residues A) (hm : Margins A 1) (hw : WeakA A r c)
    (hmulti : repeatCount A r c≤(n:ℤ)-2) (hz : ZeroC A r c) :
    Within A (4*m) := by
  classical
  by_cases hf4 : 4≤cnt c 2
  · exact actual_zeroC4 A r c m hn hm4 ha hm hw hmulti ⟨hf4,hz⟩
  let R := MyersonSupportNested.ordRows A r c
  let C := (univ : Finset (ix n)).filter (fun j=>c j=2)
  have hR : (R.card:ℤ)=repeatCount A r c := MyersonSupportNested.ordRows_card A r c
  have hC : (C.card:ℤ)=cnt c 2 := by
    rw [←MyersonSupportZeroBoost.sum_indicator]
    unfold cnt
    apply sum_congr rfl
    intro j _
    simp [C]
  have hrep (i : ix n) (hi : i∈R) (j : ix n) : A i j=if j∈C then 2 else 1 := by
    have he := ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
    simpa [word,C] using he
  have hzero (i : ix n) (hi : i∉R) (j : ix n) (hj : j∈C) : A i j=0 := hz i hi j ((mem_filter.mp hj).2)
  have hfpos : 1≤(C.card:ℤ) := by rw [hC]; exact hw.2.2.2.1
  have hfmod : (C.card:ℤ)%3=1 := by rw [hC]; exact hw.2.2.2.2.1
  have hf : C.card=1 := by omega
  have hh : 2*(C.card:ℤ)+1≤(R.card:ℤ) := by rw [hC,hR]; exact hw.2.2.2.2.2.2.1
  obtain ⟨j0,hj0⟩ : ∃ j,j∈C := card_pos.mp (by omega)
  have hsum : (∑ i,A i j0)=2*(R.card:ℤ) := by
    have he (i : ix n) : A i j0=2*I (i∈R) := by
      by_cases hi : i∈R <;> simp [hrep,hzero,hi,hj0,I]
    simp_rw [he,←mul_sum,MyersonSupportZeroBoost.sum_indicator]
  have hhm := hm.2 j0
  rw [hsum] at hhm
  have hh' : 5≤(R.card:ℤ) := by omega
  have hr : 4≤(n:ℤ)-(R.card:ℤ) := by rw [hR] at *; omega
  exact MyersonSupportZeroCOneAll.zeroC_one_all A R C m hn hm4 ha hm hf hh' hr hrep hzero

@[expose] public def ForwardNonzero : Prop :=
  ∀ m : ℕ,4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Forward A r c →
    repeatCount A r c≤3*(m:ℤ)-2 → ¬ZeroC A r c → Within A (4*m)
@[expose] public def BackwardNonzero : Prop :=
  ∀ m : ℕ,4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Backward A r c →
    repeatCount A r c≤3*(m:ℤ)-2 → ¬ZeroC A r c → Within A (4*m)

theorem forward_iff_nonzero : ForwardMulti ↔ ForwardNonzero := by
  constructor
  · intro h m hm A r c ha hM hw hF hmulti _
    exact h m hm A r c ha hM hw hF hmulti
  · intro h m hm A r c ha hM hw hF hmulti
    by_cases hz : ZeroC A r c
    · exact actual_zeroC A r c m (by push_cast; ring) hm ha hM hw (by exact_mod_cast hmulti) hz
    · exact h m hm A r c ha hM hw hF hmulti hz
theorem backward_iff_nonzero : BackwardMulti ↔ BackwardNonzero := by
  constructor
  · intro h m hm A r c ha hM hw hB hmulti _
    exact h m hm A r c ha hM hw hB hmulti
  · intro h m hm A r c ha hM hw hB hmulti
    by_cases hz : ZeroC A r c
    · exact actual_zeroC A r c m (by push_cast; ring) hm ha hM hw (by exact_mod_cast hmulti) hz
    · exact h m hm A r c ha hM hw hB hmulti hz

public theorem global_sharp_iff_nonzero : (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
    SmallGoal ∧ ForwardNonzero ∧ BackwardNonzero := by
  rw [global_sharp_iff_multi,forward_iff_nonzero,backward_iff_nonzero]

end MyersonSupportGlobalFrontier
#print axioms MyersonSupportGlobalFrontier.actual_zeroC
#print axioms MyersonSupportGlobalFrontier.global_sharp_iff_nonzero
