module
public import GlobalZeroCAll
public import SurplusActual
namespace MyersonSupportGlobalFrontier
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportModOne MyersonSupportAReserve MyersonSupportSurplusAdmission
variable {n : ℕ}

@[expose] public def NoSurplus (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : Prop :=
  ∀ i,i∉MyersonSupportNested.ordRows A r c → ¬hasSurplus A c i

@[expose] public def BackwardNonzeroNoSurplus : Prop :=
  ∀ m : ℕ,4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Backward A r c →
    repeatCount A r c≤3*(m:ℤ)-2 → ¬ZeroC A r c → NoSurplus A r c → Within A (4*m)

public theorem backward_iff_no_surplus : BackwardNonzero ↔ BackwardNonzeroNoSurplus := by
  constructor
  · intro h m hm A r c ha hM hw hB hmulti hz _
    exact h m hm A r c ha hM hw hB hmulti hz
  · intro h m hm A r c ha hM hw hB hmulti hz
    by_cases hs : NoSurplus A r c
    · exact h m hm A r c ha hM hw hB hmulti hz hs
    · have he : ∃ i,i∉MyersonSupportNested.ordRows A r c ∧ hasSurplus A c i := by
        unfold NoSurplus at hs
        push_neg at hs
        exact hs
      exact MyersonSupportSurplusActual.actual_backward_surplus A r c m (by push_cast; ring) hm ha hM hw hB (by exact_mod_cast hmulti) he

public theorem global_sharp_iff_no_surplus : (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
    SmallGoal ∧ ForwardNonzero ∧ BackwardNonzeroNoSurplus := by
  rw [global_sharp_iff_nonzero,backward_iff_no_surplus]

end MyersonSupportGlobalFrontier
#print axioms MyersonSupportGlobalFrontier.backward_iff_no_surplus
#print axioms MyersonSupportGlobalFrontier.global_sharp_iff_no_surplus
