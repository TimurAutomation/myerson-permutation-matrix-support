module
public import BackwardF4Actual
namespace MyersonSupportFewMarks
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportGlobalFrontier MyersonSupportSmallDirectional MyersonSupportModOne

@[expose] public def BackwardOne : Prop :=
  ∀ m : ℕ,4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Backward A r c →
    cnt c 2=1 → repeatCount A r c≤3*(m:ℤ)-4 → ¬ZeroC A r c → NoSurplus A r c → Within A (4*m)

theorem backward_rest_iff_one : BackwardRestFew ↔ BackwardOne := by
  constructor
  · intro H m hm A r c ha hM hw hb hf hmax hz hs
    exact H m hm A r c ha hM hw hb (by omega) hz hs (fun _=>hmax)
  · intro H m hm A r c ha hM hw hb hmax hz hs hR
    by_cases hf:cnt c 2=1
    · exact H m hm A r c ha hM hw hb hf (hR hf) hz hs
    · have hmin := hw.2.2.2.1
      have hmod := hw.2.2.2.2.1
      have hn : ((3*m:ℕ):ℤ)=3*(m:ℤ) := by push_cast; ring
      exact MyersonSupportBackwardWeights.actual_f4 A r c m hn hm ha hM hw hb (by omega) (by omega) hz hs

public theorem global_sharp_iff_one :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔ BackwardOne :=
  global_sharp_iff_backward_actual.trans backward_rest_iff_one

end MyersonSupportFewMarks
#print axioms MyersonSupportFewMarks.backward_rest_iff_one
#print axioms MyersonSupportFewMarks.global_sharp_iff_one
