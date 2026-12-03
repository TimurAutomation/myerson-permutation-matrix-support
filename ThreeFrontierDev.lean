import FewMarksFrontierDev
import ExceptionalThreeDev
namespace M10FewMarks
open Finset BigOperators M10ReserveCut M10BAssembly M10AReserve M10SurplusAdmission M10GlobalFrontier M10SmallDirectional M10ModOne
variable {n : ℕ}

theorem actual_three_forward (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hF : Forward A r c)
    (he : cnt r 0=1) (hf : cnt c 2=1)
    (h3 : repeatCount A r c=3) :
    Within A (4*m) := by
  obtain ⟨e,j0,h⟩ := M10ExceptionalOne.actual_data A r c m hn hm3 ha hm hw hF he hf (by omega)
  have hc := M10Nested.ordRows_card A r c
  exact M10ExceptionalThree.actual_three A (M10Nested.ordRows A r c) e j0 m h (by omega)

def NineExceptional45 : Prop :=
  ∀ (A : ix 9 → ix 9 → ℤ) (r c : ix 9 → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Forward A r c →
    cnt r 0=1 → cnt c 2=1 → 4≤repeatCount A r c → repeatCount A r c≤5 → Within A 12

def ExceptionalAfterThree : Prop :=
  ∀ m : ℕ,4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Forward A r c →
    cnt r 0=1 → repeatCount A r c≤3*(m:ℤ)-2 → ¬ZeroC A r c →
    (cnt c 2=1 → 4≤repeatCount A r c ∧ repeatCount A r c≤3*(m:ℤ)-4) → Within A (4*m)

theorem nine_rest_iff_45 : NineExceptionalRest ↔ NineExceptional45 := by
  constructor
  · intro h A r c ha hm hw hF he hf _ hh
    exact h A r c ha hm hw hF he hf hh
  · intro h A r c ha hm hw hF he hf hh
    have hmin := hw.2.2.2.2.2.2.1
    by_cases h3 : repeatCount A r c=3
    · exact actual_three_forward A r c 3 (by decide) (by decide) ha hm hw hF he hf h3
    · exact h A r c ha hm hw hF he hf (by omega) hh

theorem exceptional_rest_iff_after_three : ExceptionalRest ↔ ExceptionalAfterThree := by
  constructor
  · intro h m hm A r c ha hM hw hF he hh hz hR
    exact h m hm A r c ha hM hw hF he hh hz (fun hf=>(hR hf).2)
  · intro h m hm A r c ha hM hw hF he hh hz hR
    by_cases hF1 : cnt c 2=1
    · have hmin := hw.2.2.2.2.2.2.1
      by_cases h3 : repeatCount A r c=3
      · exact actual_three_forward A r c m (by push_cast; ring) (by omega) ha hM hw hF he hF1 h3
      · exact h m hm A r c ha hM hw hF he hh hz (fun hf=>⟨by omega,hR hf⟩)
    · exact h m hm A r c ha hM hw hF he hh hz (fun hf=>False.elim (hF1 hf))

theorem global_sharp_iff_45 :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
      NineExceptional45 ∧ ExceptionalAfterThree ∧ BackwardRestFew := by
  rw [global_sharp_iff_few_rest,nine_rest_iff_45,exceptional_rest_iff_after_three]

end M10FewMarks
#print axioms M10FewMarks.actual_three_forward
#print axioms M10FewMarks.nine_rest_iff_45
#print axioms M10FewMarks.exceptional_rest_iff_after_three
#print axioms M10FewMarks.global_sharp_iff_45
