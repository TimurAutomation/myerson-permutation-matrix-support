module
public import FewMarks
namespace MyersonSupportFewMarks
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportGlobalFrontier MyersonSupportSmallDirectional MyersonSupportModOne
variable {n : ℕ}

theorem actual_few_marks (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hf : cnt c 2=1)
    (hmin : (n:ℤ)-3≤repeatCount A r c) (hmax : repeatCount A r c≤(n:ℤ)-2) :
    Within A (4*m) := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let C := Cset c
  have hC : C.card=1 := by have he := cardC c; change (C.card:ℤ)=cnt c 2 at he; omega
  obtain ⟨j0,hj0⟩ := card_eq_one.mp hC
  have hCmem (j : ix n) : c j=2 ↔ j=j0 := by
    have he : j∈C ↔ j=j0 := by rw [hj0]; simp
    simpa [C,Cset] using he
  have hR : (R.card:ℤ)=repeatCount A r c := MyersonSupportNested.ordRows_card A r c
  exact few_marks A R j0 m hn hm3 ha hm (by omega)
    (fun i hi j=>by rw [((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j]; simp [word,hCmem])

@[expose] public def NineExceptionalRest : Prop :=
  ∀ (A : ix 9 → ix 9 → ℤ) (r c : ix 9 → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Forward A r c →
    cnt r 0=1 → cnt c 2=1 → repeatCount A r c≤5 → Within A 12

@[expose] public def ExceptionalRest : Prop :=
  ∀ m : ℕ,4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Forward A r c →
    cnt r 0=1 → repeatCount A r c≤3*(m:ℤ)-2 → ¬ZeroC A r c →
    (cnt c 2=1 → repeatCount A r c≤3*(m:ℤ)-4) → Within A (4*m)

@[expose] public def BackwardRestFew : Prop :=
  ∀ m : ℕ,4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Backward A r c →
    repeatCount A r c≤3*(m:ℤ)-2 → ¬ZeroC A r c → NoSurplus A r c →
    (cnt c 2=1 → repeatCount A r c≤3*(m:ℤ)-4) → Within A (4*m)

theorem nine_iff_rest : NineExceptional ↔ NineExceptionalRest := by
  constructor
  · intro h A r c ha hm hw hF he hf hh
    exact h A r c ha hm hw hF he hf (by omega)
  · intro h A r c ha hm hw hF he hf hh
    by_cases h5 : repeatCount A r c≤5
    · exact h A r c ha hm hw hF he hf h5
    · exact actual_few_marks A r c 3 (by decide) (by decide) ha hm hw hf (by omega) (by omega)

theorem exceptional_iff_rest : ExceptionalNonzero ↔ ExceptionalRest := by
  constructor
  · intro h m hm A r c ha hM hw hF he hh hz _
    exact h m hm A r c ha hM hw hF he hh hz
  · intro h m hm A r c ha hM hw hF he hh hz
    by_cases hR : cnt c 2=1 → repeatCount A r c≤3*(m:ℤ)-4
    · exact h m hm A r c ha hM hw hF he hh hz hR
    · push_neg at hR
      have hn : ((3*m:ℕ):ℤ)=3*(m:ℤ) := by push_cast; ring
      exact actual_few_marks A r c m hn (by omega) ha hM hw hR.1 (by omega) (by omega)

theorem backward_iff_rest_few : BackwardNonzeroNoSurplus ↔ BackwardRestFew := by
  constructor
  · intro h m hm A r c ha hM hw hB hh hz hs _
    exact h m hm A r c ha hM hw hB hh hz hs
  · intro h m hm A r c ha hM hw hB hh hz hs
    by_cases hR : cnt c 2=1 → repeatCount A r c≤3*(m:ℤ)-4
    · exact h m hm A r c ha hM hw hB hh hz hs hR
    · push_neg at hR
      have hn : ((3*m:ℕ):ℤ)=3*(m:ℤ) := by push_cast; ring
      exact actual_few_marks A r c m hn (by omega) ha hM hw hR.1 (by omega) (by omega)

public theorem global_sharp_iff_few_rest :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
      NineExceptionalRest ∧ ExceptionalRest ∧ BackwardRestFew := by
  rw [global_sharp_iff_small_exceptional_backward,nine_iff_rest,exceptional_iff_rest,backward_iff_rest_few]

end MyersonSupportFewMarks
#print axioms MyersonSupportFewMarks.actual_few_marks
#print axioms MyersonSupportFewMarks.nine_iff_rest
#print axioms MyersonSupportFewMarks.exceptional_iff_rest
#print axioms MyersonSupportFewMarks.backward_iff_rest_few
#print axioms MyersonSupportFewMarks.global_sharp_iff_few_rest
