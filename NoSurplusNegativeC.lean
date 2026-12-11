module
public import ZeroCUpper
public import ACutCompletion
namespace MyersonSupportNoSurplusNegativeC
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportACutCompletion MyersonSupportUniformCompletion
variable {n : ℕ}

-- Two C columns cannot simultaneously be risky: their quotas alone
-- would exceed the total available negative repair budget.
theorem risky_unique (C : Finset (ix n)) (uc : ix n → ℤ) (h K z : ℤ)
    (huc : ∀ j,0≤uc j) (hs : (∑ j,uc j)=K)
    (hK : 3*K≤h-2) (hz : 2*z≤h-3) :
    (C.filter (fun j=>h-2-3*uc j<z)).card≤1 := by
  classical
  by_contra! hbad
  let B:=C.filter (fun j=>h-2-3*uc j<z)
  have he : 1<B.card := hbad
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp he
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have hs2 := sum_le_sum_of_subset_of_nonneg (show ({i,j}:Finset (ix n))⊆univ from subset_univ _) (fun j _ _=>huc j)
  simp [hij] at hs2
  omega

public theorem choose_safe (A : ix n → ix n → ℤ) (C Z : Finset (ix n)) (uc : ix n → ℤ)
    (h K : ℤ) (huc : ∀ j,0≤uc j) (hs : (∑ j,uc j)=K)
    (hK : 3*K≤h-2) (hz : 2*(Z.card:ℤ)≤h-3)
    (hones : ∀ i∈Z,3≤∑ j∈C,I (A i j=1))
    (htwos : ∀ i∈Z,1≤∑ j∈C,I (A i j=2)) :
    ∃ (pos neg : ix n → ix n),∀ i∈Z,
      pos i∈C ∧ A i (pos i)=1 ∧ (Z.card:ℤ)≤h-2-3*uc (pos i) ∧ neg i∈C ∧ A i (neg i)=2 := by
  classical
  let B:=C.filter (fun j=>h-2-3*uc j<(Z.card:ℤ))
  have hb : B.card≤1 := risky_unique C uc h K Z.card huc hs hK hz
  have he (i : ix n) (hi : i∈Z) :
      ∃ (p q : ix n),p∈C ∧ A i p=1 ∧ (Z.card:ℤ)≤h-2-3*uc p ∧ q∈C ∧ A i q=2 := by
    have hp : ∃ p∈C,A i p=1 ∧ (Z.card:ℤ)≤h-2-3*uc p := by
      by_contra! hn
      have hh : ∀ j∈C,I (A i j=1)≤I (j∈B) := by
        intro j hj
        by_cases h1:A i j=1
        · have hb' : j∈B := mem_filter.mpr ⟨hj,by have :=hn j hj h1; omega⟩
          simp [I,h1,hb']
        · simpa [I,h1] using (ind_bounds (j∈B)).1
      have hsum:=sum_le_sum (s:=C) hh
      rw [MyersonSupportZeroCUpper.indicator_card_subset C B (filter_subset _ _)] at hsum
      have :=hones i hi
      omega
    have hq : ∃ q∈C,A i q=2 := by
      by_contra! hn
      have hzero : (∑ j∈C,I (A i j=2))=0 := sum_eq_zero (fun j hj=>by simp [I,hn j hj])
      have :=htwos i hi
      omega
    obtain ⟨p,hpC,hp1,hpS⟩ := hp
    obtain ⟨q,hqC,hq2⟩ := hq
    exact ⟨p,q,hpC,hp1,hpS,hqC,hq2⟩
  have he' : ∀ i, ∃ p q, i∈Z → p∈C ∧ A i p=1 ∧ (Z.card:ℤ)≤h-2-3*uc p ∧ q∈C ∧ A i q=2 := by
    intro i
    by_cases hi:i∈Z
    · obtain ⟨p,q,h⟩ := he i hi
      exact ⟨p,q,fun _=>h⟩
    · exact ⟨i,i,fun h=>False.elim (hi h)⟩
  choose p q hp using he'
  exact ⟨p,q,fun i hi=>hp i hi⟩

end MyersonSupportNoSurplusNegativeC
#print axioms MyersonSupportNoSurplusNegativeC.choose_safe
