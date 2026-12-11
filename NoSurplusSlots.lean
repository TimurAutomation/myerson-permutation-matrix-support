module
public import SurplusSlots
public import NoSurplusPlan
namespace MyersonSupportNoSurplusSlots
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusSlots MyersonSupportNoSurplusPlan
variable {n : ℕ}

-- Avoid one reserved column from the outset; no later relocation.
-- Among all injective assignments choose one maximizing the number
-- placed on nondense columns, using a finite maximum, not a heuristic.
public theorem slots (A : ix n → ix n → ℤ) (M O D K : Finset (ix n))
    (ha : Residues A) (hn : (M.card:ℤ)+4≤(O.card:ℤ))
    (hDM : D⊆M) (hK : K.card≤1) (hKO : K⊆O)
    (hd : ∀ i∈D,∀ j∈O,A i j≠0)
    (hones : ∀ i∈D,(∑ j∈O,I (A i j=1))≤2) (default : ix n) :
    ∃ φ : ix n→ix n,
      (∀ i∈D,φ i∈O\K ∧ A i (φ i)=2) ∧ Set.InjOn φ (↑D : Set (ix n)) ∧
      (∀ i∈D,cz A (φ i)=0 →
        ((O.filter (fun j=>cz A j>0)\D.image φ).card:ℤ)≤3) := by
  classical
  let B i := (O\K).filter (fun j=>A i j=2)
  have hB (i : ix n) (hi : i∈D) : D.card≤(B i).card := by
    have hc := card_le_card hDM
    have htw : (∑ j∈O,I (A i j=2))≥(O.card:ℤ)-2 := by
      have hp (j : ix n) (hj : j∈O) : I (A i j=1)+I (A i j=2)=1 := by
        have h :=ha i j
        have hh :=hd i hi j hj
        have he : A i j=1 ∨ A i j=2 := by omega
        rcases he with e|e <;> simp [I,e]
      have hsum := sum_congr (s₁:=O) rfl hp
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hsum
      have hone := hones i hi
      omega
    have hsplit : (∑ j∈O\K,I (A i j=2))+(∑ j∈K,I (A i j=2))=∑ j∈O,I (A i j=2) := sum_sdiff hKO
    rw [count_filter] at hsplit
    change (B i).card+(∑ j∈K,I (A i j=2))=_ at hsplit
    have hk : (∑ j∈K,I (A i j=2))≤(K.card:ℤ) := by simpa using sum_le_sum (s:=K) (fun j _=>(ind_bounds (A i j=2)).2)
    omega
  obtain ⟨φ,hφ,hinj⟩ := greedy D B default hB
  let Good (φ : ix n→ix n) := (∀ i∈D,φ i∈B i) ∧ Set.InjOn φ (↑D : Set (ix n))
  let G := (univ : Finset (ix n→ix n)).filter Good
  let score (φ : ix n→ix n) := (D.filter (fun i=>cz A (φ i)>0)).card
  have hG : G.Nonempty := ⟨φ,mem_filter.mpr ⟨mem_univ _,hφ,hinj⟩⟩
  obtain ⟨ψ,hψ,hmax⟩ := exists_max_image G score hG
  have hgood := (mem_filter.mp hψ).2
  refine ⟨ψ,fun i hi=>mem_filter.mp (hgood.1 i hi),hgood.2,?_⟩
  intro i hi hzero
  let V := O.filter (fun j=>cz A j>0)\D.image ψ
  let L := O.filter (fun j=>A i j=1)
  have hV : V⊆K∪L := by
    intro j hj
    by_contra! hno
    have hmem := mem_sdiff.mp hj
    have hjO := (mem_filter.mp hmem.1).1
    have hjz := (mem_filter.mp hmem.1).2
    have hjK : j∉K := fun h=>hno (mem_union.mpr (Or.inl h))
    have hj1 : A i j≠1 := fun h=>hno (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hjO,h⟩)))
    have hj2 : A i j=2 := by have :=ha i j; have :=hd i hi j hjO; omega
    let ψ' k := if k=i then j else ψ k
    have hψ' : ψ'∈G := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_,?_⟩
      · intro k hk
        by_cases he:k=i
        · subst k
          exact mem_filter.mpr ⟨by simp [ψ',hjO,hjK],by simp [ψ',hj2]⟩
        · simpa [ψ',he] using hgood.1 k hk
      · intro a ha b hb hab
        change a∈D at ha
        change b∈D at hb
        by_cases haa:a=i
        · by_cases hbb:b=i
          · exact haa.trans hbb.symm
          · simp [ψ',haa,hbb] at hab
            exact False.elim (hmem.2 (mem_image.mpr ⟨b,hb,hab.symm⟩))
        · by_cases hbb:b=i
          · simp [ψ',haa,hbb] at hab
            exact False.elim (hmem.2 (mem_image.mpr ⟨a,ha,hab⟩))
          · exact hgood.2 ha hb (by simpa [ψ',haa,hbb] using hab)
    have hscore : D.filter (fun k=>cz A (ψ' k)>0)=insert i (D.filter (fun k=>cz A (ψ k)>0)) := by
      ext k
      by_cases hk:k=i
      · subst k; simp [ψ',hi,hjz]
      · simp [ψ',hk]
    have hni : i∉D.filter (fun k=>cz A (ψ k)>0) := by simp [hzero]
    have he := hmax ψ' hψ'
    unfold score at he
    rw [hscore,card_insert_of_notMem hni] at he
    omega
  have hL : (L.card:ℤ)≤2 := by rw [←count_filter]; exact hones i hi
  have hs := card_le_card hV
  have ht := card_union_le K L
  change (V.card:ℤ)≤3
  omega

-- The cost lost on any group of columns is bounded by the number of
-- assigned inactive rows in that group, with no fractional leakage.
theorem loss_group (D I0 T B : Finset (ix n)) (φ : ix n→ix n) (t : ix n→ℤ)
    (ht : ∀ i∈D,0≤t i ∧ t i≤2)
    (hDT : Disjoint D T) (hBI : ∀ i∈D,φ i∈B → i∈I0) :
    (∑ j∈B,∑ i∈D,if φ i=j then t i else 0)≤2*((I0\T).card:ℤ) := by
  classical
  rw [sum_comm]
  have he (i : ix n) : (∑ j∈B,if φ i=j then t i else 0)=if φ i∈B then t i else 0 := by
    by_cases h : φ i∈B
    · rw [sum_eq_single (φ i)]
      · simp [h]
      · intro j hj hne
        simp [Ne.symm hne]
      · simp [h]
    · have hh (j : ix n) (hj : j∈B) : (if φ i=j then t i else 0)=0 := by
        have hn : φ i≠j := fun he=>h (he ▸ hj)
        simp [hn]
      rw [sum_eq_zero hh]
      simp [h]
  simp_rw [he]
  have hp (i : ix n) (hi : i∈D) : (if φ i∈B then t i else 0)≤2*I (i∈I0\T) := by
    by_cases h : φ i∈B
    · have hI := hBI i hi h
      have hT : i∉T := fun ht=>disjoint_left.mp hDT hi ht
      simp [I,h,hI,hT,(ht i hi).2]
    · have hh := ind_bounds (i∈I0\T)
      simp only [h,ite_false]
      omega
  have hs := sum_le_sum (s:=D) (fun i hi=>hp i hi)
  rw [←mul_sum] at hs
  have hsum := sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun i _ _=>(ind_bounds (i∈I0\T)).1)
  rw [MyersonSupportZeroBoost.sum_indicator] at hsum
  omega

end MyersonSupportNoSurplusSlots
#print axioms MyersonSupportNoSurplusSlots.slots
#print axioms MyersonSupportNoSurplusSlots.loss_group
