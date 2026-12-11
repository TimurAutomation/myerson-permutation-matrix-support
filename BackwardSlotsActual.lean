module
public import BackwardActualPlan
public import NoSurplusSlots
namespace MyersonSupportBackwardSlots
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusSlots MyersonSupportBackwardRowPlan
variable {n : ℕ}

-- The same finite preferred injection serves both f=1 and f>=4,
-- with an optional protected reserve column chosen BEFORE placement.
public theorem slots (A : ix n → ix n → ℤ) (M O D K : Finset (ix n))
    (κ : ℤ) (hκ : 0≤κ) (hn : (M.card:ℤ)+κ+1≤(O.card:ℤ))
    (hDM : D⊆M) (hK : K.card≤1) (hKO : K⊆O)
    (hforbid : ∀ i∈D,((O.filter (fun j=>A i j≠2)).card:ℤ)≤κ)
    (default : ix n) :
    ∃ φ : ix n→ix n,
      (∀ i∈D,φ i∈O\K ∧ A i (φ i)=2) ∧ Set.InjOn φ (↑D : Set (ix n)) ∧
      (∀ i∈D,cz A (φ i)=0 →
        ((O.filter (fun j=>cz A j>0)\D.image φ).card:ℤ)≤κ+(K.card:ℤ)) := by
  classical
  let B i := (O\K).filter (fun j=>A i j=2)
  have hB (i : ix n) (hi : i∈D) : D.card≤(B i).card := by
    let L := O.filter (fun j=>A i j≠2)
    have hL : (L.card:ℤ)≤κ := hforbid i hi
    have hc := card_le_card hDM
    have hsub : K∪L⊆O := union_subset hKO (filter_subset _ _)
    have he : B i=O\(K∪L) := by
      ext j
      simp only [B,L,mem_filter,mem_sdiff,mem_union]
      tauto
    rw [he,card_sdiff_of_subset hsub]
    have hc' := card_union_le K L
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
  let L := O.filter (fun j=>A i j≠2)
  have hV : V⊆K∪L := by
    intro j hj
    by_contra! hno
    have hmem := mem_sdiff.mp hj
    have hjO := (mem_filter.mp hmem.1).1
    have hjz := (mem_filter.mp hmem.1).2
    have hjK : j∉K := fun h=>hno (mem_union.mpr (Or.inl h))
    have hj2 : A i j=2 := by by_contra hn; exact hno (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hjO,hn⟩)))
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
  have hL : (L.card:ℤ)≤κ := hforbid i hi
  have hs := card_le_card hV
  have ht := card_union_le K L
  change (V.card:ℤ)≤κ+(K.card:ℤ)
  omega

-- All uncharged O-one placements can be chosen injectively, hence
-- at most one free boost per column.
public theorem free_slots (A : ix n → ix n → ℤ) (M O E : Finset (ix n))
    (hEM : E⊆M) (hn : (M.card:ℤ)+1≤(O.card:ℤ))
    (hcount : ∀ i∈E, (O.card:ℤ)-1≤∑ j∈O,I (A i j=1))
    (default : ix n) :
    ∃ ψ : ix n→ix n,(∀ i∈E,ψ i∈O ∧ A i (ψ i)=1) ∧ Set.InjOn ψ (↑E : Set (ix n)) := by
  classical
  let B i := O.filter (fun j=>A i j=1)
  have hB (i : ix n) (hi:i∈E) : E.card≤(B i).card := by
    have hh := hcount i hi
    rw [count_filter] at hh
    have hcard := card_le_card hEM
    change (O.card:ℤ)-1≤((B i).card:ℤ) at hh
    omega
  obtain ⟨ψ,hψ,hinj⟩ := greedy E B default hB
  exact ⟨ψ,fun i hi=>mem_filter.mp (hψ i hi),hinj⟩

-- Arbitrary nonnegative per-row weight, placed on a single injective
-- column. This yields exact column cardinality and sum bounds.
@[expose] public def slotWeight (D : Finset (ix n)) (φ : ix n→ix n) (t : ix n→ℤ) (i j : ix n) :=
  if i∈D ∧ φ i=j then t i else 0

public theorem slot_sum (D : Finset (ix n)) (φ : ix n→ix n) (t : ix n→ℤ) (i : ix n) :
    (∑ j,slotWeight D φ t i j)=if i∈D then t i else 0 := by
  classical
  by_cases hi:i∈D
  · rw [sum_eq_single (φ i)]
    · simp [slotWeight,hi]
    · intro j _ hj
      simp [slotWeight,Ne.symm hj]
    · simp
  · simp [slotWeight,hi]

public theorem slot_col (D : Finset (ix n)) (φ : ix n→ix n) (t : ix n→ℤ)
    (hinj : Set.InjOn φ (↑D : Set (ix n))) (j : ix n) :
    ((∑ i,slotWeight D φ t i j)=0 ∧ j∉D.image φ) ∨
    ∃ i∈D,φ i=j ∧ (∑ k,slotWeight D φ t k j)=t i := by
  classical
  by_cases hj:j∈D.image φ
  · obtain ⟨i,hi,he⟩ := mem_image.mp hj
    right
    refine ⟨i,hi,he,?_⟩
    rw [sum_eq_single i]
    · simp [slotWeight,hi,he]
    · intro k _ hki
      have hn : ¬(k∈D ∧ φ k=j) := by
        rintro ⟨hk,hφ⟩
        exact hki (hinj hk hi (hφ.trans he.symm))
      simp [slotWeight,hn]
    · simp
  · left
    refine ⟨?_,hj⟩
    apply sum_eq_zero
    intro i _
    have hn : ¬(i∈D ∧ φ i=j) := fun h=>hj (mem_image.mpr ⟨i,h.1,h.2⟩)
    simp [slotWeight,hn]

end MyersonSupportBackwardSlots
#print axioms MyersonSupportBackwardSlots.slots
#print axioms MyersonSupportBackwardSlots.free_slots
#print axioms MyersonSupportBackwardSlots.slot_sum
#print axioms MyersonSupportBackwardSlots.slot_col
