module
public import BackwardActualCut
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportZeroCGeometry
variable {n : ℕ}

public theorem slot_image (A : ix n→ix n→ℤ) (M K : Finset (ix n)) (c x y t L : ix n→ℤ)
    (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (hw : Weights A M K c x y t L U V W Z φ) (j : ix n) :
    (0<slotLoss W j ↔ j∈(twoRows M t).image φ) ∧
    (∀ i∈twoRows M t,φ i=j→slotLoss W j=t i) := by
  classical
  have he : slotLoss W j=∑ i,slotWeight (twoRows M t) φ t i j := by
    unfold slotLoss
    simp_rw [hw.oTwo]
  rcases slot_col (twoRows M t) φ t hw.injective j with h|⟨i,hi,hij,hs⟩
  · rw [he,h.1]
    simp only [lt_self_iff_false,h.2,iff_self,true_and]
    intro i hi hij
    exact False.elim (h.2 (mem_image.mpr ⟨i,hi,hij⟩))
  · rw [he,hs]
    have ht := (mem_filter.mp hi).2
    refine ⟨⟨fun _=>mem_image.mpr ⟨i,hi,hij⟩,fun _=>ht⟩,?_⟩
    intro k hk he
    have hh : k=i := hw.injective hk hi (he.trans hij.symm)
    rw [hh]

public theorem blocked_cut (A : ix n→ix n→ℤ) (M K T : Finset (ix n)) (c x y t d l L : ix n→ℤ)
    (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (hp : ∀ i∈M,Plan (F A c i) (MyersonSupportSurplusAdmission.T A c i) (a A c i) (b A c i) (rz A i)
       ((Cset c).card:ℤ) ((Oset c).card:ℤ) (excess A c i) (x i) (y i) (t i) (d i) (l i) (L i))
    (hw : Weights A M K c x y t L U V W Z φ)
    (hT : T⊆active M d) :
    ((Oset c).filter (fun j=>0<slotLoss W j)).card≤M.card-T.card := by
  classical
  let D := twoRows M t
  have hTM : T⊆M := fun i hi=>(mem_filter.mp (hT hi)).1
  have hD : D⊆M\T := by
    intro i hi
    have hh := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨hh.1,?_⟩
    intro h
    have hd := (hp i hh.1).twoSlot hh.2
    have hd' := (mem_filter.mp (hT h)).2
    omega
  have hB : (Oset c).filter (fun j=>0<slotLoss W j)⊆D.image φ := by
    intro j hj
    exact (slot_image A M K c x y t L U V W Z φ hw j).1.mp (mem_filter.mp hj).2
  exact (card_le_card hB).trans ((card_image_le).trans (by have he:=card_le_card hD; rwa [card_sdiff_of_subset hTM] at he))

-- The loss on any dense group of the negative upper cut is charged
-- only to the actual inactive rows in that group's two-support.
public theorem group_loss (A : ix n→ix n→ℤ) (M K T B I0 : Finset (ix n)) (c x y t d l L : ix n→ℤ)
    (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (hp : ∀ i∈M,Plan (F A c i) (MyersonSupportSurplusAdmission.T A c i) (a A c i) (b A c i) (rz A i)
       ((Cset c).card:ℤ) ((Oset c).card:ℤ) (excess A c i) (x i) (y i) (t i) (d i) (l i) (L i))
    (hw : Weights A M K c x y t L U V W Z φ) (hT : T⊆active M d)
    (hB : ∀ j∈B,∀ i∈M,A i j=2→i∈I0) :
    (∑ j∈B,slotLoss W j)≤2*((I0\T).card:ℤ) := by
  classical
  let D := twoRows M t
  let E := D.filter (fun i=>φ i∈B)
  have hE : E⊆I0\T := by
    intro i hi
    have hh := mem_filter.mp hi
    have hd := mem_filter.mp hh.1
    have ht := (hp i hd.1).twoSlot hd.2
    have hslot := hw.slot i hh.1
    refine mem_sdiff.mpr ⟨hB (φ i) hh.2 i hd.1 hslot.2,?_⟩
    intro he
    have hd' := (mem_filter.mp (hT he)).2
    omega
  have hsum : (∑ j∈B,slotLoss W j)=∑ i∈E,t i := by
    unfold slotLoss
    rw [sum_comm]
    have hh (i : ix n) : (∑ j∈B,W i j)=if i∈E then t i else 0 := by
      by_cases hi:i∈twoRows M t
      · by_cases hj:φ i∈B
        · rw [sum_eq_single (φ i)]
          · simp [hw.oTwo,slotWeight,E,D,hi,hj]
          · intro j _ hj
            simp [hw.oTwo,slotWeight,Ne.symm hj]
          · exact fun h=>False.elim (h hj)
        · have hz (j : ix n) (hj':j∈B) : W i j=0 := by
            have he : φ i≠j := fun h=>hj (h.symm ▸ hj')
            simp [hw.oTwo,slotWeight,he]
          simp [sum_eq_zero hz,E,D,hi,hj]
      · simp [hw.oTwo,slotWeight,E,D,hi]
    simp_rw [hh]
    rw [←sum_filter]
    simp
  rw [hsum]
  have hle : (∑ i∈E,t i)≤∑ i∈E,(2:ℤ) := by
    apply sum_le_sum
    intro i hi
    have hd := mem_filter.mp (mem_filter.mp hi).1
    exact ((hp i hd.1).twoSlot hd.2).2.1
  simp only [sum_const,nsmul_eq_mul] at hle
  have hcard : (E.card:ℤ)≤((I0\T).card:ℤ) := by exact_mod_cast card_le_card hE
  omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.slot_image
#print axioms MyersonSupportBackwardWeights.blocked_cut
#print axioms MyersonSupportBackwardWeights.group_loss
