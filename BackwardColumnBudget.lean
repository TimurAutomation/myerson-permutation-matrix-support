module
public import BackwardFixedRows
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportProjectedNetwork MyersonSupportLaminarRound MyersonSupportSurplusColumns
variable {n : ℕ}

@[expose] public def delta (A G : ix n→ix n→ℤ) (M : Finset (ix n)) (j : ix n) :=
  ∑ i∈M,(G i j-mass (A i j))
@[expose] public def slotLoss (W : ix n→ix n→ℤ) (j : ix n) := ∑ i,W i j

public theorem free_empty_one (F T a b z f N e x y t d l L : ℤ)
    (hp : Plan F T a b z f N e x y t d l L)
    (hf : f=1) (hn : 0≤F ∧ 0≤T) (he:e=0) : y=0 := by
  have hc := hp.caps
  have hs := hp.smallC hf
  by_contra hy
  have hfree := hp.free (by omega) he
  have hFT : F+T=0 := by omega
  have ht : t=0 := by
    by_contra ht
    have hh := hs.2.2.2 (by omega)
    omega
  have hd := hp.balance
  have hmand := hp.mandatoryExact hf hFT (by omega)
  have hy0 := hp.mandatory (by omega)
  omega

set_option maxHeartbeats 0 in
public theorem correction_budget (A : ix n→ix n→ℤ) (M K : Finset (ix n)) (c x y t d l L : ix n→ℤ)
    (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2)
    (hp : ∀ i∈M,Plan (F A c i) (T A c i) (a A c i) (b A c i) (rz A i)
       ((Cset c).card:ℤ) ((Oset c).card:ℤ) (excess A c i) (x i) (y i) (t i) (d i) (l i) (L i))
    (hEx : ∀ i∈M,0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i))
    (hw : Weights A M K c x y t L U V W Z φ) :
    let S := ∑ i∈M,excess A c i
    let G := fixed A M c U V W Z
    let loss := slotLoss W
    (∀ j,-S≤delta A G M j ∧ delta A G M j≤S+1) ∧
    (∀ j∈Cset c,delta A G M j≤S) ∧
    (∀ j,0≤loss j ∧ loss j≤2) ∧
    (∀ j∈K,loss j=0) ∧
    ((Cset c).card≠1 → (∑ j∈Oset c,loss j)≤S) ∧
    ((Cset c).card=1 → (∑ j∈Oset c,loss j)≤2*(∑ i∈M,(F A c i+T A c i))) ∧
    (∀ J⊆M,(∀ i∈J,0<d i) → (∑ j∈Oset c,loss j)≤2*((M.card:ℤ)-(J.card:ℤ))) := by
  classical
  dsimp
  let S := ∑ i∈M,excess A c i
  let G := fixed A M c U V W Z
  let loss := slotLoss W
  let D := twoRows M t
  let E := freeRows A M c y
  let f : ℤ := (Cset c).card
  have hW (i j : ix n) : 0≤W i j ∧ W i j≤2*I (c j=0 ∧ A i j=2) := by
    rw [hw.oTwo]
    unfold slotWeight
    split
    · rename_i h
      have hrow := (hp i (mem_filter.mp h.1).1).twoSlot (mem_filter.mp h.1).2
      have hpos := (mem_filter.mp h.1).2
      have hslot := hw.slot i h.1
      rw [h.2] at hslot
      have hj := (mem_filter.mp (mem_sdiff.mp hslot.1).1).2
      rw [show I (c j=0 ∧ A i j=2)=1 by simp [I,hj,hslot.2]]
      omega
    · have h := ind_bounds (c j=0 ∧ A i j=2)
      omega
  have hZ (i j : ix n) (hi:i∈M) : Z i j≤excess A c i := by
    have hh := single_le_sum (f:=Z i) (fun j _=>(hw.trimCap i j).1) (mem_univ j)
    rw [hw.trimSum] at hh
    exact hh.trans (hp i hi).trimCharge
  have hU (i j : ix n) (hi:i∈M) : U i j≤excess A c i := by
    have hh := hw.cTwo i j
    have hex := (hEx i hi).1
    have hcap : cellCap A c i≤excess A c i := by simp [cellCap,hex,min_le_iff]
    by_cases hj:j∈Cset c ∧ A i j=2
    · simp [I,hj] at hh
      omega
    · simp [I,hj] at hh
      omega
  have hone (i j : ix n) (hi:i∈M) (hj:j∈Cset c) (h1:A i j=1) : 1≤excess A c i := by
    by_cases hz:rz A i=0
    · exact (hEx i hi).2 hz
    · have hr := row_counts A c i ha hc
      have hw' := (k_w (rz A i) hr.2.2.2.2.1).2.2.2.2 (by omega)
      have hF : 1≤F A c i := by
        have hh := single_le_sum (f:=fun k=>I (A i k=1)) (fun k _=>(ind_bounds _).1) hj
        change I (A i j=1)≤F A c i at hh
        rw [show I (A i j=1)=1 by simp [I,h1]] at hh
        exact hh
      rw [show excess A c i=charge (F A c i) (T A c i) (b A c i) (rz A i)-1 by simp [excess,defect_eq A c i ha hc]]
      unfold charge
      omega
  have hE0 (hf:f=1) (i : ix n) (hi:i∈M) (he:excess A c i=0) : y i=0 := by
    have hh := row_counts A c i ha hc
    exact free_empty_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hp i hi) hf ⟨hh.1,hh.2.1⟩ he
  have hV0 (i j : ix n) (hy:y i=0) : V i j=0 :=
    MyersonSupportSurplusWeights.zero_weight (V i) (fun j=>(hw.oOne i j).1) (by rw [hw.oSum,hy]) j
  have hDsub : D⊆M := filter_subset _ _
  have hEsub : E⊆M := filter_subset _ _
  have hWs (i j : ix n) : W i j=slotWeight D φ t i j := hw.oTwo i j
  have hcolW (j : ix n) : (loss j=0 ∧ j∉D.image φ) ∨ ∃ i∈D,φ i=j ∧ loss j=t i := by
    unfold loss slotLoss
    simp_rw [hWs]
    exact slot_col D φ t hw.injective j
  have hsumW : (∑ j∈Oset c,loss j)=∑ i∈D,t i := by
    unfold loss slotLoss
    rw [sum_comm]
    have hsum (i : ix n) : (∑ j∈Oset c,W i j)=if i∈D then t i else 0 := by
      by_cases hi:i∈D
      · have hj := (mem_sdiff.mp (hw.slot i hi).1).1
        rw [sum_eq_single (φ i)]
        · simp [hWs,slotWeight,hi]
        · intro j _ hj
          simp [hWs,slotWeight,Ne.symm hj]
        · exact fun h=>False.elim (h hj)
      · simp [hWs,slotWeight,hi]
    simp_rw [hsum]
    rw [←sum_filter]
    simp
  have htn (i : ix n) (hi:i∈D) := (hp i (hDsub hi)).twoSlot (mem_filter.mp hi).2
  have hslot1 (j : ix n) : (∑ i∈M,slotWeight D φ (fun _=>1) i j)≤1 := by
    have hs : (∑ i∈M,slotWeight D φ (fun _=>1) i j)=∑ i,slotWeight D φ (fun _=>1) i j := by
      apply sum_subset (subset_univ M)
      intro i _ hi
      have hn : i∉D := fun h=>hi (hDsub h)
      simp [slotWeight,hn]
    rw [hs]
    rcases slot_col D φ (fun _=>1) hw.injective j with h|⟨i,hi,hij,h⟩ <;> omega
  have hfree1 (j : ix n) : (∑ i∈M,if i∈E then V i j else 0)≤1 := by
    rw [←sum_filter]
    have he : M.filter (fun i=>i∈E)=E := by ext i; simp only [mem_filter]; exact ⟨fun h=>h.2,fun h=>⟨hEsub h,h⟩⟩
    rw [he]
    exact hw.freeCol j
  have hupper (i j : ix n) (hi:i∈M) :
      G i j-mass (A i j)≤excess A c i+
        (if f=1 then slotWeight D φ (fun _=>1) i j else if i∈E then V i j else 0) := by
    have hu := hU i j hi
    have hu' := hw.cTwo i j
    have hv := hw.oOne i j
    have hz := (hw.trimCap i j).1
    have hW' := hW i j
    have hex := (hEx i hi).1
    have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    have hslot (hf:f=1) : W i j≤excess A c i+slotWeight D φ (fun _=>1) i j := by
      rw [hWs]
      by_cases hk:i∈D ∧ φ i=j
      · have ht := (htn i hk.1).2.2.2.2
        simp [slotWeight,hk]
        simp [f,hf,I] at ht
        omega
      · simp [slotWeight,hk,hex]
    have hslot' (hf:f≠1) : W i j≤excess A c i := by
      rw [hWs]
      by_cases hk:i∈D ∧ φ i=j
      · have ht := (htn i hk.1).2.2.2.2
        have hf' : ((Cset c).card:ℤ)≠1 := hf
        simp [I,hf'] at ht
        simpa [slotWeight,hk] using ht
      · simp [slotWeight,hk,hex]
    have hnn : 0≤slotWeight D φ (fun _=>1) i j := by unfold slotWeight; split <;> simp
    have hVsmall (hf:f=1) : V i j≤excess A c i := by
      by_cases he:excess A c i=0
      · rw [hV0 i j (hE0 hf i hi he),he]
      · have hb := ind_bounds (j∈Oset c ∧ A i j=1)
        omega
    have hVlarge : V i j≤excess A c i+(if i∈E then V i j else 0) := by
      by_cases he:i∈E
      · simp [he,hex]
      · have hnot : ¬(0<y i ∧ excess A c i=0) := fun h=>he (mem_filter.mpr ⟨hi,h⟩)
        by_cases hy:y i=0
        · simp [hV0 i j hy,he,hex]
        · have hb := ind_bounds (j∈Oset c ∧ A i j=1)
          have hyy := (hp i hi).caps.2.2.1
          simp [he]
          omega
    have hC1 (hj:c j=2) (ha1:A i j=1) : 1≤excess A c i := hone i j hi (by simp [Cset,hj]) ha1
    by_cases hf:f=1
    · have hwle := hslot hf
      have hvle := hVsmall hf
      simp only [hf,if_pos rfl]
      rcases hc j with hj|hj <;> rcases hh with h|h|h <;>
        simp [G,fixed,hi,MyersonSupportExceptionalUniversal.cOne,Cset,Oset,I,hj,h] at hu' hv hW' ⊢ <;>
        (try have ht := hC1 hj h) <;> omega
    · have hwle := hslot' hf
      simp only [hf,ite_false]
      have hnn' : 0≤(if i∈E then V i j else 0) := by split <;> omega
      rcases hc j with hj|hj <;> rcases hh with h|h|h <;>
        simp [G,fixed,hi,MyersonSupportExceptionalUniversal.cOne,Cset,Oset,I,hj,h] at hu' hv hW' ⊢ <;>
        (try have ht := hC1 hj h) <;> omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    change -S≤delta A G M j ∧ delta A G M j≤S+1
    constructor
    · unfold delta S
      rw [←sum_neg_distrib]
      apply sum_le_sum
      intro i hi
      have h := hZ i j hi
      have hu := (hw.cTwo i j).1
      have hv := (hw.oOne i j).1
      have ht := (hW i j).1
      have ho := ind_bounds (j∈Cset c ∧ A i j=1)
      simp [G,fixed,hi,MyersonSupportExceptionalUniversal.cOne]
      omega
    · have h := sum_le_sum (s:=M) (fun i hi=>hupper i j hi)
      rw [sum_add_distrib] at h
      change delta A G M j≤S+_ at h
      by_cases hf:f=1
      · have h' : delta A G M j≤S+∑ i∈M,slotWeight D φ (fun _=>1) i j := by simpa only [hf,ite_true] using h
        have hs := hslot1 j
        omega
      · simp only [hf,ite_false] at h
        linarith [hfree1 j]
  · intro j hj
    change delta A G M j≤S
    unfold delta S
    apply sum_le_sum
    intro i hi
    have hstatus := (mem_filter.mp hj).2
    have hu := hU i j hi
    have hu' := hw.cTwo i j
    have hv := hw.oOne i j
    have ht := hW i j
    have hz := (hw.trimCap i j).1
    have hex := (hEx i hi).1
    have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases hh with h|h|h
    · simp [G,fixed,hi,MyersonSupportExceptionalUniversal.cOne,Cset,Oset,hstatus,I,h] at hu' hv ht ⊢
      omega
    · have h1 := hone i j hi hj h
      simp [G,fixed,hi,MyersonSupportExceptionalUniversal.cOne,Cset,Oset,hstatus,I,h] at hu' hv ht ⊢
      omega
    · simp [G,fixed,hi,MyersonSupportExceptionalUniversal.cOne,Cset,Oset,hstatus,I,h] at hu' hv ht ⊢
      omega
  · intro j
    change 0≤loss j ∧ loss j≤2
    rcases hcolW j with h|⟨i,hi,_,h⟩
    · omega
    · have hh := htn i hi
      have hp := (mem_filter.mp hi).2
      omega
  · intro j hj
    change loss j=0
    rcases hcolW j with h|⟨i,hi,hφ,h⟩
    · exact h.1
    · exact False.elim ((mem_sdiff.mp (hw.slot i hi).1).2 (hφ.symm ▸ hj))
  · intro hf
    change (∑ j∈Oset c,loss j)≤S
    rw [hsumW]
    have hle : (∑ i∈D,t i)≤∑ i∈D,excess A c i := by
      apply sum_le_sum
      intro i hi
      have ht := (htn i hi).2.2.2.2
      have hf' : ((Cset c).card:ℤ)≠1 := by exact_mod_cast hf
      simpa [I,hf'] using ht
    exact hle.trans (sum_le_sum_of_subset_of_nonneg hDsub (fun i hi _=>(hEx i hi).1))
  · intro hf
    change (∑ j∈Oset c,loss j)≤_
    rw [hsumW,mul_sum]
    have hle : (∑ i∈D,t i)≤∑ i∈D,2*(F A c i+T A c i) := by
      apply sum_le_sum
      intro i hi
      have hh := htn i hi
      have hFT := ((hp i (hDsub hi)).smallC (by exact_mod_cast hf)).2.2.2 (mem_filter.mp hi).2
      omega
    exact hle.trans (sum_le_sum_of_subset_of_nonneg hDsub (fun i hi _=>by have hh:=row_counts A c i ha hc; omega))
  · intro J hJ hact
    change (∑ j∈Oset c,loss j)≤_
    rw [hsumW]
    have hs : D⊆M\J := by
      intro i hi
      apply mem_sdiff.mpr
      refine ⟨hDsub hi,?_⟩
      intro hj
      have hd := (htn i hi).1
      have ha := hact i hj
      omega
    have hcard := card_le_card hs
    rw [card_sdiff_of_subset hJ] at hcard
    have hjm := card_le_card hJ
    have hcard' : (D.card:ℤ)≤(M.card:ℤ)-(J.card:ℤ) := by omega
    have he : (∑ i∈D,t i)≤∑ i∈D,(2:ℤ) := sum_le_sum (fun i hi=>(htn i hi).2.1)
    simp only [sum_const,nsmul_eq_mul] at he
    clear * - hcard' he
    omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.free_empty_one
#print axioms MyersonSupportBackwardWeights.correction_budget
