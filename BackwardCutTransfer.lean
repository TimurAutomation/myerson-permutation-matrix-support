module
public import BackwardReservesActual
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBoostFlow MyersonSupportSurplusNetwork
variable {n : ℕ}

-- Subtracting a fixed one-boost cannot increase the defect of a
-- cut: adding it back increases capacity by at most its own mass.
theorem cut_cell_lipschitz (a b H v p : ℤ)
    (hv : 0≤v) :
    min H (a+min b p) ≤ min H (a-v+min b p)+v := by omega

@[expose] public def active (M : Finset (ix n)) (d : ix n→ℤ) := M.filter (fun i=>0<d i)

theorem ideal_col_le (A V : ix n→ix n→ℤ) (M T : Finset (ix n)) (c d b H : ix n→ℤ)
    (hT : T⊆active M d) (hV : ∀ i j,0≤V i j ∧ V i j≤I (j∈Oset c ∧ A i j=1))
    (j : ix n) (hj : j∈Oset c) :
    g A (active M d) (Oset c) b H T j≤
      colCost A (remaining A V M c d) b H T j+∑ i∈T,V i j := by
  classical
  have hvzero (i : ix n) (hi:A i j=2) : V i j=0 := by
    have h := hV i j
    simp [I,hi] at h
    omega
  have hB (i : ix n) (hi:i∈T) : remaining A V M c d i j=A i j-V i j := by
    have hh := mem_filter.mp (hT hi)
    simp [remaining,hh.1,hh.2,hj]
  have hcell (i : ix n) (hi:i∈T) : cell A (active M d) (Oset c) i j=A i j := by simp [cell,hT hi,hj]
  have hone (i : ix n) (hi:i∈T) :
      (if A i j=2 then 0 else cell A (active M d) (Oset c) i j)=
      (if A i j=2 then 0 else remaining A V M c d i j)+V i j := by
    rw [hB i hi,hcell i hi]
    by_cases h:A i j=2
    · simp [h,hvzero i h]
    · simp [h]
  have htwo (i : ix n) (hi:i∈T) :
      (if A i j=2 then cell A (active M d) (Oset c) i j else 0)=
      (if A i j=2 then remaining A V M c d i j else 0) := by
    rw [hB i hi,hcell i hi]
    by_cases h:A i j=2 <;> simp [h,hvzero]
  unfold g colCost
  rw [sum_congr rfl hone,sum_add_distrib,sum_congr rfl htwo]
  have hv := sum_nonneg (s:=T) (fun i _=>(hV i j).1)
  exact (by omega)

public theorem transferred_cut (A V : ix n→ix n→ℤ) (M : Finset (ix n)) (c x y t d l L b H : ix n→ℤ)
    (R0 : ℤ)
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2)
    (hp : ∀ i∈M,Plan (F A c i) (MyersonSupportSurplusAdmission.T A c i) (a A c i) (MyersonSupportSurplusAdmission.b A c i) (rz A i)
       ((Cset c).card:ℤ) ((Oset c).card:ℤ) (excess A c i) (x i) (y i) (t i) (d i) (l i) (L i))
    (hzero : ∀ i∉M,d i=0 ∧ l i=0)
    (hV : ∀ i j,0≤V i j ∧ V i j≤I (j∈Oset c ∧ A i j=1))
    (hVs : ∀ i,(∑ j,V i j)=y i)
    (hb : ∀ j,0≤b j ∧ 0≤H j)
    (hR0 : 0≤R0)
    (hbad : (∃ J : Finset (ix n), (∑ j,colCost A (remaining A V M c d) b H J j)<∑ i∈J,l i) ∨
      (∃ J : Finset (ix n), (∑ j,colCost A (remaining A V M c d) b H J j)+3*R0<∑ i∈J,d i)) :
    ∃ T : Finset (ix n), T.Nonempty ∧ T⊆active M d ∧
       ((∀ i∈T,0<l i) ∧ (∑ j∈Oset c,g A (active M d) (Oset c) b H T j)<4*(T.card:ℤ) ∨
       (∑ j∈Oset c,g A (active M d) (Oset c) b H T j)+3*R0<
           ∑ i∈T,(4-F A c i-x i)) := by
  classical
  let X := active M d
  let B := remaining A V M c d
  let O := Oset c
  have hld (i : ix n) : 0≤l i ∧ l i≤d i := by
    by_cases hi:i∈M
    · exact ⟨(hp i hi).caps.2.2.2.2.2.2.1,(hp i hi).caps.2.2.2.2.2.2.2.1⟩
    · have h := hzero i hi
      omega
  have hBn (i j : ix n) : 0≤B i j := by
    unfold B remaining
    split
    · have hv := hV i j
      have ha' := ha i j
      by_cases h:A i j=1
      · have hb' := ind_bounds (j∈Oset c ∧ A i j=1)
        omega
      · simp [I,h] at hv
        omega
    · omega
  have hcost_nn (T : Finset (ix n)) (j : ix n) : 0≤colCost A B b H T j := by
    unfold colCost
    have h1 := sum_nonneg (s:=T) (fun i _=>show 0≤(if A i j=2 then 0 else B i j) by split <;> simp [hBn i j])
    have h2 := sum_nonneg (s:=T) (fun i _=>show 0≤(if A i j=2 then B i j else 0) by split <;> simp [hBn i j])
    have hh := hb j
    omega
  have hcost_mono (T J : Finset (ix n)) (hT:T⊆J) (j : ix n) :
      colCost A B b H T j≤colCost A B b H J j := by
    unfold colCost
    have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun i=>if A i j=2 then 0 else B i j) hT (fun i _ _=>by split <;> simp [hBn i j])
    have h2 := sum_le_sum_of_subset_of_nonneg (f:=fun i=>if A i j=2 then B i j else 0) hT (fun i _ _=>by split <;> simp [hBn i j])
    omega
  have hVsO (i : ix n) : ∑ j∈O,V i j=y i := by
    rw [←hVs]
    apply sum_subset (subset_univ O)
    intro j _ hj
    have hv := hV i j
    simp [I,show j∉Oset c from hj] at hv
    omega
  have htransfer (T : Finset (ix n)) (hT:T⊆X) :
      (∑ j∈O,g A X O b H T j)≤(∑ j,colCost A B b H T j)+∑ i∈T,y i := by
    have hs := sum_le_sum (s:=O) (fun j hj=>ideal_col_le A V M T c d b H hT hV j hj)
    rw [sum_add_distrib,sum_comm (s:=O) (t:=T),sum_congr rfl (fun i _=>hVsO i)] at hs
    have ht := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>hcost_nn T j)
    change (∑ j∈O,g A X O b H T j)≤(∑ j∈O,colCost A B b H T j)+∑ i∈T,y i at hs
    change (∑ j∈O,colCost A B b H T j)≤∑ j,colCost A B b H T j at ht
    exact hs.trans (add_le_add_left ht _)
  have hplan (i : ix n) (hi:i∈X) : d i+y i=4-F A c i-x i := by
    have hh := hp i (mem_filter.mp hi).1
    have hd := (mem_filter.mp hi).2
    have ht := hh.caps.2.2.2.2.1
    have hL := hh.caps.2.2.2.2.2.2.2.2.1
    have ht0 : t i=0 := by by_contra ht0; have he := hh.twoSlot (by omega); omega
    have hL0 : L i=0 := by
      by_contra hno
      have hF : F A c i>4 := by have :=hh.trim.1; omega
      have hh' := hh.trim.2 hF
      omega
    have hbal := hh.balance
    omega
  rcases hbad with ⟨J,hJ⟩|⟨J,hJ⟩
  · let T := J.filter (fun i=>0<l i)
    have hTJ : T⊆J := filter_subset _ _
    have hTX : T⊆X := by
      intro i hi
      have hl' := (mem_filter.mp hi).2
      have him : i∈M := by by_contra h; have :=hzero i h; omega
      exact mem_filter.mpr ⟨him,by have :=hld i; omega⟩
    have hsum : (∑ i∈T,l i)=∑ i∈J,l i := by
      apply sum_subset hTJ
      intro i hi hn
      have h := hld i
      have hn' : ¬0<l i := fun hh=>hn (mem_filter.mpr ⟨hi,hh⟩)
      omega
    have hc' := sum_le_sum (s:=univ) (fun j _=>hcost_mono T J hTJ j)
    change (∑ j,colCost A B b H J j)<_ at hJ
    have hbad' : (∑ j,colCost A B b H T j)<∑ i∈T,l i := by omega
    have hTne : T.Nonempty := by
      by_contra h
      have he : T=∅ := not_nonempty_iff_eq_empty.mp h
      have hn := sum_nonneg (s:=univ) (fun j _=>hcost_nn T j)
      rw [he,sum_empty] at hbad'
      rw [he] at hn
      omega
    have hrow (i : ix n) (hi:i∈T) : y i=0 ∧ l i≤4 := by
      have hh := hp i (mem_filter.mp (hTX hi)).1
      have hm := hh.mandatory (mem_filter.mp hi).2
      have hpl := hplan i (hTX hi)
      have hF := (row_counts A c i ha hc).1
      have hx := hh.caps.1
      omega
    have hy : (∑ i∈T,y i)=0 := sum_eq_zero (fun i hi=>(hrow i hi).1)
    have hl := sum_le_sum (s:=T) (fun i hi=>(hrow i hi).2)
    simp only [sum_const,nsmul_eq_mul] at hl
    have ht := htransfer T hTX
    refine ⟨T,hTne,hTX,Or.inl ⟨fun i hi=>(mem_filter.mp hi).2,?_⟩⟩
    change (∑ j∈O,g A X O b H T j)<4*(T.card:ℤ)
    omega
  · let T := J.filter (fun i=>0<d i)
    have hTJ : T⊆J := filter_subset _ _
    have hTX : T⊆X := by
      intro i hi
      have hd' := (mem_filter.mp hi).2
      have him : i∈M := by by_contra h; have :=hzero i h; omega
      exact mem_filter.mpr ⟨him,hd'⟩
    have hsum : (∑ i∈T,d i)=∑ i∈J,d i := by
      apply sum_subset hTJ
      intro i hi hn
      have h := hld i
      have hn' : ¬0<d i := fun hh=>hn (mem_filter.mpr ⟨hi,hh⟩)
      omega
    have hc' := sum_le_sum (s:=univ) (fun j _=>hcost_mono T J hTJ j)
    change (∑ j,colCost A B b H J j)+3*R0<_ at hJ
    have hbad' : (∑ j,colCost A B b H T j)+3*R0<∑ i∈T,d i := by omega
    have hTne : T.Nonempty := by
      by_contra h
      have he : T=∅ := not_nonempty_iff_eq_empty.mp h
      have hn := sum_nonneg (s:=univ) (fun j _=>hcost_nn T j)
      rw [he,sum_empty] at hbad'
      rw [he] at hn
      omega
    have hs := sum_congr (s₁:=T) rfl (fun i hi=>hplan i (hTX hi))
    rw [sum_add_distrib] at hs
    have ht := htransfer T hTX
    refine ⟨T,hTne,hTX,Or.inr ?_⟩
    change (∑ j∈O,g A X O b H T j)+3*R0<∑ i∈T,(4-F A c i-x i)
    omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.ideal_col_le
#print axioms MyersonSupportBackwardWeights.transferred_cut
