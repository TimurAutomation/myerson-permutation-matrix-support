module
public import ZeroCOneCuts
namespace MyersonSupportZeroCOneFailure
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCOneGeometry MyersonSupportZeroCOneCuts MyersonSupportZeroCUpper
variable {n : ℕ}

public theorem g_mono (A : ix n → ix n → ℤ) (R C S T V : Finset (ix n))
    (ha : Residues A) (hTV : T⊆V) (j : ix n) :
    g A R C S T j≤g A R C S V j := by
  let E := MyersonSupportZeroCFlow.cellCap A R C
  have he (i : ix n) : 0≤E i j := by unfold E MyersonSupportZeroCFlow.cellCap; split <;> simp [(ha i j).1]
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun i=>if A i j=2 then 0 else E i j) hTV (fun i _ _=>by split <;> simp [he i])
  have h2 := sum_le_sum_of_subset_of_nonneg (f:=fun i=>if A i j=2 then E i j else 0) hTV (fun i _ _=>by split <;> simp [he i])
  unfold g MyersonSupportBoostFlow.colCost
  change min _ ((∑ i∈T,if A i j=2 then 0 else E i j)+min _ (∑ i∈T,if A i j=2 then E i j else 0)) ≤
    min _ ((∑ i∈V,if A i j=2 then 0 else E i j)+min _ (∑ i∈V,if A i j=2 then E i j else 0))
  omega

public theorem bad_exists (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) (D : Data A R C S)
    (hbad : ¬MyersonSupportZeroCGeneral.CutOK A R C S ∨ ¬MyersonSupportZeroCGeneral.MandatoryOK A R C S) :
    ∃ T : Finset (ix n), (∀ i∈T,i∉R) ∧
      ((T⊆mandatoryRows A R ∧ (∑ j,g A R C S T j)<4*(T.card:ℤ)) ∨
       (mandatoryRows A R≠marks R ∧ (∑ j,ch A R C S T j)<4*(T.card:ℤ))) := by
  classical
  by_cases hm : MyersonSupportZeroCGeneral.MandatoryOK A R C S
  · have hg : ¬MyersonSupportZeroCGeneral.CutOK A R C S := hbad.resolve_right (not_not_intro hm)
    have hall : mandatoryRows A R≠marks R := by
      intro hall
      have he (i : ix n) : MyersonSupportZeroCGeneral.mandatory A R i=MyersonSupportZeroCFlow.demand R i := by
        by_cases hi : i∈R
        · simp [MyersonSupportZeroCGeneral.mandatory,MyersonSupportZeroCFlow.demand,hi]
        · have hh : i∈mandatoryRows A R := by rw [hall]; simp [marks,hi]
          simp [MyersonSupportZeroCGeneral.mandatory,MyersonSupportZeroCFlow.demand,hi,(mem_filter.mp hh).2]
      apply hg
      intro T
      have h := hm T
      simp_rw [he] at h
      have hu := sum_nonneg (s:=univ) (fun j _=>MyersonSupportZeroCOneCuts.reserve_nn A R C S D j)
      change _≤(∑ j,g A R C S T j)+3*(∑ j,u A R C S j)
      change _≤∑ j,g A R C S T j at h
      omega
    unfold MyersonSupportZeroCGeneral.CutOK at hg
    push_neg at hg
    obtain ⟨V,hV⟩ := hg
    let T := V\R
    have hT (i : ix n) (hi : i∈T) : i∉R := (mem_sdiff.mp hi).2
    have he (i : ix n) : MyersonSupportZeroCFlow.demand R i=4*I (i∉R) := by by_cases hi : i∈R <;> simp [MyersonSupportZeroCFlow.demand,I,hi]
    have hsum : (∑ i∈V,MyersonSupportZeroCFlow.demand R i)=4*(T.card:ℤ) := by
      simp_rw [he,←mul_sum]
      unfold I
      rw [←sum_filter]
      have hh : V.filter (fun i=>i∉R)=T := by ext i; simp [T]
      rw [hh]
      simp
    rw [hsum] at hV
    have h1 := sum_le_sum (s:=univ) (fun j _=>g_mono A R C S T V D.residues sdiff_subset j)
    change (∑ j,g A R C S V j)+3*(∑ j,u A R C S j)<4*(T.card:ℤ) at hV
    refine ⟨T,hT,Or.inr ⟨hall,?_⟩⟩
    unfold ch
    rw [sum_add_distrib,←mul_sum]
    omega
  · unfold MyersonSupportZeroCGeneral.MandatoryOK at hm
    push_neg at hm
    obtain ⟨V,hV⟩ := hm
    let T := V∩mandatoryRows A R
    have hT (i : ix n) (hi : i∈T) : i∉R := by
      have he := (mem_inter.mp hi).2
      exact (mem_sdiff.mp (mem_filter.mp he).1).2
    have he (i : ix n) : MyersonSupportZeroCGeneral.mandatory A R i=4*I (i∈mandatoryRows A R) := by
      by_cases hi : i∈R <;> by_cases hz : rz A i≤3 <;> simp [MyersonSupportZeroCGeneral.mandatory,mandatoryRows,marks,I,hi,hz]
    have hsum : (∑ i∈V,MyersonSupportZeroCGeneral.mandatory A R i)=4*(T.card:ℤ) := by
      simp_rw [he,←mul_sum]
      unfold I
      rw [←sum_filter]
      have hh : V.filter (fun i=>i∈mandatoryRows A R)=T := by ext i; simp [T]
      rw [hh]
      simp
    rw [hsum] at hV
    have h1 := sum_le_sum (s:=univ) (fun j _=>g_mono A R C S T V D.residues inter_subset_left j)
    change (∑ j,g A R C S V j)<4*(T.card:ℤ) at hV
    exact ⟨T,hT,Or.inl ⟨inter_subset_right,by omega⟩⟩

public theorem card_le_marks (R T : Finset (ix n)) (hT : ∀ i∈T,i∉R) :
    (T.card:ℤ)≤(n:ℤ)-(R.card:ℤ) := by
  have h := card_le_card (show T⊆marks R from fun i hi=>mem_sdiff.mpr ⟨mem_univ i,hT i hi⟩)
  have he := card_marks R
  omega

public theorem mandatory_holes (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hT : T⊆mandatoryRows A R) :
    (∑ j∈outsideCols C,count A T j 0)≤2*(T.card:ℤ) := by
  classical
  have hrow (i : ix n) (hi : i∈T) :
      (∑ j∈outsideCols C,I (A i j=0))≤2 := by
    have hm := mem_filter.mp (hT hi)
    have hz : (∑ j∈C,I (A i j=0))=1 := by
      calc
        _ = ∑ j∈C,(1:ℤ) := by apply sum_congr rfl; intro j hj; simp [I,D.zero i (mem_sdiff.mp hm.1).2 j hj]
        _ = _ := by simp [D.ccard]
    have hsum := sum_add_sum_compl C (fun j=>I (A i j=0))
    change (∑ j∈C,I (A i j=0))+(∑ j∈outsideCols C,I (A i j=0))=rz A i at hsum
    omega
  unfold count
  rw [sum_comm]
  have hh := sum_le_sum (s:=T) (fun i hi=>hrow i hi)
  simpa [mul_comm] using hh

-- Scaled versions avoid rational arithmetic and preserve the true cut
-- hole budget (not q copies of a worst individual column).
public theorem raw_sum_bonus (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hT : ∀ i∈T,i∉R) (hm : T⊆mandatoryRows A R)
    (k : ℤ) (hk : k=2 ∨ k=4) (hq : k≤(T.card:ℤ)) (bonus : ix n → ℤ)
    (hbonus : ∀ j∈outsideCols C,
      min k ((T.card:ℤ)-count A T j 0)-(if k=4 then 2*I (cz A j=0) else 0)-k*I (j∈S)+bonus j≤g A R C S T j) :
    k*((outsideCols C).card:ℤ)-2*k-(if k=4 then 2*((denseCols A C).card:ℤ) else 0)-k*(S.card:ℤ)+(∑ j∈outsideCols C,bonus j)
      ≤∑ j,g A R C S T j := by
  classical
  let q : ℤ := T.card
  let O := outsideCols C
  let B := denseCols A C
  have hq0 : 0<q := by dsimp [q]; omega
  have hholes := mandatory_holes A R C S T D hm
  have hS : S⊆O := fun j hj=>(mem_filter.mp (D.special hj)).1
  have hB : B⊆O := filter_subset _ _
  have hpt (j : ix n) (hj : j∈O) :
      q*k-k*count A T j 0-q*(if k=4 then 2*I (j∈B) else 0)-q*k*I (j∈S)+q*bonus j≤q*g A R C S T j := by
    have he := col_bound A R C S T D hT j (mem_sdiff.mp hj).2
    have hz := count_zero_le A T j
    have hz' := count_nn A T j 0
    have hcnt := count_sum A T j D.residues
    have h1 := count_nn A T j 1
    have h2 := count_nn A T j 2
    let z := count A T j 0
    have hzq : z≤q := by dsimp [z,q]; omega
    have hmin : q*k-k*z≤q*min k (q-z) := by
      by_cases h : k≤q-z
      · rw [min_eq_left h]
        have := mul_nonneg (show 0≤k by omega) (show 0≤z by exact hz')
        linarith
      · rw [min_eq_right (by omega : q-z≤k)]
        have hh := mul_nonneg (show 0≤q-k by omega) (show 0≤q-z by omega)
        nlinarith only [hh]
    have hd : I (cz A j=0)=I (j∈B) := by
      have hj' : j∈outsideCols C := hj
      simp [B,denseCols,hj',I]
    have hb := hbonus j hj
    rw [hd] at hb
    have hh := mul_le_mul_of_nonneg_left hb (le_of_lt hq0)
    nlinarith only [hmin,hh]
  have hsum := sum_le_sum (s:=O) (fun j hj=>hpt j hj)
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum] at hsum
  -- Extract the coefficient sums explicitly rather than normalize
  -- arbitrary products through the whole proof.
  have heB : (∑ j∈O,if k=4 then 2*I (j∈B) else 0)=(if k=4 then 2*(B.card:ℤ) else 0) := by
    by_cases hk4 : k=4
    · simp only [hk4,ite_true,←mul_sum,indicator_card_subset O B hB]
    · simp [hk4]
  simp only [sum_const,nsmul_eq_mul] at hsum
  rw [heB,←mul_sum,←mul_sum,indicator_card_subset O S hS,←mul_sum] at hsum
  have hle := mul_le_mul_of_nonneg_left hholes (show 0≤k by omega)
  have ht : (∑ j∈O,g A R C S T j)≤∑ j,g A R C S T j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>MyersonSupportZeroCOneCuts.cost_nn A R C S T D hT j)
  have ht' := mul_le_mul_of_nonneg_left ht (le_of_lt hq0)
  have hmul : q*(k*(O.card:ℤ)-2*k-(if k=4 then 2*(B.card:ℤ) else 0)-k*(S.card:ℤ)+(∑ j∈O,bonus j))≤q*(∑ j,g A R C S T j) := by
    change (∑ j∈O,count A T j 0)≤2*q at hholes
    change k*(∑ j∈O,count A T j 0)≤k*(2*q) at hle
    nlinarith only [hsum,hle,ht']
  exact le_of_mul_le_mul_left hmul hq0

public theorem raw_sum_bound (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hT : ∀ i∈T,i∉R) (hm : T⊆mandatoryRows A R)
    (k : ℤ) (hk : k=2 ∨ k=4) (hq : k≤(T.card:ℤ)) :
    k*((outsideCols C).card:ℤ)-2*k-(if k=4 then 2*((denseCols A C).card:ℤ) else 0)-k*(S.card:ℤ)
      ≤∑ j,g A R C S T j := by
  have he := raw_sum_bonus A R C S T D hT hm k hk hq (fun _=>0) (by
    intro j hj
    have hh := col_bound A R C S T D hT j (mem_sdiff.mp hj).2
    rcases hk with h|h
    · subst k
      simpa using hh.2.2.1
    · subst k
      simpa using hh.2.2.2.1)
  simpa using he

public theorem small_mandatory (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hT : ∀ i∈T,i∉R) (hm : T⊆mandatoryRows A R) (hq : (T.card:ℤ)≤4) :
    4*(T.card:ℤ)≤∑ j,g A R C S T j := by
  classical
  let q : ℤ := T.card
  let O := outsideCols C
  have hN : 11≤((outsideCols C).card:ℤ) := by rw [card_O,D.ccard]; have := D.nmin; omega
  have hs : (S.card:ℤ)≤2 := by exact_mod_cast D.sbound
  have hS : S⊆O := fun j hj=>(mem_filter.mp (D.special hj)).1
  by_cases h2 : 2≤q
  · have he := raw_sum_bound A R C S T D hT hm 2 (Or.inl rfl) h2
    simp only [show (2:ℤ)≠4 by decide,ite_false] at he
    change q≤4 at hq
    by_cases h4 : q=4
    · have hq' := card_le_marks R T hT
      by_cases hr : 7≤(n:ℤ)-(R.card:ℤ)
      · have hs' : (S.card:ℤ)≤1 := by exact_mod_cast D.sbound7 hr
        omega
      · have hr' : (n:ℤ)-(R.card:ℤ)=4 := by have := D.rmin; have := D.hmod; have := D.nmod; omega
        have hcard := card_marks R
        have hsub : mandatoryRows A R⊆marks R := filter_subset _ _
        have hh := card_le_card hm
        have hall : mandatoryRows A R=marks R := eq_of_subset_of_card_le hsub (by omega)
        have hS0 := D.allMandatory hall
        rw [hS0] at he ⊢
        simp at he
        omega
    · omega
  · have hq0 : 0≤q := by dsimp [q]; positivity
    by_cases h1 : q=1
    · have hp (j : ix n) (hj : j∈O) :
        1-count A T j 0-2*I (j∈S)≤g A R C S T j := by
        have he := (col_bound A R C S T D hT j (mem_sdiff.mp hj).2).2.2.1
        change q=(1:ℤ) at h1
        rw [show (T.card:ℤ)=1 from h1] at he
        have hz := count_nn A T j 0
        omega
      have hh := sum_le_sum (s:=O) (fun j hj=>hp j hj)
      rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,indicator_card_subset O S hS] at hh
      simp only [sum_const,nsmul_eq_mul,mul_one] at hh
      have hz := mandatory_holes A R C S T D hm
      have ht := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>MyersonSupportZeroCOneCuts.cost_nn A R C S T D hT j)
      change (∑ j∈O,count A T j 0)≤2*q at hz
      change 11≤(O.card:ℤ) at hN
      omega
    · have hh := sum_nonneg (s:=univ) (fun j _=>MyersonSupportZeroCOneCuts.cost_nn A R C S T D hT j)
      change 4*q≤_
      omega

end MyersonSupportZeroCOneFailure
#print axioms MyersonSupportZeroCOneFailure.bad_exists
#print axioms MyersonSupportZeroCOneFailure.raw_sum_bound
#print axioms MyersonSupportZeroCOneFailure.small_mandatory
