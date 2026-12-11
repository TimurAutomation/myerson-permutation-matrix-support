module
public import SmallZeroC
namespace MyersonSupportNineZero
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCOneGeometry MyersonSupportZeroCOneCuts MyersonSupportZeroCUpper
variable {n : ℕ}

theorem local_nine (q x y w z a b : ℤ)
    (hq : 0≤q ∧ q≤4) (hx : 0≤x ∧ 0≤y ∧ 0≤w ∧ 0≤z ∧ 0≤a ∧ 0≤b)
    (hs : x+y+w=q) (ht : z+a+b=4) (hm : (a+2*b)%3=2)
    (hsub : x≤a ∧ y≤b ∧ w≤z) :
    let u := I (2≤z)
    let g := min (14-3*u) (x+min (2*z+2-6*u) (2*y))
    0≤g ∧ min 2 (q-w)≤g ∧
    (q=4 → 2≤g) ∧ (q=2 → 1≤g+3*u) ∧ (q=3 → 2≤g+3*u) := by
  let u := I (2≤z)
  let g := min (14-3*u) (x+min (2*z+2-6*u) (2*y))
  change 0≤g ∧ min 2 (q-w)≤g ∧ (q=4 → 2≤g) ∧ (q=2 → 1≤g+3*u) ∧ (q=3 → 2≤g+3*u)
  have hc : (z=0 ∧ a=3 ∧ b=1) ∨ (z=0 ∧ a=0 ∧ b=4) ∨
      (z=1 ∧ a=1 ∧ b=2) ∨ (z=2 ∧ a=2 ∧ b=0) ∨ (z=3 ∧ a=0 ∧ b=1) := by
    have hb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
    have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases hb with e|e|e|e|e <;> rcases ha with t|t|t|t|t <;>
      subst b <;> subst a <;> norm_num at hm <;> omega
  have hU := ind_bounds (2≤z)
  change 0≤u ∧ u≤1 at hU
  have hg : g=x+min (2*z+2-6*u) (2*y) := by
    apply min_eq_right
    have hh := min_le_right (2*z+2-6*u) (2*y)
    omega
  rw [hg]
  rcases hc with ⟨hz,ha,hb⟩|⟨hz,ha,hb⟩|⟨hz,ha,hb⟩|⟨hz,ha,hb⟩|⟨hz,ha,hb⟩ <;>
    subst z <;> subst a <;> subst b <;> norm_num [u,I] at * <;> omega

public theorem actual_zeroC_nine (A : ix 9 → ix 9 → ℤ) (R C : Finset (ix 9))
    (ha : Residues A) (hm : Margins A 1) (hR : R.card=5) (hC : C.card=1)
    (hrep : ∀ i∈R,∀ j,A i j=if j∈C then 2 else 1)
    (hzero : ∀ i∉R,∀ j∈C,A i j=0) :
    Within A 12 := by
  classical
  let M := marks R
  let O := outsideCols C
  let S := avail A C
  have hM : (M.card:ℤ)=4 := by rw [card_marks R,hR]; norm_num
  have hO : (O.card:ℤ)=8 := by rw [card_O C,hC]; norm_num
  have hOmem (j : ix 9) : j∈O ↔ j∉C := by simp [O,outsideCols]
  have hMmem (i : ix 9) : i∈M ↔ i∉R := by simp [M,marks]
  have hsub (T : Finset (ix 9)) (ht : ∀ i∈T,i∉R) : T⊆M :=
    fun i hi=>(hMmem i).mpr (ht i hi)
  have hcnt (j : ix 9) (hj : j∈O) : cz A j=count A M j 0 := by
    have hh := sum_add_sum_compl R (fun i=>I (A i j=0))
    change (∑ i∈R,I (A i j=0))+(∑ i∈M,I (A i j=0))=cz A j at hh
    have hz : (∑ i∈R,I (A i j=0))=0 := sum_eq_zero (fun i hi=>by simp [I,hrep i hi j,(hOmem j).mp hj])
    rw [hz,zero_add] at hh
    exact hh.symm
  have hmod (j : ix 9) (hj : j∈O) : (count A M j 1+2*count A M j 2)%3=2 := by
    have hh := sum_add_sum_compl R (fun i=>A i j)
    change (∑ i∈R,A i j)+(∑ i∈M,A i j)=∑ i,A i j at hh
    have h5 : (∑ i∈R,A i j)=5 := by
      calc
        _ = ∑ _i∈R,(1:ℤ) := sum_congr rfl (fun i hi=>by simp [hrep i hi j,(hOmem j).mp hj])
        _ = _ := by simp [hR]
    have he : (∑ i∈M,A i j)=count A M j 1+2*count A M j 2 := by
      unfold count
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
      rcases hv with e|e|e <;> simp [e,I]
    have h := hm.2 j
    rw [h5,he] at hh
    omega
  have hzmax (j : ix 9) (hj : j∈O) : cz A j≤3 := by
    have hc := count_sum A M j ha
    have h1 := count_nn A M j 1
    have h2 := count_nn A M j 2
    have h3 := hmod j hj
    rw [←hcnt j hj,hM] at hc
    omega
  have hu (j : ix 9) (hj : j∈O) : u A R C S j=I (2≤cz A j) := by
    have hz := cz_nn A j
    have hz' := hzmax j hj
    rw [u_O A R C S j ((hOmem j).mp hj),hR]
    have he : I (j∈S)=I (2≤cz A j) := by
      have hh : j∈S ↔ 2≤cz A j := by have hj' : j∈outsideCols C := hj; simp [S,avail,hj',hz']
      by_cases h : 2≤cz A j <;> simp [I,h,hh]
    rw [he]
    omega
  have huc (j : ix 9) (hj : j∈C) : u A R C S j=2 := by rw [u_C A R C S j hj,hR]; norm_num
  have hn (j : ix 9) : 0≤u A R C S j := by
    by_cases hj : j∈C
    · rw [huc j hj]; norm_num
    · rw [hu j ((hOmem j).mpr hj)]
      exact (ind_bounds _).1
  have hpt (T : Finset (ix 9)) (ht : ∀ i∈T,i∉R) (j : ix 9) (hj : j∈O) :
      0≤g A R C S T j ∧ min 2 ((T.card:ℤ)-count A T j 0)≤g A R C S T j ∧
      (T.card=4 → 2≤g A R C S T j) ∧
      (T.card=2 → 1≤ch A R C S T j) ∧ (T.card=3 → 2≤ch A R C S T j) := by
    have hT := hsub T ht
    have hq : (T.card:ℤ)≤4 := by have h := card_le_card hT; omega
    have hb (a : ℤ) : count A T j a≤count A M j a :=
      sum_le_sum_of_subset_of_nonneg hT (fun i _ _=>(ind_bounds _).1)
    have hsum := count_sum A T j ha
    have hm' := count_sum A M j ha
    rw [←hcnt j hj,hM] at hm'
    have h := local_nine (T.card:ℤ) (count A T j 1) (count A T j 2) (count A T j 0)
      (cz A j) (count A M j 1) (count A M j 2)
      ⟨by positivity,hq⟩ ⟨count_nn A T j 1,count_nn A T j 2,count_nn A T j 0,cz_nn A j,count_nn A M j 1,count_nn A M j 2⟩
      (by omega) hm' (hmod j hj) ⟨hb 1,hb 2,by rw [hcnt j hj]; exact hb 0⟩
    dsimp at h
    rw [raw_formula A R C S T j ha ((hOmem j).mp hj) ht,hR,hu j hj]
    simp only [Nat.cast_ofNat] 
    have hc : ch A R C S T j = min (14-3*I (2≤cz A j)) (count A T j 1+min (2*cz A j+2-6*I (2≤cz A j)) (2*count A T j 2))+3*I (2≤cz A j) := by
      rw [ch,raw_formula A R C S T j ha ((hOmem j).mp hj) ht,hR,hu j hj]
      norm_num
    rw [hc]
    have h0 := h.1
    have h1 := h.2.1
    have h2 := h.2.2.1
    have h3 := h.2.2.2.1
    have h4 := h.2.2.2.2
    refine ⟨by omega,by omega,fun he=>by omega,fun he=>by omega,fun he=>by omega⟩
  have hgn (T : Finset (ix 9)) (ht : ∀ i∈T,i∉R) (j : ix 9) : 0≤g A R C S T j := by
    by_cases hj : j∈C
    · rw [raw_C A R C S T j hj]
    · exact (hpt T ht j ((hOmem j).mpr hj)).1
  have hcredit (T : Finset (ix 9)) : (∑ j∈C,ch A R C S T j)=6 := by
    calc
      _ = ∑ _j∈C,(6:ℤ) := sum_congr rfl (fun j hj=>by rw [ch,raw_C A R C S T j hj,huc j hj]; norm_num)
      _ = _ := by simp [hC]
  have hglobal (T : Finset (ix 9)) (ht : ∀ i∈T,i∉R) : 4*(T.card:ℤ)≤∑ j,ch A R C S T j := by
    have hT := hsub T ht
    have hq : (T.card:ℤ)≤4 := by have h := card_le_card hT; omega
    rw [←sum_add_sum_compl C (ch A R C S T),hcredit T]
    change _≤6+∑ j∈O,ch A R C S T j
    have hnn := sum_nonneg (s:=O) (fun j _=>show 0≤ch A R C S T j by unfold ch; have :=hgn T ht j; have :=hn j; omega)
    have hcases : T.card≤1 ∨ T.card=2 ∨ T.card=3 ∨ T.card=4 := by omega
    rcases hcases with h1|h2|h3|h4
    · omega
    · have h := sum_le_sum (s:=O) (f:=fun _=>(1:ℤ)) (g:=ch A R C S T) (fun j hj=>(hpt T ht j hj).2.2.2.1 h2)
      rw [sum_const,nsmul_eq_mul,hO,mul_one] at h
      omega
    · have h := sum_le_sum (s:=O) (f:=fun _=>(2:ℤ)) (g:=ch A R C S T) (fun j hj=>(hpt T ht j hj).2.2.2.2 h3)
      rw [sum_const,nsmul_eq_mul,hO] at h
      omega
    · have h := sum_le_sum (s:=O) (f:=fun _=>(2:ℤ)) (g:=ch A R C S T) (fun j hj=>by have :=(hpt T ht j hj).2.2.1 h4; have :=hn j; unfold ch; omega)
      rw [sum_const,nsmul_eq_mul,hO] at h
      omega
  have hmandatory (T : Finset (ix 9)) (ht : T⊆mandatoryRows A R) : 4*(T.card:ℤ)≤∑ j,g A R C S T j := by
    have ht' (i : ix 9) (hi : i∈T) : i∉R := (mem_sdiff.mp (mem_filter.mp (ht hi)).1).2
    have hq : (T.card:ℤ)≤4 := by have h := card_le_card (hsub T ht'); omega
    have hholes : (∑ j∈O,count A T j 0)≤2*(T.card:ℤ) := by
      have hrow (i : ix 9) (hi : i∈T) : (∑ j∈O,I (A i j=0))≤2 := by
        have h := (mem_filter.mp (ht hi)).2
        have hs := sum_add_sum_compl C (fun j=>I (A i j=0))
        change (∑ j∈C,I (A i j=0))+(∑ j∈O,I (A i j=0))=rz A i at hs
        have he : (∑ j∈C,I (A i j=0))=1 := by
          calc
            _ = ∑ _j∈C,(1:ℤ) := sum_congr rfl (fun j hj=>by simp [I,hzero i (ht' i hi) j hj])
            _ = _ := by simp [hC]
        rw [he] at hs
        omega
      unfold count
      rw [sum_comm]
      have h := sum_le_sum (s:=T) (fun i hi=>hrow i hi)
      simpa [mul_comm] using h
    have htot := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>hgn T ht' j)
    have hz (j : ix 9) : 0≤count A T j 0 ∧ count A T j 0≤(T.card:ℤ) := by
      have :=count_sum A T j ha
      have :=count_nn A T j 1
      have :=count_nn A T j 2
      have :=count_nn A T j 0
      omega
    by_cases h4 : T.card=4
    · have h := sum_le_sum (s:=O) (f:=fun _=>(2:ℤ)) (g:=g A R C S T) (fun j hj=>(hpt T ht' j hj).2.2.1 h4)
      rw [sum_const,nsmul_eq_mul,hO] at h
      omega
    by_cases h1 : T.card≤1
    · have h := sum_le_sum (s:=O) (f:=fun j=>(T.card:ℤ)-count A T j 0) (g:=g A R C S T)
        (fun j hj=>by have :=(hpt T ht' j hj).2.1; have :=hz j; omega)
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hO] at h
      omega
    have hq' : T.card=2 ∨ T.card=3 := by omega
    have h := sum_le_sum (s:=O) (f:=fun j=>2-count A T j 0) (g:=g A R C S T)
      (fun j hj=>by have :=(hpt T ht' j hj).2.1; have :=hz j; omega)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hO] at h
    -- At q=3 this gives 10, so use the stronger scaled bound.
    by_cases h2 : T.card=2
    · omega
    have h3 : T.card=3 := by omega
    have h' := sum_le_sum (s:=O) (f:=fun j=>6-2*count A T j 0) (g:=fun j=>3*g A R C S T j)
      (fun j hj=>by have :=(hpt T ht' j hj).2.1; have :=hz j; omega)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hO,←mul_sum,←mul_sum] at h'
    omega
  have hcut : MyersonSupportZeroCGeneral.CutOK A R C S := by
    intro T
    let V := T\R
    have he : (∑ i∈T,MyersonSupportZeroCFlow.demand R i)=4*(V.card:ℤ) := by
      have he (i : ix 9) : MyersonSupportZeroCFlow.demand R i=4*I (i∉R) := by by_cases hi : i∈R <;> simp [MyersonSupportZeroCFlow.demand,I,hi]
      simp_rw [he,←mul_sum]
      unfold I
      rw [←sum_filter]
      have hh : T.filter (fun i=>i∉R)=V := by ext i; simp [V]
      rw [hh]
      simp
    rw [he]
    have hh := hglobal V (fun i hi=>(mem_sdiff.mp hi).2)
    unfold ch at hh
    rw [sum_add_distrib,←mul_sum] at hh
    have hmono := sum_le_sum (s:=univ) (fun j _=>MyersonSupportZeroCOneFailure.g_mono A R C S V T ha sdiff_subset j)
    change _≤(∑ j,g A R C S T j)+3*(∑ j,u A R C S j)
    omega
  have hmand : MyersonSupportZeroCGeneral.MandatoryOK A R C S := by
    intro T
    let V := T∩mandatoryRows A R
    have he : (∑ i∈T,MyersonSupportZeroCGeneral.mandatory A R i)=4*(V.card:ℤ) := by
      have he (i : ix 9) : MyersonSupportZeroCGeneral.mandatory A R i=4*I (i∈mandatoryRows A R) := by
        by_cases hi : i∈R <;> by_cases hz : rz A i≤3 <;> simp [MyersonSupportZeroCGeneral.mandatory,mandatoryRows,marks,I,hi,hz]
      simp_rw [he,←mul_sum]
      unfold I
      rw [←sum_filter]
      have hh : T.filter (fun i=>i∈mandatoryRows A R)=V := by ext i; simp [V]
      rw [hh]
      simp
    rw [he]
    have hh := hmandatory V inter_subset_right
    have hmono := sum_le_sum (s:=univ) (fun j _=>MyersonSupportZeroCOneFailure.g_mono A R C S V T ha inter_subset_left j)
    change _≤∑ j,g A R C S T j
    omega
  exact MyersonSupportZeroCGeneral.zeroC_general_positive_small A R C S 3 (by decide) (by decide) ha hm
    (by omega) (by omega) (by omega)
    (fun j hj=>by have he:=mem_filter.mp hj; exact ⟨(hOmem j).mp he.1,he.2⟩)
    hcut hmand hrep hzero

end MyersonSupportNineZero
#print axioms MyersonSupportNineZero.local_nine
#print axioms MyersonSupportNineZero.actual_zeroC_nine
