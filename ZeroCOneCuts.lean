module
public import ZeroCOneGeometry
public import ZeroCUpper
namespace MyersonSupportZeroCOneCuts
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCOneGeometry MyersonSupportZeroCUpper
variable {n : ℕ}

@[expose] public def marks (R : Finset (ix n)) := univ\R
@[expose] public def mandatoryRows (A : ix n → ix n → ℤ) (R : Finset (ix n)) :=
  (marks R).filter (fun i=>rz A i≤3)
@[expose] public def avail (A : ix n → ix n → ℤ) (C : Finset (ix n)) :=
  (outsideCols C).filter (fun j=>2≤cz A j ∧ cz A j≤3)
@[expose] public def denseCols (A : ix n → ix n → ℤ) (C : Finset (ix n)) :=
  (outsideCols C).filter (fun j=>cz A j=0)

public structure Data (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) : Prop where
  residues : Residues A
  hmin : 5≤(R.card:ℤ)
  hmod : (R.card:ℤ)%3=2
  ccard : C.card=1
  nmin : 12≤n
  nmod : (n:ℤ)%3=0
  rmin : 4≤(n:ℤ)-(R.card:ℤ)
  rep : ∀ i∈R,∀ j,A i j=if j∈C then 2 else 1
  zero : ∀ i∉R,∀ j∈C,A i j=0
  special : S⊆avail A C
  sbound : S.card≤2
  sbound7 : 7≤(n:ℤ)-(R.card:ℤ) → S.card≤1
  allMandatory : mandatoryRows A R=marks R → S=∅
  saturated : mandatoryRows A R≠marks R → (∑ j,u A R C S j)<4 → S=avail A C

public theorem card_O (C : Finset (ix n)) : ((outsideCols C).card:ℤ)=(n:ℤ)-(C.card:ℤ) := by
  unfold outsideCols
  rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have hc : C.card≤n := by simpa using card_le_univ C
  rw [Nat.cast_sub hc]
public theorem card_marks (R : Finset (ix n)) : ((marks R).card:ℤ)=(n:ℤ)-(R.card:ℤ) := by
  exact card_O R

public theorem reserve_choose (A : ix n → ix n → ℤ) (R C : Finset (ix n))
    (ha : Residues A) (hh : 5≤(R.card:ℤ)) (hhmod : (R.card:ℤ)%3=2)
    (hf : C.card=1) (hn : 12≤n) (hnmod : (n:ℤ)%3=0)
    (hr : 4≤(n:ℤ)-(R.card:ℤ))
    (hrep : ∀ i∈R,∀ j,A i j=if j∈C then 2 else 1)
    (hzero : ∀ i∉R,∀ j∈C,A i j=0) :
    ∃ S,Data A R C S := by
  classical
  let h : ℤ := R.card
  let r : ℤ := (n:ℤ)-h
  let B := ∑ j,u A R C ∅ j
  have hc : ∃ j,j∈C := card_pos.mp (by omega)
  obtain ⟨j0,hj0⟩ := hc
  have hnn (j : ix n) : 0≤u A R C ∅ j := by
    by_cases hj : j∈C
    · rw [u_C A R C ∅ j hj]; omega
    · rw [u_O A R C ∅ j hj]; simp [I]; omega
  have hB : 2≤B := by
    have hu := single_le_sum (f:=u A R C ∅) (fun j _=>hnn j) (mem_univ j0)
    rw [u_C A R C ∅ j0 hj0] at hu
    change _≤B at hu
    omega
  have hB7 : 7≤r → 3≤B := by
    intro hr7
    have hu := single_le_sum (f:=u A R C ∅) (fun j _=>hnn j) (mem_univ j0)
    rw [u_C A R C ∅ j0 hj0] at hu
    change _≤B at hu
    omega
  by_cases hall : mandatoryRows A R=marks R
  · exact ⟨∅,⟨ha,hh,hhmod,hf,hn,hnmod,hr,hrep,hzero,empty_subset _,by simp,by simp,fun _=>rfl,fun hn=>False.elim (hn hall)⟩⟩
  let k := min (avail A C).card (max 0 (4-B)).toNat
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (show k≤(avail A C).card by dsimp [k]; omega)
  have hk : (S.card:ℤ)≤max 0 (4-B) := by rw [hcard]; dsimp [k]; omega
  have hsum : (∑ j,u A R C S j)=B+(S.card:ℤ) := by
    have he (j : ix n) : u A R C S j=u A R C ∅ j+I (j∈S) := by
      by_cases hj : j∈C
      · have hnot : j∉S := fun hi=>(mem_sdiff.mp (mem_filter.mp (hS hi)).1).2 hj
        rw [u_C A R C S j hj,u_C A R C ∅ j hj]
        simp [I,hnot]
      · rw [u_O A R C S j hj,u_O A R C ∅ j hj]
        simp [I]
    simp_rw [he,sum_add_distrib,MyersonSupportZeroBoost.sum_indicator]
    rfl
  refine ⟨S,⟨ha,hh,hhmod,hf,hn,hnmod,hr,hrep,hzero,hS,by omega,?_,?_,?_⟩⟩
  · intro hr7
    have he := hB7 hr7
    omega
  · intro he
    exact False.elim (hall he)
  · intro _ hsmall
    rw [hsum] at hsmall
    apply eq_of_subset_of_card_le hS
    rw [hcard]
    dsimp [k] at *
    omega

public theorem col_bound (A : ix n → ix n → ℤ) (R C S T : Finset (ix n))
    (D : Data A R C S) (hT : ∀ i∈T,i∉R) (j : ix n) (hj : j∉C) :
    let q := (T.card:ℤ)
    let z := count A T j 0
    0≤u A R C S j ∧ 0≤g A R C S T j ∧
    min 2 (q-z)-2*I (j∈S)≤g A R C S T j ∧
    min 4 (q-z)-2*I (cz A j=0)-4*I (j∈S)≤g A R C S T j ∧
    min 5 (count A T j 1)≤g A R C S T j ∧
    (cz A j≤1 → j∉S ∧ min 2 (q-z)≤g A R C S T j) ∧
    (4≤q → 1≤ch A R C S T j) ∧
    (5≤q → 2≤ch A R C S T j) ∧
    (7≤q → 4-2*I (cz A j=0 ∧ count A T j 1≤1)-I (j∈S)≤ch A R C S T j ∧
      (7≤cz A j → 4+min (2*(R.card:ℤ)-6) (cz A j-7)≤ch A R C S T j)) := by
  have hc := count_sum A T j D.residues
  have hs : I (j∈S)=1 → 2≤cz A j ∧ cz A j≤3 := by
    intro he
    have hm : j∈S := by by_contra hn; simp [I,hn] at he
    exact (mem_filter.mp (D.special hm)).2
  have he := local_bounds (R.card:ℤ) (T.card:ℤ) (count A T j 1) (count A T j 2) (count A T j 0)
    (cz A j) (I (j∈S)) D.hmin D.hmod (by positivity)
    (count_nn A T j 1) (count_nn A T j 2) ⟨count_nn A T j 0,count_zero_le A T j⟩ (by omega) (ind_bounds _) hs
  dsimp at he ⊢
  simp only [ch,raw_formula A R C S T j D.residues hj hT,u_O A R C S j hj]
  simpa [I] using he

public theorem reserve_nn (A : ix n → ix n → ℤ) (R C S : Finset (ix n))
    (D : Data A R C S) (j : ix n) : 0≤u A R C S j := by
  by_cases hj : j∈C
  · rw [u_C A R C S j hj]; have := D.hmin; have := D.rmin; omega
  · rw [u_O A R C S j hj]; have := D.hmin; have := ind_bounds (j∈S); omega

public theorem cost_nn (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hT : ∀ i∈T,i∉R) (j : ix n) : 0≤g A R C S T j := by
  by_cases hj : j∈C
  · rw [raw_C A R C S T j hj]
  · exact (col_bound A R C S T D hT j hj).2.1

public theorem sum_credit (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S) :
    6≤∑ j∈C,ch A R C S T j := by
  have hpt (j : ix n) (hj : j∈C) : 6≤ch A R C S T j := by
    rw [ch,raw_C A R C S T j hj,u_C A R C S j hj]
    have := D.hmin; have := D.rmin
    omega
  have hs := sum_le_sum (s:=C) (fun j hj=>hpt j hj)
  simpa [D.ccard] using hs

public theorem small_global (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hall : mandatoryRows A R≠marks R) (hT : ∀ i∈T,i∉R) (hq : (T.card:ℤ)≤6) :
    4*(T.card:ℤ)≤∑ j,ch A R C S T j := by
  classical
  let q : ℤ := T.card
  let O := outsideCols C
  have hO : (O.card:ℤ)=(n:ℤ)-1 := by rw [card_O,D.ccard]; norm_num
  have hN : 11≤(O.card:ℤ) := by have := D.nmin; omega
  have hsum : (∑ j,ch A R C S T j)=(∑ j∈C,ch A R C S T j)+(∑ j∈O,ch A R C S T j) :=
    (sum_add_sum_compl C (ch A R C S T)).symm
  have hc := sum_credit A R C S T D
  have hgn (j : ix n) := cost_nn A R C S T D hT j
  have hun (j : ix n) := reserve_nn A R C S D j
  have hch (j : ix n) : 0≤ch A R C S T j := by unfold ch; have := hgn j; have := hun j; omega
  have hO0 : 0≤∑ j∈O,ch A R C S T j := sum_nonneg (fun j _=>hch j)
  change q≤6 at hq
  change 4*q≤_ 
  by_cases h4 : 4≤q
  · by_cases h5 : 5≤q
    · have hp (j : ix n) (hj : j∈O) : 2≤ch A R C S T j :=
        (col_bound A R C S T D hT j (mem_sdiff.mp hj).2).2.2.2.2.2.2.2.1 h5
      have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
      simp only [sum_const,nsmul_eq_mul] at hs
      omega
    · have hp (j : ix n) (hj : j∈O) : 1≤ch A R C S T j :=
        (col_bound A R C S T D hT j (mem_sdiff.mp hj).2).2.2.2.2.2.2.1 h4
      have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
      simp only [sum_const,nsmul_eq_mul,mul_one] at hs
      omega
  · have hs : 3*(∑ j,u A R C S j)≤∑ j,ch A R C S T j := by
      unfold ch
      rw [sum_add_distrib,←mul_sum]
      have hh := sum_nonneg (s:=univ) (fun j _=>hgn j)
      omega
    by_cases hR : 4≤∑ j,u A R C S j
    · omega
    · by_cases hq1:q≤1
      · omega
      · let B := O.filter (fun j=>2≤cz A j)
        have hB (j : ix n) (hj : j∈B) : 1≤u A R C S j := by
          have hm := mem_filter.mp hj
          have hno := (mem_sdiff.mp hm.1).2
          have hz := hm.2
          rw [u_O A R C S j hno]
          by_cases h3 : cz A j≤3
          · have hS : j∈S := by rw [D.saturated hall (by omega)]; exact mem_filter.mpr ⟨hm.1,hz,h3⟩
            simp [I,hS]
            have := D.hmin
            omega
          · have := D.hmin
            have := ind_bounds (j∈S)
            omega
        have hBsub : B⊆O := filter_subset _ _
        have hb1 := sum_le_sum (s:=B) (fun j hj=>hB j hj)
        have hb2 := sum_le_sum_of_subset_of_nonneg hBsub (fun j _ _=>hun j)
        have hC2 : 2≤∑ j∈C,u A R C S j := by
          have he (j : ix n) (hj : j∈C) : 2≤u A R C S j := by rw [u_C A R C S j hj]; have := D.hmin; have := D.rmin; omega
          simpa [D.ccard] using sum_le_sum (s:=C) (fun j hj=>he j hj)
        have hU : (∑ j,u A R C S j)=(∑ j∈C,u A R C S j)+(∑ j∈O,u A R C S j) :=
          (sum_add_sum_compl C (u A R C S)).symm
        simp only [sum_const,nsmul_eq_mul,mul_one] at hb1
        have hb : (B.card:ℤ)≤1 := by omega
        have hgood : ((O\B).card:ℤ)≥10 := by
          rw [card_sdiff,inter_eq_left.mpr hBsub,Nat.cast_sub (card_le_card hBsub)]
          omega
        have hp (j : ix n) (hj : j∈O\B) : 1≤ch A R C S T j := by
          have hmem := mem_sdiff.mp hj
          have hno := (mem_sdiff.mp hmem.1).2
          have hz : cz A j≤1 := by
            by_contra! h
            exact hmem.2 (mem_filter.mpr ⟨hmem.1,by omega⟩)
          have he := (col_bound A R C S T D hT j hno).2.2.2.2.2.1 hz
          have hz' := count_zero_le A T j
          have hu := hun j
          unfold ch
          omega
        have hs1 := sum_le_sum (s:=O\B) (fun j hj=>hp j hj)
        have hs2 := sum_le_sum_of_subset_of_nonneg (sdiff_subset : O\B⊆O) (fun j _ _=>hch j)
        simp only [sum_const,nsmul_eq_mul,mul_one] at hs1
        omega

end MyersonSupportZeroCOneCuts
#print axioms MyersonSupportZeroCOneCuts.reserve_choose
#print axioms MyersonSupportZeroCOneCuts.small_global
