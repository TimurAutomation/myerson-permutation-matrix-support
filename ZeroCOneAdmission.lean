module
public import ZeroCOneFailure
namespace MyersonSupportZeroCOneAdmission
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCOneGeometry MyersonSupportZeroCOneCuts MyersonSupportZeroCOneFailure MyersonSupportZeroCUpper MyersonSupportRepairSupply
variable {n : ℕ}

@[expose] public def Bad (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) :=
  (T⊆mandatoryRows A R ∧ (∑ j,g A R C S T j)<4*(T.card:ℤ)) ∨
  (mandatoryRows A R≠marks R ∧ (∑ j,ch A R C S T j)<4*(T.card:ℤ))

public theorem global_bounds (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hT : ∀ i∈T,i∉R) (hq : 7≤(T.card:ℤ)) :
    2*((outsideCols C).card:ℤ)+6≤∑ j,ch A R C S T j ∧
    4*((outsideCols C).card:ℤ)-2*(badDense A C T).card-(S.card:ℤ)+6≤∑ j,ch A R C S T j := by
  classical
  let O := outsideCols C
  let B := badDense A C T
  have hS : S⊆O := fun j hj=>(mem_filter.mp (D.special hj)).1
  have hB : B⊆O := filter_subset _ _
  have hsum : (∑ j,ch A R C S T j)=(∑ j∈C,ch A R C S T j)+(∑ j∈O,ch A R C S T j) :=
    (sum_add_sum_compl C (ch A R C S T)).symm
  have hc := sum_credit A R C S T D
  have hpt (j : ix n) (hj : j∈O) : 2≤ch A R C S T j :=
    (col_bound A R C S T D hT j (mem_sdiff.mp hj).2).2.2.2.2.2.2.2.1 (by omega)
  have he := sum_le_sum (s:=O) (fun j hj=>hpt j hj)
  simp only [sum_const,nsmul_eq_mul] at he
  have hpt' (j : ix n) (hj : j∈O) : 4-2*I (j∈B)-I (j∈S)≤ch A R C S T j := by
    have hh := ((col_bound A R C S T D hT j (mem_sdiff.mp hj).2).2.2.2.2.2.2.2.2 hq).1
    have hj' : j∈outsideCols C := hj
    simpa [B,badDense,hj',I] using hh
  have he' := sum_le_sum (s:=O) (fun j hj=>hpt' j hj)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,indicator_card_subset O B hB,indicator_card_subset O S hS] at he'
  simp only [sum_const,nsmul_eq_mul] at he'
  change 2*(O.card:ℤ)+6≤_ ∧ 4*(O.card:ℤ)-2*(B.card:ℤ)-(S.card:ℤ)+6≤_
  omega

public theorem bad_global_geometry (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hT : ∀ i∈T,i∉R) (hall : mandatoryRows A R≠marks R)
    (hbad : (∑ j,ch A R C S T j)<4*(T.card:ℤ)) :
    7≤(T.card:ℤ) ∧ ((outsideCols C).card:ℤ)<2*(T.card:ℤ) ∧
    2*((outsideCols C).card-(T.card:ℤ))+2<(badDense A C T).card := by
  have hq : 7≤(T.card:ℤ) := by
    by_contra! h
    have hh := small_global A R C S T D hall hT (by omega)
    omega
  have he := global_bounds A R C S T D hT hq
  have hs : (S.card:ℤ)≤2 := by exact_mod_cast D.sbound
  omega

theorem bad_mandatory_geometry (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hT : ∀ i∈T,i∉R) (hm : T⊆mandatoryRows A R)
    (hbad : (∑ j,g A R C S T j)<4*(T.card:ℤ)) :
    5≤(T.card:ℤ) ∧ (S.card:ℤ)≤1 ∧ ((outsideCols C).card:ℤ)-3<2*(T.card:ℤ) ∧
    2*((outsideCols C).card-(T.card:ℤ))-6<(denseCols A C).card := by
  have hq : 5≤(T.card:ℤ) := by
    by_contra! h
    have hh := small_mandatory A R C S T D hT hm (by omega)
    omega
  have hq' := card_le_marks R T hT
  have hr : 7≤(n:ℤ)-(R.card:ℤ) := by have := D.hmod; have := D.nmod; omega
  have hs : (S.card:ℤ)≤1 := by exact_mod_cast D.sbound7 hr
  have h2 := raw_sum_bound A R C S T D hT hm 2 (Or.inl rfl) (by omega)
  have h4 := raw_sum_bound A R C S T D hT hm 4 (Or.inr rfl) (by omega)
  norm_num at h2 h4
  omega

theorem dense_sub (A : ix n → ix n → ℤ) (C T : Finset (ix n)) :
    badDense A C T⊆denseCols A C := by
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩

public theorem bad_admission (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hT : ∀ i∈T,i∉R) (hb : Bad A R C S T) :
    5≤(T.card:ℤ) ∧ 7≤(n:ℤ)-(R.card:ℤ) ∧ (S.card:ℤ)≤1 ∧
    (R.card:ℤ)≤2*((n:ℤ)-(R.card:ℤ))+3 ∧
    3≤(denseCols A C).card ∧ ((R.card:ℤ)-2)/3<(T.card:ℤ) := by
  have hN := card_O C
  rw [D.ccard] at hN
  have hq := card_le_marks R T hT
  have hh := D.hmin
  have hhm := D.hmod
  have hnm := D.nmod
  rcases hb with ⟨hm,hbad⟩|⟨hall,hbad⟩
  · obtain ⟨hq5,hs,hq2,hd⟩ := bad_mandatory_geometry A R C S T D hT hm hbad
    omega
  · obtain ⟨hq7,hq2,hd⟩ := bad_global_geometry A R C S T D hT hall hbad
    have hr : 7≤(n:ℤ)-(R.card:ℤ) := by omega
    have hs : (S.card:ℤ)≤1 := by exact_mod_cast D.sbound7 hr
    have hd' := card_le_card (dense_sub A C T)
    omega

public theorem dense_nonzero (A : ix n → ix n → ℤ) (C : Finset (ix n)) (j : ix n)
    (hj : j∈denseCols A C) (i : ix n) : A i j≠0 := by
  intro he
  have hz : cz A j=0 := (mem_filter.mp hj).2
  have hh := single_le_sum (f:=fun i=>I (A i j=0)) (fun k _=>(ind_bounds _).1) (mem_univ i)
  change I (A i j=0)≤cz A j at hh
  simp [I,he,hz] at hh

theorem colzeros_le_marks (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) (D : Data A R C S)
    (j : ix n) (hj : j∉C) : cz A j≤(n:ℤ)-(R.card:ℤ) := by
  have he : cz A j=∑ i∈marks R,I (A i j=0) := by
    unfold cz
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hir : i∈R := by simpa [marks] using hi
    simp [I,D.rep i hir j,hj]
  rw [he,←card_marks]
  have hh := sum_le_sum (s:=marks R) (fun i _=>(ind_bounds (A i j=0)).2)
  simpa using hh

-- Mandatory low-two rows have nearly full one-support, so if there
-- are too many, their aggregate ones alone defeat the deficient cut.
theorem mandatory_low_one (A : ix n → ix n → ℤ) (R C S T L : Finset (ix n)) (D : Data A R C S)
    (hT : T⊆mandatoryRows A R) (hLT : L⊆T)
    (hlow : ∀ i∈L,(∑ j∈outsideCols C,I (A i j=2))≤4) :
    ((L.card:ℤ)*(((outsideCols C).card:ℤ)-6))≤∑ j∈outsideCols C,count A L j 1 := by
  let O := outsideCols C
  have hpt (i : ix n) (hi : i∈L) : (O.card:ℤ)-6≤∑ j∈O,I (A i j=1) := by
    have hsingle : ({i} : Finset (ix n))⊆mandatoryRows A R := by
      intro k hk
      have he : k=i := mem_singleton.mp hk
      rw [he]
      exact hT (hLT hi)
    have hz := mandatory_holes A R C S {i} D hsingle
    simp [count] at hz
    have ht := hlow i hi
    have he : (∑ j∈O,I (A i j=0))+(∑ j∈O,I (A i j=1))+(∑ j∈O,I (A i j=2))=(O.card:ℤ) := by
      rw [←sum_add_distrib,←sum_add_distrib]
      calc
        _ = ∑ j∈O,(1:ℤ) := by
          apply sum_congr rfl
          intro j _
          have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := D.residues i j; omega
          rcases hv with h|h|h <;> simp [I,h]
        _ = _ := by simp
    change (∑ j∈O,I (A i j=0))≤2 at hz
    change (∑ j∈O,I (A i j=2))≤4 at ht
    omega
  have hs := sum_le_sum (s:=L) (fun i hi=>hpt i hi)
  rw [sum_comm] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  change (L.card:ℤ)*((O.card:ℤ)-6)≤∑ j∈O,∑ i∈L,I (A i j=1)
  exact hs

public theorem repair_supply (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (D : Data A R C S)
    (hT : ∀ i∈T,i∉R) (hb : Bad A R C S T) :
    ∃ U : Finset (ix n), U⊆T ∧ (U.card:ℤ)=((R.card:ℤ)-2)/3 ∧
      ∀ i∈U,5≤∑ j∈outsideCols C,I (A i j=2) := by
  classical
  let h : ℤ := R.card
  let r : ℤ := (n:ℤ)-h
  let q : ℤ := T.card
  let O := outsideCols C
  let N : ℤ := O.card
  let K := (h-2)/3
  have hN : N=h+r-1 := by dsimp [N,O,r,h]; rw [card_O,D.ccard]; omega
  have hn := D.nmin
  have hnm := D.nmod
  have hhm := D.hmod
  have hh : 5≤h := D.hmin
  have hK0 : 0≤K := by dsimp [K]; omega
  have hK : 3*K=h-2 := by dsimp [K,h] at *; omega
  have hqle : q≤r := card_le_marks R T hT
  obtain ⟨hq5,hr7,hs1,hcap,hdense,hKq⟩ := bad_admission A R C S T D hT hb
  have hKq' : K<q := hKq
  rcases hb with ⟨hm,hbad⟩|⟨hall,hbad⟩
  · obtain ⟨_,_,hq2,_⟩ := bad_mandatory_geometry A R C S T D hT hm hbad
    let H := T.filter (fun i=>5≤∑ j∈O,I (A i j=2))
    let L := T\H
    by_cases hH : K.toNat≤H.card
    · obtain ⟨U,hUH,hUK⟩ := exists_subset_card_eq hH
      refine ⟨U,hUH.trans (filter_subset _ _),?_,fun i hi=>(mem_filter.mp (hUH hi)).2⟩
      rw [hUK,Int.toNat_of_nonneg hK0]
    · have hL : (L.card:ℤ)≥q-K+1 := by
        have hsub : H⊆T := filter_subset _ _
        have hlt : (H.card:ℤ)<K := by
          have he : (K.toNat:ℤ)=K := Int.toNat_of_nonneg hK0
          omega
        have he : (L.card:ℤ)=(T.card:ℤ)-(H.card:ℤ) := by
          unfold L
          rw [card_sdiff,inter_eq_left.mpr hsub,Nat.cast_sub (card_le_card hsub)]
        change (L.card:ℤ)≥(T.card:ℤ)-K+1
        omega
      have hLT : L⊆T := sdiff_subset
      have hlow (i : ix n) (hi : i∈L) : (∑ j∈O,I (A i j=2))≤4 := by
        have hmem := mem_sdiff.mp hi
        have h := hmem.2
        simp [H,hmem.1] at h
        omega
      have hones := mandatory_low_one A R C S T L D hm hLT hlow
      have hLn : 0<(L.card:ℤ) := by omega
      have hN11 : 11≤N := by omega
      have hNcase : N=11 ∨ 14≤N := by omega
      have hsumg : (∑ j∈O,g A R C S T j)≤∑ j,g A R C S T j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>MyersonSupportZeroCOneCuts.cost_nn A R C S T D hT j)
      have hcount (j : ix n) : count A L j 1≤(L.card:ℤ) := by
        unfold count
        simpa using sum_le_sum (s:=L) (fun i _=>(ind_bounds (A i j=1)).2)
      have hbad' : (∑ j,g A R C S T j)<4*q := hbad
      rcases hNcase with he|he
      · have hh5 : h=5 := by omega
        have hr7' : r=7 := by omega
        have hK1 : K=1 := by omega
        have hLq : (L.card:ℤ)=q := by have := card_le_card hLT; omega
        have hp (j : ix n) (hj : j∈O) : count A L j 1≤g A R C S T j := by
          have hno := (mem_sdiff.mp hj).2
          have hLmark (i : ix n) (hi : i∈L) := hT i (hLT hi)
          have hu := colzeros_le_marks A R C S D j hno
          have hu' := u_O A R C S j hno
          have hs := ind_bounds (j∈S)
          have hz := cz_nn A j
          have hcap : 2*h+4-3*u A R C S j≥7 := by
            by_cases hjS : j∈S
            · have hsp := (mem_filter.mp (D.special hjS)).2
              simp [I,hjS] at hu'
              omega
            · simp [I,hjS] at hu'
              omega
          have hcc := col_bound A R C S L D hLmark j hno
          have hcb : 0≤2*cz A j+2-6*u A R C S j := by
            by_cases hjS : j∈S
            · have hsp := (mem_filter.mp (D.special hjS)).2
              simp [I,hjS] at hu'
              omega
            · simp [I,hjS] at hu'
              omega
          have he' := g_mono A R C S L T D.residues hLT j
          rw [raw_formula A R C S L j D.residues hno hLmark] at he'
          have hcnt := hcount j
          have h1 := count_nn A L j 1
          have h2 := count_nn A L j 2
          omega
        have hsum := sum_le_sum (s:=O) (fun j hj=>hp j hj)
        change (L.card:ℤ)*(N-6)≤∑ j∈O,count A L j 1 at hones
        rw [he,hLq] at hones
        omega
      · have hL5 : 5≤(L.card:ℤ) := by
          change N-3<2*q at hq2
          omega
        have hp (j : ix n) (hj : j∈O) : 5*count A L j 1≤(L.card:ℤ)*g A R C S T j := by
          have hLmark (i : ix n) (hi : i∈L) := hT i (hLT hi)
          have hg := (col_bound A R C S L D hLmark j (mem_sdiff.mp hj).2).2.2.2.2.1
          have hg' := (le_trans hg (g_mono A R C S L T D.residues hLT j))
          have hcnt := hcount j
          have hcn := count_nn A L j 1
          by_cases h5 : 5≤count A L j 1
          · rw [min_eq_left h5] at hg'
            have hh := mul_le_mul_of_nonneg_left hg' (show 0≤(L.card:ℤ) by positivity)
            linarith
          · rw [min_eq_right (by omega : count A L j 1≤5)] at hg'
            have hh := mul_le_mul_of_nonneg_left hg' (show 0≤(L.card:ℤ) by positivity)
            have hh' := mul_le_mul_of_nonneg_right hL5 hcn
            linarith
        have hsum := sum_le_sum (s:=O) (fun j hj=>hp j hj)
        rw [←mul_sum,←mul_sum] at hsum
        change (L.card:ℤ)*(N-6)≤∑ j∈O,count A L j 1 at hones
        have hm1 := mul_le_mul_of_nonneg_left hones (by decide : (0:ℤ)≤5)
        have hm2 := mul_le_mul_of_nonneg_left hsumg (le_of_lt hLn)
        have hcomb : (L.card:ℤ)*(5*(N-6))≤(L.card:ℤ)*(∑ j,g A R C S T j) := by nlinarith only [hm1,hm2,hsum]
        have he' := le_of_mul_le_mul_left hcomb hLn
        omega
  · obtain ⟨_,_,hd⟩ := bad_global_geometry A R C S T D hT hall hbad
    let B := badDense A C T
    have hBO : B⊆O := filter_subset _ _
    have hd' : 2*(4:ℤ)<(B.card:ℤ) := by change 2*(N-q)+2<(B.card:ℤ) at hd; omega
    have hcol (j : ix n) (hj : j∈B) : (∑ i∈T,I (A i j=1))≤1 := (mem_filter.mp hj).2.2
    have hdense (i : ix n) (hi : i∈T) (j : ix n) (hj : j∈B) : A i j=1 ∨ A i j=2 := by
      have hnz := dense_nonzero A C j (dense_sub A C T hj) i
      have hh := D.residues i j
      omega
    obtain ⟨U,hUT,hUK,hU⟩ := exists_repairs A T B O 4 K.toNat hBO (by decide) hd' hdense hcol (by omega)
    refine ⟨U,hUT,?_,hU⟩
    rw [hUK,Int.toNat_of_nonneg hK0]

end MyersonSupportZeroCOneAdmission
#print axioms MyersonSupportZeroCOneAdmission.bad_admission
#print axioms MyersonSupportZeroCOneAdmission.repair_supply
