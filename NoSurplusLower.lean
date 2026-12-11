module
public import NoSurplusGeometry
namespace MyersonSupportNoSurplusLower
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCUpper MyersonSupportNoSurplusGeometry
variable {n : ℕ}

public theorem no_lower_obstruction (A : ix n → ix n → ℤ) (R C X L T J S U : Finset (ix n))
    (u b H loss : ix n → ℤ) (B0 R0 Dn : ℤ)
    (Data0 : MyersonSupportNoSurplusGeometry.Data A R C X L u b H loss B0 R0)
    (hT : T⊆X) (hq2 : 2≤(T.card:ℤ))
    (hbad : (∑ j∈outsideCols C,MyersonSupportSurplusNetwork.g A X (outsideCols C) b H T j)+3*R0<4*(T.card:ℤ))
    (hJO : J⊆outsideCols C) (hS : ∀ i∈S,i∉R) (hs : 0<S.card)
    (hK : 3*(U.card:ℤ)≤(R.card:ℤ))
    (hDn : Dn≤B0)
    (hsmall : ((R.card:ℤ)+1)*(J.card:ℤ)<2*(S.card:ℤ)+5*(U.card:ℤ)+Dn)
    (hsupp : ∀ i∈S,(∑ j∈outsideCols C\J,I (A i j≠0))≤1+3*I (i∈U))
    (hlarge : ∀ j∈outsideCols C,7≤cz A j→min 9 (cz A j-3)≤3*u j) : False := by
  classical
  let h : ℤ := R.card
  let f : ℤ := C.card
  let r : ℤ := (n:ℤ)-h
  let q : ℤ := T.card
  let p : ℤ := S.card
  let jn : ℤ := J.card
  let K : ℤ := U.card
  let O := outsideCols C
  let D := O.filter (fun j=>cz A j=0)
  let k (j : ix n) := ∑ i∈S,I (A i j≠0)
  have hO : (O.card:ℤ)=(n:ℤ)-f := by
    unfold O outsideCols
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
    have hc : C.card≤n := by simpa using card_le_univ C
    rw [Nat.cast_sub hc]
  have hcard (V : Finset (ix n)) (hv : ∀ i∈V,i∉R) : (V.card:ℤ)≤r := by
    have hc := card_le_card (show V⊆univ\R from fun i hi=>mem_sdiff.mpr ⟨mem_univ i,hv i hi⟩)
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at hc
    have hh : R.card≤n := by simpa using card_le_univ R
    dsimp [r,h]
    omega
  have hq := hcard T (fun i hi=>Data0.marked i (hT hi))
  have hp := hcard S hS
  have ⟨hq7,_,hd⟩ := failure_geometry A R C X L T u b H loss B0 R0 Data0 hT hq2 hbad
  have hDsub : badDense A C T ⊆ D := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩
  have hd' := card_le_card hDsub
  have hDS : D⊆O := filter_subset _ _
  obtain ⟨i0,hi0⟩ := card_pos.mp hs
  have hDpt (j : ix n) (hj : j∈O) :
      I (j∈D)≤I (j∈J)+(if j∈J then 0 else I (A i0 j≠0)) := by
    by_cases hjD : j∈D
    · have hz := (mem_filter.mp hjD).2
      have hnz : A i0 j≠0 := by
        intro hz'
        have he := single_le_sum (f:=fun i=>I (A i j=0)) (fun i _=>(ind_bounds _).1) (mem_univ i0)
        change I (A i0 j=0)≤cz A j at he
        simp [I,hz',hz] at he
      by_cases hjJ : j∈J <;> simp [I,hjD,hjJ,hnz]
    · by_cases hjJ : j∈J <;> simp [I,hjD,hjJ] <;> split <;> omega
  have hDsum := sum_le_sum (s:=O) (fun j hj=>hDpt j hj)
  rw [sum_add_distrib,indicator_card_subset O D hDS,indicator_card_subset O J hJO] at hDsum
  have hfilter : O.filter (fun j=>j∉J)=O\J := by ext j; simp
  have hswap (j : ix n) (x : ℤ) : (if j∈J then 0 else x)=(if j∉J then x else 0) := by by_cases hj : j∈J <;> simp [hj]
  simp_rw [hswap] at hDsum
  rw [←sum_filter,hfilter] at hDsum
  have hs0 := hsupp i0 hi0
  change (∑ j∈O\J,I (A i0 j≠0))≤1+3*I (i0∈U) at hs0
  have hU0 := ind_bounds (i0∈U)
  have hdle : (D.card:ℤ)≤jn+4 := by dsimp [jn]; omega
  let G := MyersonSupportSurplusNetwork.g A X O b H T
  let ch := MyersonSupportNoSurplusGeometry.charge A X O T b H u
  have hh : 2*f+3≤h := Data0.hmin
  have hf : 4≤f := Data0.fmin
  have hbudget : B0≤h-2*f-3 := Data0.budget
  have hls : (∑ j∈O,loss j)≤B0 := Data0.lossSum
  have hL : (L.card:ℤ)≤4 := Data0.special4
  have hR : (∑ j∈O,u j)≤R0 := Data0.totalR
  have hbad' : (∑ j∈O,ch j)<4*q := by
    change (∑ j∈O,G j)+3*R0<4*q at hbad
    change (∑ j∈O,(G j+3*u j))<4*q
    rw [sum_add_distrib,←mul_sum]
    omega
  have hbase (j : ix n) (hj : j∈O) : 4-2*I (j∈D)-loss j-I (j∈L)≤ch j := by
    have hc := ((col_bound A R C X L T u b H loss B0 R0 Data0 hT j hj).2.2.2.2.1 hq7).2
    have hi : I (j∈badDense A C T)≤I (j∈D) := by
      by_cases he:j∈badDense A C T
      · simp [I,he,hDsub he]
      · simp [I,he]; split <;> omega
    change _≤ch j at hc
    omega
  have hbasesum := sum_le_sum (s:=O) (fun j hj=>hbase j hj)
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,indicator_card_subset O D hDS,indicator_card_subset O L Data0.specialSub] at hbasesum
  simp only [sum_const,nsmul_eq_mul] at hbasesum
  have hjbig : 3*h-2*f-9<2*jn := by omega
  have hhn : 11≤h := by omega
  have hj9 : 9≤jn := by omega
  have hp13 : 13≤p := by
    have hm := mul_le_mul_of_nonneg_left hj9 (show 0≤h+1 by omega)
    change (h+1)*jn<2*p+5*K+Dn at hsmall
    change 3*K≤h at hK
    linarith
  have hj6 : 6*jn<2*p+5*K+Dn := by
    have hm := mul_le_mul_of_nonneg_right (show (6:ℤ)≤h+1 by omega) (show 0≤jn by positivity)
    linarith
  have hks : (∑ j∈O\J,k j)≤p+3*K := by
    have he := sum_le_sum (s:=S) (fun i hi=>hsupp i hi)
    rw [sum_comm] at he
    change (∑ j∈O\J,k j)≤_ at he
    rw [sum_add_distrib,←mul_sum] at he
    have hu := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _=>(ind_bounds (i∈U)).1)
    rw [MyersonSupportZeroBoost.sum_indicator] at hu
    simp only [sum_const,nsmul_eq_mul,mul_one] at he
    dsimp [p,K]
    omega
  have hkz (j : ix n) : p-k j≤cz A j := by
    have hs := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _=>(ind_bounds (A i j=0)).1)
    change (∑ i∈S,I (A i j=0))≤cz A j at hs
    have he : (∑ i∈S,I (A i j=0)) + k j=p := by
      unfold k
      rw [←sum_add_distrib]
      simp only [I]
      have hsum : (∑ i∈S, ((if A i j=0 then (1:ℤ) else 0)+(if A i j≠0 then 1 else 0)))=∑ i∈S,(1:ℤ) := by
        apply sum_congr rfl
        intro i hi
        by_cases he : A i j=0 <;> simp [he]
      rw [hsum]
      simp [p]
    omega
  have hpt (j : ix n) (hj : j∈O) :
      4-2*I (j∈D)-loss j-I (j∈L)+(if j∈J then 0 else 4-k j)≤ch j := by
    have hb := hbase j hj
    by_cases hjJ : j∈J
    · simpa [hjJ] using hb
    · by_cases hk:4≤k j
      · simp only [hjJ,ite_false]; omega
      · have hz := hkz j
        have hkn : 0≤k j := sum_nonneg (fun i _=>(ind_bounds _).1)
        have hu := hlarge j hj (by omega)
        have hg := (col_bound A R C X L T u b H loss B0 R0 Data0 hT j hj).1
        have hn := Data0.nonneg j hj
        have hi := ind_bounds (j∈D)
        have hi' := ind_bounds (j∈L)
        change 0≤G j at hg
        change _≤G j+3*u j
        simp only [hjJ,ite_false]
        omega
  have hsum := sum_le_sum (s:=O) (fun j hj=>hpt j hj)
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,indicator_card_subset O D hDS,indicator_card_subset O L Data0.specialSub] at hsum
  simp_rw [hswap] at hsum
  rw [←sum_filter,hfilter,sum_sub_distrib] at hsum
  simp only [sum_const,nsmul_eq_mul] at hsum
  have hdiff : ((O\J).card:ℤ)=(O.card:ℤ)-jn := by
    rw [card_sdiff,inter_eq_left.mpr hJO,Nat.cast_sub (card_le_card hJO)]
  rw [hdiff] at hsum
  change 3*K≤h at hK
  omega

end MyersonSupportNoSurplusLower
#print axioms MyersonSupportNoSurplusLower.no_lower_obstruction
