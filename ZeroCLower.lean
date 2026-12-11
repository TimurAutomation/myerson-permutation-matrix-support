module
public import ZeroCUpper
namespace MyersonSupportZeroCLower
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCFlow MyersonSupportZeroCGeometry MyersonSupportZeroCUpper
variable {n : ℕ}

public theorem no_lower_obstruction (A : ix n → ix n → ℤ) (R C T J S U : Finset (ix n))
    (ha : Residues A) (hf : 4≤(C.card:ℤ)) (hh : 2*(C.card:ℤ)+3≤(R.card:ℤ))
    (hr : 4≤(n:ℤ)-(R.card:ℤ)) (hT : ∀ i∈T,i∉R)
    (hbad : (∑ j,charge A R C T j)<4*(T.card:ℤ))
    (hJO : J⊆outsideCols C) (hS : ∀ i∈S,i∉R) (hs : 0<S.card)
    (hK : (U.card:ℤ)=((R.card:ℤ)-2*(C.card:ℤ))/3)
    (hsmall : ((R.card:ℤ)+1)*(J.card:ℤ)<2*(S.card:ℤ)+3*(U.card:ℤ))
    (hsupp : ∀ i∈S,(∑ j∈outsideCols C\J,I (A i j≠0))≤1+3*I (i∈U)) : False := by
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
    have hh := card_le_univ R
    dsimp [r,h]
    omega
  have hq := hcard T hT
  have hp := hcard S hS
  have ⟨hq7,_,hd⟩ := bad_cut_geometry A R C T ha hf hh hr hT hbad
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
  have hjbig : h≤jn := by dsimp [h,f,jn] at *; omega
  have hhn : 11≤h := by dsimp [h,f]; omega
  have hK' : 3*K≤h := by dsimp [K,h,f] at *; omega
  have hsm : (h+1)*jn<2*p+3*K := hsmall
  have hj11 : 11≤jn := by omega
  have hp13 : 13≤p := by
    have hm := mul_le_mul_of_nonneg_left hj11 (show 0≤h+1 by omega)
    linarith
  have hj6 : 6*jn < 2*p+3*K := by
    have hm := mul_le_mul_of_nonneg_right (show (6:ℤ)≤h+1 by omega) (show 0≤jn by dsimp [jn]; positivity)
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
      4-2*I (j∈D)+(if j∈J then 0 else 4-k j)≤charge A R C T j := by
    have hno := (mem_sdiff.mp hj).2
    have he := column_charge_bound h q (count A T j 1) (count A T j 2) (count A T j 0) (cz A j)
      (by omega) hq7 (count_nn A T j 1) (count_nn A T j 2)
      ⟨count_nn A T j 0,count_zero_le A T j⟩ (by have hc := count_sum A T j ha; omega)
    have hcol : 2≤charge A R C T j ∧ (cz A j≠0→4≤charge A R C T j) ∧
        (7≤cz A j→4+min (2*h-6) (cz A j-7)≤charge A R C T j) := by
      rw [charge_O A R C T j ha hno hT]
      simp only [reserve,hno,ite_false]
      refine ⟨he.1,?_,he.2.2⟩
      intro hz
      simpa [hz] using he.2.1
    have hbase : 4-2*I (j∈D)≤charge A R C T j := by
      by_cases hd : j∈D
      · simpa [I,hd] using hcol.1
      · have hz : cz A j≠0 := fun hz=>hd (mem_filter.mpr ⟨hj,hz⟩)
        simpa [I,hd] using hcol.2.1 hz
    by_cases hjJ : j∈J
    · simpa [hjJ] using hbase
    · by_cases hk : 4≤k j
      · simp only [hjJ,ite_false]; omega
      · have hz := hkz j
        have hsur := hcol.2.2 (by omega)
        have hkn : 0≤k j := sum_nonneg (fun i _=>(ind_bounds _).1)
        have hmin : 4-k j≤min (2*h-6) (cz A j-7) := by omega
        have hi := ind_bounds (j∈D)
        simp only [hjJ,ite_false]
        omega
  have hsum := sum_le_sum (s:=O) (fun j hj=>hpt j hj)
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,indicator_card_subset O D hDS] at hsum
  simp_rw [hswap] at hsum
  rw [←sum_filter,hfilter,sum_sub_distrib] at hsum
  simp only [sum_const,nsmul_eq_mul] at hsum
  have hdiff : ((O\J).card:ℤ)=(O.card:ℤ)-jn := by
    rw [card_sdiff,inter_eq_left.mpr hJO,Nat.cast_sub (card_le_card hJO)]
  rw [hdiff] at hsum
  have hnn := charge_nn A R C T ha (by omega) hr hT
  have htot := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>hnn j)
  change (∑ j∈O,charge A R C T j)≤∑ j,charge A R C T j at htot
  change (∑ j,charge A R C T j)<4*q at hbad
  have hhf : 2*f+3≤h := hh
  omega

end MyersonSupportZeroCLower
#print axioms MyersonSupportZeroCLower.no_lower_obstruction
