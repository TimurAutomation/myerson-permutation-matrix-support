module
public import ZeroCOneAdmission
namespace MyersonSupportZeroCOneLower
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCUpper MyersonSupportZeroCOneGeometry MyersonSupportZeroCOneCuts MyersonSupportZeroCOneFailure MyersonSupportZeroCOneAdmission
variable {n : ℕ}

public theorem no_lower_obstruction (A : ix n → ix n → ℤ) (R C V T J S U : Finset (ix n))
    (data : Data A R C V) (hT : ∀ i∈T,i∉R) (hbad : Bad A R C V T)
    (hJO : J⊆outsideCols C) (hS : ∀ i∈S,i∉R) (hj : 0<J.card) (hs : 3≤S.card)
    (hK : (U.card:ℤ)=((R.card:ℤ)-2)/3)
    (hsmall : ((R.card:ℤ)+1)*(J.card:ℤ)<2*(S.card:ℤ)+5*(U.card:ℤ))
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
  have hcard (V : Finset (ix n)) (hv : ∀ i∈V,i∉R) : (V.card:ℤ)≤r := card_le_marks R V hv
  have hq := hcard T hT
  have hp := hcard S hS
  have ⟨hq5,hr7,hv,_,_,_⟩ := bad_admission A R C V T data hT hbad
  have hh : 5≤h := data.hmin
  have hhm := data.hmod
  have hf : f=1 := by dsimp [f]; exact_mod_cast data.ccard
  have hp3 : 3≤p := by dsimp [p]; exact_mod_cast hs
  have hj0 : 0≤jn := by dsimp [jn]; positivity
  have hKeq : 3*K=h-2 := by dsimp [K,h] at *; omega
  have hsm : (h+1)*jn<2*p+5*K := hsmall
  have hjp : jn<p := by
    by_contra! hle
    have h1 := mul_le_mul_of_nonneg_left hle (show 0≤h+1 by omega)
    have h2 := mul_le_mul_of_nonneg_left hp3 (show 0≤h-1 by omega)
    nlinarith only [h1,h2,hsm,hKeq,hh]
  have hrem : 7≤(O.card:ℤ)-jn := by
    by_cases h5 : h=5
    · rw [h5] at hsm hKeq
      omega
    · have h8 : 8≤h := by dsimp [h] at *; omega
      omega
  have hDsub : badDense A C T ⊆ D := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩
  have hd' := card_le_card hDsub
  have hDS : D⊆O := filter_subset _ _
  obtain ⟨i0,hi0⟩ := card_pos.mp (by omega : 0<S.card)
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
  have hVS : V⊆O := fun j hj=>(mem_filter.mp (data.special hj)).1
  rcases hbad with ⟨hm,hbad⟩|⟨hall,hbad⟩
  · have hdis : Disjoint T S := by
      rw [disjoint_left]
      intro i hiT hiS
      have hh := mandatory_holes A R C V {i} data (by intro k hk; rw [mem_singleton.mp hk]; exact hm hiT)
      simp [count] at hh
      have hs := hsupp i hiS
      have hb := ind_bounds (i∈U)
      have hd : ((O\J).card:ℤ)=(O.card:ℤ)-jn := by
        rw [card_sdiff,inter_eq_left.mpr hJO,Nat.cast_sub (card_le_card hJO)]
      have hsum : (∑ j∈O\J,I (A i j=0))+(∑ j∈O\J,I (A i j≠0))=((O\J).card:ℤ) := by
        rw [←sum_add_distrib]
        calc
          _ = ∑ j∈O\J,(1:ℤ) := by
            apply sum_congr rfl
            intro j _
            by_cases hz : A i j=0 <;> simp [I,hz]
          _ = _ := by simp
      have hle := sum_le_sum_of_subset_of_nonneg (sdiff_subset : O\J⊆O) (fun j _ _=>(ind_bounds (A i j=0)).1)
      change (∑ j∈O,I (A i j=0))≤2 at hh
      change (∑ j∈O\J,I (A i j≠0))≤_ at hs
      omega
    have hqp : q+p≤r := by
      have h := hcard (T∪S) (by intro i hi; rcases mem_union.mp hi with hi|hi; exact hT i hi; exact hS i hi)
      rw [card_union_of_disjoint hdis,Nat.cast_add] at h
      omega
    have he := raw_sum_bound A R C V T data hT hm 4 (Or.inr rfl) (by omega)
    norm_num at he
    change 4*(O.card:ℤ)≤(∑ j,g A R C V T j)+4*(V.card:ℤ)+2*(D.card:ℤ)+8 at he
    change (∑ j,g A R C V T j)<4*q at hbad
    omega
  · have ⟨hq7,_,_⟩ := bad_global_geometry A R C V T data hT hall hbad
    have he := global_bounds A R C V T data hT hq7
    have hjbig : 2*h-5≤jn := by
      change 2*(O.card:ℤ)+6≤_ ∧ 4*(O.card:ℤ)-2*(badDense A C T).card-(V.card:ℤ)+6≤_ at he
      change (∑ j,ch A R C V T j)<4*q at hbad
      by_contra! hle
      omega
    have hj5 : 5≤jn := by omega
    have hp13 : 13≤p := by
      have hm := mul_le_mul_of_nonneg_left hj5 (show 0≤h+1 by omega)
      linarith
    have hj6 : 6*jn < 2*p+5*K := by
      have hm := mul_le_mul_of_nonneg_right (show (6:ℤ)≤h+1 by omega) hj0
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
        4-2*I (j∈D)-I (j∈V)+(if j∈J then 0 else 4-k j)≤ch A R C V T j := by
      have hno := (mem_sdiff.mp hj).2
      have hc := col_bound A R C V T data hT j hno
      have hcol := hc.2.2.2.2.2.2.2.2 hq7
      have hbase : 4-2*I (j∈D)-I (j∈V)≤ch A R C V T j := by
        have hI : I (cz A j=0 ∧ count A T j 1≤1)≤I (j∈D) := by
          by_cases hd : cz A j=0 ∧ count A T j 1≤1
          · have hjD : j∈D := mem_filter.mpr ⟨hj,hd.1⟩
            simp [I,hd,hjD]
          · simpa [I,hd] using (ind_bounds (j∈D)).1
        omega
      by_cases hjJ : j∈J
      · simpa [hjJ] using hbase
      · by_cases hk : 4≤k j
        · simp only [hjJ,ite_false]; omega
        · have hz := hkz j
          have hsur := hcol.2 (by omega)
          have hkn : 0≤k j := sum_nonneg (fun i _=>(ind_bounds _).1)
          have hmin : 4-k j≤min (2*h-6) (cz A j-7) := by omega
          have hi := ind_bounds (j∈D)
          have hv := ind_bounds (j∈V)
          simp only [hjJ,ite_false]
          omega
    have hsum := sum_le_sum (s:=O) (fun j hj=>hpt j hj)
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,indicator_card_subset O D hDS,indicator_card_subset O V hVS] at hsum
    simp_rw [hswap] at hsum
    rw [←sum_filter,hfilter,sum_sub_distrib] at hsum
    simp only [sum_const,nsmul_eq_mul] at hsum
    have hdiff : ((O\J).card:ℤ)=(O.card:ℤ)-jn := by
      rw [card_sdiff,inter_eq_left.mpr hJO,Nat.cast_sub (card_le_card hJO)]
    rw [hdiff] at hsum
    have hnn (j : ix n) : 0≤ch A R C V T j := by
      unfold ch
      have h1 := MyersonSupportZeroCOneCuts.cost_nn A R C V T data hT j
      have h2 := MyersonSupportZeroCOneCuts.reserve_nn A R C V data j
      omega
    have htot := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>hnn j)
    change (∑ j∈O,ch A R C V T j)≤∑ j,ch A R C V T j at htot
    change (∑ j,ch A R C V T j)<4*q at hbad
    omega

end MyersonSupportZeroCOneLower
#print axioms MyersonSupportZeroCOneLower.no_lower_obstruction
