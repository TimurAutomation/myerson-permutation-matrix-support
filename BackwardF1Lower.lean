module
public import BackwardF1LowerGroups
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCUpper MyersonSupportSurplusAdmission
variable {n : ℕ}

-- The lower negative obstruction must contradict the very same positive cut.
set_option maxHeartbeats 0 in
public theorem f1_no_lower_group (A : ix n→ix n→ℤ) (O X T L J S U E : Finset (ix n))
        (H0 loss u b H : ix n→ℤ) (C0 h r aC bC Dn : ℤ) (extra:Bool)
    (ha:Residues A) (D0:ReserveData A O L H0 loss u b H C0 extra)
    (hLoss:∀ j,0≤loss j ∧ loss j≤2) (hT:T⊆X) (hq7:7≤(T.card:ℤ))
    (hO:(O.card:ℤ)=h+r-1) (hh:6≤h) (hqle:(T.card:ℤ)≤r) (hCnn:0≤C0)
    (hls:(∑ j∈O,loss j)≤2*(r-(T.card:ℤ)))
    (ha0:0≤aC) (hb0:0≤bC) (hbudget:aC+2*bC≤h-5)
    (hEc:(E.card:ℤ)=aC) (hEU:Disjoint U E) (hK:3*(U.card:ℤ)≤h-aC)
    (hDn:Dn≤aC+bC) (hls2:(∑ j∈O,loss j)≤2*(aC+bC))
    (hJO:J⊆O) (hs:0<S.card) (hp:(S.card:ℤ)≤r)
    (hsmall:(h+1)*(J.card:ℤ)<2*(S.card:ℤ)+5*(U.card:ℤ)+Dn+aC)
    (hsupp:∀ i∈S,(∑ j∈O\J,I (A i j≠0))≤1+3*I (i∈U)+I (i∈E))
    (hcase: ((∑ j∈O,count A T j 0)≤2*(T.card:ℤ) ∧ (L.card:ℤ)≤1 ∧
       (∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)<4*(T.card:ℤ) ∧
       ((J.card:ℤ)≤(O.card:ℤ)-8 → ∃ k:ℤ,
         (T.card:ℤ)+(S.card:ℤ)+k≤r ∧ (∑ j∈O,loss j)≤2*k)) ∨
       ((∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)+3*(C0+∑ j∈O,u j)<4*(T.card:ℤ))) : False := by
  classical
  let q : ℤ := T.card
  let p : ℤ := S.card
  let jn : ℤ := J.card
  let K : ℤ := U.card
  let D := O.filter (fun j=>cz A j=0)
  let k (j : ix n) := ∑ i∈S,I (A i j≠0)
  have hDS : D⊆O := filter_subset _ _
  have hSp : 1≤p := by dsimp [p]; exact_mod_cast hs
  have hjn0 : 0≤jn := by dsimp [jn]; positivity
  have hK0 : 0≤K := by dsimp [K]; positivity
  have hr7 : 7≤r := by omega
  have hbudget' : 6*(aC+5*K+Dn)≤13*h-15 := by omega
  change (h+1)*jn<2*p+5*K+Dn+aC at hsmall
  have hj6 : 6*jn<2*p+5*K+Dn+aC := by
    have hm := mul_le_mul_of_nonneg_right (show (6:ℤ)≤h+1 by omega) hjn0
    linarith
  have hj2p : jn≤2*p := by
    by_cases hj:jn≤2
    · omega
    · have he := mul_le_mul_of_nonneg_left (show 3≤jn by omega) (show 0≤h by omega)
      linarith
  have hjN : jn≤(O.card:ℤ)-8 := by
    by_contra! hbad
    have he := mul_le_mul_of_nonneg_right (show (7:ℤ)≤h+1 by omega) hjn0
    linarith
  have hsupp4 (i : ix n) (hi:i∈S) : (∑ j∈O\J,I (A i j≠0))≤4 := by
    have he := hsupp i hi
    by_cases hu:i∈U
    · have hn:i∉E := fun he=>disjoint_left.mp hEU hu he
      rw [show I (i∈U)=1 by simp [I,hu],show I (i∈E)=0 by simp [I,hn]] at he
      omega
    · have hb := ind_bounds (i∈E)
      rw [show I (i∈U)=0 by simp [I,hu]] at he
      omega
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
  have hs0 := hsupp4 i0 hi0
  have hdle : (D.card:ℤ)≤jn+4 := by dsimp [jn]; omega
  let G := MyersonSupportSurplusNetwork.g A X O b H T
  rcases hcase with ⟨hholes,hL,hbad,hsep⟩|hbad
  · obtain ⟨k0,hk0,hkl⟩ := hsep hjN
    let B := O.filter (fun j=>cz A j=0 ∧ count A T j 1≤1)
    have hBD : B⊆D := by intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩
    have hBc : (B.card:ℤ)≤(D.card:ℤ) := by exact_mod_cast card_le_card hBD
    have he := mandatory_sum A O X T L H0 loss u b H C0 extra ha D0 hLoss hT hholes 4 (Or.inr rfl) (by omega)
    norm_num at he
    change 4*(O.card:ℤ)≤(∑ j∈O,G j)+4*(L.card:ℤ)+(∑ j∈O,loss j)+2*(B.card:ℤ)+8 at he
    change (∑ j∈O,G j)<4*q at hbad
    change q+p+k0≤r at hk0
    omega
  · let ch := MyersonSupportNoSurplusGeometry.charge A X O T b H u
    have hL := D0.specialCount
    have hbad' : (∑ j∈O,ch j)<4*q := by
      change (∑ j∈O,G j)+3*(C0+∑ j∈O,u j)<4*q at hbad
      change (∑ j∈O,(G j+3*u j))<4*q
      rw [sum_add_distrib,←mul_sum]
      omega
    have hbase (j : ix n) (hj : j∈O) : 4-2*I (j∈D)-loss j-I (j∈L)≤ch j := by
      have hc := ((one_col_bound A O X T L H0 loss u b H C0 extra ha D0 hLoss hT j hj).2.2.2.2.1 hq7).2
      change _≤ch j at hc
      have hi : I (cz A j=0 ∧ count A T j 1≤1)≤I (j∈D) := by
        by_cases he:cz A j=0 <;> simp [I,D,hj,he] <;> split <;> omega
      omega
    have hbasesum := sum_le_sum (s:=O) (fun j hj=>hbase j hj)
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,indicator_card_subset O D hDS,indicator_card_subset O L D0.specialSub] at hbasesum
    simp only [sum_const,nsmul_eq_mul] at hbasesum
    have hjbig : 2*h-8<jn := by omega
    have hj5 : 5≤jn := by omega
    have hp13 : 13≤p := by
      have hm := mul_le_mul_of_nonneg_left hj5 (show 0≤h+1 by omega)
      linarith
    have hks : (∑ j∈O\J,k j)≤p+3*K+aC := by
      have he := sum_le_sum (s:=S) (fun i hi=>hsupp i hi)
      rw [sum_comm] at he
      change (∑ j∈O\J,k j)≤_ at he
      rw [sum_add_distrib,sum_add_distrib,←mul_sum] at he
      have hu := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _=>(ind_bounds (i∈U)).1)
      have hE := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _=>(ind_bounds (i∈E)).1)
      rw [MyersonSupportZeroBoost.sum_indicator] at hu hE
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
          have hu := D0.large j hj (by omega)
          have hg := (one_col_bound A O X T L H0 loss u b H C0 extra ha D0 hLoss hT j hj).1
          have hn := D0.nonneg j
          have hi := ind_bounds (j∈D)
          have hi' := ind_bounds (j∈L)
          change 0≤G j at hg
          have hlj := (hLoss j).1
          have hch : ch j=G j+3*u j := rfl
          change _≤G j+3*u j
          simp only [hjJ,ite_false]
          omega
    have hsum := sum_le_sum (s:=O) (fun j hj=>hpt j hj)
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,indicator_card_subset O D hDS,indicator_card_subset O L D0.specialSub] at hsum
    simp_rw [hswap] at hsum
    rw [←sum_filter,hfilter,sum_sub_distrib] at hsum
    simp only [sum_const,nsmul_eq_mul] at hsum
    have hdiff : ((O\J).card:ℤ)=(O.card:ℤ)-jn := by
      rw [card_sdiff,inter_eq_left.mpr hJO,Nat.cast_sub (card_le_card hJO)]
    rw [hdiff] at hsum
    change 3*K≤h-aC at hK
    omega
  

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f1_no_lower_group
