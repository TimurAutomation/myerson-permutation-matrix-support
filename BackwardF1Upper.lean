module
public import DenseGroupsWeighted
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCUpper MyersonSupportSurplusAdmission
variable {n : ℕ}

-- The weighted group can lose two units in its cardinal bound.
-- Equality of the actual positive and negative row sets then forces
-- two trimmed C2 rows, which reduce the positive demand by four.
set_option maxHeartbeats 0 in
public theorem f1_no_upper_group (A : ix n→ix n→ℤ) (O X T J B P I0 : Finset (ix n))
    (H0 loss u b H δ : ix n→ℤ) (C0 h r : ℤ) (extra:Bool)
    (ha:Residues A) (D:ReserveData A O J H0 loss u b H C0 extra)
    (hLoss:∀ j,0≤loss j ∧ loss j≤2) (hT:T⊆X) (hq7:7≤(T.card:ℤ))
    (hO:(O.card:ℤ)=h+r-1) (hh:6≤h) (hqle:(T.card:ℤ)≤r) (hCnn:0≤C0)
    (hls:(∑ j∈O,loss j)≤2*(r-(T.card:ℤ)))
    (j0:ix n)
    (hcase: ((∀ i∈T,A i j0=0) ∧ (∑ j∈O,count A T j 0)≤2*(T.card:ℤ) ∧
       (J.card:ℤ)≤1 ∧ (∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)<4*(T.card:ℤ)) ∨
       ((∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)+3*(C0+∑ j∈O,u j)<
          4*(T.card:ℤ)-count A T j0 1-2*count A T j0 2))
    (hBO:B⊆O) (hPO:P⊆O) (hdis:Disjoint B P) (ht:0<(I0.card:ℤ))
    (hmult:(P.card:ℤ)+2*(I0.card:ℤ)+(∑ i∈I0,δ i)<(B.card:ℤ))
    (hδ:-2≤∑ i∈I0,δ i)
    (htrim:(∑ i∈I0,δ i)≤-2→2≤count A I0 j0 2)
    (hB:∀ j∈B,cz A j=0 ∧ ∀ i∈T,A i j=if i∈I0 then 2 else 1)
    (hother:∀ j∈O,cz A j=0→j∈B ∨ j∈P)
    (hgroup:(∑ j∈B,loss j)≤2*((I0\T).card:ℤ)) : False := by
  classical
  let q : ℤ := T.card
  let t : ℤ := I0.card
  let s : ℤ := (T\I0).card
  let bn : ℤ := B.card
  let pn : ℤ := P.card
  let G := MyersonSupportSurplusNetwork.g A X O b H T
  have hs : ((I0\T).card:ℤ)=t-q+s := by
    have h1 : ((I0\T).card:ℤ)=(I0.card:ℤ)-((I0∩T).card:ℤ) := by
      rw [card_sdiff,inter_comm T I0,Nat.cast_sub (card_le_card (inter_subset_left : I0∩T⊆I0))]
    have h2 : ((T\I0).card:ℤ)=(T.card:ℤ)-((T∩I0).card:ℤ) := by
      rw [card_sdiff,inter_comm I0 T,Nat.cast_sub (card_le_card (inter_subset_left : T∩I0⊆T))]
    rw [inter_comm I0 T] at h1
    dsimp [t,q,s]
    omega
  have hs0 : 0≤s := by dsimp [s]; positivity
  have hst : s≤q := by dsimp [s,q]; exact_mod_cast card_le_card (sdiff_subset : T\I0⊆T)
  have hp0 : 0≤pn := by dsimp [pn]; positivity
  have hRnn : 0≤C0+∑ j∈O,u j := add_nonneg hCnn (sum_nonneg (fun j _=>(D.nonneg j).1))
  have hGnn (j : ix n) (hj : j∈O) : 0≤G j := (one_col_bound A O X T J H0 loss u b H C0 extra ha D hLoss hT j hj).1
  have hBsum : (∑ j∈B,G j)≤∑ j∈O,G j :=
    sum_le_sum_of_subset_of_nonneg hBO (fun j hj _=>hGnn j hj)
  have hBg (j : ix n) (hj : j∈B) : min 6 (s+2)-loss j≤G j := by
    have he := (one_col_bound A O X T J H0 loss u b H C0 extra ha D hLoss hT j (hBO hj)).2.2.2.2.2 (hB j hj).1 hq7
    rw [MyersonSupportNoSurplusUpper.dense_word_count A T I0 j (hB j hj).2] at he
    exact he
  have hsumB := sum_le_sum (s:=B) (fun j hj=>hBg j hj)
  rw [sum_sub_distrib] at hsumB
  simp only [sum_const,nsmul_eq_mul] at hsumB
  rw [hs] at hgroup
  change bn*min 6 (s+2)-(∑ j∈B,loss j)≤∑ j∈B,G j at hsumB
  change pn+2*t+(∑ i∈I0,δ i)<bn at hmult
  have hbad : (∑ j∈O,G j)<4*q := by
    rcases hcase with h|h
    · exact h.2.2.2
    · have h1 := count_nn A T j0 1
      have h2 := count_nn A T j0 2
      change (∑ j∈O,G j)+3*(C0+∑ j∈O,u j)<4*q-count A T j0 1-2*count A T j0 2 at h
      omega
  have hsq : t-q+s≥0 := by rw [←hs]; positivity
  have hbn : pn+2*t-1≤bn := by omega
  by_cases hs4:4≤s
  · have hJ0 (j : ix n) (hj : j∈B) : j∉J := fun hi=>by have h:=(D.special j hi).2.1; have hz:=(hB j hj).1; omega
    rcases hcase with ⟨hm,hholes,hJ1,hmBad⟩|hgBad
    · have hpt (j : ix n) (hj:j∈O) :
          q*(4+2*I (j∈B)-2*I (j∈P)-loss j-4*I (j∈J))-4*count A T j 0≤q*G j := by
        have hq0 : 0<q := by omega
        have hz := count_nn A T j 0
        have hc := count_sum A T j ha
        have hmin := MyersonSupportSurplusCuts.scaled_min q (count A T j 0) 4 hq0
          ⟨hz,by have :=count_nn A T j 1; have :=count_nn A T j 2; dsimp [q]; omega⟩ ⟨by decide,by omega⟩
        by_cases hBj:j∈B
        · have hPj : j∉P := fun h=>disjoint_left.mp hdis hBj h
          have hg := hBg j hBj
          rw [min_eq_left (by omega : (6:ℤ)≤s+2)] at hg
          have hp := mul_le_mul_of_nonneg_left hg (le_of_lt hq0)
          simp [I,hBj,hPj,hJ0 j hBj]
          nlinarith only [hp,hz]
        · have hc := (mandatory_local A O X T J H0 loss u b H C0 extra ha D hLoss hT j hj).2.2
          change min 4 ((T.card:ℤ)-count A T j 0)-2*I (cz A j=0 ∧ count A T j 1≤1)-loss j-4*I (j∈J)≤G j at hc
          change q*4-4*count A T j 0≤q*min 4 (q-count A T j 0) at hmin
          by_cases hPj:j∈P
          · have hi := ind_bounds (cz A j=0 ∧ count A T j 1≤1)
            have hc' : min 4 (q-count A T j 0)-2-loss j-4*I (j∈J)≤G j := by dsimp [q] at *; omega
            have hp := mul_le_mul_of_nonneg_left hc' (le_of_lt hq0)
            by_cases hjJ:j∈J <;> simp [I,hBj,hPj,hjJ] at hp ⊢ <;> nlinarith only [hp,hmin]
          · have hz' : cz A j≠0 := by intro h; exact (hother j hj h).elim hBj hPj
            simp only [hz',false_and] at hc
            have hc' : min 4 (q-count A T j 0)-loss j-4*I (j∈J)≤G j := by simpa [q,I] using hc
            have hp := mul_le_mul_of_nonneg_left hc' (le_of_lt hq0)
            by_cases hjJ:j∈J <;> simp [I,hBj,hPj,hjJ] at hp ⊢ <;> nlinarith only [hp,hmin]
      have hsum := sum_le_sum (s:=O) (fun j hj=>hpt j hj)
      rw [sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum] at hsum
      rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
        indicator_card_subset O B hBO,indicator_card_subset O P hPO,indicator_card_subset O J D.specialSub] at hsum
      simp only [sum_const,nsmul_eq_mul] at hsum
      have hq0 : 0<q := by omega
      have hp := mul_le_mul_of_nonneg_left hholes (by decide : (0:ℤ)≤4)
      have hbase : 4*(O.card:ℤ)+2*bn-2*pn-(∑ j∈O,loss j)-4*(J.card:ℤ)-8≤∑ j∈O,G j := by
        apply le_of_mul_le_mul_left _ hq0
        change q*(4*(O.card:ℤ)+2*bn-2*pn-(∑ j∈O,loss j)-4*(J.card:ℤ)-8)≤q*(∑ j∈O,G j)
        change 4*(∑ j∈O,count A T j 0)≤4*(2*q) at hp
        nlinarith only [hsum,hp]
      omega
    · have hp (j : ix n) (hj : j∈O) :
          4+2*I (j∈B)-2*I (j∈P)-loss j-I (j∈J)≤
            MyersonSupportNoSurplusGeometry.charge A X O T b H u j := by
        by_cases hBj:j∈B
        · have hPj : j∉P := fun h=>disjoint_left.mp hdis hBj h
          have hg := hBg j hBj
          have hu := (D.nonneg j).1
          rw [min_eq_left (by omega : (6:ℤ)≤s+2)] at hg
          simp [I,hBj,hPj,hJ0 j hBj,MyersonSupportNoSurplusGeometry.charge]
          change 6≤G j+3*u j+loss j
          omega
        · have hc := ((one_col_bound A O X T J H0 loss u b H C0 extra ha D hLoss hT j hj).2.2.2.2.1 hq7)
          by_cases hPj:j∈P
          · have hi := ind_bounds (j∈J)
            simp [I,hBj,hPj]
            change _≤MyersonSupportNoSurplusGeometry.charge A X O T b H u j+(if j∈J then 1 else 0)+loss j
            have h := hc.1
            omega
          · have hz : cz A j≠0 := by intro h; exact (hother j hj h).elim hBj hPj
            simpa [I,hBj,hPj,hz] using hc.2
      have hh := sum_le_sum (s:=O) (fun j hj=>hp j hj)
      unfold MyersonSupportNoSurplusGeometry.charge at hh
      rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,indicator_card_subset O B hBO,indicator_card_subset O P hPO,indicator_card_subset O J D.specialSub,sum_add_distrib,←mul_sum] at hh
      simp only [sum_const,nsmul_eq_mul] at hh
      change (O.card:ℤ)*4+2*bn-2*pn-(∑ j∈O,loss j)-(J.card:ℤ)≤(∑ j∈O,G j)+3*(∑ j∈O,u j) at hh
      have hJ := D.specialCount
      have h1 := count_nn A T j0 1
      have h2 := count_nn A T j0 2
      change (∑ j∈O,G j)+3*(C0+∑ j∈O,u j)<4*q-count A T j0 1-2*count A T j0 2 at hgBad
      omega
  · by_cases hsZ:s=0
    · rw [hsZ] at hsumB hgroup
      norm_num at hsumB hgroup
      have htq : t=q := by omega
      have hTsub : T⊆I0 := by
        have hz : (T\I0).card=0 := by dsimp [s] at hsZ; omega
        have he : T\I0=∅ := card_eq_zero.mp hz
        exact sdiff_eq_empty_iff_subset.mp he
      have hTI : T=I0 := by
        apply eq_of_subset_of_card_le hTsub
        dsimp [q,t] at htq
        omega
      have htr := htrim (by omega)
      rw [←hTI] at htr
      rcases hcase with ⟨hm,_,_,_⟩|hgb
      · have hz : count A T j0 2=0 := by unfold count; apply sum_eq_zero; intro i hi; simp [I,hm i hi]
        omega
      · have h1 := count_nn A T j0 1
        change (∑ j∈O,G j)+3*(C0+∑ j∈O,u j)<4*q-count A T j0 1-2*count A T j0 2 at hgb
        omega
    · have he : s=1 ∨ s=2 ∨ s=3 := by omega
      rcases he with he|he|he <;> rw [he] at hsumB hgroup <;> norm_num at hsumB hgroup <;> omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f1_no_upper_group
