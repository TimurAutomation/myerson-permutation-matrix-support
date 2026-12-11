module
public import BackwardF1Resources
public import BackwardF1SmallGlobal
public import MandatoryAllSmall
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry MyersonSupportZeroCUpper MyersonSupportSurplusAdmission MyersonSupportAReserve MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots
variable {n : ℕ}

-- All mandatory row holes and ones are charged on the actual subset.
public theorem mandatory_counts (A : ix n→ix n→ℤ) (c : ix n→ℤ) (T : Finset (ix n)) (j0 : ix n)
    (ha : Residues A) (hm : Margins A 1) (hn : (n:ℤ)%3=0)
    (hc : ∀ j,c j=0 ∨ c j=2) (hC : Cset c={j0})
    (hT : ∀ i∈T,A i j0=0 ∧ rz A i≤3) :
    (∑ j∈Oset c,count A T j 0)≤2*(T.card:ℤ) ∧
    (∑ j∈Oset c,count A T j 0)≤∑ j∈Oset c,count A T j 1 := by
  classical
  have hrow (i : ix n) (hi:i∈T) : 
      (∑ j∈Oset c,I (A i j=0))≤2 ∧ (∑ j∈Oset c,I (A i j=0))≤∑ j∈Oset c,I (A i j=1) := by
    obtain ⟨h0,hz⟩ := hT i hi
    have he := sum_add_sum_compl (Cset c) (fun j=>I (A i j=0))
    change (∑ j∈Cset c,I (A i j=0))+(∑ j∈(univ\Cset c),I (A i j=0))=rz A i at he
    rw [←complement c hc,hC,sum_singleton] at he
    change I (A i j0=0)+(∑ j∈Oset c,I (A i j=0))=rz A i at he
    rw [show I (A i j0=0)=1 by simp [I,h0]] at he
    obtain ⟨hF,hTw,ha',hb',hz',hfc,ho,h1,h2,hct,hsumr⟩ := row_counts A c i ha hc
    have hF0 : F A c i=0 := by simp [F,hC,I,h0]
    have hTw0 : MyersonSupportSurplusAdmission.T A c i=0 := by simp [MyersonSupportSurplusAdmission.T,hC,I,h0]
    have hmod := hm.1 i
    rw [←hsumr] at hmod
    change _≤2 ∧ _≤a A c i
    have hzn : 0≤∑ j∈Oset c,I (A i j=0) := sum_nonneg (fun _ _=>(ind_bounds _).1)
    omega
  unfold count
  rw [sum_comm (s:=Oset c) (t:=T),sum_comm (s:=Oset c) (t:=T)]
  have he := sum_le_sum (s:=T) (fun i hi=>(hrow i hi).1)
  simp only [sum_const,nsmul_eq_mul] at he
  exact ⟨by omega,sum_le_sum (s:=T) (fun i hi=>(hrow i hi).2)⟩

-- The raw cut column estimate retains the bad dense group rather than
-- charging all dense columns with loss two.
public theorem mandatory_local (A : ix n→ix n→ℤ) (O X T J : Finset (ix n))
    (H0 loss u b H : ix n→ℤ) (C0 : ℤ) (extra : Bool)
    (ha : Residues A) (D : ReserveData A O J H0 loss u b H C0 extra)
    (hLoss : ∀ j,0≤loss j ∧ loss j≤2) (hT : T⊆X) (j : ix n) (hj : j∈O) :
    let q := (T.card:ℤ)
    let z := count A T j 0
    let a := count A T j 1
    let g := MyersonSupportSurplusNetwork.g A X O b H T j
    0≤g ∧
    min 2 (q-z)-loss j-2*I (j∈J)≤g ∧
    min 4 (q-z)-2*I (cz A j=0 ∧ a≤1)-loss j-4*I (j∈J)≤g := by
  dsimp
  have hnn := D.nonneg j
  have hcap := D.caps j hj
  have hl := hLoss j
  have hz := cz_nn A j
  have hzT := count_nn A T j 0
  have hza := count_nn A T j 1
  have hzb := count_nn A T j 2
  have hzt := count_zero_le A T j
  have hcnt := count_sum A T j ha
  rw [MyersonSupportSurplusNetwork.raw A X O T b H ha hT j hj]
  by_cases hJ:j∈J
  · have hs := D.special j hJ
    simp only [I,hJ,ite_true]
    by_cases hz0:cz A j=0 <;> simp [hz0] <;> omega
  · simp only [I,hJ,ite_false,mul_zero,sub_zero]
    by_cases hz0:cz A j=0
    · have hU := (D.dense j hj hz0).2
      have hB := hcap.2.2
      by_cases hA:count A T j 1≤1 <;> simp [hz0,hA] <;> omega
    · have hB := D.twoBase j hj hJ (by omega)
      simp [hz0]
      omega

-- Global sum of the mandatory raw cuts, with the actual hole budget.
public theorem mandatory_sum (A : ix n→ix n→ℤ) (O X T J : Finset (ix n))
    (H0 loss u b H : ix n→ℤ) (C0 : ℤ) (extra : Bool)
    (ha : Residues A) (D : ReserveData A O J H0 loss u b H C0 extra)
    (hLoss : ∀ j,0≤loss j ∧ loss j≤2) (hT : T⊆X)
    (hholes : (∑ j∈O,count A T j 0)≤2*(T.card:ℤ))
    (k : ℤ) (hk:k=2 ∨ k=4) (hq:k≤(T.card:ℤ)) :
    k*(O.card:ℤ)-2*k-(if k=4 then 2*((O.filter (fun j=>cz A j=0 ∧ count A T j 1≤1)).card:ℤ) else 0)
      -(∑ j∈O,loss j)-k*(J.card:ℤ)≤∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j := by
  classical
  let q : ℤ := T.card
  let B := O.filter (fun j=>cz A j=0 ∧ count A T j 1≤1)
  let g := MyersonSupportSurplusNetwork.g A X O b H T
  have hq0 : 0<q := by dsimp [q]; omega
  have hk0 : 0≤k := by omega
  have hp (j : ix n) (hj:j∈O) :
      q*k-k*count A T j 0-q*(if k=4 then 2*I (j∈B) else 0)-q*loss j-q*k*I (j∈J)≤q*g j := by
    have hz := count_nn A T j 0
    have hcnt := count_sum A T j ha
    have h1 := count_nn A T j 1
    have h2 := count_nn A T j 2
    have hmin := MyersonSupportSurplusCuts.scaled_min q (count A T j 0) k hq0 ⟨hz,by dsimp [q]; omega⟩ ⟨hk0,hq⟩
    have he := mandatory_local A O X T J H0 loss u b H C0 extra ha D hLoss hT j hj
    change _ ∧ min 2 (q-count A T j 0)-loss j-2*I (j∈J)≤g j ∧
      min 4 (q-count A T j 0)-2*I (cz A j=0 ∧ count A T j 1≤1)-loss j-4*I (j∈J)≤g j at he
    rcases hk with e|e
    · have hb := mul_le_mul_of_nonneg_left he.2.1 (le_of_lt hq0)
      rw [e] at hmin ⊢
      norm_num
      nlinarith only [hmin,hb]
    · have hI : I (cz A j=0 ∧ count A T j 1≤1)=I (j∈B) := by simp [I,B,hj]
      rw [hI] at he
      have hb := mul_le_mul_of_nonneg_left he.2.2 (le_of_lt hq0)
      rw [e] at hmin ⊢
      norm_num
      nlinarith only [hmin,hb]
  have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,←mul_sum] at hs
  have he : (∑ j∈O,if k=4 then 2*I (j∈B) else 0)=if k=4 then 2*(B.card:ℤ) else 0 := by
    by_cases h:k=4 <;> simp [h,←mul_sum,indicator_card_subset O B (filter_subset _ _)]
  rw [he,←mul_sum,indicator_card_subset O J D.specialSub] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  have hl := mul_le_mul_of_nonneg_left hholes hk0
  change k*(O.card:ℤ)-2*k-(if k=4 then 2*(B.card:ℤ) else 0)-(∑ j∈O,loss j)-k*(J.card:ℤ)≤∑ j∈O,g j
  apply le_of_mul_le_mul_left _ hq0
  change k*(∑ j∈O,count A T j 0)≤k*(2*q) at hl
  nlinarith only [hs,hl]

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.mandatory_counts
#print axioms MyersonSupportBackwardWeights.mandatory_local
#print axioms MyersonSupportBackwardWeights.mandatory_sum
