module
public import SurplusCuts
namespace MyersonSupportSurplusNetwork
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportBoostFlow MyersonSupportZeroCGeometry MyersonSupportSurplusCuts
variable {n : ℕ}

@[expose] public def cell (A : ix n → ix n → ℤ) (X O : Finset (ix n)) (i j : ix n) : ℤ :=
  if i∈X ∧ j∈O then A i j else 0
@[expose] public def g (A : ix n → ix n → ℤ) (X O : Finset (ix n)) (b H : ix n → ℤ) (T : Finset (ix n)) (j : ix n) :=
  colCost A (cell A X O) b H T j

public theorem raw (A : ix n → ix n → ℤ) (X O T : Finset (ix n)) (b H : ix n → ℤ)
    (ha : Residues A) (hT : T⊆X) (j : ix n) (hj : j∈O) :
    g A X O b H T j=min (H j) (count A T j 1+min (b j) (2*count A T j 2)) := by
  have h1 : (∑ i∈T,if A i j=2 then 0 else cell A X O i j)=count A T j 1 := by
    unfold count
    apply sum_congr rfl
    intro i hi
    have hc : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases hc with e|e|e <;> simp [cell,hT hi,hj,e,I]
  have h2 : (∑ i∈T,if A i j=2 then cell A X O i j else 0)=2*count A T j 2 := by
    unfold count
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    by_cases h : A i j=2 <;> simp [cell,hT hi,hj,h,I]
  unfold g colCost
  rw [h1,h2]

-- X = active rows, Y = mandatory rows, O = outside columns,
-- W = one inactive surplus row, J = extra reserve columns.
-- All assumptions are local preallocation invariants. No cut or
-- feasibility assumptions are included.
public structure Data (A : ix n → ix n → ℤ) (X Y O J : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (u b H loss : ix n → ℤ) : Prop where
  residues : Residues A
  fmin : 7≤f
  hmin : 2*f+10≤h
  rmin : 2≤r
  oc : (O.card:ℤ)=h+r-f
  xc : (X.card:ℤ)≤r-1
  ym : Y⊆X
  winactive : W∉X
  wsmall : (∑ j∈O,I (A W j≠0))≤f-7
  holes : ∀ i∈Y,(∑ j∈O,I (A i j=0))≤3
  budget : S≤h-2*f-3
  specialSub : J⊆O
  specialCount : (J.card:ℤ)≤8
  nonneg : ∀ j,0≤u j ∧ 0≤b j ∧ 0≤H j ∧ 0≤loss j
  caps : ∀ j∈O,5≤H j ∧ b j=2*cz A j+2-6*u j-loss j
  zero0 : ∀ j∈O,j∉J → u j=0 → cz A j≤3
  zero1 : ∀ j∈O,j∉J → u j=1 → cz A j≤6
  twoBase : ∀ j∈O,j∉J → 1≤cz A j → 4≤2*cz A j+2-6*u j
  special : ∀ j∈J,u j=1 ∧ 2≤cz A j ∧ cz A j≤3 ∧ loss j=0
  lossSum : (∑ j∈O,loss j)≤S
  lossCount : Y.Nonempty → ((O.filter (fun j=>0<loss j)).card:ℤ)≤r-2+S/3
  exhausted : (∑ j∈O,u j)<8 → ∀ j∈O,loss j=0 → u j=0 → cz A j≤1

public theorem col_bound (A : ix n → ix n → ℤ) (X Y O J T : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (u b H loss : ix n → ℤ) (D : Data A X Y O J W h f r S u b H loss)
    (hT : T⊆X) (j : ix n) (hj : j∈O) :
    let q := (T.card:ℤ)
    let t := count A T j 0
    0≤g A X O b H T j ∧
    min 2 (q-t)-loss j-2*I (j∈J)≤g A X O b H T j ∧
    min 4 (q-t)-2*I (cz A j=0)-loss j-4*I (j∈J)≤g A X O b H T j ∧
    (7≤q → 4-2*I (cz A j=0)-loss j-I (j∈J)≤g A X O b H T j+3*u j) ∧
    (cz A j=1 → u j=0 → loss j=0 → t=0 → min q 4≤g A X O b H T j) := by
  have hcap := D.caps j hj
  have hn := D.nonneg j
  have he := local_cut (T.card:ℤ) (count A T j 1) (count A T j 2) (count A T j 0)
    (cz A j) (u j) (H j) (loss j) (I (j∈J)) (by positivity)
    (count_nn A T j 1) (count_nn A T j 2) ⟨count_nn A T j 0,count_zero_le A T j⟩
    (by have := count_sum A T j D.residues; omega) hn.1 hcap.1 hn.2.2.2 (ind_bounds _) (by omega)
    (fun hs hu=>D.zero0 j hj (by intro h; simp [I,h] at hs) hu)
    (fun hs hu=>D.zero1 j hj (by intro h; simp [I,h] at hs) hu)
    (fun hs hz=>D.twoBase j hj (by intro h; simp [I,h] at hs) hz)
    (fun hs=>D.special j (by by_contra hn; simp [I,hn] at hs))
  dsimp at he ⊢
  rw [raw A X O T b H D.residues hT j hj,hcap.2]
  exact he

public theorem g_nn (A : ix n → ix n → ℤ) (X Y O J T : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (u b H loss : ix n → ℤ) (D : Data A X Y O J W h f r S u b H loss)
    (j : ix n) : 0≤g A X O b H T j := by
  have he (i : ix n) : 0≤cell A X O i j := by unfold cell; split <;> simp [(D.residues i j).1]
  have h1 := sum_nonneg (s:=T) (fun i _=>show 0≤(if A i j=2 then 0 else cell A X O i j) by split <;> simp [he i])
  have h2 := sum_nonneg (s:=T) (fun i _=>show 0≤(if A i j=2 then cell A X O i j else 0) by split <;> simp [he i])
  have hn:=D.nonneg j
  unfold g colCost
  omega

theorem dense_count (A : ix n → ix n → ℤ) (X Y O J : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (u b H loss : ix n → ℤ) (D : Data A X Y O J W h f r S u b H loss) :
    (∑ j∈O,I (cz A j=0))≤f-7 := by
  have hp (j : ix n) (hj : j∈O) : I (cz A j=0)≤I (A W j≠0) := by
    by_cases hz:cz A j=0
    · have h := single_le_sum (f:=fun i=>I (A i j=0)) (fun i _=>(ind_bounds _).1) (mem_univ W)
      change I (A W j=0)≤cz A j at h
      by_cases hw:A W j=0 <;> simp [I,hz,hw] at h ⊢
    · simp [I,hz]; split <;> omega
  exact (sum_le_sum hp).trans D.wsmall

theorem holes_sum (A : ix n → ix n → ℤ) (X Y O J T : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (u b H loss : ix n → ℤ) (D : Data A X Y O J W h f r S u b H loss)
    (hT : T⊆Y) : (∑ j∈O,count A T j 0)≤3*(T.card:ℤ) := by
  unfold count
  rw [sum_comm]
  have hs := sum_le_sum (s:=T) (fun i hi=>D.holes i (hT hi))
  simpa [mul_comm] using hs

public theorem indicator_sub (O J : Finset (ix n)) (h : J⊆O) : (∑ j∈O,I (j∈J))=(J.card:ℤ) := by
  unfold I
  rw [←sum_filter]
  have he : O.filter (fun j=>j∈J)=J := by ext j; simp only [mem_filter]; exact ⟨And.right,fun hj=>⟨h hj,hj⟩⟩
  rw [he]
  simp

public theorem global_large (A : ix n → ix n → ℤ) (X Y O J T : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (u b H loss : ix n → ℤ) (D : Data A X Y O J W h f r S u b H loss)
    (hT : T⊆X) (hq : 7≤(T.card:ℤ)) :
    4*(T.card:ℤ)≤(∑ j∈O,g A X O b H T j)+3*(∑ j∈O,u j) := by
  have hq' := card_le_card hT
  have hxc := D.xc
  have hs := sum_le_sum (s:=O) (fun j hj=>(col_bound A X Y O J T W h f r S u b H loss D hT j hj).2.2.2.1 hq)
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,indicator_sub O J D.specialSub,sum_add_distrib,←mul_sum] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  have hd := dense_count A X Y O J W h f r S u b H loss D
  have hl := D.lossSum
  have hj := D.specialCount
  have hf := D.fmin
  have hh := D.hmin
  have hS := D.budget
  have hO := D.oc
  omega

public theorem mandatory_many (A : ix n → ix n → ℤ) (X Y O J T : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (u b H loss : ix n → ℤ) (D : Data A X Y O J W h f r S u b H loss)
    (hT : T⊆Y) (hq : 2≤(T.card:ℤ)) :
    4*(T.card:ℤ)≤∑ j∈O,g A X O b H T j := by
  let q : ℤ := T.card
  let k : ℤ := if q≥4 then 4 else 2
  have hk : k=2 ∨ k=4 := by unfold k; split <;> omega
  have hq0 : 0<q := by dsimp [q]; omega
  have hkq : k≤q := by unfold k; split <;> omega
  have hTX := hT.trans D.ym
  have hp (j : ix n) (hj : j∈O) :
      q*k-k*count A T j 0-q*(if k=4 then 2*I (cz A j=0) else 0)-q*loss j-q*k*I (j∈J)≤q*g A X O b H T j := by
    have hz := count_nn A T j 0
    have hzq := count_sum A T j D.residues
    have h1 := count_nn A T j 1
    have h2 := count_nn A T j 2
    have hmin := scaled_min q (count A T j 0) k hq0 ⟨hz,by dsimp [q]; omega⟩ ⟨by omega,hkq⟩
    have he := col_bound A X Y O J T W h f r S u b H loss D hTX j hj
    rcases hk with e|e
    · have hb := he.2.1
      have hh := mul_le_mul_of_nonneg_left hb (le_of_lt hq0)
      rw [e] at hmin ⊢
      norm_num
      nlinarith only [hmin,hh]
    · have hb := he.2.2.1
      have hh := mul_le_mul_of_nonneg_left hb (le_of_lt hq0)
      rw [e] at hmin ⊢
      norm_num
      nlinarith only [hmin,hh]
  have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,←mul_sum] at hs
  have he : (∑ j∈O,if k=4 then 2*I (cz A j=0) else 0)=if k=4 then 2*(∑ j∈O,I (cz A j=0)) else 0 := by
    by_cases h:k=4 <;> simp [h,mul_sum]
  rw [he,←mul_sum,indicator_sub O J D.specialSub] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  have hh := holes_sum A X Y O J T W h f r S u b H loss D hT
  have hd := dense_count A X Y O J W h f r S u b H loss D
  have hqle := card_le_card hTX
  have hxc := D.xc
  have hO := D.oc
  have hS := D.budget
  have hls := D.lossSum
  have hf := D.fmin
  have hhm := D.hmin
  have hj := D.specialCount
  have hlin : 4*q≤k*(O.card:ℤ)-3*k-(if k=4 then 2*(∑ j∈O,I (cz A j=0)) else 0)-S-k*(J.card:ℤ) := by
    by_cases h4:4≤q
    · have he : k=4 := by simp [k,h4]
      rw [he]
      norm_num
      omega
    · have he : k=2 := by simp [k,show ¬q≥4 by omega]
      rw [he]
      norm_num
      omega
  have ha := mul_le_mul_of_nonneg_left hh (show 0≤k by omega)
  have hb := mul_le_mul_of_nonneg_left hls (le_of_lt hq0)
  have hlin' := mul_le_mul_of_nonneg_left hlin (le_of_lt hq0)
  have hmul : q*(4*q)≤q*(∑ j∈O,g A X O b H T j) := by
    change (∑ j∈O,count A T j 0)≤3*q at hh
    change k*(∑ j∈O,count A T j 0)≤k*(3*q) at ha
    nlinarith only [hs,ha,hb,hlin']
  exact le_of_mul_le_mul_left hmul hq0

end MyersonSupportSurplusNetwork
#print axioms MyersonSupportSurplusNetwork.global_large
#print axioms MyersonSupportSurplusNetwork.mandatory_many
