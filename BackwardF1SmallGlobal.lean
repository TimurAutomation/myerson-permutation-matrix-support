module
public import BackwardF1Resources
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry MyersonSupportZeroCUpper
variable {n : ℕ}

-- The local column estimate never used the number of C columns.
public theorem one_col_bound (A : ix n→ix n→ℤ) (O X T J : Finset (ix n))
    (H0 loss u b H : ix n→ℤ) (C0 : ℤ) (extra : Bool)
    (ha : Residues A) (D : ReserveData A O J H0 loss u b H C0 extra)
    (hLoss : ∀ j,0≤loss j ∧ loss j≤2) (hT : T⊆X) (j : ix n) (hj : j∈O) :
    let q := (T.card:ℤ)
    let g := MyersonSupportSurplusNetwork.g A X O b H T j
    let c := MyersonSupportNoSurplusGeometry.charge A X O T b H u j
    0≤g ∧
    (u j=0 → loss j=0 → cz A j≤1 → min 2 (q-1)≤g) ∧
    (4≤q → 1+2*u j-loss j≤c) ∧
    (5≤q → 2+u j-loss j≤c) ∧
    (7≤q → 2-loss j≤c ∧
      4-2*I (cz A j=0 ∧ count A T j 1≤1)-loss j-I (j∈J)≤c) ∧
    (cz A j=0 → 7≤q → min 6 (count A T j 1+2)-loss j≤g) := by
  have hn := D.nonneg j
  have hc := D.caps j hj
  have he := local_bound (T.card:ℤ) (count A T j 1) (count A T j 2) (count A T j 0) (cz A j)
    (u j) (H j) (loss j) (I (j∈J)) (by positivity)
    (count_nn A T j 1) (count_nn A T j 2) ⟨count_nn A T j 0,count_zero_le A T j⟩
    (by have := count_sum A T j ha; omega) hn.1 hc.1 (hLoss j)
    (ind_bounds _) (by omega)
    (fun hs hu=>D.zero0 j hj (by intro h; simp [I,h] at hs) hu)
    (fun hs hu=>D.zero1 j hj (by intro h; simp [I,h] at hs) hu)
    (fun hs hz=>D.twoBase j hj (by intro h; simp [I,h] at hs) hz)
    (fun hs=>D.special j (by by_contra hn; simp [I,hn] at hs))
    (fun hz=>(D.dense j hj hz).1)
  dsimp at he ⊢
  unfold MyersonSupportNoSurplusGeometry.charge
  rw [MyersonSupportSurplusNetwork.raw A X O T b H ha hT j hj,hc.2.2]
  exact he

-- All small GLOBAL cuts of size 2..6 pass whenever extra reserves
-- are enabled. This uses actual inactive-row slot bounds, not a
-- fictitious bound on the number of rows with C support.
set_option maxHeartbeats 0 in
public theorem f1_small_global (A : ix n→ix n→ℤ) (O X T J : Finset (ix n))
    (H0 loss u b H : ix n→ℤ) (C0 h r aC bC R0 : ℤ)
    (ha : Residues A) (D : ReserveData A O J H0 loss u b H C0 true)
    (hLoss : ∀ j,0≤loss j ∧ loss j≤2) (hT : T⊆X)
    (hO : (O.card:ℤ)=h+r-1) (hh : 6≤h) (hqle : (T.card:ℤ)≤r)
    (hbudget : aC+2*bC≤h-5) (haC : 0≤aC) (hbC : 0≤bC)
    (hCnn : 0≤C0) (h6 : h=6 → 3≤C0)
    (hR0 : R0=C0+∑ j∈O,u j)
    (hloss : (∑ j∈O,loss j)≤2*(aC+bC))
    (hlossCut : (∑ j∈O,loss j)≤2*(r-(T.card:ℤ)))
    (hblocked : ((O.filter (fun j=>0<loss j)).card:ℤ)≤r-(T.card:ℤ))
    (hq2 : 2≤(T.card:ℤ)) (hq6 : (T.card:ℤ)≤6) :
    4*(T.card:ℤ)≤(∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)+3*R0 := by
  classical
  let q : ℤ := T.card
  let G := MyersonSupportSurplusNetwork.g A X O b H T
  have hR : (∑ j∈O,u j)≤R0 := by omega
  have huSum : 0≤∑ j∈O,u j := sum_nonneg (fun j _=>(D.nonneg j).1)
  have hRnn : 0≤R0 := huSum.trans hR
  have hGnn (j : ix n) (hj : j∈O) : 0≤G j :=
    (one_col_bound A O X T J H0 loss u b H C0 true ha D hLoss hT j hj).1
  have hg := sum_nonneg (s:=O) hGnn
  change 4*q≤(∑ j∈O,G j)+3*R0
  by_cases hR4:4≤R0
  · by_cases hq4:4≤q
    · by_cases hq5:5≤q
      · have hp (j : ix n) (hj:j∈O) :=
          (one_col_bound A O X T J H0 loss u b H C0 true ha D hLoss hT j hj).2.2.2.1 hq5
        have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
        unfold MyersonSupportNoSurplusGeometry.charge at hs
        rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum] at hs
        simp only [sum_const,nsmul_eq_mul] at hs
        change _≤(∑ j∈O,G j)+3*(∑ j∈O,u j) at hs
        omega
      · have hp (j : ix n) (hj:j∈O) :=
          (one_col_bound A O X T J H0 loss u b H C0 true ha D hLoss hT j hj).2.2.1 hq4
        have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
        unfold MyersonSupportNoSurplusGeometry.charge at hs
        rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at hs
        simp only [sum_const,nsmul_eq_mul,mul_one] at hs
        change _≤(∑ j∈O,G j)+3*(∑ j∈O,u j) at hs
        omega
    · omega
  · let B := O.filter (fun j=>0<loss j)
    let V := O.filter (fun j=>0<u j)
    let E := O\(B∪V)
    have hB : B⊆O := filter_subset _ _
    have hV : V⊆O := filter_subset _ _
    have hBV : B∪V⊆O := union_subset hB hV
    have hVcard : (V.card:ℤ)≤R0 := by
      have hp (j : ix n) (hj : j∈O) : I (j∈V)≤u j := by
        have hn := (D.nonneg j).1
        by_cases he:j∈V
        · have hu := (mem_filter.mp he).2
          simp [I,he]; omega
        · simp [I,he,hn]
      have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
      rw [indicator_card_subset O V hV] at hs
      exact hs.trans hR
    have hE : (E.card:ℤ)≥h-1+q-R0 := by
      have he := card_union_le B V
      have hsd := card_sdiff_of_subset hBV
      change E.card=O.card-(B∪V).card at hsd
      have hcast : (E.card:ℤ)=(O.card:ℤ)-((B∪V).card:ℤ) := by rw [hsd,Nat.cast_sub (card_le_card hBV)]
      change (B.card:ℤ)≤r-q at hblocked
      omega
    have hpoint (j : ix n) (hj : j∈E) : min 2 (q-1)≤G j := by
      have ho := (mem_sdiff.mp hj).1
      have hno := (mem_sdiff.mp hj).2
      have hl0 : loss j=0 := by
        have hn := (hLoss j).1
        have he : ¬0<loss j := fun h=>hno (mem_union.mpr (Or.inl (mem_filter.mpr ⟨ho,h⟩)))
        omega
      have hu0 : u j=0 := by
        have hn := (D.nonneg j).1
        have he : ¬0<u j := fun h=>hno (mem_union.mpr (Or.inr (mem_filter.mpr ⟨ho,h⟩)))
        omega
      exact (one_col_bound A O X T J H0 loss u b H C0 true ha D hLoss hT j ho).2.1 hu0 hl0
        (D.exhausted rfl (by omega) j ho hl0 hu0)
    have hs := sum_le_sum (s:=E) (fun j hj=>hpoint j hj)
    simp only [sum_const,nsmul_eq_mul] at hs
    have ht := sum_le_sum_of_subset_of_nonneg (sdiff_subset : E⊆O) (fun j hj _=>hGnn j hj)
    change (∑ j∈E,G j)≤∑ j∈O,G j at ht
    change (E.card:ℤ)*min 2 (q-1)≤∑ j∈E,G j at hs
    by_cases hq:q=2
    · rw [hq] at hs
      norm_num at hs
      by_cases hh6:h=6
      · have :=h6 hh6; omega
      · omega
    · have he : min 2 (q-1)=2 := by omega
      rw [he] at hs
      by_cases hh6:h=6
      · have :=h6 hh6; omega
      · omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.one_col_bound
#print axioms MyersonSupportBackwardWeights.f1_small_global
