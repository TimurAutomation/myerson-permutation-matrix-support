module
public import SurplusNetwork
namespace MyersonSupportGoodColumns
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportBoostFlow
variable {n : ℕ}

-- All sparse rows can be routed in a common pool of columns whenever
-- its size, after paying every missing support cell, covers both four
-- and the number of active rows. Both column budgets are four.
theorem cut_scalar (x y w q : ℤ)
    (hx : 0≤x) (hy : 0≤y) (hw : 0≤w) (h : x+y+w=q) :
    min 4 q-w≤min 4 (x+min 4 (2*y)) := by omega

theorem aggregate (q N B g : ℤ)
    (hq : 0≤q) (hB : 0≤B) (hN : B+4≤N) (hX : q+B≤N)
    (hg : min 4 q*N-B≤g) (hg0 : 0≤g) : 4*q≤g := by
  by_cases h4 : 4≤q
  · rw [min_eq_left h4] at hg
    omega
  · have hcases : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
    rcases hcases with h|h|h|h <;> subst q <;> norm_num [min_def] at hg ⊢ <;> omega

public theorem route (A : ix n → ix n → ℤ) (X S : Finset (ix n)) (d : ix n → ℤ) (B : ℤ)
    (ha : Residues A) (hB : 0≤B) (hS : B+4≤(S.card:ℤ))
    (hXS : (X.card:ℤ)+B≤(S.card:ℤ))
    (hholes : (∑ j∈S,count A X j 0)≤B)
    (hd : ∀ i,0≤d i ∧ d i≤4) (hzero : ∀ i,i∉X → d i=0) :
    ∃ F : ix n → ix n → ℤ,
      (∀ i j,0≤F i j ∧ F i j≤MyersonSupportSurplusNetwork.cell A X S i j) ∧
      (∀ i,(∑ j,F i j)=d i) ∧
      (∀ j,(∑ i,F i j)≤4*I (j∈S)) := by
  classical
  let C := MyersonSupportSurplusNetwork.cell A X S
  let cap (j : ix n) := 4*I (j∈S)
  let g (T : Finset (ix n)) (j : ix n) := colCost A C cap cap T j
  have hc (i j : ix n) : 0≤C i j := by
    unfold C MyersonSupportSurplusNetwork.cell
    split <;> simp [(ha i j).1]
  have hcap (j : ix n) : 0≤cap j ∧ 0≤cap j := by
    have :=ind_bounds (j∈S)
    dsimp [cap]
    omega
  have hg (T : Finset (ix n)) (j : ix n) : 0≤g T j := by
    have hx := sum_nonneg (s:=T) (fun i _=>show 0≤(if A i j=2 then 0 else C i j) by split <;> simp [hc i j])
    have hy := sum_nonneg (s:=T) (fun i _=>show 0≤(if A i j=2 then C i j else 0) by split <;> simp [hc i j])
    have hh := (hcap j).1
    unfold g colCost
    omega
  have hcut (T : Finset (ix n)) : (∑ i∈T,d i)≤∑ j,g T j := by
    let V := T∩X
    let q : ℤ := V.card
    have hV : V⊆X := inter_subset_right
    have hVT : V⊆T := inter_subset_left
    have hq : 0≤q := by dsimp [q]; positivity
    have hqX : q≤(X.card:ℤ) := by
      dsimp [q]
      exact_mod_cast card_le_card hV
    have hsum : (∑ i∈T,d i)=∑ i∈V,d i := by
      symm
      apply sum_subset hVT
      intro i hi hnot
      exact hzero i (fun h=>hnot (mem_inter.mpr ⟨hi,h⟩))
    have hsame (j : ix n) : g V j=g T j := by
      unfold g colCost
      have h1 : (∑ i∈V,if A i j=2 then 0 else C i j)=∑ i∈T,if A i j=2 then 0 else C i j := by
        apply sum_subset hVT
        intro i hi hn
        have hnot : i∉X := fun h=>hn (mem_inter.mpr ⟨hi,h⟩)
        simp [C,MyersonSupportSurplusNetwork.cell,hnot]
      have h2 : (∑ i∈V,if A i j=2 then C i j else 0)=∑ i∈T,if A i j=2 then C i j else 0 := by
        apply sum_subset hVT
        intro i hi hn
        have hnot : i∉X := fun h=>hn (mem_inter.mpr ⟨hi,h⟩)
        simp [C,MyersonSupportSurplusNetwork.cell,hnot]
      rw [h1,h2]
    have hl (j : ix n) (hj : j∈S) :
        min 4 q-count A V j 0≤g V j := by
      have he : g V j=min 4 (count A V j 1+min 4 (2*count A V j 2)) := by
        change MyersonSupportSurplusNetwork.g A X S cap cap V j=_
        rw [MyersonSupportSurplusNetwork.raw A X S V cap cap ha hV j hj]
        simp [cap,I,hj]
      rw [he]
      exact cut_scalar _ _ _ _ (count_nn A V j 1) (count_nn A V j 2)
        (count_nn A V j 0) (by have :=count_sum A V j ha; dsimp [q]; omega)
    have hholesV : (∑ j∈S,count A V j 0)≤B := by
      have he := sum_le_sum (s:=S) (f:=fun j=>count A V j 0) (g:=fun j=>count A X j 0)
        (fun j _=>sum_le_sum_of_subset_of_nonneg hV (fun i _ _=>(ind_bounds _).1))
      omega
    have hh := sum_le_sum (s:=S) (fun j hj=>hl j hj)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
    have hh' : min 4 q*(S.card:ℤ)-B≤∑ j∈S,g V j := by
      rw [mul_comm (min 4 q)]
      omega
    have hn := sum_nonneg (s:=S) (fun j _=>hg V j)
    have hG := aggregate q (S.card:ℤ) B (∑ j∈S,g V j) hq hB hS (by omega) hh' hn
    have htotal := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _=>hg V j)
    have hdem := sum_le_sum (s:=V) (fun i _=>(hd i).2)
    rw [sum_const,nsmul_eq_mul] at hdem
    rw [hsum,←show (∑ j,g V j)=∑ j,g T j from sum_congr rfl (fun j _=>hsame j)]
    dsimp [q] at hG
    omega
  obtain ⟨F,hF,hr,hcol,_⟩ := boost_cut A C d d cap cap (∑ i,d i)
    (fun i=>⟨(hd i).1,le_rfl⟩) hcap hc ⟨sum_nonneg (fun i _=>(hd i).1),le_rfl⟩
    hcut (fun T=>by have hh:=hcut T; change _≤(∑ j,g T j)+(∑ i,d i)-(∑ i,d i); omega)
  exact ⟨F,hF,fun i=>le_antisymm (hr i).2 (hr i).1,fun j=>(hcol j).1⟩

end MyersonSupportGoodColumns
#print axioms MyersonSupportGoodColumns.cut_scalar
#print axioms MyersonSupportGoodColumns.aggregate
#print axioms MyersonSupportGoodColumns.route
