module
public import SurplusNetwork
namespace MyersonSupportSurplusSmall
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportBoostFlow MyersonSupportZeroCGeometry MyersonSupportSurplusCuts MyersonSupportSurplusNetwork
variable {n : ℕ}

theorem unique_zero (A : ix n → ix n → ℤ) (T : Finset (ix n)) (W j : ix n)
    (hw : W∉T) (hz : A W j=0) (hc : cz A j≤1) : count A T j 0=0 ∧ cz A j=1 := by
  have he : count A (insert W T) j 0=1+count A T j 0 := by
    unfold count
    rw [sum_insert hw]
    simp [I,hz]
  have hle := count_zero_le A (insert W T) j
  have hnn := count_nn A T j 0
  omega

public theorem small_global (A : ix n → ix n → ℤ) (X Y O J T : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (u b H loss : ix n → ℤ) (D : Data A X Y O J W h f r S u b H loss)
    (hT : T⊆X) (hq : (T.card:ℤ)≤6) :
    4*(T.card:ℤ)≤(∑ j∈O,g A X O b H T j)+3*(∑ j∈O,u j) := by
  classical
  let q : ℤ := T.card
  let R := ∑ j∈O,u j
  have hgn := sum_nonneg (s:=O) (fun j _=>g_nn A X Y O J T W h f r S u b H loss D j)
  have hu := sum_nonneg (s:=O) (fun j _=>(D.nonneg j).1)
  by_cases hR : 8≤R
  · omega
  · let G := O.filter (fun j=>A W j=0 ∧ u j=0 ∧ loss j=0)
    have hGsub : G⊆O := filter_subset _ _
    have hpt (j : ix n) (hj : j∈O) :
        1-I (j∈G)≤I (A W j≠0)+u j+loss j := by
      have hn := D.nonneg j
      by_cases hw:A W j=0 <;> by_cases hu:u j=0 <;> by_cases hl:loss j=0 <;>
        simp [G,hj,hw,hu,hl,I] <;> omega
    have hs := sum_le_sum (s:=O) (fun j hj=>hpt j hj)
    rw [sum_sub_distrib,indicator_sub O G hGsub,sum_add_distrib,sum_add_distrib] at hs
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    have hw := D.wsmall
    have hl := D.lossSum
    have hO := D.oc
    have hS := D.budget
    have hR' : (∑ j∈O,u j)<8 := by change ¬8≤(∑ j∈O,u j) at hR; omega
    have hG : r+3≤(G.card:ℤ) := by omega
    have hg (j : ix n) (hj : j∈G) : min q 4≤g A X O b H T j := by
      have hm := mem_filter.mp hj
      have hW : W∉T := fun hw=>D.winactive (hT hw)
      have hz := D.exhausted hR' j hm.1 hm.2.2.2 hm.2.2.1
      have he := unique_zero A T W j hW hm.2.1 hz
      exact (col_bound A X Y O J T W h f r S u b H loss D hT j hm.1).2.2.2.2 he.2 hm.2.2.1 hm.2.2.2 he.1
    have hs1 := sum_le_sum (s:=G) (fun j hj=>hg j hj)
    simp only [sum_const,nsmul_eq_mul] at hs1
    have hs2 := sum_le_sum_of_subset_of_nonneg hGsub (fun j _ _=>g_nn A X Y O J T W h f r S u b H loss D j)
    have hqle := card_le_card hT
    have hxc := D.xc
    have hr := D.rmin
    have hq0 : 0≤q := by dsimp [q]; positivity
    have he : 4*q≤(G.card:ℤ)*min q 4 := by
      by_cases h4:4≤q
      · rw [min_eq_right h4]
        omega
      · rw [min_eq_left (by omega : q≤4)]
        have hh := mul_le_mul_of_nonneg_right (show (4:ℤ)≤(G.card:ℤ) by omega) hq0
        linarith
    change 4*q≤_
    linarith only [he,hs1,hs2,hu]

public theorem mandatory_single (A : ix n → ix n → ℤ) (X Y O J T : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (u b H loss : ix n → ℤ) (D : Data A X Y O J W h f r S u b H loss)
    (hT : T⊆Y) (hq : T.card=1) :
    4*(T.card:ℤ)≤∑ j∈O,g A X O b H T j := by
  classical
  obtain ⟨i,hi⟩ := card_eq_one.mp hq
  have hiY : i∈Y := hT (by simp [hi])
  have hy : Y.Nonempty := ⟨i,hiY⟩
  let B := O.filter (fun j=>0<loss j)
  have hBO : B⊆O := filter_subset _ _
  have hp (j : ix n) (hj : j∈O) :
      1-I (A i j=0)-I (j∈B)-I (j∈J)≤g A X O b H T j := by
    have hgn := g_nn A X Y O J T W h f r S u b H loss D j
    by_cases hz:A i j=0
    · simp [I,hz]; split <;> split <;> omega
    · by_cases hb:j∈B
      · simp [I,hz,hb]; split <;> omega
      · by_cases hs:j∈J
        · simp [I,hz,hb,hs]; omega
        · have hl : loss j=0 := by
            have hh := (D.nonneg j).2.2.2
            have he : ¬0<loss j := fun h=>hb (mem_filter.mpr ⟨hj,h⟩)
            omega
          have he := (col_bound A X Y O J T W h f r S u b H loss D (hT.trans D.ym) j hj).2.1
          have he0 : count A T j 0=0 := by rw [hi]; unfold count; rw [sum_singleton]; simp [I,hz]
          rw [show (T.card:ℤ)=1 by exact_mod_cast hq,he0,hl] at he
          simp only [I,hs,ite_false] at he
          have hg : 1≤g A X O b H T j := by omega
          simpa [I,hz,hb,hs] using hg
  have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,indicator_sub O B hBO,indicator_sub O J D.specialSub] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  have hholes := D.holes i hiY
  have hb : (B.card:ℤ)≤r-2+S/3 := D.lossCount hy
  have hJ := D.specialCount
  have hO := D.oc
  have hS := D.budget
  have hhm := D.hmin
  have hf := D.fmin
  omega

end MyersonSupportSurplusSmall
#print axioms MyersonSupportSurplusSmall.small_global
#print axioms MyersonSupportSurplusSmall.mandatory_single
