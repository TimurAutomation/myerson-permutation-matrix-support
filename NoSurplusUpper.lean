module
public import NoSurplusGeometry
namespace MyersonSupportNoSurplusUpper
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCUpper MyersonSupportNoSurplusGeometry MyersonSupportSurplusNetwork
variable {n : ℕ}

public theorem dense_word_count (A : ix n → ix n → ℤ) (T I0 : Finset (ix n)) (j : ix n)
    (hw : ∀ i∈T,A i j=if i∈I0 then 2 else 1) :
    count A T j 1=((T\I0).card:ℤ) := by
  classical
  unfold count
  calc
    _ = ∑ i∈T,I (i∉I0) := by
      apply sum_congr rfl
      intro i hi
      rw [hw i hi]
      by_cases h : i∈I0 <;> simp [I,h]
    _ = _ := by
      unfold I
      rw [←sum_filter]
      have he : T.filter (fun i=>i∉I0)=T\I0 := by ext i; simp
      rw [he]
      simp

-- The two-preboost rows are inactive, so the loss on a negative dense
-- group is at most twice its number of marked rows outside the SAME
-- positive cut. This bound is required, not the looser global budget.
public theorem no_dense_obstruction (A : ix n → ix n → ℤ) (R C X J T B P I0 : Finset (ix n))
    (u b H loss : ix n → ℤ) (S R0 : ℤ)
    (D : MyersonSupportNoSurplusGeometry.Data A R C X J u b H loss S R0)
    (hT : T⊆X) (hq2 : 2≤(T.card:ℤ))
    (hbad : (∑ j∈outsideCols C,MyersonSupportSurplusNetwork.g A X (outsideCols C) b H T j)+3*R0<4*(T.card:ℤ))
    (hBO : B⊆outsideCols C) (hPO : P⊆outsideCols C) (hdis : Disjoint B P)
    (ht : 0<(I0.card:ℤ)) (hmult : (P.card:ℤ)+2*(I0.card:ℤ)<(B.card:ℤ))
    (hB : ∀ j∈B,cz A j=0 ∧ ∀ i∈T,A i j=if i∈I0 then 2 else 1)
    (hother : ∀ j∈outsideCols C,cz A j=0 → j∈B ∨ j∈P)
    (hgroup : (∑ j∈B,loss j)≤2*((I0\T).card:ℤ)) : False := by
  classical
  let O := outsideCols C
  let q : ℤ := T.card
  let t : ℤ := I0.card
  let s : ℤ := (T\I0).card
  let bn : ℤ := B.card
  let pn : ℤ := P.card
  let G := MyersonSupportSurplusNetwork.g A X O b H T
  have ⟨hq7,hqbig,hd⟩ := failure_geometry A R C X J T u b H loss S R0 D hT hq2 hbad
  have hq7' : 7≤q := hq7
  have hqle : q≤(n:ℤ)-(R.card:ℤ) := by
    have he := card_le_card (show T⊆univ\R from fun i hi=>mem_sdiff.mpr ⟨mem_univ i,D.marked i (hT hi)⟩)
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at he
    dsimp [q]
    omega
  have hO : (O.card:ℤ)=(n:ℤ)-(C.card:ℤ) := by unfold O outsideCols; rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ C)]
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
  have hR : (∑ j∈O,u j)≤R0 := D.totalR
  have hRnn : 0≤R0 := (sum_nonneg (s:=O) (fun j hj=>(D.nonneg j hj).1)).trans hR
  have hGnn (j : ix n) (hj : j∈O) : 0≤G j := (col_bound A R C X J T u b H loss S R0 D hT j hj).1
  have hBsum : (∑ j∈B,G j)≤∑ j∈O,G j :=
    sum_le_sum_of_subset_of_nonneg hBO (fun j hj _=>hGnn j hj)
  have hBg (j : ix n) (hj : j∈B) : min 6 (s+2)-loss j≤G j := by
    have he := (col_bound A R C X J T u b H loss S R0 D hT j (hBO hj)).2.2.2.2.2 (hB j hj).1 hq7
    rw [dense_word_count A T I0 j (hB j hj).2] at he
    exact he
  have hsumB := sum_le_sum (s:=B) (fun j hj=>hBg j hj)
  rw [sum_sub_distrib] at hsumB
  simp only [sum_const,nsmul_eq_mul] at hsumB
  rw [hs] at hgroup
  change bn*min 6 (s+2)-(∑ j∈B,loss j)≤∑ j∈B,G j at hsumB
  change (∑ j∈O,G j)+3*R0<4*q at hbad
  change pn+2*t<bn at hmult
  by_cases hs4:4≤s
  · have hJ0 (j : ix n) (hj : j∈B) : j∉J := fun hi=>by have h:=(D.special j hi).2.1; have hz:=(hB j hj).1; omega
    have hp (j : ix n) (hj : j∈O) :
        4+2*I (j∈B)-2*I (j∈P)-loss j-I (j∈J)≤
          MyersonSupportNoSurplusGeometry.charge A X O T b H u j := by
      by_cases hBj:j∈B
      · have hPj : j∉P := fun h=>disjoint_left.mp hdis hBj h
        have hg := hBg j hBj
        have hu := (D.nonneg j hj).1
        rw [min_eq_left (by omega : (6:ℤ)≤s+2)] at hg
        simp [I,hBj,hPj,hJ0 j hBj,MyersonSupportNoSurplusGeometry.charge]
        change 6≤G j+3*u j+loss j
        omega
      · have hc := (col_bound A R C X J T u b H loss S R0 D hT j hj).2.2.2.2.1 hq7
        by_cases hPj:j∈P
        · have hi := ind_bounds (j∈J)
          simp [I,hBj,hPj]
          change _≤MyersonSupportNoSurplusGeometry.charge A X O T b H u j+(if j∈J then 1 else 0)+loss j
          have h := hc.1
          change 2-loss j≤MyersonSupportNoSurplusGeometry.charge A X O T b H u j at h
          omega
        · have hz : cz A j≠0 := by intro h; exact (hother j hj h).elim hBj hPj
          have hd : j∉badDense A C T := fun h=>hz (mem_filter.mp h).2.1
          simpa [I,hBj,hPj,hd] using hc.2
    have hh := sum_le_sum (s:=O) (fun j hj=>hp j hj)
    unfold MyersonSupportNoSurplusGeometry.charge at hh
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,indicator_card_subset O B hBO,indicator_card_subset O P hPO,indicator_card_subset O J D.specialSub,sum_add_distrib,←mul_sum] at hh
    simp only [sum_const,nsmul_eq_mul] at hh
    change (O.card:ℤ)*4+2*bn-2*pn-(∑ j∈O,loss j)-(J.card:ℤ)≤(∑ j∈O,G j)+3*(∑ j∈O,u j) at hh
    have hls : (∑ j∈O,loss j)≤S := D.lossSum
    have hS := D.budget
    have hj := D.special4
    have hf := D.fmin
    have hmin := D.hmin
    omega
  · have he : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
    rcases he with he|he|he|he <;> rw [he] at hsumB hgroup <;> norm_num at hsumB hgroup <;> omega

end MyersonSupportNoSurplusUpper
#print axioms MyersonSupportNoSurplusUpper.no_dense_obstruction
