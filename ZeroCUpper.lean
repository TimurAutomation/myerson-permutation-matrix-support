module
public import ZeroCGeometry
namespace MyersonSupportZeroCUpper
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCFlow MyersonSupportZeroCGeometry
variable {n : ℕ}

public theorem indicator_card_subset (S T : Finset (ix n)) (ht : T⊆S) :
    (∑ i∈S,I (i∈T))=(T.card:ℤ) := by
  classical
  unfold I
  rw [←sum_filter]
  have he : S.filter (fun i=>i∈T)=T := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right,fun hi=>⟨ht hi,hi⟩⟩
  rw [he]
  simp

theorem dense_word_charge (A : ix n → ix n → ℤ) (R C T S : Finset (ix n)) (j : ix n)
    (ha : Residues A) (hh : 5≤(R.card:ℤ)) (hq : 7≤(T.card:ℤ))
    (hT : ∀ i∈T,i∉R) (hj : j∉C) (hz : cz A j=0)
    (hw : ∀ i∈T,A i j=if i∈S then 2 else 1) :
    min 6 (min (T.card:ℤ) (max 2 ((T.card:ℤ)-(S.card:ℤ)+2)))≤charge A R C T j := by
  classical
  have he (i : ix n) (hi : i∈T) : I (A i j=1)=1-I (i∈S) := by
    rw [hw i hi]
    by_cases h : i∈S <;> simp [I,h]
  have hcount : count A T j 1=(T.card:ℤ)-(∑ i∈T,I (i∈S)) := by
    unfold count
    rw [sum_congr rfl he,sum_sub_distrib]
    simp
  have hI : (∑ i∈T,I (i∈S))≤(S.card:ℤ) := by
    have hh := sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _=>(ind_bounds (i∈S)).1)
    rw [MyersonSupportZeroBoost.sum_indicator] at hh
    exact hh
  have h0 := count_zero_le A T j
  have h0' := count_nn A T j 0
  have h1 := count_nn A T j 1
  have h2 := count_nn A T j 2
  have hs := count_sum A T j ha
  rw [charge_O A R C T j ha hj hT]
  simp [reserve,hj,hz]
  omega

-- The same deficient positive cut rules out every negative upper
-- obstruction with this group structure. No solver or shape search.
public theorem no_dense_obstruction (A : ix n → ix n → ℤ) (R C T B P S : Finset (ix n))
    (ha : Residues A) (hf : 4≤(C.card:ℤ)) (hh : 2*(C.card:ℤ)+3≤(R.card:ℤ))
    (hr : 4≤(n:ℤ)-(R.card:ℤ)) (hT : ∀ i∈T,i∉R)
    (hbad : (∑ j,charge A R C T j)<4*(T.card:ℤ))
    (hBO : B⊆outsideCols C) (hPO : P⊆outsideCols C) (hdis : Disjoint B P)
    (ht : 0<(S.card:ℤ)) (hmult : (P.card:ℤ)+2*(S.card:ℤ)<(B.card:ℤ))
    (hB : ∀ j∈B,cz A j=0 ∧ ∀ i∈T,A i j=if i∈S then 2 else 1)
    (hother : ∀ j∈outsideCols C,cz A j=0 → j∈B ∨ j∈P) : False := by
  classical
  let q : ℤ := T.card
  let t : ℤ := S.card
  let b : ℤ := B.card
  let p : ℤ := P.card
  let O := outsideCols C
  have ⟨hq,hN,hd⟩ := bad_cut_geometry A R C T ha hf hh hr hT hbad
  have hq7 : 7≤q := hq
  have hq' : q≤(n:ℤ)-(R.card:ℤ) := by
    have hs : T⊆univ\R := fun i hi=>mem_sdiff.mpr ⟨mem_univ i,hT i hi⟩
    have hc := card_le_card hs
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at hc
    have hh := card_le_univ R
    dsimp [q]
    omega
  have hO : (O.card:ℤ)=(n:ℤ)-(C.card:ℤ) := by
    unfold O outsideCols
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
    have hc : C.card≤n := by simpa using card_le_univ C
    rw [Nat.cast_sub hc]
  have hnn := charge_nn A R C T ha (by omega) hr hT
  let g := min 6 (min q (max 2 (q-t+2)))
  have hg (j : ix n) (hj : j∈B) : g≤charge A R C T j :=
    dense_word_charge A R C T S j ha (by omega) hq hT ((mem_sdiff.mp (hBO hj)).2) (hB j hj).1 (hB j hj).2
  have hsumB : b*g≤∑ j∈B,charge A R C T j := by
    have hs := sum_le_sum (s:=B) (fun j hj=>hg j hj)
    simpa [b] using hs
  have hBsum : (∑ j∈B,charge A R C T j)≤∑ j,charge A R C T j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun j _ _=>hnn j)
  have hb0 : 0≤b := by dsimp [b]; omega
  have hp0 : 0≤p := by dsimp [p]; omega
  change p+2*t<b at hmult
  change 0<t at ht
  change (∑ j,charge A R C T j)<4*q at hbad
  by_cases hqt : q≤t+3
  · have hb : 2*t+1≤b := by omega
    by_cases hle : q≤t
    · have he : g=2 := by dsimp [g]; omega
      rw [he] at hsumB
      omega
    · have hq' : q=t+1 ∨ q=t+2 ∨ q=t+3 := by omega
      rcases hq' with he|he|he
      · have hg' : g=3 := by dsimp [g]; omega
        rw [hg'] at hsumB
        omega
      · have hg' : g=4 := by dsimp [g]; omega
        rw [hg'] at hsumB
        omega
      · have hg' : g=5 := by dsimp [g]; omega
        rw [hg'] at hsumB
        omega
  · have hg6 : g=6 := by dsimp [g]; omega
    have hp (j : ix n) (hj : j∈O) :
        4+2*I (j∈B)-2*I (j∈P)≤charge A R C T j := by
      by_cases hBj : j∈B
      · have hPj : j∉P := fun h=>disjoint_left.mp hdis hBj h
        have h := hg j hBj
        rw [hg6] at h
        simpa [I,hBj,hPj] using h
      · have hno : j∉C := (mem_sdiff.mp hj).2
        have he := column_charge_bound (R.card:ℤ) q (count A T j 1) (count A T j 2) (count A T j 0) (cz A j)
          (by omega) hq7 (count_nn A T j 1) (count_nn A T j 2) ⟨count_nn A T j 0,count_zero_le A T j⟩
          (by have hs := count_sum A T j ha; omega)
        have hcol : 2≤charge A R C T j ∧ (cz A j≠0→4≤charge A R C T j) := by
          rw [charge_O A R C T j ha hno hT]
          simp only [reserve,hno,ite_false]
          refine ⟨he.1,?_⟩
          intro h
          simpa [h] using he.2.1
        by_cases hPj : j∈P
        · simpa [I,hBj,hPj] using hcol.1
        · have hz : cz A j≠0 := by intro h; exact (hother j hj h).elim hBj hPj
          simpa [I,hBj,hPj] using hcol.2 hz
    have hsum := sum_le_sum (s:=O) (fun j hj=>hp j hj)
    rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,indicator_card_subset O B hBO,indicator_card_subset O P hPO] at hsum
    simp only [sum_const,nsmul_eq_mul] at hsum
    have hsumO : (O.card:ℤ)*4+2*b-2*p≤∑ j∈O,charge A R C T j := by simpa [b,p] using hsum
    have hle : (∑ j∈O,charge A R C T j)≤∑ j,charge A R C T j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>hnn j)
    omega

end MyersonSupportZeroCUpper
#print axioms MyersonSupportZeroCUpper.no_dense_obstruction
