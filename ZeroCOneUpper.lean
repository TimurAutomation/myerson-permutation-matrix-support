module
public import ZeroCOneAdmission
namespace MyersonSupportZeroCOneUpper
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCOneGeometry MyersonSupportZeroCOneCuts MyersonSupportZeroCOneFailure MyersonSupportZeroCOneAdmission MyersonSupportZeroCUpper
variable {n : ℕ}

theorem dense_word_raw (A : ix n → ix n → ℤ) (R C S T I0 : Finset (ix n)) (D : Data A R C S)
    (hT : ∀ i∈T,i∉R) (j : ix n) (hj : j∉C) (hz : cz A j=0)
    (hw : ∀ i∈T,A i j=if i∈I0 then 2 else 1) :
    min 6 (min (T.card:ℤ) (max 2 ((T.card:ℤ)-(I0.card:ℤ)+2)))≤g A R C S T j := by
  classical
  have he (i : ix n) (hi : i∈T) : I (A i j=1)=1-I (i∈I0) := by
    rw [hw i hi]
    by_cases h : i∈I0 <;> simp [I,h]
  have hcount : count A T j 1=(T.card:ℤ)-(∑ i∈T,I (i∈I0)) := by
    unfold count
    rw [sum_congr rfl he,sum_sub_distrib]
    simp
  have hI : (∑ i∈T,I (i∈I0))≤(I0.card:ℤ) := by
    have hh := sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _=>(ind_bounds (i∈I0)).1)
    rw [MyersonSupportZeroBoost.sum_indicator] at hh
    exact hh
  have h0 := count_zero_le A T j
  have h0' := count_nn A T j 0
  have h1 := count_nn A T j 1
  have h2 := count_nn A T j 2
  have hs := count_sum A T j D.residues
  have hno : j∉S := fun hi=>by have := (mem_filter.mp (D.special hi)).2; omega
  have hu : u A R C S j=0 := by
    rw [u_O A R C S j hj]
    simp [I,hno,hz]
    have := D.hmin
    omega
  rw [raw_formula A R C S T j D.residues hj hT,hu]
  have := D.hmin
  omega

public theorem no_dense_obstruction (A : ix n → ix n → ℤ) (R C S T B P I0 : Finset (ix n))
    (D : Data A R C S) (hT : ∀ i∈T,i∉R) (hbad : Bad A R C S T)
    (hBO : B⊆outsideCols C) (hPO : P⊆outsideCols C) (hdis : Disjoint B P)
    (ht : 0<(I0.card:ℤ)) (hmult : (P.card:ℤ)+2*(I0.card:ℤ)<(B.card:ℤ))
    (hB : ∀ j∈B,cz A j=0 ∧ ∀ i∈T,A i j=if i∈I0 then 2 else 1)
    (hother : ∀ j∈outsideCols C,cz A j=0 → j∈B ∨ j∈P) : False := by
  classical
  let q : ℤ := T.card
  let t : ℤ := I0.card
  let b : ℤ := B.card
  let p : ℤ := P.card
  let O := outsideCols C
  let N : ℤ := O.card
  let s : ℤ := S.card
  have ⟨hq5,hr7,hs1,_,_,_⟩ := bad_admission A R C S T D hT hbad
  have hq : 5≤q := hq5
  have hq' := card_le_marks R T hT
  have hN : N=(n:ℤ)-1 := by dsimp [N,O]; rw [card_O,D.ccard]; omega
  have hN11 : 11≤N := by have := D.nmin; omega
  have hh := D.hmin
  have hNq : q+4≤N := by omega
  have hnn := MyersonSupportZeroCOneCuts.cost_nn A R C S T D hT
  have hun := MyersonSupportZeroCOneCuts.reserve_nn A R C S D
  have hchn (j : ix n) : 0≤ch A R C S T j := by unfold ch; have := hnn j; have := hun j; omega
  let a := min 6 (min q (max 2 (q-t+2)))
  have hg (j : ix n) (hj : j∈B) : a≤g A R C S T j :=
    dense_word_raw A R C S T I0 D hT j (mem_sdiff.mp (hBO hj)).2 (hB j hj).1 (hB j hj).2
  have hsumB : b*a≤∑ j∈B,g A R C S T j := by
    have hs := sum_le_sum (s:=B) (fun j hj=>hg j hj)
    simpa [b] using hs
  have hBsum : (∑ j∈B,g A R C S T j)≤∑ j,g A R C S T j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun j _ _=>hnn j)
  have hgch : (∑ j,g A R C S T j)≤∑ j,ch A R C S T j := by
    apply sum_le_sum
    intro j _
    unfold ch
    have := hun j
    omega
  have hshort : (∑ j,g A R C S T j)<4*q := by
    rcases hbad with ⟨_,h⟩|⟨_,h⟩ <;> omega
  have hb0 : 0≤b := by dsimp [b]; positivity
  have hp0 : 0≤p := by dsimp [p]; positivity
  change p+2*t<b at hmult
  change 0<t at ht
  by_cases hqt : q≤t+3
  · have hb : 2*t+1≤b := by omega
    by_cases hle : q≤t
    · have he : a=2 := by dsimp [a]; omega
      rw [he] at hsumB
      omega
    · have hq' : q=t+1 ∨ q=t+2 ∨ q=t+3 := by omega
      rcases hq' with he|he|he
      · have hg' : a=3 := by dsimp [a]; omega
        rw [hg'] at hsumB
        omega
      · have hg' : a=4 := by dsimp [a]; omega
        rw [hg'] at hsumB
        omega
      · have hg' : a=5 := by dsimp [a]; omega
        rw [hg'] at hsumB
        omega
  · have hS : S⊆O := fun j hj=>(mem_filter.mp (D.special hj)).1
    have hB0 (j : ix n) (hj : j∈B) : j∉S := fun hi=>by have h:= (mem_filter.mp (D.special hi)).2; have hz:=(hB j hj).1; omega
    have hBraw (j : ix n) (hj : j∈B) : min 6 q≤g A R C S T j := by
      have hh := hg j hj
      have he : a=min 6 q := by dsimp [a]; omega
      rwa [he] at hh
    rcases hbad with ⟨hm,hbad⟩|⟨hall,hbad⟩
    · by_cases hq7 : 7≤q
      · have hbonus (j : ix n) (hj : j∈O) :
          min 4 ((T.card:ℤ)-count A T j 0)-2*I (cz A j=0)-4*I (j∈S)+4*I (j∈B)≤g A R C S T j := by
          by_cases hjB : j∈B
          · have hz := (hB j hjB).1
            have hz0 := count_zero_le A T j
            have hn := count_nn A T j 0
            have hh := hBraw j hjB
            simp [I,hjB,hB0 j hjB,hz]
            omega
          · have he := (col_bound A R C S T D hT j (mem_sdiff.mp hj).2).2.2.2.1
            simpa [I,hjB] using he
        have hsum := raw_sum_bonus A R C S T D hT hm 4 (Or.inr rfl) (by omega) (fun j=>4*I (j∈B)) (by
          intro j hj
          simpa using hbonus j hj)
        simp only [ite_true,←mul_sum] at hsum
        rw [indicator_card_subset (outsideCols C) B hBO] at hsum
        have hDsub : denseCols A C⊆B∪P := fun j hj=>by
          have he := mem_filter.mp hj
          exact mem_union.mpr (hother j he.1 he.2)
        have hDcard := card_le_card hDsub
        rw [card_union_of_disjoint hdis] at hDcard
        change 4*N-8-2*(denseCols A C).card-4*s+4*b≤_ at hsum
        omega
      · have hq56 : q=5 ∨ q=6 := by omega
        have hbonus (j : ix n) (hj : j∈O) :
          min 2 ((T.card:ℤ)-count A T j 0)-2*I (j∈S)+(q-2)*I (j∈B)≤g A R C S T j := by
          by_cases hjB : j∈B
          · have hz := (hB j hjB).1
            have hz0 := count_zero_le A T j
            have hn := count_nn A T j 0
            have hh := hBraw j hjB
            simp [I,hjB,hB0 j hjB]
            omega
          · have he := (col_bound A R C S T D hT j (mem_sdiff.mp hj).2).2.2.1
            simpa [I,hjB] using he
        have hsum := raw_sum_bonus A R C S T D hT hm 2 (Or.inl rfl) (by omega) (fun j=>(q-2)*I (j∈B)) (by
          intro j hj
          simpa using hbonus j hj)
        simp only [show (2:ℤ)≠4 by decide,ite_false,sub_zero,←mul_sum] at hsum
        rw [indicator_card_subset (outsideCols C) B hBO] at hsum
        change 2*N-4-2*s+(q-2)*b≤_ at hsum
        have hb3 : 3≤b := by omega
        rcases hq56 with he|he <;> rw [he] at hsum <;> omega
    · have hq7 : 7≤q := (bad_global_geometry A R C S T D hT hall hbad).1
      have hp (j : ix n) (hj : j∈O) :
          4+2*I (j∈B)-2*I (j∈P)-I (j∈S)≤ch A R C S T j := by
        by_cases hBj : j∈B
        · have hPj : j∉P := fun h=>disjoint_left.mp hdis hBj h
          have h := hBraw j hBj
          have hu := hun j
          simp [I,hBj,hPj,hB0 j hBj,ch]
          omega
        · have hno : j∉C := (mem_sdiff.mp hj).2
          have he := ((col_bound A R C S T D hT j hno).2.2.2.2.2.2.2.2 hq7).1
          by_cases hPj : j∈P
          · have hi := ind_bounds (cz A j=0 ∧ count A T j 1≤1)
            simp [I,hBj,hPj] at *
            split at he <;> split <;> omega
          · have hz : cz A j≠0 := by intro h; exact (hother j hj h).elim hBj hPj
            simpa [I,hBj,hPj,hz] using he
      have hsum := sum_le_sum (s:=O) (fun j hj=>hp j hj)
      rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,indicator_card_subset O B hBO,indicator_card_subset O P hPO,indicator_card_subset O S hS] at hsum
      simp only [sum_const,nsmul_eq_mul] at hsum
      have hle := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>hchn j)
      change N*4+2*b-2*p-s≤_ at hsum
      omega

end MyersonSupportZeroCOneUpper
#print axioms MyersonSupportZeroCOneUpper.no_dense_obstruction
