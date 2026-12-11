module
public import ExceptionalUniversalData
public import SurplusColumns
namespace MyersonSupportUniversalPositiveRecovery
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportUniformCompletion
variable {n : ℕ}

@[expose] public def delta (A G : ix n → ix n → ℤ) (M : Finset (ix n)) (j : ix n) :=
  ∑ i∈M,(G i j-mass (A i j))
@[expose] public def deltaTwo (A G : ix n → ix n → ℤ) (M : Finset (ix n)) (j : ix n) :=
  ∑ i∈M,if A i j=2 then G i j-mass (A i j) else 0

-- Positive scaled recovery stated only in actual corrections, rather
-- than the old case-dependent network capacity profiles.
public theorem recover (A G : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (m : ℕ) (ur uc vr vc : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hc : ∀ j,c j=0 ∨ c j=2)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m)
    (hh : 2*((Cset c).card:ℤ)+1≤(R.card:ℤ))
    (hrep : ∀ i∈R,A i=word c)
    (hrepairs : ∀ i,0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i)
    (hu : (∑ i,ur i)=∑ j,uc j) (hv : (∑ i,vr i)=∑ j,vc j)
    (hzero : ∀ i∈R,ur i=0 ∧ vr i=0 ∧ ∀ j,G i j=0)
    (hcell : ∀ i j,0≤G i j ∧ G i j≤3 ∧ (A i j=0 → G i j=0))
    (hrow : ∀ i,i∉R →
      (∑ j,G i j)=3*(target (A i) (2*m+2) (2*m-2)+vr i-ur i) ∧
      (∑ j,two (A i j) (G i j))≤3*((2*(m:ℤ)+2)-target (A i) (2*m+2) (2*m-2)-2*ur i-vr i))
    (hC : ∀ j∈Cset c, vc j=0 ∧
      (∀ i,i∉R → A i j=1 → G i j=3) ∧
      delta A G (univ\R) j+3*uc j≤(R.card:ℤ)+4 ∧
      -delta A G (univ\R) j-3*uc j≤2*(R.card:ℤ)-4 ∧
      3*uc j+2≤MyersonSupportSurplusColumns.ac A (univ\R) j+2*cz A j)
    (hO : ∀ j∈Oset c,
      delta A G (univ\R) j+3*uc j-3*vc j≤2*(R.card:ℤ)+4 ∧
      -delta A G (univ\R) j-3*uc j+3*vc j≤(R.card:ℤ)-4 ∧
      deltaTwo A G (univ\R) j+6*uc j+3*vc j≤2*cz A j+2)
    (hblock : 0≤∑ j∈Cset c,delta A G (univ\R) j) :
    Within A (4*m) := by
  classical
  let P : ℕ := 2*m+2
  let Q : ℕ := 2*m-2
  let h : ℤ := R.card
  let f : ℤ := (Cset c).card
  let M := (univ : Finset (ix n))\R
  let C := Cset c
  let v := word c
  let t (j : ix n) := target (fun i=>A i j) P Q
  let d (j : ix n) := 3*(t j+vc j-uc j)-(∑ i,G i j)
  have hfc : 0≤((Cset c).card:ℤ) := by positivity
  have hRpos : 0<R.card := by omega
  have hhdef : h=(R.card:ℤ) := rfl
  have hP : (P:ℤ)=2*(m:ℤ)+2 := by simp [P]
  have hPQ : (P:ℤ)-(Q:ℤ)=4 := by
    dsimp [P,Q]
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    omega
  have hsumG (j : ix n) : (∑ i,G i j)=∑ i∈M,G i j := by
    symm
    apply sum_subset (subset_univ M)
    intro i _ hi
    have hir : i∈R := by simpa [M] using hi
    exact (hzero i hir).2.2 j
  have hmass (j : ix n) :
      (∑ i∈M,mass (A i j))=2*MyersonSupportSurplusColumns.ac A M j+MyersonSupportSurplusColumns.bc A M j := by
    unfold MyersonSupportSurplusColumns.ac MyersonSupportSurplusColumns.bc
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hv := ha i j
    have he : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
    rcases he with e|e|e <;> simp [e,mass,I]
  have hcorr (j : ix n) : (∑ i,G i j)=2*MyersonSupportSurplusColumns.ac A M j+MyersonSupportSurplusColumns.bc A M j+delta A G M j := by
    unfold delta
    rw [sum_sub_distrib,hsumG,hmass]
    omega
  have htwocorr (j : ix n) :
      (∑ i,two (A i j) (G i j))=MyersonSupportSurplusColumns.bc A M j+deltaTwo A G M j := by
    have hs : (∑ i,two (A i j) (G i j))=∑ i∈M,two (A i j) (G i j) := by
      symm
      apply sum_subset (subset_univ M)
      intro i _ hi
      have hir : i∈R := by simpa [M] using hi
      simp [two,(hzero i hir).2.2 j]
    have he (i : ix n) : (if A i j=2 then G i j-mass (A i j) else 0)=two (A i j) (G i j)-I (A i j=2) := by
      by_cases h:A i j=2 <;> simp [two,h,mass,I]
    unfold deltaTwo MyersonSupportSurplusColumns.bc
    simp_rw [he,sum_sub_distrib]
    rw [hs]
    omega
  have hmarkedOne (j : ix n) (hj : j∈C) :
      (∑ i,G i j)-(∑ i,two (A i j) (G i j))=3*MyersonSupportSurplusColumns.ac A M j := by
    rw [hsumG]
    have he (i : ix n) (hi : i∈M) : G i j-two (A i j) (G i j)=3*I (A i j=1) := by
      have hir : i∉R := (mem_sdiff.mp hi).2
      have hv := ha i j
      have ht : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
      rcases ht with e|e|e
      · simp [two,e,I,(hcell i j).2.2 e]
      · simp [two,e,I,(hC j hj).2.1 i hir e]
      · simp [two,e,I]
    have hz : (∑ i,two (A i j) (G i j))=∑ i∈M,two (A i j) (G i j) := by
      symm
      apply sum_subset (subset_univ M)
      intro i _ hi
      have hir : i∈R := by simpa [M] using hi
      simp [two,(hzero i hir).2.2 j]
    rw [hz,←sum_sub_distrib]
    calc
      _ = ∑ i∈M,3*I (A i j=1) := sum_congr rfl he
      _ = _ := by rw [←mul_sum]; rfl
  have hcolLine (j : ix n) :=
    line_counts (fun i=>A i j) m hn (by omega) (fun i=>ha i j) (hm.2 j)
  have hcolCnt (j : ix n) := MyersonSupportSurplusColumns.column_counts A c R M j rfl hrep
  have hcols (j : ix n) : 0≤d j ∧ d j≤3*h ∧
      (∑ i,two (A i j) (G i j))+two (v j) (d j)≤3*((P:ℤ)-t j-2*uc j-vc j) := by
    have hline := hcolLine j
    dsimp at hline
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*t j=_ ∧ 3*((P:ℤ)-t j)=_ at hline
    have hc' := hcolCnt j
    have hz : cnt (fun i=>A i j) 0=cz A j := rfl
    have hsum := hcorr j
    have htwo := htwocorr j
    rcases hc j with hj|hj
    · have hJ : j∈Oset c := by simp [Oset,hj]
      have hcap := hO j hJ
      change delta A G M j+3*uc j-3*vc j≤2*h+4 ∧
        -delta A G M j-3*uc j+3*vc j≤h-4 ∧
        deltaTwo A G M j+6*uc j+3*vc j≤2*cz A j+2 at hcap
      have hc1 := hc'.1
      have hc2 := hc'.2.1
      simp [hj,I] at hc1 hc2
      have hl1 := hline.2.2.2.2.2.2.1
      have hl2 := hline.2.2.2.2.2.2.2
      rw [hz,hc2] at hl2
      rw [hc1,hc2] at hl1
      have he : v j=1 := by simp [v,word,hj]
      rw [show two (v j) (d j)=0 by simp [two,he],add_zero]
      dsimp only [d]
      rw [hsum,htwo]
      omega
    · have hJ : j∈C := by simp [C,Cset,hj]
      have hcap := hC j hJ
      have hone := hmarkedOne j hJ
      have hv0 := hcap.1
      have hlow := hcap.2.2.1
      have hup := hcap.2.2.2.1
      have ht := hcap.2.2.2.2
      change delta A G M j+3*uc j≤h+4 at hlow
      change -delta A G M j-3*uc j≤2*h-4 at hup
      change 3*uc j+2≤MyersonSupportSurplusColumns.ac A M j+2*cz A j at ht
      have hc1 := hc'.1
      have hc2 := hc'.2.1
      simp [hj,I] at hc1 hc2
      have hl1 := hline.2.2.2.2.2.2.1
      have hl2 := hline.2.2.2.2.2.2.2
      rw [hz,hc2] at hl2
      rw [hc1,hc2] at hl1
      have he : v j=2 := by simp [v,word,hj]
      rw [show two (v j) (d j)=d j by simp [two,he]]
      dsimp only [d]
      rw [hsum,htwo]
      rw [hsum,htwo] at hone
      omega
  have htword : 3*((P:ℤ)-target v P Q)=f+2 := by
    have hmword : (∑ j,v j)%3=1 := by
      obtain ⟨i,hi⟩ : R.Nonempty := card_pos.mp hRpos
      change (∑ j,word c j)%3=1
      rw [←hrep i hi]
      exact hm.1 i
    have hwordRes (j : ix n) : 0≤v j ∧ v j≤2 := by unfold v word; split <;> omega
    have hl := line_counts v m hn (by omega) hwordRes hmword
    dsimp at hl
    have hb : cnt v 2=f := by
      unfold cnt v word f Cset
      rw [←MyersonSupportZeroBoost.sum_indicator]
      apply sum_congr rfl
      intro j _
      by_cases h:c j=2 <;> simp [I,h]
    have hz : cnt v 0=0 := by unfold cnt v word; apply sum_eq_zero; intro j _; split <;> simp [I]
    have ht := hl.2.2.2.2.2.2.2
    rw [hb,hz] at ht
    simpa [hP,P,Q] using ht
  have hblocks : (∑ j,two (v j) (d j))≤3*h*((P:ℤ)-target v P Q) := by
    have hde (j : ix n) (hj : j∈C) : d j=h+4-delta A G M j-3*uc j := by
      have hl := hcolLine j
      dsimp at hl
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*t j=_ ∧ _ at hl
      have hc' := hcolCnt j
      have hj' := (mem_filter.mp hj).2
      simp [hj',I] at hc'
      have hs := hcorr j
      have hv0 := (hC j hj).1
      dsimp [d]
      omega
    have he : (∑ j,two (v j) (d j))=∑ j∈C,d j := by
      have hp (j : ix n) : two (v j) (d j)=if j∈C then d j else 0 := by
        by_cases hj:c j=2 <;> simp [two,v,word,C,Cset,hj]
      simp_rw [hp]
      rw [←sum_filter]
      simp
    rw [he]
    have hsum : (∑ j∈C,d j)≤f*(h+4) := by
      have hs := sum_congr (s₁:=C) rfl hde
      change (∑ j∈C,d j)=∑ j∈C,(h+4-delta A G M j-3*uc j) at hs
      have hs' : (∑ j∈C,d j)=(C.card:ℤ)*(h+4)-(∑ j∈C,delta A G M j)-3*(∑ j∈C,uc j) := by
        calc
          _ = ∑ j∈C,(h+4-delta A G M j-3*uc j) := sum_congr rfl hde
          _ = _ := by rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
      clear hs
      have hu0 : 0≤∑ j∈C,uc j := sum_nonneg (fun j _=>(hrepairs j).2.1)
      change 0≤∑ j∈C,delta A G M j at hblock
      have hcsize : (C.card:ℤ)=f := rfl
      rw [hcsize] at hs'
      omega
    have hf0 : 0≤f := by dsimp [f]; positivity
    have hh' : 2*f≤h := by dsimp [f,h]; omega
    have hh0 : f*(h+4)≤h*(f+2) := by nlinarith only [hh']
    have hright : 3*h*((P:ℤ)-target v P Q)=h*(f+2) := by
      calc
        _ = h*(3*((P:ℤ)-target v P Q)) := by ring
        _ = _ := by rw [htword]
    rw [hright]
    omega
  refine ⟨P,Q,by dsimp [P,Q]; omega,?_⟩
  apply complete_scaled A G R v P Q 3 (by decide) ur uc vr vc d ha hm (by omega)
    hRpos
    (fun j=>by unfold v word; split <;> simp) hrep hrepairs hu hv hzero hcell
  · intro i hi
    have he := hrow i hi
    simpa [P,Q,hP] using he
  · exact fun j=>⟨(hcols j).1,(hcols j).2.1⟩
  · intro j
    exact ⟨by change (∑ i,G i j)+d j=3*(t j+vc j-uc j); dsimp [d]; omega,(hcols j).2.2⟩
  · exact hblocks

end MyersonSupportUniversalPositiveRecovery
#print axioms MyersonSupportUniversalPositiveRecovery.recover
