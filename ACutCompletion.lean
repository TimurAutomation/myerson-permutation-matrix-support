module
public import UniformCompletion
public import IntervalCuts
namespace MyersonSupportACutCompletion
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportConcreteReserve MyersonSupportUniformCompletion MyersonSupportIntervalFactor
variable {n : ℕ}

@[expose] public noncomputable def outside (A : ix n → ix n → ℤ) (R C : Finset (ix n)) (i j : ix n) : ℤ :=
  if i∈R ∨ j∈C then 0 else A i j

@[expose] public def demand (A F : ix n → ix n → ℤ) (R : Finset (ix n)) (P Q : ℕ)
    (ur vr : ix n → ℤ) (i : ix n) : ℤ :=
  if i∈R then 0 else 3*deg (A i) P Q (ur i) (vr i)-(∑ j,F i j)
@[expose] public def rowCap (A F : ix n → ix n → ℤ) (R : Finset (ix n)) (P Q : ℕ)
    (ur vr : ix n → ℤ) (i : ix n) : ℤ :=
  if i∈R then 0 else 3*cap (A i) P Q (ur i) (vr i)-(∑ j,two (A i j) (F i j))
@[expose] public def colDemand (A : ix n → ix n → ℤ) (C : Finset (ix n)) (P Q : ℕ)
    (uc vc : ix n → ℤ) (j : ix n) : ℤ :=
  if j∈C then 0 else 3*deg (fun i=>A i j) P Q (uc j) (vc j)
@[expose] public def colCap (A : ix n → ix n → ℤ) (C : Finset (ix n)) (P Q : ℕ)
    (uc vc : ix n → ℤ) (j : ix n) : ℤ :=
  if j∈C then 0 else 3*cap (fun i=>A i j) P Q (uc j) (vc j)
@[expose] public def colLower (A : ix n → ix n → ℤ) (R C : Finset (ix n)) (P Q : ℕ)
    (uc vc : ix n → ℤ) (j : ix n) : ℤ :=
  max 0 (colDemand A C P Q uc vc j-3*(R.card:ℤ))

-- C weights are explicit integral thirds, supported only on marked C.
-- All remaining freedom is an O factor. This is the actual sign-lift
-- construction used by the forward/backward arguments.
public theorem signed_of_factor (A F Z : ix n → ix n → ℤ) (R C : Finset (ix n))
    (v : ix n → ℤ) (P Q : ℕ) (ur uc vr vc : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1)
    (hR : 0<R.card) (hword : ∀ j,v j=if j∈C then 2 else 1)
    (hrep : ∀ i∈R,A i=v)
    (hn : ∀ i,0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i)
    (hu : (∑ i,ur i)=∑ j,uc j) (hv : (∑ i,vr i)=∑ j,vc j)
    (hz : ∀ i∈R,ur i=0 ∧ vr i=0)
    (hf : ∀ i j,0≤F i j ∧ F i j≤3 ∧ (A i j=0 ∨ i∈R ∨ j∉C → F i j=0))
    (hC : ∀ j∈C,let d := 3*deg (fun i=>A i j) P Q (uc j) (vc j)-(∑ i,F i j)
      0≤d ∧ d≤3*(R.card:ℤ) ∧ (∑ i,two (A i j) (F i j))+d≤3*cap (fun i=>A i j) P Q (uc j) (vc j))
    (hblock : (∑ j∈C, (3*deg (fun i=>A i j) P Q (uc j) (vc j)-(∑ i,F i j)))≤
      3*(R.card:ℤ)*((P:ℤ)-target v P Q))
    (hZ : Factor (outside A R C) (fun i j=>3*I (outside A R C i j≠0)) Z
      (demand A F R P Q ur vr) (fun _=>0) (rowCap A F R P Q ur vr)
      (fun _=>0) (colCap A C P Q uc vc) (colLower A R C P Q uc vc) (colDemand A C P Q uc vc)) :
    Signed A P Q := by
  classical
  let B i j := F i j+Z i j
  let d j := 3*deg (fun i=>A i j) P Q (uc j) (vc j)-(∑ i,B i j)
  have hZb (i j : ix n) : 0≤Z i j ∧ Z i j≤3 := by
    have hh := hZ.1 i j
    change 0≤Z i j ∧ Z i j≤3*I (outside A R C i j≠0) at hh
    have hb := ind_bounds (outside A R C i j≠0)
    omega
  have hZ0 (i j : ix n) (h : A i j=0 ∨ i∈R ∨ j∈C) : Z i j=0 := by
    have hh := hZ.1 i j
    have he : outside A R C i j=0 := by
      rcases h with e|e|e <;> simp [outside,e]
    simp [he,I] at hh
    omega
  have hZtwo (i j : ix n) : two (A i j) (Z i j)=two (outside A R C i j) (Z i j) := by
    by_cases h : i∈R ∨ j∈C
    · have h0 := hZ0 i j (Or.inr h)
      simp [two,h0]
    · simp [outside,h]
  have hB (i j : ix n) : 0≤B i j ∧ B i j≤3 ∧ (A i j=0 → B i j=0) := by
    have hh := hf i j
    have hzz := hZb i j
    by_cases hj : j∈C
    · have h0 := hZ0 i j (Or.inr (Or.inr hj))
      simp [B,h0]
      exact ⟨hh.1,hh.2.1,fun e=>hh.2.2 (Or.inl e)⟩
    · have h0 := hh.2.2 (Or.inr (Or.inr hj))
      simp [B,h0]
      exact ⟨hzz.1,hzz.2,fun e=>hZ0 i j (Or.inl e)⟩
  have hBr (i : ix n) (hi : i∉R) : (∑ j,B i j)=3*deg (A i) P Q (ur i) (vr i) ∧
      (∑ j,two (A i j) (B i j))≤3*cap (A i) P Q (ur i) (vr i) := by
    have hr := hZ.2.1 i
    simp [demand,rowCap,hi] at hr
    have he (j : ix n) : two (A i j) (B i j)=two (A i j) (F i j)+two (outside A R C i j) (Z i j) := by
      rw [←hZtwo]
      unfold B two
      split <;> ring
    simp_rw [he,sum_add_distrib]
    unfold B
    rw [sum_add_distrib]
    omega
  have hdc (j : ix n) : 0≤d j ∧ d j≤3*(R.card:ℤ) ∧
      (∑ i,two (A i j) (B i j))+two (v j) (d j)≤3*cap (fun i=>A i j) P Q (uc j) (vc j) := by
    by_cases hj : j∈C
    · have he (i : ix n) : B i j=F i j := by simp [B,hZ0 i j (Or.inr (Or.inr hj))]
      have hh := hC j hj
      dsimp at hh
      simp only [d,he,hword j,hj,ite_true,two]
      -- keep the same two expression as hC; no independent rounding.
      simpa [two] using hh
    · have he (i : ix n) : B i j=Z i j := by simp [B,(hf i j).2.2 (Or.inr (Or.inr hj))]
      have hh := hZ.2.2 j
      simp [colDemand,colLower,colCap,hj] at hh
      simp only [d,he,hword j,hj,ite_false,two]
      have htwo' : (∑ i,two (A i j) (Z i j))≤3*cap (fun i=>A i j) P Q (uc j) (vc j) := by
        simp_rw [hZtwo]
        exact hh.2.2.2
      simp only [two] at htwo'
      omega
  apply complete_scaled A B R v P Q 3 (by decide) ur uc vr vc d ha hm hmod hR
    (fun j=>by rw [hword j]; split <;> simp) hrep hn hu hv
  · intro i hi
    refine ⟨(hz i hi).1,(hz i hi).2,?_⟩
    intro j
    simp [B,(hf i j).2.2 (Or.inr (Or.inl hi)),hZ0 i j (Or.inr (Or.inl hi))]
  · exact hB
  · intro i hi
    simpa [deg,cap] using hBr i hi
  · intro j
    exact ⟨(hdc j).1,(hdc j).2.1⟩
  · intro j
    refine ⟨?_,?_⟩
    · dsimp [d,deg]
      ring
    · simpa [cap] using (hdc j).2.2
  · have he (j : ix n) : two (v j) (d j)=if j∈C then
        3*deg (fun i=>A i j) P Q (uc j) (vc j)-(∑ i,F i j) else 0 := by
      by_cases hj : j∈C
      · simp [two,hword j,hj,d,B,hZ0 _ j (Or.inr (Or.inr hj))]
      · simp [two,hword j,hj]
    simp_rw [he]
    rw [←sum_filter]
    simpa using hblock

public theorem signed_of_normalized_cuts (A F : ix n → ix n → ℤ) (R C : Finset (ix n))
    (v : ix n → ℤ) (P Q : ℕ) (ur uc vr vc : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1)
    (hR : 0<R.card) (hword : ∀ j,v j=if j∈C then 2 else 1)
    (hrep : ∀ i∈R,A i=v)
    (hn : ∀ i,0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i)
    (hu : (∑ i,ur i)=∑ j,uc j) (hv : (∑ i,vr i)=∑ j,vc j)
    (hz : ∀ i∈R,ur i=0 ∧ vr i=0)
    (hf : ∀ i j,0≤F i j ∧ F i j≤3 ∧ (A i j=0 ∨ i∈R ∨ j∉C → F i j=0))
    (hC : ∀ j∈C,let d := 3*deg (fun i=>A i j) P Q (uc j) (vc j)-(∑ i,F i j)
      0≤d ∧ d≤3*(R.card:ℤ) ∧ (∑ i,two (A i j) (F i j))+d≤3*cap (fun i=>A i j) P Q (uc j) (vc j))
    (hblock : (∑ j∈C, (3*deg (fun i=>A i j) P Q (uc j) (vc j)-(∑ i,F i j)))≤
      3*(R.card:ℤ)*((P:ℤ)-target v P Q))
    (hcap : ∀ e,0≤lo (demand A F R P Q ur vr) (fun _=>0) (fun _=>0) (colLower A R C P Q uc vc) e ∧
      lo (demand A F R P Q ur vr) (fun _=>0) (fun _=>0) (colLower A R C P Q uc vc) e≤
      hi (fun i j=>3*I (outside A R C i j≠0)) (demand A F R P Q ur vr)
       (rowCap A F R P Q ur vr) (colCap A C P Q uc vc) (colDemand A C P Q uc vc) e)
    (hup : ∀ r r2 c c2,Normalized r r2 c c2 →
      0≤upperSlack (outside A R C) (fun i j=>3*I (outside A R C i j≠0))
        (demand A F R P Q ur vr) (rowCap A F R P Q ur vr) (colCap A C P Q uc vc)
        (colDemand A C P Q uc vc) r r2 c c2)
    (hdown : ∀ r r2 c c2,Normalized r r2 c c2 →
      0≤upperSlack (fun j i=>outside A R C i j) (fun j i=>3*I (outside A R C i j≠0))
        (colLower A R C P Q uc vc) (colCap A C P Q uc vc) (rowCap A F R P Q ur vr)
        (demand A F R P Q ur vr) r r2 c c2) :
    Signed A P Q := by
  obtain ⟨Z,hZ⟩ := factor_of_normalized_cuts (outside A R C) (fun i j=>3*I (outside A R C i j≠0))
    (demand A F R P Q ur vr) (rowCap A F R P Q ur vr) (colCap A C P Q uc vc)
    (colLower A R C P Q uc vc) (colDemand A C P Q uc vc) hcap hup hdown
  exact signed_of_factor A F Z R C v P Q ur uc vr vc ha hm hmod hR hword hrep hn hu hv hz hf hC hblock hZ

end MyersonSupportACutCompletion
#print axioms MyersonSupportACutCompletion.signed_of_factor

#print axioms MyersonSupportACutCompletion.signed_of_normalized_cuts
