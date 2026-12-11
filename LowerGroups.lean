module
public import ANegativeCuts
namespace MyersonSupportLowerGroups
open Finset BigOperators MyersonSupportReserveCut MyersonSupportIntervalFactor MyersonSupportANegativeCuts
variable {n : ℕ}

-- Reverse cuts with nonnegative residual row-two quotas: extract the
-- exact small outside support that is responsible for a negative slack.
public theorem lower_group (W : ix n → ix n → ℤ) (M O U : Finset (ix n))
    (h : ℤ) (sig : ix n → ℤ) (r r2 c c2 : ix n → Bool)
    (hh : 5≤h) (ha : ∀ i j,0≤W i j ∧ W i j≤2)
    (hmask : ∀ i j,i∉M ∨ j∉O → W i j=0)
    (hsig : ∀ i,0≤sig i) (hsig0 : ∀ i∉M,sig i=0)
    (hn : Normalized r r2 c c2)
    (hp : ∀ j,r j=true → max 0 (Cmass W j-(if j∈O then h+2 else 0))≠0)
    (hbad : upperSlack (fun j i=>W i j) (fun j i=>3*I (W i j≠0))
      (fun j=>max 0 (Cmass W j-(if j∈O then h+2 else 0)))
      (fun j=>Ctwo W j+(if j∈O then 2*markedZeros W M j-1 else 0))
      (fun i=>Rtwo W i+sig i)
      (fun i=>Rmass W i-(if i∈M then 2+3*I (i∈U) else 0)) r r2 c c2<0) :
    ∃ J S : Finset (ix n), J⊆O ∧ S⊆M ∧ 0<S.card ∧
      (h+1)*(J.card:ℤ)<2*(S.card:ℤ)+3*(U.card:ℤ) ∧
      ∀ i∈S,(∑ j∈O\J,I (W i j≠0))≤1+3*I (i∈U) := by
  classical
  let V := fun j i=>W i j
  let J := univ.filter (fun j=>r j=true)
  let rho j := if j∈O then h+2 else 0
  let sigma j := if j∈O then 2*markedZeros W M j-1 else 0
  let eta i := -(if i∈M then 2+3*I (i∈U) else 0)
  let Y i := (if c i then eta i else 0)+(if c2 i && !c i then sig i else 0)+∑ j,cost V r r2 c c2 j i
  let S := univ.filter (fun i=>Y i<0)
  have hJ (j : ix n) : j∈J ↔ r j=true := by simp [J]
  have hS (i : ix n) : i∈S ↔ Y i<0 := by simp [S]
  have hJO : J⊆O := by
    intro j hj
    by_contra hno
    have hc : Cmass W j=0 := by
      unfold Cmass
      simp [one,tw,I,hmask _ j (Or.inr hno)]
    have he := hp j ((hJ j).1 hj)
    simp [hc,hno] at he
  have hcost0 (i j : ix n) (hz : W i j=0) : cost V r r2 c c2 j i=0 := by
    simp [cost,one,tw,V,I,hz]
  have hY0 (i : ix n) (hi : i∉M) : Y i=0 := by
    have he := hsig0 i hi
    simp [Y,eta,hi,he,hcost0 i _ (hmask i _ (Or.inl hi))]
  have hSM : S⊆M := by
    intro i hi
    have h := (hS i).1 hi
    by_contra hno
    rw [hY0 i hno] at h
    omega
  have hcut := clipped_cut_expansion V rho sigma eta sig (fun j i=>ha i j) r r2 c c2 hn
    (by simpa [V,rho,Rmass,Cmass,one,tw] using hp)
  have hbad' : upperSlack V (fun j i=>3*I (V j i≠0))
      (fun j=>max 0 (Rmass V j-rho j)) (fun j=>Rtwo V j+sigma j)
      (fun i=>Ctwo V i+sig i) (fun i=>Cmass V i+eta i) r r2 c c2<0 := by
    simpa [V,rho,sigma,eta,Rmass,Cmass,Rtwo,Ctwo,one,tw,sub_eq_add_neg] using hbad
  rw [hcut] at hbad'
  have hslack : (∑ j,rowCharge rho sigma r r2 j)+(∑ i,Y i)<0 := by
    unfold Y
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun j i=>cost V r r2 c c2 j i)] at hbad'
    simp only [sum_add_distrib] at hbad'
    linarith
  have hjbound (j : ix n) : (h+1)*I (j∈J)≤rowCharge rho sigma r r2 j := by
    by_cases hj : j∈J
    · have hO := hJO hj
      have hR := (hJ j).1 hj
      have hz : 0≤markedZeros W M j := sum_nonneg (fun i _=>(ind_bounds _).1)
      cases e : r2 j <;> simp [rowCharge,rho,sigma,I,hj,hO,hR,e] <;> omega
    · have hR : r j=false := by cases e : r j <;> simp_all [hJ]
      simp [rowCharge,I,hj,hR]
  have hjs := sum_le_sum (s:=univ) (fun j _=>hjbound j)
  rw [←mul_sum,MyersonSupportZeroBoost.sum_indicator] at hjs
  have hYbound (i : ix n) : -2*I (i∈S)-3*I (i∈U)≤Y i := by
    by_cases hi : i∈S
    · have hm := hSM hi
      have hb := sum_nonneg (s:=univ) (fun j _=>cost_nn V r r2 c c2 j i)
      have hs := hsig i
      have hu := ind_bounds (i∈U)
      cases e : c i <;> cases e2 : c2 i <;> simp [Y,eta,hm,e,e2,I,hi] <;> omega
    · have h0 : 0≤Y i := by have hh := (hS i).mpr; by_contra! hneg; exact hi (hh hneg)
      have hu := ind_bounds (i∈U)
      simp [I,hi]
      omega
  have hys := sum_le_sum (s:=univ) (fun i _=>hYbound i)
  rw [sum_sub_distrib,←mul_sum,←mul_sum,MyersonSupportZeroBoost.sum_indicator,MyersonSupportZeroBoost.sum_indicator] at hys
  have hp0 : 0<S.card := by
    by_contra! hs0
    have hS0 : S=∅ := card_eq_zero.mp (by omega)
    have hYnn (i : ix n) : 0≤Y i := by
      by_contra! hneg
      have hm := (hS i).mpr hneg
      simp [hS0] at hm
    have hsum := sum_nonneg (s:=univ) (fun i _=>hYnn i)
    have hj0 : 0≤(h+1)*(J.card:ℤ) := mul_nonneg (by omega) (by positivity)
    omega
  refine ⟨J,S,hJO,hSM,hp0,by omega,?_⟩
  intro i hi
  have hiM := hSM hi
  have hY := (hS i).1 hi
  have hnn := sum_nonneg (s:=univ) (fun j _=>cost_nn V r r2 c c2 j i)
  have hc : c i=true := by
    cases e : c i <;> simp [Y,eta,e,hiM] at hY ⊢
    have hh := hsig i
    split at hY <;> omega
  have hc2 : c2 i=true := hn.2 i hc
  have hcost : (∑ j,cost V r r2 c c2 j i)<2+3*I (i∈U) := by
    simp [Y,eta,hiM,hc,hc2] at hY
    omega
  have hpt (j : ix n) (hj : j∈O\J) : I (W i j≠0)≤cost V r r2 c c2 j i := by
    have hR : r j=false := by cases e : r j <;> simp_all [hJ,mem_sdiff.mp hj]
    have hR2 : r2 j=false := by cases e : r2 j <;> simp_all [hn.1 j,hR]
    have h := ha i j
    have he : W i j=0 ∨ W i j=1 ∨ W i j=2 := by omega
    rcases he with e|e|e <;> simp [cost,one,tw,V,I,e,hc,hc2,hR,hR2]
  have hh := sum_le_sum (s:=O\J) (fun j hj=>hpt j hj)
  have hh' := sum_le_sum_of_subset_of_nonneg (subset_univ (O\J)) (fun j _ _=>cost_nn V r r2 c c2 j i)
  omega

end MyersonSupportLowerGroups
#print axioms MyersonSupportLowerGroups.lower_group
