module
public import BackwardF1Upper
public import NoSurplusLowerGroups
namespace MyersonSupportNoSurplusLowerGroups
open Finset BigOperators MyersonSupportReserveCut MyersonSupportIntervalFactor MyersonSupportANegativeCuts
variable {n : ℕ}

-- Reverse cuts with nonnegative residual row-two quotas: extract the
-- exact small outside support that is responsible for a negative slack.
public theorem lower_group_weighted (W : ix n → ix n → ℤ) (M O U Z E : Finset (ix n))
    (h : ℤ) (sig δ : ix n → ℤ) (r r2 c c2 : ix n → Bool)
    (hh : 5≤h) (ha : ∀ i j,0≤W i j ∧ W i j≤2)
    (hmask : ∀ i j,i∉M ∨ j∉O → W i j=0)
    (hsig : ∀ i,-5*I (i∈U)-I (i∈Z)≤sig i)
    (hδ : ∀ i,-1≤δ i ∧ δ i≤I (i∈E))
    (hδU : ∀ i∈U,δ i=0) (hEU : Disjoint U E)
    (hUZ : Disjoint U Z) (hZ : Z⊆M) (hZbound : (Z.card:ℤ)≤h-3)
    (hzeroTwo : ∀ i∈Z,0≤sig i+∑ j∈O,I (W i j=2))
    (hU : U⊆M) (hK : 3*(U.card:ℤ)≤h)
    (heligible : ∀ i∈U,6≤∑ j∈O,I (W i j=2))
    (hsupport : ∀ i∈M,3≤∑ j∈O,I (W i j≠0)) (hsig0 : ∀ i∉M,sig i=0)
    (hn : Normalized r r2 c c2)
    (hp : ∀ j,r j=true → max 0 (Cmass W j-(if j∈O then h+2 else 0))≠0)
    (hbad : upperSlack (fun j i=>W i j) (fun j i=>3*I (W i j≠0))
      (fun j=>max 0 (Cmass W j-(if j∈O then h+2 else 0)))
      (fun j=>Ctwo W j+(if j∈O then 2*markedZeros W M j-1 else 0))
      (fun i=>Rtwo W i+sig i)
      (fun i=>Rmass W i-(if i∈M then 2+3*I (i∈U)+δ i else 0)) r r2 c c2<0) :
    ∃ J S : Finset (ix n), J⊆O ∧ S⊆M ∧ 0<J.card ∧ 0<S.card ∧
      (h+1)*(J.card:ℤ)<2*(S.card:ℤ)+5*(U.card:ℤ)+(Z.card:ℤ)+(E.card:ℤ) ∧
      ∀ i∈S,(∑ j∈O\J,I (W i j≠0))≤1+3*I (i∈U)+I (i∈E) := by
  classical
  let V := fun j i=>W i j
  let J := univ.filter (fun j=>r j=true)
  let rho j := if j∈O then h+2 else 0
  let sigma j := if j∈O then 2*markedZeros W M j-1 else 0
  let eta i := -(if i∈M then 2+3*I (i∈U)+δ i else 0)
  let Y i := (if c i then eta i else 0)+(if c2 i && !c i then sig i else 0)+∑ j,cost V r r2 c c2 j i
  let S := univ.filter (fun i=>c i=true ∧ Y i<0)
  have hJ (j : ix n) : j∈J ↔ r j=true := by simp [J]
  have hS (i : ix n) : i∈S ↔ c i=true ∧ Y i<0 := by simp [S]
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
    have h := ((hS i).1 hi).2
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
  have houtside (i j : ix n) (hj : j∈O\J) :
      (if c i then I (W i j≠0) else if c2 i then I (W i j=2) else 0)≤cost V r r2 c c2 j i := by
    have hR : r j=false := by cases e : r j <;> simp_all [hJ,mem_sdiff.mp hj]
    have hR2 : r2 j=false := by cases e : r2 j <;> simp_all [hn.1 j,hR]
    have h := ha i j
    have he : W i j=0 ∨ W i j=1 ∨ W i j=2 := by omega
    rcases he with e|e|e <;> cases hc : c i <;> cases hc2 : c2 i <;> simp [cost,one,tw,V,I,e,hc,hc2,hR,hR2]
  have htwo_cost (i : ix n) (hi : i∈U) (hc : c i=true ∨ c2 i=true) :
      6-(J.card:ℤ)≤∑ j,cost V r r2 c c2 j i := by
    have he (j : ix n) (hj : j∈O\J) : I (W i j=2)≤cost V r r2 c c2 j i := by
      have hh := houtside i j hj
      rcases hc with h|h
      · simp [h] at hh
        have hI : I (W i j=2)≤I (W i j≠0) := by by_cases hz : W i j=2 <;> simp [I,hz]; split <;> omega
        exact hI.trans hh
      · cases hc' : c i
        · simpa [hc',h] using hh
        · simp [hc'] at hh
          have hI : I (W i j=2)≤I (W i j≠0) := by by_cases hz : W i j=2 <;> simp [I,hz]; split <;> omega
          exact hI.trans hh
    have hh := sum_le_sum (s:=O\J) (fun j hj=>he j hj)
    have ht := sum_le_sum_of_subset_of_nonneg (subset_univ (O\J)) (fun j _ _=>cost_nn V r r2 c c2 j i)
    have hsum : (∑ j∈O\J,I (W i j=2))+(∑ j∈J,I (W i j=2))=∑ j∈O,I (W i j=2) :=
      sum_sdiff hJO
    have hj : (∑ j∈J,I (W i j=2))≤(J.card:ℤ) := by
      simpa using sum_le_sum (s:=J) (fun j _=>(ind_bounds (W i j=2)).2)
    have h5 := heligible i hi
    omega
  have hcost_full (i : ix n) (hi : i∈M) (hc : c i=true) (hJ0 : J=∅) :
      3≤∑ j,cost V r r2 c c2 j i := by
    have he (j : ix n) (hj : j∈O\J) : I (W i j≠0)≤cost V r r2 c c2 j i := by
      simpa [hc] using houtside i j hj
    have hh := sum_le_sum (s:=O\J) (fun j hj=>he j hj)
    have ht := sum_le_sum_of_subset_of_nonneg (subset_univ (O\J)) (fun j _ _=>cost_nn V r r2 c c2 j i)
    rw [hJ0,sdiff_empty] at hh ht
    have hs := hsupport i hi
    omega
  have hJpos : 0<J.card := by
    by_contra! hJ'
    have hJ0 : J=∅ := card_eq_zero.mp (by omega)
    have hYnn (i : ix n) : 0≤Y i := by
      by_cases hi : i∈M
      · have hb := sum_nonneg (s:=univ) (fun j _=>cost_nn V r r2 c c2 j i)
        have hs := hsig i
        have hd := (hδ i).2
        have hd' := (ind_bounds (i∈E)).2
        by_cases hui : i∈U
        · have hdu := hδU i hui
          have hne : i∉E := fun he=>disjoint_left.mp hEU hui he
          have hz : i∉Z := fun hz=>disjoint_left.mp hUZ hui hz
          have hb' : (J.card:ℤ)=0 := by simp [hJ0]
          cases hc : c i <;> cases hc2 : c2 i
          · simpa [Y,hc,hc2] using hb
          · have hh := htwo_cost i hui (Or.inr hc2)
            simp [Y,eta,hi,hc,hc2,I,hui,hz,hne,hdu] at hs ⊢
            omega
          · have hh := htwo_cost i hui (Or.inl hc)
            simp [Y,eta,hi,hc,hc2,I,hui]
            omega
          · have hh := htwo_cost i hui (Or.inl hc)
            simp [Y,eta,hi,hc,hc2,I,hui]
            omega
        · cases hc : c i <;> cases hc2 : c2 i
          · simpa [Y,hc,hc2] using hb
          · by_cases hz : i∈Z
            · have he (j : ix n) (hj : j∈O) : I (W i j=2)≤cost V r r2 c c2 j i := by
                have hj' : j∈O\J := by simp [hJ0,hj]
                simpa [hc,hc2] using houtside i j hj'
              have hs1 := sum_le_sum (s:=O) (fun j hj=>he j hj)
              have hs2 := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>cost_nn V r r2 c c2 j i)
              have hs3 := hzeroTwo i hz
              simp [Y,hc,hc2]
              omega
            · have hs' : 0≤sig i := by simpa [I,hui,hz] using hs
              simp [Y,hc,hc2]
              omega
          · have hh := hcost_full i hi hc hJ0
            simp [Y,eta,hi,hc,hc2,I,hui]
            omega
          · have hh := hcost_full i hi hc hJ0
            simp [Y,eta,hi,hc,hc2,I,hui]
            omega
      · rw [hY0 i hi]
    have hsum := sum_nonneg (s:=univ) (fun i _=>hYnn i)
    rw [hJ0] at hjs
    simp at hjs
    omega
  have hYbound (k : ℤ) (hk : 0≤k)
      (hrepair : ∀ i∈U,c i=true ∨ c2 i=true → 5-k≤∑ j,cost V r r2 c c2 j i)
      (i : ix n) : -2*I (i∈S)-I (i∈S∧i∈E)-k*I (i∈U)-I (i∈Z)≤Y i := by
    have hb := sum_nonneg (s:=univ) (fun j _=>cost_nn V r r2 c c2 j i)
    have hs := hsig i
    have hZb := ind_bounds (i∈Z)
    have hd := (hδ i).2
    by_cases hui : i∈U
    · have hdu := hδU i hui
      have hne : i∉E := fun he=>disjoint_left.mp hEU hui he
      have hM := hU hui
      have hz : i∉Z := fun hz=>disjoint_left.mp hUZ hui hz
      have hs' : -5≤sig i := by simpa [I,hui,hz,hne,hdu] using hs
      have hI := ind_bounds (i∈S)
      cases hc:c i <;> cases hc2:c2 i
      · simp [Y,hc,hc2,I,hui,hz,hne,hdu]
        split <;> omega
      · have h := hrepair i hui (Or.inr hc2)
        simp [Y,hc,hc2,I,hui,hz,hne,hdu]
        split <;> omega
      · have h := hrepair i hui (Or.inl hc)
        simp [Y,eta,hM,hc,hc2,I,hui,hz,hne,hdu]
        split <;> omega
      · have h := hrepair i hui (Or.inl hc)
        simp [Y,eta,hM,hc,hc2,I,hui,hz,hne,hdu]
        split <;> omega
    · have hs' : -I (i∈Z)≤sig i := by simpa [I,hui] using hs
      by_cases hi : i∈S
      · have hM := hSM hi
        have hc := ((hS i).1 hi).1
        by_cases he:i∈E <;> simp [I,he] at hd <;> simp [Y,eta,hM,hc,I,hi,hui,he] <;> split <;> omega
      · have hno : ¬(c i=true ∧ Y i<0) := fun h=>hi ((hS i).mpr h)
        by_cases hc : c i=true
        · have hy : 0≤Y i := by
            by_contra! hneg
            exact hno ⟨hc,hneg⟩
          simp [I,hi,hui]
          split <;> omega
        · have hc' : c i=false := by cases he : c i <;> simp_all
          cases hc2:c2 i <;> simp [Y,hc',hc2,I,hi,hui] <;> by_cases hz:i∈Z <;> simp [I,hz] at hs' ⊢ <;> omega
  have hsumBound (k : ℤ) (hk : 0≤k)
      (hrepair : ∀ i∈U,c i=true ∨ c2 i=true → 5-k≤∑ j,cost V r r2 c c2 j i) :
      (h+1)*(J.card:ℤ)<2*(S.card:ℤ)+k*(U.card:ℤ)+(Z.card:ℤ)+∑ i,I (i∈S∧i∈E) := by
    have hs := sum_le_sum (s:=univ) (fun i _=>hYbound k hk hrepair i)
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,MyersonSupportZeroBoost.sum_indicator,MyersonSupportZeroBoost.sum_indicator,MyersonSupportZeroBoost.sum_indicator] at hs
    omega
  have hlarge := hsumBound 5 (by omega) (by intro i _ _; have hs := sum_nonneg (s:=univ) (fun j _=>cost_nn V r r2 c c2 j i); omega)
  have hp : 0<S.card := by
    by_contra! hS0
    have hp0 : S.card=0 := by omega
    have h1 : (S.card:ℤ)=0 := by exact_mod_cast hp0
    have hSe : S=∅ := card_eq_zero.mp hp0
    have he0 : (∑ i,I (i∈S∧i∈E))=0 := by simp [I,hSe]
    rw [he0] at hlarge
    by_cases hj1 : J.card=1
    · have hs := hsumBound 0 (by omega) (by intro i hi hc; have he := htwo_cost i hi hc; rw [hj1] at he; norm_num at he ⊢; exact he)
      rw [hj1,he0] at hs
      norm_num at hs
      omega
    · by_cases hj2 : J.card=2
      · have hs := hsumBound 1 (by omega) (by intro i hi hc; have he := htwo_cost i hi hc; rw [hj2] at he; norm_num at he ⊢; exact he)
        rw [hj2,he0] at hs
        norm_num at hs
        omega
      · have hj3 : 3≤(J.card:ℤ) := by omega
        have hh' := mul_le_mul_of_nonneg_left hj3 (show 0≤h+1 by omega)
        omega
  have hEc : (∑ i,I (i∈S∧i∈E))≤(E.card:ℤ) := by
    rw [←MyersonSupportZeroBoost.sum_indicator E]
    apply sum_le_sum
    intro i _
    by_cases hi:i∈S <;> simp [I,hi] <;> split <;> omega
  refine ⟨J,S,hJO,hSM,hJpos,hp,by omega,?_⟩
  intro i hi
  have hiM := hSM hi
  have hY := ((hS i).1 hi).2
  have hc := ((hS i).1 hi).1
  have hc2 : c2 i=true := hn.2 i hc
  have hcost : (∑ j,cost V r r2 c c2 j i)<2+3*I (i∈U)+δ i := by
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
  have hd := (hδ i).2
  omega

end MyersonSupportNoSurplusLowerGroups
#print axioms MyersonSupportNoSurplusLowerGroups.lower_group_weighted
