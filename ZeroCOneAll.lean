module
public import ZeroCAll
public import ZeroCOneUpper
public import ZeroCOneLower
public import LowerGroupsGeneral
namespace MyersonSupportZeroCOneAll
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportConcreteReserve MyersonSupportIntervalFactor MyersonSupportUniformCompletion MyersonSupportACutCompletion MyersonSupportANegativeCuts MyersonSupportDenseGroups MyersonSupportLowerGroups MyersonSupportZeroCReserve MyersonSupportZeroCGeometry MyersonSupportZeroCUpper MyersonSupportZeroCLower MyersonSupportZeroCOneCuts MyersonSupportZeroCOneFailure MyersonSupportZeroCOneAdmission MyersonSupportLowerGroupsGeneral
variable {n : ℕ}

-- All local arithmetic and both opposite-sign cut families, in the
-- actual matrix, rather than a conditional abstract profile.
public theorem zeroC_one_all (A : ix n → ix n → ℤ) (R C : Finset (ix n)) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m)
    (ha : Residues A) (hm : Margins A 1)
    (hf : C.card=1) (hh : 5≤(R.card:ℤ))
    (hr : 4≤(n:ℤ)-(R.card:ℤ))
    (hrep : ∀ i∈R,∀ j,A i j=if j∈C then 2 else 1)
    (hzero : ∀ i∉R,∀ j∈C,A i j=0) :
    Within A (4*m) := by
  classical
  have hfc : (C.card:ℤ)=1 := by exact_mod_cast hf
  obtain ⟨j0,hj0⟩ := card_pos.mp (by omega : 0<C.card)
  have hsum : (∑ i,A i j0)=2*(R.card:ℤ) := by
    have he (i : ix n) : A i j0=2*I (i∈R) := by
      by_cases hi : i∈R <;> simp [hrep,hzero,hi,hj0,I]
    simp_rw [he,←mul_sum,MyersonSupportZeroBoost.sum_indicator]
  have hmodR := hm.2 j0
  rw [hsum] at hmodR
  have hhmod : (R.card:ℤ)%3=2 := by omega
  obtain ⟨V,data⟩ := reserve_choose A R C ha hh hhmod hf (by omega) (by omega) hr hrep hzero
  by_cases hcut : MyersonSupportZeroCGeneral.CutOK A R C V ∧ MyersonSupportZeroCGeneral.MandatoryOK A R C V
  · apply MyersonSupportZeroCGeneral.zeroC_general_positive A R C V m hn hm4 ha hm (by omega) (by omega) hr ?_ hcut.1 hcut.2 hrep hzero
    intro j hj
    have he := mem_filter.mp (data.special hj)
    exact ⟨(mem_sdiff.mp he.1).2,he.2⟩
  have hfail : ¬MyersonSupportZeroCGeneral.CutOK A R C V ∨ ¬MyersonSupportZeroCGeneral.MandatoryOK A R C V := by
    tauto
  obtain ⟨T,hT,hbad⟩ := bad_exists A R C V data hfail
  obtain ⟨hq,hr7,hv,hbound,hd,hKq⟩ := bad_admission A R C V T data hT hbad
  obtain ⟨U,hUT,hUK,hU⟩ := MyersonSupportZeroCOneAdmission.repair_supply A R C V T data hT hbad
  let h : ℤ := R.card
  let f : ℤ := C.card
  let r : ℤ := (n:ℤ)-h
  let K : ℤ := U.card
  let M := univ\R
  let O := outsideCols C
  let W := MyersonSupportACutCompletion.outside A R C
  let v (j : ix n) : ℤ := if j∈C then 2 else 1
  let P : ℕ := 2*m-1
  let Q : ℕ := 2*m+1
  let ur (i : ix n) := I (i∈U)
  have hP : (P:ℤ)=2*(m:ℤ)-1 := by dsimp [P]; rw [Nat.cast_sub (by omega : 1≤2*m)]; push_cast; ring
  have hPQ : (P:ℤ)-(Q:ℤ)= -2 := by rw [hP]; simp [Q]; ring
  have hmod : ((P:ℤ)-(Q:ℤ))%3=1 := by omega
  have hR : 0<R.card := by omega
  obtain ⟨i0,hi0⟩ := card_pos.mp hR
  let uc (j : ix n) : ℤ := if j=j0 then K else 0
  let rho (i : ix n) : ℤ := if i∈M then 2+3*ur i else 0
  let sig (i : ix n) : ℤ := if i∈M then 2*rz A i-1-6*ur i else 0
  let eta (j : ix n) : ℤ := if j∈O then 2*h-2 else 0
  let zeta (j : ix n) : ℤ := if j∈O then 2*markedZeros W M j-1 else 0
  have hmem (i : ix n) : i∈M ↔ i∉R := by simp [M]
  have hmemO (j : ix n) : j∈O ↔ j∉C := by simp [O,outsideCols]
  have hUmark (i : ix n) (hi : i∈U) : i∈M := (hmem i).mpr (hT i (hUT hi))
  have hW (i j : ix n) (hi : i∈M) (hj : j∈O) : W i j=A i j := by simp [W,MyersonSupportACutCompletion.outside,(hmem i).mp hi,(hmemO j).mp hj]
  have hmask (i j : ix n) (he : i∉M ∨ j∉O) : W i j=0 := by
    rcases he with hi|hj
    · have hir : i∈R := by simpa [M] using hi
      simp [W,MyersonSupportACutCompletion.outside,hir]
    · have hjc : j∈C := by simpa [O,outsideCols] using hj
      simp [W,MyersonSupportACutCompletion.outside,hjc]
  have haW (i j : ix n) : 0≤W i j ∧ W i j≤2 := by unfold W MyersonSupportACutCompletion.outside; split <;> simp [ha i j]
  have hCtarget (j : ix n) (hj : j∈C) : 3*target (fun i=>A i j) P Q=h-2 := by
    have hs (i : ix n) : mass (A i j)=I (i∈R) := by
      by_cases hi : i∈R <;> simp [hrep,hzero,hi,hj,mass,I]
    have ht := target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)
    rw [add_sub_assoc,hPQ] at ht
    simp_rw [hs,MyersonSupportZeroBoost.sum_indicator] at ht
    exact ht
  have hhm : h%3=2 := by have ht:=hCtarget j0 hj0; omega
  have hvword : A i0=v := funext (hrep i0 hi0)
  have hvsum : (∑ j,v j)=(n:ℤ)+f := by
    have he (j : ix n) : v j=1+I (j∈C) := by by_cases hj : j∈C <;> simp [v,I,hj]
    simp_rw [he,sum_add_distrib,MyersonSupportZeroBoost.sum_indicator]
    simp [f]
  have hvmod := hm.1 i0
  rw [hvword,hvsum] at hvmod
  have hf1 : f=1 := hfc
  have hK : 3*K=h-2*f := by change K=(h-2)/3 at hUK; omega
  have hK0 : 0≤K := by dsimp [K]; positivity
  have hqle : (T.card:ℤ)≤r := by
    have hc := card_le_card (show T⊆M from fun i hi=>(hmem i).mpr (hT i hi))
    have hcard : (M.card:ℤ)=r := by
      unfold M
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
      have hRle : R.card≤n := by simpa using card_le_univ R
      rw [Nat.cast_sub hRle]
    omega
  have hKbound : 3*K≤2*r+1 := by omega
  have hKbound' : 3*K≤h-2 := by omega
  have huv : (∑ i,ur i)=∑ j,uc j := by
    simp [ur,uc,MyersonSupportZeroBoost.sum_indicator,K]
  have hu0 (i : ix n) : 0≤ur i ∧ ur i≤1 := ind_bounds _
  have huc0 (j : ix n) : 0≤uc j ∧ uc j≤K := by by_cases hj : j=j0 <;> simp [uc,hj,hK0]
  have hucO (j : ix n) (hj : j∈O) : uc j=0 := by
    have hne : j≠j0 := fun he=> (hmemO j).mp hj (he ▸ hj0)
    simp [uc,hne]
  have hCcap (j : ix n) (hj : j∈C) :
      0≤3*deg (fun i=>A i j) P Q (uc j) 0 ∧
      3*deg (fun i=>A i j) P Q (uc j) 0≤3*h ∧
      3*deg (fun i=>A i j) P Q (uc j) 0≤3*cap (fun i=>A i j) P Q (uc j) 0 := by
    have ht:=hCtarget j hj
    have hu:=huc0 j
    unfold deg cap
    omega
  have hmassv : (∑ j,mass (v j))=2*(n:ℤ)-f := by
    have he (j : ix n) : mass (v j)=2-I (j∈C) := by by_cases hj : j∈C <;> simp [v,I,hj,mass]
    simp_rw [he,sum_sub_distrib,MyersonSupportZeroBoost.sum_indicator]
    simp [f,mul_comm]
  have hvtarget : 3*target v P Q=2*(n:ℤ)-f-2 := by
    have ht:=target_exact v P Q (fun j=>by unfold v; split <;> omega) (by rw [←hvword]; exact (hm.1 i0).trans hmod.symm)
    rw [hmassv,add_sub_assoc,hPQ] at ht
    exact ht
  have hblock : (∑ j∈C,3*deg (fun i=>A i j) P Q (uc j) 0)≤3*h*((P:ℤ)-target v P Q) := by
    have he (j : ix n) (hj : j∈C) : 3*deg (fun i=>A i j) P Q (uc j) 0=h-2-3*uc j := by
      have ht := hCtarget j hj
      unfold deg
      omega
    rw [sum_congr rfl he,sum_sub_distrib,←mul_sum]
    have hucsum : (∑ j∈C,uc j)=K := by simp [uc,hj0]
    rw [hucsum]
    simp only [sum_const,nsmul_eq_mul]
    change f*(h-2)-3*K≤3*h*((P:ℤ)-target v P Q)
    nlinarith
  have hrowmass (i : ix n) (hi : i∈M) : Rmass W i=∑ j,mass (A i j) := by
    unfold Rmass
    apply sum_congr rfl
    intro j _
    have he : W i j=A i j := by by_cases hj : j∈C <;> simp [W,MyersonSupportACutCompletion.outside,(hmem i).mp hi,hj,hzero]
    have haij:=ha i j
    have hc : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
    rcases hc with e|e|e <;> simp [he,e,one,tw,I,mass]
  have hrowtwo (i : ix n) (hi : i∈M) : Rtwo W i=cnt (A i) 2 := by
    unfold Rtwo cnt
    apply sum_congr rfl
    intro j _
    by_cases hj : j∈C <;> simp [W,MyersonSupportACutCompletion.outside,(hmem i).mp hi,hj,hzero,tw,I]
  have hcolmass (j : ix n) (hj : j∈O) : (∑ i,mass (A i j))=Cmass W j+2*h := by
    have he (i : ix n) : mass (A i j)=2*one W i j+tw W i j+2*I (i∈R) := by
      by_cases hi : i∈R
      · simp [W,MyersonSupportACutCompletion.outside,hi,hrep i hi j,(hmemO j).mp hj,one,tw,mass,I]
      · have hc : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have hh:=ha i j; omega
        rcases hc with e|e|e <;> simp [W,MyersonSupportACutCompletion.outside,hi,(hmemO j).mp hj,one,tw,mass,I,e]
    simp_rw [he,sum_add_distrib,←mul_sum,MyersonSupportZeroBoost.sum_indicator]
    unfold Cmass
    rw [sum_add_distrib,←mul_sum]
  have hcoltwo (j : ix n) (hj : j∈O) : Ctwo W j=cnt (fun i=>A i j) 2 := by
    unfold Ctwo cnt
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈R <;> simp [W,MyersonSupportACutCompletion.outside,hi,(hmemO j).mp hj,hrep,tw,I]
  have hcolzero (j : ix n) (hj : j∈O) : markedZeros W M j=cz A j := by
    unfold markedZeros cz
    calc
      (∑ i∈M,I (W i j=0)) = ∑ i∈M,I (A i j=0) := sum_congr rfl (fun i hi=>by rw [hW i j hi hj])
      _ = ∑ i,I (A i j=0) := by
        apply sum_subset (subset_univ M)
        intro i _ hi
        have hir : i∈R := by simpa [M] using hi
        simp [I,hrep i hir j,(hmemO j).mp hj]
  have hzeros (i : ix n) (hi : i∈M) : f≤rz A i := by
    have he (j : ix n) : I (j∈C)≤I (A i j=0) := by
      by_cases hj : j∈C
      · simp [I,hj,hzero i ((hmem i).mp hi) j hj]
      · simpa [I,hj] using (ind_bounds (A i j=0)).1
    have hs:=sum_le_sum (s:=univ) (fun j _=>he j)
    rw [MyersonSupportZeroBoost.sum_indicator] at hs
    exact hs
  have hsig (i : ix n) : -5*ur i≤sig i := by
    by_cases hi : i∈M
    · have hz:=hzeros i hi
      have hu:=hu0 i
      simp only [sig,hi,ite_true]
      omega
    · have hnot : i∉U := fun hu=>hi (hUmark i hu)
      simp [sig,hi,ur,I,hnot]
  have heligible (i : ix n) (hi : i∈U) : 5≤∑ j∈O,I (W i j=2) := by
    have he : (∑ j∈O,I (W i j=2))=∑ j∈O,I (A i j=2) := by
      apply sum_congr rfl
      intro j hj
      rw [hW i j (hUmark i hi) hj]
    rw [he]
    exact hU i hi
  have htw5 (i : ix n) (hi : i∈U) : 5≤Rtwo W i := by
    have he := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>(ind_bounds (W i j=2)).1)
    exact (heligible i hi).trans he
  have hsupport (i : ix n) (hi : i∈M) : 2≤∑ j∈O,I (W i j≠0) := by
    let D:=denseCols A C
    have hDO : D⊆O := filter_subset _ _
    have hD (j : ix n) (hj : j∈D) : I (W i j≠0)=1 := by
      rw [hW i j hi (hDO hj)]
      simp [I,dense_nonzero A C j hj i]
    have he : (∑ j∈D,I (W i j≠0))=(D.card:ℤ) := by
      rw [sum_congr rfl hD]
      simp
    have hs := sum_le_sum_of_subset_of_nonneg hDO (fun j _ _=>(ind_bounds (W i j≠0)).1)
    rw [he] at hs
    have hd' : 3≤(D.card:ℤ) := by exact_mod_cast hd
    omega
  have hrmass (i : ix n) (hi : i∈M) : rho i≤Rmass W i := by
    have h1 (j : ix n) : I (W i j≠0)≤2*one W i j+tw W i j := by
      have he:=haW i j
      have hc : W i j=0 ∨ W i j=1 ∨ W i j=2 := by omega
      rcases hc with e|e|e <;> simp [I,e,one,tw]
    have h2 := sum_le_sum (s:=univ) (fun j _=>h1 j)
    have h3 := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>(ind_bounds (W i j≠0)).1)
    have h4 := hsupport i hi
    have h5 (j : ix n) : tw W i j≤2*one W i j+tw W i j := by
      have := ind_bounds (W i j=1)
      unfold one
      omega
    have h6 := sum_le_sum (s:=univ) (fun j _=>h5 j)
    change Rtwo W i≤Rmass W i at h6
    change (∑ j,I (W i j≠0))≤Rmass W i at h2
    by_cases hui : i∈U
    · have ht := htw5 i hui
      simp [rho,hi,ur,I,hui]
      omega
    · simp [rho,hi,ur,I,hui]
      omega
  have hrowD (i : ix n) : MyersonSupportACutCompletion.demand A (fun _ _=>0) R P Q ur (fun _=>0) i=Rmass W i-rho i := by
    by_cases hi : i∈M
    · have ht:=target_exact (A i) P Q (ha i) ((hm.1 i).trans hmod.symm)
      rw [←hrowmass i hi,add_sub_assoc,hPQ] at ht
      simp [MyersonSupportACutCompletion.demand,deg,(hmem i).mp hi,rho,hi]
      omega
    · have hir : i∈R := by simpa [M] using hi
      simp [MyersonSupportACutCompletion.demand,hir,rho,hi,Rmass,one,tw,I,hmask i _ (Or.inl hi)]
  have hrowB (i : ix n) : rowCap A (fun _ _=>0) R P Q ur (fun _=>0) i=Rtwo W i+sig i := by
    by_cases hi : i∈M
    · have ht:=target_exact (A i) P Q (ha i) ((hm.1 i).trans hmod.symm)
      have hc := mass_counts (A i) (ha i)
      have hcs := cnt_sum (A i) (ha i)
      rw [hc.1,add_sub_assoc,hPQ] at ht
      rw [hrowtwo i hi]
      simp [rowCap,cap,(hmem i).mp hi,sig,hi,two]
      change _ = cnt (A i) 2 + (2*cnt (A i) 0-1-6*ur i)
      omega
    · have hir : i∈R := by simpa [M] using hi
      simp [rowCap,hir,sig,hi,Rtwo,tw,I,hmask i _ (Or.inl hi)]
  have hcolD (j : ix n) : colDemand A C P Q uc (fun _=>0) j=Cmass W j+eta j := by
    by_cases hj : j∈O
    · have ht:=target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)
      rw [hcolmass j hj,add_sub_assoc,hPQ] at ht
      simp [colDemand,deg,(hmemO j).mp hj,eta,hj,hucO j hj]
      omega
    · have hjc : j∈C := by simpa [O,outsideCols] using hj
      simp [colDemand,hjc,eta,hj,Cmass,one,tw,I,hmask _ j (Or.inr hj)]
  have hcolB (j : ix n) : colCap A C P Q uc (fun _=>0) j=Ctwo W j+zeta j := by
    by_cases hj : j∈O
    · have ht:=target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)
      have hc:=mass_counts (fun i=>A i j) (fun i=>ha i j)
      have hcs:=cnt_sum (fun i=>A i j) (fun i=>ha i j)
      rw [hc.1,add_sub_assoc,hPQ] at ht
      rw [hcoltwo j hj]
      simp [colCap,cap,(hmemO j).mp hj,zeta,hj,hucO j hj,hcolzero j hj]
      change _ = cnt (fun i=>A i j) 2+(2*cnt (fun i=>A i j) 0-1)
      omega
    · have hjc : j∈C := by simpa [O,outsideCols] using hj
      simp [colCap,hjc,zeta,hj,Ctwo,tw,I,hmask _ j (Or.inr hj)]
  have hcolL (j : ix n) : colLower A R C P Q uc (fun _=>0) j=max 0 (Cmass W j-(if j∈O then h+2 else 0)) := by
    unfold colLower
    rw [hcolD]
    by_cases hj : j∈O
    · simp [eta,hj]; congr 1 <;> dsimp [h] <;> ring
    · simp [eta,hj,Cmass,one,tw,I,hmask _ j (Or.inr hj)]
  have hDense (j : ix n) (hj : j∈O) : Dense W M j ↔ cz A j=0 := by
    rw [←hcolzero j hj]
    constructor
    · intro hd
      unfold markedZeros
      apply sum_eq_zero
      intro i hi
      rcases hd i hi with e|e <;> simp [I,e]
    · intro hz i hi
      have he := single_le_sum (f:=fun i=>I (W i j=0)) (fun i _=>(ind_bounds _).1) hi
      change I (W i j=0)≤markedZeros W M j at he
      have hnz : W i j≠0 := by intro hh; simp [hh,I,hz] at he
      have ha:=haW i j
      omega
  have hDenseMod (j : ix n) (hj : j∈O) (hd : Dense W M j) :
      (∑ i∈M,I (W i j=2))%3=1 := by
    have h2 := hcoltwo j hj
    have hc := mass_counts (fun i=>A i j) (fun i=>ha i j)
    have hs := cnt_sum (fun i=>A i j) (fun i=>ha i j)
    have hz : cnt (fun i=>A i j) 0=0 := (hDense j hj).mp hd
    have ht:=hm.2 j
    rw [hc.2] at ht
    have he : (∑ i∈M,I (W i j=2))=Ctwo W j := by
      unfold Ctwo tw
      apply sum_subset (subset_univ M)
      intro i _ hi
      simp [I,hmask i j (Or.inl hi)]
    rw [he,h2]
    omega
  have hdnn (i : ix n) : 0≤MyersonSupportACutCompletion.demand A (fun _ _=>0) R P Q ur (fun _=>0) i := by
    rw [hrowD]
    by_cases hi:i∈M
    · have := hrmass i hi; omega
    · simp [Rmass,rho,hi,one,tw,I,hmask i _ (Or.inl hi)]
  have hbnn (i : ix n) : 0≤rowCap A (fun _ _=>0) R P Q ur (fun _=>0) i := by
    rw [hrowB]
    have hs:=hsig i
    have ht:0≤Rtwo W i := sum_nonneg (fun j _=>(ind_bounds _).1)
    by_cases hui : i∈U
    · have h5 := htw5 i hui
      simp [ur,I,hui] at hs
      omega
    · simp [ur,I,hui] at hs
      omega
  have hcnn (j : ix n) : 0≤colCap A C P Q uc (fun _=>0) j := by
    rw [hcolB]
    have ht:0≤Ctwo W j := sum_nonneg (fun i _=>(ind_bounds _).1)
    by_cases hj:j∈O
    · simp only [zeta,hj,ite_true]
      have hz:=cz_nn A j
      rw [hcolzero j hj]
      by_cases h0:cz A j=0
      · have hmod:=hDenseMod j hj ((hDense j hj).mpr h0)
        have he : (∑ i∈M,I (W i j=2))=Ctwo W j := by
          unfold Ctwo tw
          apply sum_subset (subset_univ M)
          intro i _ hi
          simp [I,hmask i j (Or.inl hi)]
        rw [he] at hmod
        omega
      · omega
    · simp [zeta,hj,ht]
  have hDnn (j : ix n) : 0≤colDemand A C P Q uc (fun _=>0) j := by
    rw [hcolD]
    have ht : 0≤Cmass W j := by
      unfold Cmass
      apply sum_nonneg
      intro i _
      have h1:=ind_bounds (W i j=1); have h2:=ind_bounds (W i j=2)
      unfold one tw
      omega
    unfold eta
    split <;> omega
  refine ⟨P,Q,by dsimp [P,Q]; omega,?_⟩
  apply signed_of_normalized_cuts A (fun _ _=>0) R C v P Q ur uc (fun _=>0) (fun _=>0) ha hm hmod hR (fun j=>rfl) (fun i hi=>funext (hrep i hi))
    (fun i=>⟨(hu0 i).1,(huc0 i).1,le_rfl,le_rfl⟩) huv (by simp) ?_ (by simp) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hnot : i∉U := fun hu=>(hmem i).mp (hUmark i hu) hi
    simp [ur,I,hnot]
  · intro j hj
    simpa [two,h] using hCcap j hj
  · simpa [h] using hblock
  · intro e
    rcases e with ⟨a,i⟩|⟨⟨i,j⟩|u⟩
    · have h0:=hdnn i; have h1:=hbnn i; have h2:=hcnn i; have h3:=hDnn i
      have h4 : 0≤colLower A R C P Q uc (fun _=>0) i ∧ colLower A R C P Q uc (fun _=>0) i≤colDemand A C P Q uc (fun _=>0) i := by
        unfold colLower; omega
      have he : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases he with e|e|e|e <;> simp [lo,hi,e,h0,h1,h2,h3,h4.1,h4.2]
    · have hh:=ind_bounds (W i j≠0)
      change 0≤(0:ℤ) ∧ 0≤3*I (W i j≠0)
      omega
    · simp [lo,hi,sum_nonneg (fun i _=>hdnn i)]
  · intro a a2 b b2 hnrm
    by_contra! hneg
    rw [funext hrowD,funext hrowB,funext hcolB,funext hcolD] at hneg
    have heta (j : ix n) : if j∈O then 1≤eta j else eta j=0 := by by_cases hj:j∈O <;> simp [eta,hj] <;> omega
    have hrr (i : ix n) (hi : i∈M) : 2≤rho i := by have :=hu0 i; simp [rho,hi]; omega
    have hrc (i : ix n) : 0≤rowCharge rho sig a a2 i := by
      have hs:=hsig i
      have hr : 0≤rho i := by have :=hu0 i; unfold rho; split <;> omega
      have hrs : 0≤rho i+sig i := by
        by_cases hi : i∈M
        · have hz := hzeros i hi
          have hu := hu0 i
          simp [rho,sig,hi]
          omega
        · simp [rho,sig,hi]
      cases ha : a i <;> cases ha2 : a2 i <;> simp [rowCharge,ha,ha2] <;> omega
    obtain ⟨hBO,hPO,hdis,ht,hmult,hw,hother⟩ := dense_group W M O rho sig eta a a2 b b2 haW hmask heta hrr hrc hDenseMod hnrm hneg
    apply MyersonSupportZeroCOneUpper.no_dense_obstruction A R C V T _ _ _ data hT hbad hBO hPO hdis ht hmult ?_ ?_
    · intro j hj
      have hjO:=hBO hj
      refine ⟨(hDense j hjO).mp (fun i hi=>by rw [hw j hj i hi]; split <;> simp),?_⟩
      intro i hi
      have hiM: i∈M := (hmem i).mpr (hT i hi)
      rw [←hW i j hiM hjO]
      exact hw j hj i hiM
    · intro j hj hz
      exact hother j hj ((hDense j hj).mpr hz)
  · intro a a2 b b2 hnrm
    apply upper_all_of_positive_normal _ _ _ _ _ _ (fun j i=>by change 0≤3*I (W i j≠0); have :=ind_bounds (W i j≠0); omega) hcnn ?_ a a2 b b2 hnrm
    intro aa aa2 bb bb2 hnorm hpos
    by_contra! hneg
    rw [funext hcolL,funext hcolB,funext hrowB,funext hrowD] at hneg
    rw [funext hcolL] at hpos
    obtain ⟨J,S,hJO,hSM,hj,hs,hsmall,_,hsupp⟩ := lower_group_general W M O U h sig aa aa2 bb bb2 (by omega) haW hmask hsig hUmark hKbound' heligible hsupport (fun i hi=>by simp [sig,hi]) hnorm hpos hneg
    apply MyersonSupportZeroCOneLower.no_lower_obstruction A R C V T J S U data hT hbad hJO (fun i hi=>(hmem i).mp (hSM hi)) hj hs hUK hsmall
    intro i hi
    have he : (∑ j∈O\J,I (A i j≠0))=∑ j∈O\J,I (W i j≠0) := by
      apply sum_congr rfl
      intro j hj
      rw [hW i j (hSM hi) (mem_sdiff.mp hj).1]
    rw [he]
    exact hsupp i hi

end MyersonSupportZeroCOneAll
#print axioms MyersonSupportZeroCOneAll.zeroC_one_all
