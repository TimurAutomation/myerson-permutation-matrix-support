module
public import BackwardF1Lower
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportConcreteReserve MyersonSupportIntervalFactor MyersonSupportUniformCompletion MyersonSupportACutCompletion MyersonSupportANegativeCuts MyersonSupportDenseGroups MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry MyersonSupportBackwardRowPlan MyersonSupportZeroCUpper MyersonSupportGlobalFrontier MyersonSupportBackwardSlots
variable {n : ℕ}

-- Recover the original signed permutation representation, using BOTH
-- negative cuts of the actual matrix on the SAME failed positive cut.
set_option maxHeartbeats 0 in
public theorem f1_large_cut (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf1 : cnt c 2=1) (hz:¬ZeroC A r c) (j0:ix n) (hC:Cset c={j0})
    (K0 : Finset (ix n)) (x y t d l L : ix n→ℤ) (U0 V0 W0 Z0 : ix n→ix n→ℤ) (φ : ix n→ix n)
    (J T0 : Finset (ix n)) (u b0 H : ix n→ℤ) (extra:Bool)
    (D : ActualCut A (MyersonSupportNested.ordRows A r c) (univ\MyersonSupportNested.ordRows A r c) K0 c x y t d l L U0 V0 W0 Z0 φ J T0 u b0 H extra)
    (hq7 : 7≤(T0.card:ℤ)) : Within A (4*m) := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ : Finset (ix n))\R
  let C := Cset c
  let O := outsideCols C
  let X := MyersonSupportBackwardWeights.active M d
  let h : ℤ := R.card
  let rr : ℤ := M.card
  let G := fixed A M c U0 V0 W0 Z0
  let H0 := slackO A G M h
  let C0 := ∑ j,reserveC A G M c h j
  let R0 := ∑ j,(u j+reserveC A G M c h j)
  let loss := slotLoss W0
  let aC := count A M j0 1
  let bC := count A M j0 2
  let zC := count A M j0 0
  let B0 := O.filter (fun j=>cz A j=0 ∧ count A T0 j 1≤1)
  have hc := hw.2.1
  have hOeq : Oset c=O := complement c hc
  have hO : (O.card:ℤ)=h+rr-1 := by
    have hm' : (M.card:ℤ)=(n:ℤ)-h := by
      unfold M
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
    rw [←hOeq,cardO c hc,hf1]
    omega
  have hnrr : (h+rr)%3=0 := by
    have hm' : (M.card:ℤ)=(n:ℤ)-h := by
      unfold M
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
    omega
  have hjO : j0∉O := by simp [O,outsideCols,C,hC]
  have hTX : T0⊆X := D.activeSub
  have hTM : T0⊆M := fun i hi=>(mem_filter.mp (hTX hi)).1
  have hqle : (T0.card:ℤ)≤rr := by dsimp [rr]; exact_mod_cast card_le_card hTM
  have hQ (i : ix n) (hi:i∈T0) : i∉R := (mem_sdiff.mp (hTM hi)).2
  obtain ⟨hh,hab,hbudget,hcmod,hcounts,hD0bound,hC0,hCnn,hR0,hrow,hQactive,hmand,hLoss,hKzero,hls2,hls,hbc,hbc2⟩ :=
    f1_resources A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K0 x y t d l L U0 V0 W0 Z0 φ J T0 u b0 H extra D
  change 6≤h at hh
  change 0<aC+bC at hab
  change aC+2*bC≤h-5 at hbudget
  change (2*h+aC+2*bC)%3=1 at hcmod
  change aC+bC+zC=rr at hcounts
  change C0=min ((h+4-aC-2*bC)/3) ((aC+2*zC-2)/3) at hC0
  change 0≤C0 at hCnn
  rw [hOeq] at hR0 hls2 hls
  change R0=C0+∑ j∈O,u j at hR0
  change (∑ j∈O,loss j)≤2*(aC+bC) at hls2
  change (∑ j∈O,loss j)≤2*(rr-(T0.card:ℤ)) at hls
  have hRes : ReserveData A O J H0 loss u b0 H C0 extra := hOeq ▸ D.reserves
  have ha0 : 0≤aC := count_nn A M j0 1
  have hb0 : 0≤bC := count_nn A M j0 2
  have hcz0 : count A T0 j0 0≤zC := sum_le_sum_of_subset_of_nonneg hTM (fun i _ _=>(ind_bounds _).1)
  have hcz1 : count A T0 j0 1≤aC := sum_le_sum_of_subset_of_nonneg hTM (fun i _ _=>(ind_bounds _).1)
  have hg (i : ix n) (hi:i∈T0) : 4-F A c i-x i=4-I (A i j0=1)-2*I (A i j0=2) := by
    have he := hrow i (hTM hi)
    rw [he.1,he.2.2.1]
  have hsum : (∑ i∈T0,(4-F A c i-x i))=4*(T0.card:ℤ)-count A T0 j0 1-2*count A T0 j0 2 := by
    rw [sum_congr rfl hg,sum_sub_distrib,sum_sub_distrib,←mul_sum]
    simp only [sum_const,nsmul_eq_mul]
    unfold count
    ring
  have hholes (i : ix n) (hi:i∈T0) (hl:0<l i) : A i j0=0 ∧ (∑ j∈O,I (A i j=0))≤2 := by
    have he := hmand i hi hl
    have hs := sum_add_sum_compl C (fun j=>I (A i j=0))
    change (∑ j∈C,I (A i j=0))+(∑ j∈O,I (A i j=0))=rz A i at hs
    rw [show C={j0} from hC,sum_singleton,show I (A i j0=0)=1 by simp [I,he.1]] at hs
    exact ⟨he.1,by omega⟩
  let g := MyersonSupportSurplusNetwork.g A X O b0 H T0
  have hcase : ((∀ i∈T0,A i j0=0 ∧ (∑ j∈O,I (A i j=0))≤2) ∧ (∑ j∈O,count A T0 j 0)≤2*(T0.card:ℤ) ∧
       (J.card:ℤ)≤1 ∧ (∑ j∈O,g j)<4*(T0.card:ℤ) ∧ h-4<(T0.card:ℤ) ∧ 2*h-8<(B0.card:ℤ)) ∨
       ((∑ j∈O,g j)+3*(C0+∑ j∈O,u j)<4*(T0.card:ℤ)-count A T0 j0 1-2*count A T0 j0 2 ∧
        h+3<2*count A T0 j0 0 ∧ 2*h-4<(B0.card:ℤ)) := by
    rcases D.failed with ⟨hm0,hm1⟩|hg0
    · have hqz : (T0.card:ℤ)≤zC := by
        have he : count A T0 j0 0=(T0.card:ℤ) := by
          unfold count
          rw [sum_congr rfl (fun i hi=>show I (A i j0=0)=1 by simp [I,(hholes i hi (hm0 i hi)).1])]
          simp
        omega
      obtain ⟨hz0,hz1⟩ := mandatory_counts A c T0 j0 ha hm (by omega) hc hC (fun i hi=>hmand i hi (hm0 i hi))
      rw [hOeq] at hz0
      rw [hOeq] at hm1
      change (∑ j∈O,g j)<4*(T0.card:ℤ) at hm1
      have hc3 : 3≤C0 := by omega
      have hJ1 : (J.card:ℤ)≤1 := by have :=hRes.specialLimit; omega
      have h2 := mandatory_sum A O X T0 J H0 loss u b0 H C0 extra ha hRes hLoss hTX hz0 2 (Or.inl rfl) (by omega)
      have h4 := mandatory_sum A O X T0 J H0 loss u b0 H C0 extra ha hRes hLoss hTX hz0 4 (Or.inr rfl) (by omega)
      norm_num at h2 h4
      change 2*(O.card:ℤ)≤(∑ j∈O,g j)+2*(J.card:ℤ)+(∑ j∈O,loss j)+4 at h2
      change 4*(O.card:ℤ)≤(∑ j∈O,g j)+4*(J.card:ℤ)+(∑ j∈O,loss j)+2*(B0.card:ℤ)+8 at h4
      exact Or.inl ⟨fun i hi=>hholes i hi (hm0 i hi),hz0,hJ1,hm1,by omega,by omega⟩
    · rw [hOeq] at hg0
      change (∑ j∈O,g j)+3*R0<∑ i∈T0,(4-F A c i-x i) at hg0
      rw [hsum,hR0] at hg0
      obtain ⟨hg2,hg4⟩ := f1_global_sum A O X T0 J H0 loss u b0 H C0 extra ha hRes hLoss hTX hq7
      change 4*(O.card:ℤ)-2*(B0.card:ℤ)-(∑ j∈O,loss j)-(J.card:ℤ)≤_ at hg4
      change 2*(O.card:ℤ)-(∑ j∈O,loss j)≤(∑ j∈O,g j)+3*(∑ j∈O,u j) at hg2
      change 4*(O.card:ℤ)-2*(B0.card:ℤ)-(∑ j∈O,loss j)-(J.card:ℤ)≤(∑ j∈O,g j)+3*(∑ j∈O,u j) at hg4
      have hcnt := count_sum A T0 j0 ha
      have h1 := count_nn A T0 j0 1
      have h2 := count_nn A T0 j0 2
      have hJ := hRes.specialCount
      exact Or.inr ⟨hg0,by omega,by omega⟩
  have hq0 : count A T0 j0 0≤rr-aC-bC := by omega
  have hBadDense : 5≤(B0.card:ℤ) := by
    rcases hcase with he|he <;> omega
  have hzlarge : h<2*zC := by
    rcases hcase with he|he
    · have hqz : (T0.card:ℤ)≤zC := by
        have he' : count A T0 j0 0=(T0.card:ℤ) := by
          unfold count
          rw [sum_congr rfl (fun i hi=>show I (A i j0=0)=1 by simp [I,(he.1 i hi).1])]
          simp
        omega
      omega
    · omega
  obtain ⟨U,hUT,hUK,hUb⟩ := f1_repair_rows A O X T0 J H0 loss u b0 H C0 h rr aC bC zC extra ha hRes hTX hq7 hO hh hnrr ha0 hb0 hab hbudget j0 hjO hq0
    (by rcases hcase with he|he
        · exact Or.inl ⟨he.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2⟩
        · exact Or.inr ⟨he.2.1,he.2.2⟩)
  obtain ⟨Z,i0,e,hTrim⟩ := one_trim_exists A M j0 h ha hh hbudget hcmod
  let δ := oneDelta A M Z j0 i0 e
  let Fneg := oneNegC A M Z j0 i0 e
  let D0 := M.filter (fun i=>rz A i=0)
  let E := M.filter (fun i=>A i j0=1)
  let K : ℤ := U.card
  let uc (j : ix n) := ((h-aC)/3)*I (j=j0)
  let W := MyersonSupportACutCompletion.outside A R C
  let v (j : ix n) : ℤ := if j∈C then 2 else 1
  let P : ℕ := 2*m-1
  let Q : ℕ := 2*m+1
  let ur (i : ix n) := I (i∈U)
  obtain ⟨hδ,hδsum,hδtrim,hFneg,hFsum,hFtwo,_⟩ := one_trim_properties A M Z j0 i0 e h ha hTrim
  change (∀ i,-1≤δ i ∧ δ i≤I (i∈M ∧ A i j0=1) ∧ (i∉M ∨ A i j0=0→δ i=0)) at hδ
  change (D0.card:ℤ)≤aC+bC at hD0bound
  change (∀ i∈M,(∑ j,Fneg i j)=mass (A i j0)+δ i) at hFsum
  change (∀ i∈M,(∑ j,two (A i j) (Fneg i j))=I (A i j0=2)-I (i∈Z)) at hFtwo
  have hP : (P:ℤ)=2*(m:ℤ)-1 := by dsimp [P]; omega
  have hPQ : (P:ℤ)-(Q:ℤ)= -2 := by rw [hP]; simp [Q]; ring
  have hmod : ((P:ℤ)-(Q:ℤ))%3=1 := by omega
  have hR : 0<R.card := by omega
  have hrep (i : ix n) (hi:i∈R) (j : ix n) : A i j=if j∈C then 2 else 1 := by
    have he := ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
    by_cases hj:j∈C
    · have h2 := (mem_filter.mp hj).2
      simpa [word,hj,h2] using he
    · have h2 : c j≠2 := by simpa [C,Cset] using hj
      simpa [word,hj,h2] using he
  let rho (i : ix n) : ℤ := if i∈M then 2+3*ur i+δ i else 0
  let sig (i : ix n) : ℤ := if i∈M then 2*rz A i-1-6*ur i+I (i∈Z) else 0
  let eta (j : ix n) : ℤ := if j∈O then 2*h-2 else 0
  let zeta (j : ix n) : ℤ := if j∈O then 2*markedZeros W M j-1 else 0
  have hmem (i : ix n) : i∈M ↔ i∉R := by simp [M]
  have hmemO (j : ix n) : j∈O ↔ j∉C := by simp [O,outsideCols]
  have hUmark (i : ix n) (hi : i∈U) : i∈M := (hmem i).mpr (hQ i (hUT hi))
  have hW (i j : ix n) (hi : i∈M) (hj : j∈O) : W i j=A i j := by simp [W,MyersonSupportACutCompletion.outside,(hmem i).mp hi,(hmemO j).mp hj]
  have hmask (i j : ix n) (he : i∉M ∨ j∉O) : W i j=0 := by
    rcases he with hi|hj
    · have hir : i∈R := by simpa [M] using hi
      simp [W,MyersonSupportACutCompletion.outside,hir]
    · have hjc : j∈C := by simpa [O,outsideCols] using hj
      simp [W,MyersonSupportACutCompletion.outside,hjc]
  have haW (i j : ix n) : 0≤W i j ∧ W i j≤2 := by unfold W MyersonSupportACutCompletion.outside; split <;> simp [ha i j]
  have hUsub : U⊆M := fun i hi=>hUmark i hi
  have hUsparse (i : ix n) (hi:i∈U) : 1≤rz A i := by
    have hz := (hUb i hi).1
    have he := single_le_sum (f:=fun k=>I (A i k=0)) (fun k _=>(ind_bounds _).1) (mem_univ j0)
    change I (A i j0=0)≤rz A i at he
    simpa [I,hz] using he
  have hZsub : Z⊆M := fun i hi=>(hTrim.twos i hi).1
  have hD0sub : D0⊆M := filter_subset _ _
  have hUZ0 : Disjoint U D0 := by
    refine disjoint_left.mpr ?_
    intro i hi hd
    have he := hUsparse i hi
    have hz := (mem_filter.mp hd).2
    omega
  have hEc : (E.card:ℤ)=aC := by unfold E aC count; rw [MyersonSupportSurplusSlots.count_filter]
  have hEU : Disjoint U E := disjoint_left.mpr (fun i hi he=>by have hz:=(hUb i hi).1; have h1:=(mem_filter.mp he).2; omega)
  have hδU (i : ix n) (hi:i∈U) : δ i=0 := (hδ i).2.2 (Or.inr (hUb i hi).1)
  have hδE (i : ix n) : -1≤δ i ∧ δ i≤I (i∈E) := by
    exact ⟨(hδ i).1,by simpa only [E,mem_filter] using (hδ i).2.1⟩
  have hK : 3*K≤h-aC := by change K=(h-aC)/3 at hUK; omega
  have huv : (∑ i,ur i)=∑ j,uc j := by simp [ur,uc,←mul_sum,MyersonSupportZeroBoost.sum_indicator,I,hUK]
  have hu0 (i : ix n) : 0≤ur i ∧ ur i≤1 := ind_bounds _
  have huc0 (j : ix n) : 0≤uc j := by unfold uc; exact mul_nonneg (by omega) (ind_bounds _).1
  have hucO (j : ix n) (hj : j∈O) : uc j=0 := by have hj':j≠j0 := fun he=>hjO (he ▸ hj); simp [uc,I,hj']
  obtain ⟨hCcap,hblock⟩ := one_neg_column A R Z j0 i0 e m hn hm4 ha hm
    (fun i hi=>funext (fun j=>by simpa [C,hC] using hrep i hi j)) hh hbudget hzlarge hTrim
  have hCcap' : ∀ j∈C,let d := 3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,Fneg i j)
      0≤d ∧ d≤3*h ∧ (∑ i,two (A i j) (Fneg i j))+d≤3*cap (fun i=>A i j) P Q (uc j) 0 := by
    simpa only [C,hC] using hCcap
  have hblock' : (∑ j∈C,(3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,Fneg i j)))≤3*h*((P:ℤ)-target v P Q) := by
    have hv : v=(fun j=>if j=j0 then 2 else 1) := by funext j; simp [v,C,hC]
    rw [show C={j0} from hC,hv]
    exact hblock
  have hrowmass (i : ix n) (hi : i∈M) : (∑ j,mass (A i j))=Rmass W i+(∑ j,Fneg i j)-δ i := by
    have he : Rmass W i=∑ j∈O,mass (A i j) := by
      unfold Rmass
      have hh' (j : ix n) : 2*one W i j+tw W i j=if j∈O then mass (A i j) else 0 := by
        by_cases hj:j∈O
        · unfold one tw
          rw [hW i j hi hj]
          have hc : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
          rcases hc with e|e|e <;> simp [e,one,tw,I,mass,hj]
        · simp [one,tw,I,hmask i j (Or.inr hj),hj]
      simp_rw [hh']
      rw [←sum_filter]
      simp
    rw [he,hFsum i hi]
    have hs := sum_add_sum_compl C (fun j=>mass (A i j))
    change (∑ j∈C,mass (A i j))+(∑ j∈O,mass (A i j))=_ at hs
    rw [show C={j0} from hC,sum_singleton] at hs
    omega
  have hrowtwo (i : ix n) (hi : i∈M) : cnt (A i) 2=Rtwo W i+(∑ j,two (A i j) (Fneg i j))+I (i∈Z) := by
    have he : Rtwo W i=∑ j∈O,I (A i j=2) := by
      unfold Rtwo tw
      have hh' (j : ix n) : I (W i j=2)=if j∈O then I (A i j=2) else 0 := by
        by_cases hj:j∈O
        · simp [hW i j hi hj,hj]
        · simp [hmask i j (Or.inr hj),hj,I]
      simp_rw [hh']
      rw [←sum_filter]
      simp
    rw [he,hFtwo i hi]
    have hs := sum_add_sum_compl C (fun j=>I (A i j=2))
    change (∑ j∈C,I (A i j=2))+(∑ j∈O,I (A i j=2))=cnt (A i) 2 at hs
    rw [show C={j0} from hC,sum_singleton] at hs
    omega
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
  have hsupport (i : ix n) (hi:i∈M) : 5≤∑ j∈O,I (W i j≠0) := by
    let B := B0
    have hBO : B⊆O := filter_subset _ _
    have hpt (j : ix n) (hj:j∈B) : I (W i j≠0)=1 := by
      have hz := (mem_filter.mp hj).2.1
      have hno : A i j≠0 := by
        intro he
        have hs:=single_le_sum (f:=fun k=>I (A k j=0)) (fun k _=>(ind_bounds _).1) (mem_univ i)
        change I (A i j=0)≤cz A j at hs
        simp [I,he,hz] at hs
      simp [I,hW i j hi (hOeq ▸ hBO hj),hno]
    have hs : (∑ j∈B,I (W i j≠0))=(B.card:ℤ) := by rw [sum_congr rfl hpt]; simp
    have he := sum_le_sum_of_subset_of_nonneg hBO (fun j _ _=>(ind_bounds (W i j≠0)).1)
    change 5≤(B.card:ℤ) at hBadDense
    omega
  have hUtwo (i : ix n) (hi:i∈U) : 6≤∑ j∈O,I (W i j=2) := by
    have he := (hUb i hi).2
    have hh' : (∑ j∈O,I (W i j=2))=∑ j∈O,I (A i j=2) := sum_congr rfl (fun j hj=>by rw [hW i j (hUmark i hi) hj])
    rw [hh']; exact he
  have hsig (i : ix n) : -5*I (i∈U)-I (i∈D0)≤sig i := by
    by_cases hi:i∈M
    · by_cases hu:i∈U
      · have hz := hUsparse i hu
        have hI := ind_bounds (i∈Z)
        simp [sig,hi,ur,I,hu]
        split <;> split <;> omega
      · have hz := rz_nn A i
        by_cases h0:rz A i=0
        · have hd:i∈D0 := mem_filter.mpr ⟨hi,h0⟩
          simp [sig,hi,ur,I,hu,hd,h0]
          split <;> omega
        · simp [sig,hi,ur,I,hu]
          split <;> split <;> omega
    · have hu:i∉U := fun h=>hi (hUsub h)
      have hd:i∉D0 := fun h=>hi (hD0sub h)
      simp [sig,hi,I,hu,hd]
  have hzeroTwo (i : ix n) (hi:i∈D0) : 0≤sig i+∑ j∈O,I (W i j=2) := by
    have hiM := hD0sub hi
    have hz := (mem_filter.mp hi).2
    have hu:i∉U := fun h=>disjoint_left.mp hUZ0 h hi
    have he : (∑ j∈O,I (W i j=2))=MyersonSupportSurplusAdmission.b A c i := by
      unfold MyersonSupportSurplusAdmission.b
      rw [hOeq]
      exact sum_congr rfl (fun j hj=>by rw [hW i j hiM hj])
    rw [he]
    have hcnt := row_counts A c i ha hc
    have hmod := hm.1 i
    have hCcard : ((Cset c).card:ℤ)=1 := by rw [cardC c,hf1]
    have hrow' := hrow i hiM
    have hrowEq := hcnt.2.2.2.2.2.2.2.2.2.2
    have hn0 : A i j0≠0 := by
      intro he
      have hh := single_le_sum (f:=fun k=>I (A i k=0)) (fun k _=>(ind_bounds _).1) (mem_univ j0)
      change I (A i j0=0)≤rz A i at hh
      simp [I,he,hz] at hh
    have hbb : 1≤MyersonSupportSurplusAdmission.b A c i := by
      by_contra! hbad
      have hb0 : MyersonSupportSurplusAdmission.b A c i=0 := by omega
      have hc0 : A i j0=1 ∨ A i j0=2 := by have :=ha i j0; omega
      obtain ⟨hF,hT,ha',hb',hz',hfc,ho,h1,h2,hct,hsumr⟩ := hcnt
      rcases hc0 with h1c|h2c
      · simp [I,h1c] at hrow'
        omega
      · have hall : ∀ j∈O,A i j=1 := by
          intro j hj
          have hzero := single_le_sum (f:=fun k=>I (A i k=0)) (fun k _=>(ind_bounds _).1) (mem_univ j)
          change I (A i j=0)≤rz A i at hzero
          have htwo := single_le_sum (s:=Oset c) (f:=fun k=>I (A i k=2)) (fun k _=>(ind_bounds _).1) (hOeq.symm ▸ hj)
          change I (A i j=2)≤MyersonSupportSurplusAdmission.b A c i at htwo
          by_cases h0:A i j=0
          · simp [I,h0,hz] at hzero
          · by_cases h2:A i j=2
            · simp [I,h2,hb0] at htwo
            · have :=ha i j; omega
        have hword : A i=word c := by
          funext j
          by_cases hj:j∈C
          · have he:j=j0 := by simpa [C,hC] using hj
            have hc2 : c j=2 := (mem_filter.mp hj).2
            rw [he] at hc2 ⊢
            simp [word,hc2,h2c]
          · have hjO : j∈O := (hmemO j).mpr hj
            have hc2 : c j≠2 := by simpa [C,Cset] using hj
            simp [word,hc2,hall j hjO]
        have he := (MyersonSupportNested.ordRows_mem A r c i).mpr ?_
        exact (hmem i).mp hiM he
        refine ⟨?_,fun j=>congrFun hword j⟩
        intro hz0
        have hs := single_le_sum (f:=fun k=>I (r k=0)) (fun k _=>(ind_bounds _).1) (mem_univ i)
        change I (r i=0)≤cnt r 0 at hs
        obtain ⟨hr0,_,_,_⟩ := MyersonSupportBackwardAdmission.resource A r c ha hw hb
        simp [I,hz0] at hs
        omega
    simp [sig,hiM,ur,I,hu,hz]
    split <;> omega
  have hrmass (i : ix n) (hi : i∈M) : rho i≤Rmass W i := by
    have hp := hsupport i hi
    have hh' : (∑ j∈O,I (W i j≠0))≤Rmass W i := by
      unfold Rmass
      have he (j : ix n) : I (W i j≠0)≤2*one W i j+tw W i j := by
        have hv := haW i j
        have hh : W i j=0 ∨ W i j=1 ∨ W i j=2 := by omega
        rcases hh with e|e|e <;> simp [one,tw,I,e]
      exact (sum_le_sum (s:=O) (fun j _=>he j)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>by have h1:=ind_bounds (W i j=1); have h2:=ind_bounds (W i j=2); unfold one tw; omega))
    have hu := hu0 i
    have hδ' := hδE i
    have hI := ind_bounds (i∈E)
    by_cases hui:i∈U
    · have hδ0 := hδU i hui
      simp [rho,hi,ur,I,hui,hδ0]
      omega
    · simp [rho,hi,ur,I,hui]
      omega
  have hrowD (i : ix n) : MyersonSupportACutCompletion.demand A Fneg R P Q ur (fun _=>0) i=Rmass W i-rho i := by
    by_cases hi : i∈M
    · have ht:=target_exact (A i) P Q (ha i) ((hm.1 i).trans hmod.symm)
      rw [hrowmass i hi,add_sub_assoc,hPQ] at ht
      simp [MyersonSupportACutCompletion.demand,deg,(hmem i).mp hi,rho,hi]
      omega
    · have hir : i∈R := by simpa [M] using hi
      simp [MyersonSupportACutCompletion.demand,hir,rho,hi,Rmass,one,tw,I,hmask i _ (Or.inl hi)]
  have hrowB (i : ix n) : rowCap A Fneg R P Q ur (fun _=>0) i=Rtwo W i+sig i := by
    by_cases hi : i∈M
    · have ht:=target_exact (A i) P Q (ha i) ((hm.1 i).trans hmod.symm)
      have hc := MyersonSupportNineRows.mass_counts (A i) (ha i)
      have hcs := cnt_sum (A i) (ha i)
      rw [hc.1,add_sub_assoc,hPQ] at ht
      have htw := hrowtwo i hi
      simp [rowCap,cap,(hmem i).mp hi,sig,hi]
      change _=Rtwo W i+ (2*cnt (A i) 0-1-6*ur i+I (i∈Z))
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
      have hc:=MyersonSupportNineRows.mass_counts (fun i=>A i j) (fun i=>ha i j)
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
    have hc := MyersonSupportNineRows.mass_counts (fun i=>A i j) (fun i=>ha i j)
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
  have hdnn (i : ix n) : 0≤MyersonSupportACutCompletion.demand A Fneg R P Q ur (fun _=>0) i := by
    rw [hrowD]
    by_cases hi:i∈M
    · have := hrmass i hi; omega
    · simp [Rmass,rho,hi,one,tw,I,hmask i _ (Or.inl hi)]
  have hbnn (i : ix n) : 0≤rowCap A Fneg R P Q ur (fun _=>0) i := by
    rw [hrowB]
    have hsig' := hsig i
    have ht:0≤Rtwo W i := sum_nonneg (fun j _=>(ind_bounds _).1)
    by_cases hu:i∈U
    · have hs := hUtwo i hu
      have hle : (∑ j∈O,I (W i j=2))≤Rtwo W i := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>(ind_bounds _).1)
      have hno : i∉D0 := fun h=>disjoint_left.mp hUZ0 hu h
      simp [I,hu,hno] at hsig'
      omega
    · by_cases hd:i∈D0
      · have he := hzeroTwo i hd
        have hle : (∑ j∈O,I (W i j=2))≤Rtwo W i := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>(ind_bounds _).1)
        omega
      · simp [I,hu,hd] at hsig'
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
  apply signed_of_normalized_cuts A Fneg R C v P Q ur uc (fun _=>0) (fun _=>0) ha hm hmod hR (fun j=>rfl) (fun i hi=>funext (hrep i hi))
    (fun i=>⟨(hu0 i).1,huc0 i,le_rfl,le_rfl⟩) huv (by simp) ?_ ?_ hCcap' hblock' ?_ ?_ ?_
  · intro i hi
    have hnot : i∉U := fun hu=>(hmem i).mp (hUmark i hu) hi
    simp [ur,I,hnot]
  · intro i j
    have he := hFneg i j
    refine ⟨he.1,he.2.1,?_⟩
    intro ht
    apply he.2.2
    rcases ht with e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl (by simp [M,e]))
    · exact Or.inr (Or.inr (by simpa [C,hC] using e))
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
    have hrc (i : ix n) : 0≤rowCharge rho sig a a2 i := by
      by_cases hi:i∈M
      · have hu := hu0 i
        have hI := ind_bounds (i∈Z)
        have hδ' := (hδ i).1
        have hz := rz_nn A i
        have hsz : i∈U → 1≤rz A i := hUsparse i
        by_cases hu':i∈U <;> cases ha' : a i <;> cases ha2:a2 i <;>
          simp [rowCharge,rho,sig,ur,I,hi,hu',ha',ha2] <;> (try have hs := hsz hu') <;> (try have hd := hδU i hu') <;> (try split) <;> omega
      · simp [rowCharge,rho,sig,hi]
    obtain ⟨hBO,hPO,hdis,ht,hmult,hword,hother⟩ := dense_group_weighted W M O rho sig eta a a2 b b2 haW hmask heta hrc hDenseMod hnrm hneg
    let B := negCols W M O eta a a2 b b2
    let PP := posCols W M O eta a a2 b b2
    let I0 := MyersonSupportDenseGroups.active M a
    change (PP.card:ℤ)+(∑ i∈I0,rho i)<(B.card:ℤ) at hmult
    have hmult' : (PP.card:ℤ)+2*(I0.card:ℤ)+(∑ i∈I0,δ i)<(B.card:ℤ) := by
      have he (i : ix n) (hi:i∈I0) : 2+δ i≤rho i := by
        have him := (mem_filter.mp hi).1
        have hu := hu0 i
        simp [rho,him]
        omega
      have hs := sum_le_sum (s:=I0) (fun i hi=>he i hi)
      rw [sum_add_distrib] at hs
      simp only [sum_const,nsmul_eq_mul] at hs
      omega
    have hcase' : ((∀ i∈T0,A i j0=0) ∧ (∑ j∈O,count A T0 j 0)≤2*(T0.card:ℤ) ∧
       (J.card:ℤ)≤1 ∧ (∑ j∈O,g j)<4*(T0.card:ℤ)) ∨
       ((∑ j∈O,g j)+3*(C0+∑ j∈O,u j)<4*(T0.card:ℤ)-count A T0 j0 1-2*count A T0 j0 2) := by
      rcases hcase with he|he
      · exact Or.inl ⟨fun i hi=>(he.1 i hi).1,he.2.1,he.2.2.1,he.2.2.2.1⟩
      · exact Or.inr he.1
    apply f1_no_upper_group A O X T0 J B PP I0 H0 loss u b0 H δ C0 h rr extra ha hRes hLoss hTX hq7 hO hh hqle hCnn hls j0 hcase' hBO hPO hdis ht hmult' (hδsum I0) (hδtrim I0) ?_ ?_ ?_
    · intro j hj
      have hjO := hBO hj
      refine ⟨(hDense j hjO).mp (fun i hi=>by rw [hword j hj i hi]; split <;> simp),?_⟩
      intro i hi
      have hiM : i∈M := (hmem i).mpr (hQ i hi)
      rw [←hW i j hiM hjO]
      exact hword j hj i hiM
    · intro j hj hz
      exact hother j hj ((hDense j hj).mpr hz)
    · apply group_loss A M K0 T0 B I0 c x y t d l L U0 V0 W0 Z0 φ D.plans D.weights hTX
      intro j hj i hi htwo
      have he := hword j hj i hi
      change W i j=if i∈I0 then 2 else 1 at he
      rw [hW i j hi (hBO hj),htwo] at he
      by_contra hn
      simp [hn] at he
  · intro a a2 b b2 hnrm
    apply upper_all_of_positive_normal _ _ _ _ _ _ (fun j i=>by change 0≤3*I (W i j≠0); have :=ind_bounds (W i j≠0); omega) hcnn ?_ a a2 b b2 hnrm
    intro aa aa2 bb bb2 hnorm hpos'
    by_contra! hneg
    rw [funext hcolL,funext hcolB,funext hrowB,funext hrowD] at hneg
    rw [funext hcolL] at hpos'
    obtain ⟨J0,S0,hJO,hSM,_,hs,hsmall,hsupp⟩ := MyersonSupportNoSurplusLowerGroups.lower_group_weighted W M O U D0 E h sig δ aa aa2 bb bb2
      (by omega) haW hmask hsig hδE hδU hEU hUZ0 hD0sub (by omega) hzeroTwo hUsub (by omega) hUtwo
      (fun i hi=>by have he:=hsupport i hi; omega) (fun i hi=>by simp [sig,hi]) hnorm hpos' hneg
    have hsupp' (i : ix n) (hi:i∈S0) : (∑ j∈O\J0,I (A i j≠0))≤1+3*I (i∈U)+I (i∈E) := by
      have he : (∑ j∈O\J0,I (A i j≠0))=∑ j∈O\J0,I (W i j≠0) := by
        apply sum_congr rfl
        intro j hj
        rw [hW i j (hSM hi) (mem_sdiff.mp hj).1]
      rw [he]
      exact hsupp i hi
    have hsmall' : (h+1)*(J0.card:ℤ)<2*(S0.card:ℤ)+5*(U.card:ℤ)+(D0.card:ℤ)+aC := by omega
    have hp : (S0.card:ℤ)≤rr := by dsimp [rr]; exact_mod_cast card_le_card hSM
    apply f1_no_lower_group A O X T0 J J0 S0 U E H0 loss u b0 H C0 h rr aC bC D0.card extra ha hRes hLoss hTX hq7 hO hh hqle hCnn hls ha0 hb0 hbudget hEc hEU hK hD0bound hls2 hJO hs hp hsmall' hsupp'
    rcases hcase with he|he
    · refine Or.inl ⟨he.2.1,he.2.2.1,he.2.2.2.1,?_⟩
      intro hj
      let F0 := twoRows M t
      have hFM : F0⊆M := filter_subset _ _
      have hTS : Disjoint T0 S0 := by
        refine disjoint_left.mpr ?_
        intro i hi his
        have h0 := (he.1 i hi).2
        have h1 := hsupp' i his
        have h4 : (∑ j∈O\J0,I (A i j≠0))≤4 := by
          by_cases hui:i∈U
          · have hne:i∉E := fun h=>disjoint_left.mp hEU hui h
            rw [show I (i∈U)=1 by simp [I,hui],show I (i∈E)=0 by simp [I,hne]] at h1
            omega
          · have hb := ind_bounds (i∈E)
            rw [show I (i∈U)=0 by simp [I,hui]] at h1
            omega
        have hcard : ((O\J0).card:ℤ)=(O.card:ℤ)-(J0.card:ℤ) := by rw [card_sdiff_of_subset hJO,Nat.cast_sub (card_le_card hJO)]
        have hcount : (∑ j∈O\J0,I (A i j=0))+(∑ j∈O\J0,I (A i j≠0))=((O\J0).card:ℤ) := by
          rw [←sum_add_distrib]
          calc
            _ = ∑ j∈O\J0,(1:ℤ) := sum_congr rfl (fun j _=>by by_cases hz:A i j=0 <;> simp [I,hz])
            _ = _ := by simp
        have hle := sum_le_sum_of_subset_of_nonneg (sdiff_subset : O\J0⊆O) (fun j _ _=>(ind_bounds (A i j=0)).1)
        omega
      have hFS : Disjoint F0 S0 := by
        refine disjoint_left.mpr ?_
        intro i hi his
        have hslot := (D.plans i (hFM hi)).twoSlot (mem_filter.mp hi).2
        have hN : (O.card:ℤ)-1≤MyersonSupportSurplusAdmission.a A c i+MyersonSupportSurplusAdmission.b A c i := by rw [←hOeq]; exact hslot.2.2.2.1
        have h0 : (∑ j∈O,I (A i j=0))≤1 := by
          have hh' : (∑ j∈O,I (A i j=0))+(MyersonSupportSurplusAdmission.a A c i+MyersonSupportSurplusAdmission.b A c i)=(O.card:ℤ) := by
            unfold MyersonSupportSurplusAdmission.a MyersonSupportSurplusAdmission.b
            rw [hOeq,←sum_add_distrib,←sum_add_distrib]
            calc
              _ = ∑ j∈O,(1:ℤ) := by
                apply sum_congr rfl
                intro j _
                have hh := ha i j
                rcases (show A i j=0∨A i j=1∨A i j=2 by omega) with hz|hz|hz <;> simp [I,hz]
              _ = _ := by simp
          omega
        have h1 := hsupp' i his
        have h4 : (∑ j∈O\J0,I (A i j≠0))≤4 := by
          by_cases hui:i∈U
          · have hne:i∉E := fun h=>disjoint_left.mp hEU hui h
            rw [show I (i∈U)=1 by simp [I,hui],show I (i∈E)=0 by simp [I,hne]] at h1
            omega
          · have hb := ind_bounds (i∈E)
            rw [show I (i∈U)=0 by simp [I,hui]] at h1
            omega
        have hcard : ((O\J0).card:ℤ)=(O.card:ℤ)-(J0.card:ℤ) := by rw [card_sdiff_of_subset hJO,Nat.cast_sub (card_le_card hJO)]
        have hcount : (∑ j∈O\J0,I (A i j=0))+(∑ j∈O\J0,I (A i j≠0))=((O\J0).card:ℤ) := by
          rw [←sum_add_distrib]
          calc
            _ = ∑ j∈O\J0,(1:ℤ) := sum_congr rfl (fun j _=>by by_cases hz:A i j=0 <;> simp [I,hz])
            _ = _ := by simp
        have hle := sum_le_sum_of_subset_of_nonneg (sdiff_subset : O\J0⊆O) (fun j _ _=>(ind_bounds (A i j=0)).1)
        omega
      have hFT : Disjoint F0 T0 := by
        refine disjoint_left.mpr ?_
        intro i hi hit
        have hd := (D.plans i (hFM hi)).twoSlot (mem_filter.mp hi).2
        have hd' := (mem_filter.mp (hTX hit)).2
        omega
      have hFS' : Disjoint F0 (T0∪S0) := by
        refine disjoint_left.mpr ?_
        intro i hi hj
        rcases mem_union.mp hj with ht|hs
        · exact disjoint_left.mp hFT hi ht
        · exact disjoint_left.mp hFS hi hs
      have hcard := card_le_card (union_subset hFM (union_subset hTM hSM) : F0∪(T0∪S0)⊆M)
      rw [card_union_of_disjoint hFS',card_union_of_disjoint hTS] at hcard
      refine ⟨F0.card,by omega,?_⟩
      have hWs (i j : ix n) : W0 i j=slotWeight F0 φ t i j := D.weights.oTwo i j
      have hsumW : (∑ j∈O,loss j)=∑ i∈F0,t i := by
        unfold loss slotLoss
        rw [sum_comm]
        have hsum (i : ix n) : (∑ j∈O,W0 i j)=if i∈F0 then t i else 0 := by
          by_cases hi:i∈F0
          · have hj := hOeq ▸ (mem_sdiff.mp (D.weights.slot i hi).1).1
            rw [sum_eq_single (φ i)]
            · simp [hWs,slotWeight,hi]
            · intro j _ hj
              simp [hWs,slotWeight,Ne.symm hj]
            · exact fun h=>False.elim (h hj)
          · simp [hWs,slotWeight,hi]
        simp_rw [hsum]
        rw [←sum_filter]
        simp
      rw [hsumW]
      have hle : (∑ i∈F0,t i)≤∑ i∈F0,(2:ℤ) := sum_le_sum (fun i hi=>((D.plans i (hFM hi)).twoSlot (mem_filter.mp hi).2).2.1)
      simpa [mul_comm] using hle
    · right
      change (∑ j∈O,g j)+3*(C0+∑ j∈O,u j)<4*(T0.card:ℤ)
      have h' := he.1
      have h1 := count_nn A T0 j0 1
      have h2 := count_nn A T0 j0 2
      omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f1_large_cut
