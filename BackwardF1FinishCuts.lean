module
public import BackwardF1SingleGlobal
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry MyersonSupportGlobalFrontier MyersonSupportZeroCUpper
variable {n : ℕ}

@[expose] public def OneSpecial (A : ix n→ix n→ℤ) (R : Finset (ix n)) (j0 : ix n) : Prop :=
  let M := (univ:Finset (ix n))\R
  (R.card:ℤ)=7 ∧ (M.card:ℤ)=8 ∧ count A M j0 1=2 ∧ count A M j0 2=0 ∧
    ∀ i∈M,A i j0 = 0 → rz A i ≤ 3

theorem g_mono_actual (A : ix n→ix n→ℤ) (O X T Q : Finset (ix n)) (b H : ix n→ℤ)
    (ha:Residues A) (hT:T⊆Q) (hQ:Q⊆X) (j:ix n) (hj:j∈O) :
    MyersonSupportSurplusNetwork.g A X O b H T j≤MyersonSupportSurplusNetwork.g A X O b H Q j := by
  rw [MyersonSupportSurplusNetwork.raw A X O T b H ha (hT.trans hQ) j hj,
    MyersonSupportSurplusNetwork.raw A X O Q b H ha hQ j hj]
  have h1 : count A T j 1≤count A Q j 1 := sum_le_sum_of_subset_of_nonneg hT (fun i _ _=>(ind_bounds _).1)
  have h2 : count A T j 2≤count A Q j 2 := sum_le_sum_of_subset_of_nonneg hT (fun i _ _=>(ind_bounds _).1)
  omega

-- The exceptional special-free input is handled with its actual six
-- mandatory C0 rows. The C reserve covers all other rows at once.
set_option maxHeartbeats 0 in
public theorem f1_special_free (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf1 : cnt c 2=1)
    (hz:¬ZeroC A r c) (j0:ix n) (hC:Cset c={j0})
    (K : Finset (ix n))
    (x y t d l L : ix n→ℤ) (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (J Q : Finset (ix n)) (u b0 H : ix n→ℤ)
    (D : ActualCut A (MyersonSupportNested.ordRows A r c) (univ\MyersonSupportNested.ordRows A r c) K c x y t d l L U V W Z φ J Q u b0 H false)
    (hsp:OneSpecial A (MyersonSupportNested.ordRows A r c) j0) : False := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  let O := Oset c
  let X := active M d
  let h : ℤ := R.card
  let rr : ℤ := M.card
  let aC := count A M j0 1
  let bC := count A M j0 2
  let zC := count A M j0 0
  let G := fixed A M c U V W Z
  let C0 := ∑ j,reserveC A G M c h j
  let R0 := ∑ j,(u j+reserveC A G M c h j)
  let g := MyersonSupportSurplusNetwork.g A X O b0 H
  obtain ⟨hh,hab,hbudget,hcmod,hcounts,_,hC0,hCnn,hR0,hrow,hQactive,hmand,hLoss,_,_,_,_,_⟩ :=
    f1_resources A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K x y t d l L U V W Z φ J Q u b0 H false D
  change h=7 ∧ rr=8 ∧ aC=2 ∧ bC=0 ∧ ∀ i∈M,A i j0 = 0 → rz A i ≤ 3 at hsp
  obtain ⟨h7,r8,a2,bzero,hsp⟩ := hsp
  change aC+bC+zC=rr at hcounts
  change C0=min ((h+4-aC-2*bC)/3) ((aC+2*zC-2)/3) at hC0
  change R0=C0+∑ j∈O,u j at hR0
  have hc3 : C0=3 := by omega
  have hJ : J=∅ := D.reserves.specialFree rfl
  have hu := sum_nonneg (s:=O) (fun j _=>(D.reserves.nonneg j).1)
  have hR3 : 3≤R0 := by omega
  have hQX : Q⊆X := D.activeSub
  have hQM : Q⊆M := hQX.trans (filter_subset _ _)
  let T := Q.filter (fun i=>A i j0=0)
  have hTQ : T⊆Q := filter_subset _ _
  have hTX : T⊆X := hTQ.trans hQX
  have hT0 (i:ix n) (hi:i∈T) : A i j0=0 ∧ rz A i≤3 := by
    have he := mem_filter.mp hi
    exact ⟨he.2,hsp i (hQM he.1) he.2⟩
  have hTcount : (T.card:ℤ)≤6 := by
    have he := sum_le_sum_of_subset_of_nonneg (hTQ.trans hQM) (f:=fun i=>I (A i j0=0)) (fun i _ _=>(ind_bounds _).1)
    have hsum : (∑ i∈T,I (A i j0=0))=(T.card:ℤ) := by
      calc
        _ = ∑ i∈T,(1:ℤ) := sum_congr rfl (fun i hi=>by simp [I,(hT0 i hi).1])
        _ = _ := by simp
    rw [hsum] at he
    change (T.card:ℤ)≤zC at he
    omega
  have hg (j:ix n) (hj:j∈O) : 0≤g Q j :=
    (one_col_bound A O X Q J _ _ u b0 H C0 false ha D.reserves hLoss hQX j hj).1
  have hTg : 4*(T.card:ℤ)≤∑ j∈O,g Q j := by
    by_cases hTne:T.Nonempty
    · have hq : 1≤(T.card:ℤ) ∧ (T.card:ℤ)≤6 := ⟨by have :=card_pos.mpr hTne; omega,hTcount⟩
      have hsmall := f1_small_mandatory_actual A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K x y t d l L U V W Z φ J Q T u b0 H false D hTX hT0 hq
        (fun _ _ _ _ _=>hJ)
      exact hsmall.trans (sum_le_sum (s:=O) (fun j hj=>g_mono_actual A O X T Q b0 H ha hTQ hQX j hj))
    · have he : T=∅ := not_nonempty_iff_eq_empty.mp hTne
      rw [he,card_empty]
      norm_num
      exact sum_nonneg hg
  have hno2 (i:ix n) (hi:i∈M) : A i j0≠2 := by
    intro he
    have ht := single_le_sum (s:=M) (f:=fun k=>I (A k j0=2)) (fun k _=>(ind_bounds _).1) hi
    change I (A i j0=2)≤bC at ht
    simp [I,he,bzero] at ht
  have hdiff : ((Q\T).card:ℤ)≤2 := by
    have hp (i:ix n) (hi:i∈Q\T) : I (A i j0=1)=1 := by
      have he := mem_sdiff.mp hi
      have h0 : A i j0≠0 := fun h=>he.2 (mem_filter.mpr ⟨he.1,h⟩)
      have h2 := hno2 i (hQM he.1)
      have ha' := ha i j0
      have h1 : A i j0=1 := by omega
      simp [I,h1]
    have hs := sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hQM : Q\T⊆M) (f:=fun i=>I (A i j0=1)) (fun i _ _=>(ind_bounds _).1)
    rw [sum_congr rfl hp] at hs
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    change ((Q\T).card:ℤ)≤aC at hs
    omega
  rcases D.failed with hbad|hbad
  · have hQT : Q=T := by
      ext i
      simp only [T,mem_filter]
      exact ⟨fun hi=>⟨hi,(hmand i hi (hbad.1 i hi)).1⟩,And.left⟩
    have hbad' := hbad.2
    change (∑ j∈O,g Q j)<4*(Q.card:ℤ) at hbad'
    rw [←hQT] at hTg
    omega
  · have hbound (i:ix n) (hi:i∈Q) : 4-F A c i-x i≤4 := by
      have he := hrow i (hQM hi)
      have h1 := ind_bounds (A i j0=1)
      have h2 := ind_bounds (A i j0=2)
      omega
    have hs := sum_le_sum (s:=Q) hbound
    simp only [sum_const,nsmul_eq_mul] at hs
    have hcard : ((Q\T).card:ℤ)=(Q.card:ℤ)-(T.card:ℤ) := by rw [card_sdiff_of_subset hTQ,Nat.cast_sub (card_le_card hTQ)]
    change (∑ j∈O,g Q j)+3*R0<∑ i∈Q,(4-F A c i-x i) at hbad
    omega

-- The special case is selected from the actual input, not a cut
-- supplied by the caller.
set_option maxHeartbeats 0 in
public theorem f1_finish_true (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf1 : cnt c 2=1)
    (hz:¬ZeroC A r c) (j0:ix n) (hC:Cset c={j0})
    (K : Finset (ix n)) (hK:K.card≤1) (hKO:K⊆Oset c)
    (hKz:∀ j∈K,2≤cz A j)
    (hprotect:∀ i∈(univ:Finset (ix n))\MyersonSupportNested.ordRows A r c,(∑ j,A i j)=1→K.Nonempty)
    (x y t d l L : ix n→ℤ) (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (J Q : Finset (ix n)) (u b0 H : ix n→ℤ)
    (D : ActualCut A (MyersonSupportNested.ordRows A r c) (univ\MyersonSupportNested.ordRows A r c) K c x y t d l L U V W Z φ J Q u b0 H true)
    (hsp:¬OneSpecial A (MyersonSupportNested.ordRows A r c) j0) : Within A (4*m) := by
  classical
  by_cases hq7:7≤(Q.card:ℤ)
  · exact f1_large_cut A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K x y t d l L U V W Z φ J Q u b0 H true D hq7
  exfalso
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  let O := Oset c
  let X := active M d
  let h : ℤ := R.card
  let rr : ℤ := M.card
  let aC := count A M j0 1
  let bC := count A M j0 2
  let zC := count A M j0 0
  let G := fixed A M c U V W Z
  let C0 := ∑ j,reserveC A G M c h j
  let R0 := ∑ j,(u j+reserveC A G M c h j)
  let loss := slotLoss W
  let g := MyersonSupportSurplusNetwork.g A X O b0 H Q
  have hc := hw.2.1
  have hQX : Q⊆X := D.activeSub
  have hQM : Q⊆M := hQX.trans (filter_subset _ _)
  have hq : 1≤(Q.card:ℤ) ∧ (Q.card:ℤ)≤6 := ⟨by have :=card_pos.mpr D.nonempty; omega,by omega⟩
  obtain ⟨hh,hab,hbudget,hcmod,hcounts,_,hC0,hCnn,hR0,hrow,hQactive,hmand,hLoss,_,hls2,hls,_,hbc⟩ :=
    f1_resources A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K x y t d l L U V W Z φ J Q u b0 H true D
  change 6≤h at hh
  change 0<aC+bC at hab
  change aC+2*bC≤h-5 at hbudget
  change aC+bC+zC=rr at hcounts
  change C0=min ((h+4-aC-2*bC)/3) ((aC+2*zC-2)/3) at hC0
  change 0≤C0 at hCnn
  change R0=C0+∑ j∈O,u j at hR0
  have hMcard : rr=(n:ℤ)-h := by
    unfold rr M h
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
  have hOcard : (O.card:ℤ)=h+rr-1 := by rw [show O=Oset c from rfl,cardO c hc,hf1]; omega
  have ha0 : 0≤aC := count_nn A M j0 1
  have hb0' : 0≤bC := count_nn A M j0 2
  have h6 : h=6 → 3≤C0 := by intro he; omega
  have hqle : (Q.card:ℤ)≤rr := by dsimp [rr]; exact_mod_cast card_le_card hQM
  rcases D.failed with hbad|hbad
  · have hTm (i:ix n) (hi:i∈Q) : A i j0=0 ∧ rz A i≤3 := hmand i hi (hbad.1 i hi)
    have hfree : h=7 → rr=8 → aC=2 → bC=0 → (Q.card:ℤ)=6 → J=∅ := by
      intro h7 r8 a2 bzero q6
      exfalso
      apply hsp
      change h=7 ∧ rr=8 ∧ aC=2 ∧ bC=0 ∧ ∀ i∈M,A i j0 = 0 → rz A i ≤ 3
      refine ⟨h7,r8,a2,bzero,?_⟩
      intro i hi h0
      have hQz : Q⊆M.filter (fun i=>A i j0=0) := fun k hk=>mem_filter.mpr ⟨hQM hk,(hTm k hk).1⟩
      have hZc : ((M.filter (fun i=>A i j0=0)).card:ℤ)=zC := by unfold zC count; rw [MyersonSupportSurplusSlots.count_filter]
      have hcard : Q.card=(M.filter (fun i=>A i j0=0)).card := by omega
      have hEq := eq_of_subset_of_card_le hQz (by omega)
      have hiQ : i∈Q := hEq ▸ (mem_filter.mpr ⟨hi,h0⟩)
      exact (hTm i hiQ).2
    have hsmall := f1_small_mandatory_actual A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K x y t d l L U V W Z φ J Q Q u b0 H true D hQX hTm hq hfree
    exact (not_lt_of_ge hsmall) hbad.2
  · have hsum : (∑ i∈Q,(4-F A c i-x i))≤4*(Q.card:ℤ) := by
      have hs := sum_le_sum (s:=Q) (fun i hi=>show 4-F A c i-x i≤4 by
        have he := hrow i (hQM hi)
        have h1 := ind_bounds (A i j0=1)
        have h2 := ind_bounds (A i j0=2)
        omega)
      simpa only [sum_const,nsmul_eq_mul,mul_comm] using hs
    by_cases hq2:2≤(Q.card:ℤ)
    · have he := f1_small_global A O X Q J (slackO A G M h) loss u b0 H C0 h rr aC bC R0 ha D.reserves hLoss hQX
        hOcard hh hqle hbudget ha0 hb0' hCnn h6 hR0 hls2 hls hbc hq2 hq.2
      change 4*(Q.card:ℤ)≤(∑ j∈O,g j)+3*R0 at he
      change (∑ j∈O,g j)+3*R0<∑ i∈Q,(4-F A c i-x i) at hbad
      omega
    · have hcard : Q.card=1 := by omega
      obtain ⟨i,rfl⟩ := card_eq_one.mp hcard
      have hiM := hQM (mem_singleton_self i)
      have he := f1_single_global A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K hK hKO hKz x y t d l L U V W Z φ J i u b0 H D (hprotect i hiM)
      have hrow' := hrow i hiM
      have hact := hQactive i (mem_singleton_self i)
      have hb' := ha i j0
      have hreq : 4-F A c i-x i=4-A i j0 := by
        rcases (show A i j0=0∨A i j0=1∨A i j0=2 by omega) with e|e|e <;> simp [I,e] at hrow' <;> omega
      rw [sum_singleton,hreq] at hbad
      exact (not_lt_of_ge he) hbad

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f1_special_free
#print axioms MyersonSupportBackwardWeights.f1_finish_true
