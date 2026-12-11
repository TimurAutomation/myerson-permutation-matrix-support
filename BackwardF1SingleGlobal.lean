module
public import BackwardF1NegativeActual
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry MyersonSupportGlobalFrontier MyersonSupportZeroCUpper
variable {n : ℕ}

-- Protecting an actual outside column with >=2 zeros prevents a
-- zero-reserve singleton. The same choice works for all cuts.
set_option maxHeartbeats 0 in
public theorem f1_single_global (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf1 : cnt c 2=1)
    (hz:¬ZeroC A r c) (j0:ix n) (hC:Cset c={j0})
    (K : Finset (ix n)) (hK:K.card≤1) (hKO:K⊆Oset c)
    (hKz:∀ j∈K,2≤cz A j)
    (x y t d l L : ix n→ℤ) (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (J : Finset (ix n)) (i : ix n) (u b0 H : ix n→ℤ)
    (D : ActualCut A (MyersonSupportNested.ordRows A r c) (univ\MyersonSupportNested.ordRows A r c) K c x y t d l L U V W Z φ J {i} u b0 H true)
    (hprotect : (∑ j,A i j)=1 → K.Nonempty) :
    4-A i j0≤(∑ j∈Oset c,MyersonSupportSurplusNetwork.g A (active (univ\MyersonSupportNested.ordRows A r c) d) (Oset c) b0 H {i} j)+
      3*(∑ j,(u j+reserveC A (fixed A (univ\MyersonSupportNested.ordRows A r c) c U V W Z) (univ\MyersonSupportNested.ordRows A r c) c ((MyersonSupportNested.ordRows A r c).card:ℤ) j)) := by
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
  let loss := slotLoss W
  let g := MyersonSupportSurplusNetwork.g A X O b0 H {i}
  have hc := hw.2.1
  have hi : i∈X := D.activeSub (mem_singleton_self i)
  have hiM : i∈M := (mem_filter.mp hi).1
  have hdi : 0<d i := (mem_filter.mp hi).2
  obtain ⟨hh,hab,hbudget,hcmod,hcounts,_,hC0,hCnn,hR0,hrow,hQactive,_,hLoss,hKzero,_,_,_,hbc⟩ :=
    f1_resources A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K x y t d l L U V W Z φ J {i} u b0 H true D
  change 6≤h at hh
  change 0<aC+bC at hab
  change aC+2*bC≤h-5 at hbudget
  change aC+bC+zC=rr at hcounts
  change C0=min ((h+4-aC-2*bC)/3) ((aC+2*zC-2)/3) at hC0
  change 0≤C0 at hCnn
  change R0=C0+∑ j∈O,u j at hR0
  change (∀ j,0≤loss j ∧ loss j≤2) at hLoss
  have hRes : ReserveData A O J (slackO A G M h) loss u b0 H C0 true := D.reserves
  have hnn := sum_nonneg (s:=O) (fun j _=>(hRes.nonneg j).1)
  have hRnn : 0≤R0 := by omega
  have hMcard : rr=(n:ℤ)-h := by
    unfold rr M h
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
  have hOcard : (O.card:ℤ)=(n:ℤ)-1 := by rw [show O=Oset c from rfl,cardO c hc,hf1]
  have ha0 : 0≤aC := count_nn A M j0 1
  have hb0' : 0≤bC := count_nn A M j0 2
  have h6 : h=6 → 3≤C0 := by intro he; omega
  have hRpos (hKne:K.Nonempty) : 1≤R0 := by
    obtain ⟨j,hj⟩ := hKne
    have hjO := hKO hj
    have he := single_le_sum (s:=O) (f:=u) (fun j _=>(hRes.nonneg j).1) hjO
    have hju := (hRes.nonneg j).1
    have hz := hKz j hj
    by_contra! hno
    have h0 := hRes.exhausted rfl (by omega) j hjO (hKzero j hj) (by omega)
    omega
  have hgg (j : ix n) (hj:j∈O) : 0≤g j ∧ (2≤b0 j ∨ A i j≠2→g j=A i j) :=
    singleton_g A X O b0 H i j hi hj ha (hRes.nonneg j).2.1 (by have :=(hRes.caps j hj).1; omega)
  have hgn := sum_nonneg (s:=O) (fun j hj=>(hgg j hj).1)
  have hai := ha i j0
  change 4-A i j0≤(∑ j∈O,g j)+3*R0
  by_cases hR2:2≤R0
  · omega
  let B := O.filter (fun j=>0<loss j)
  let E := O.filter (fun j=>cz A j=0)\B
  have hB : B=(twoRows M t).image φ := by
    ext j
    constructor
    · intro hj
      exact (slot_image A M K c x y t L U V W Z φ D.weights j).1.mp (mem_filter.mp hj).2
    · intro hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨(mem_sdiff.mp (D.weights.slot k hk).1).1,(slot_image A M K c x y t L U V W Z φ D.weights (φ k)).1.mpr (mem_image.mpr ⟨k,hk,rfl⟩)⟩
  have hBcard : (B.card:ℤ)≤rr-1 := by simpa [B,loss,rr] using hbc
  by_cases hdense : ∃ k∈twoRows M t,cz A (φ k)=0
  · obtain ⟨k,hk,hz0⟩ := hdense
    let N := O.filter (fun j=>0<cz A j)\B
    have hN : (N.card:ℤ)≤3+(K.card:ℤ) := by
      have he := D.weights.preferred k hk hz0
      rw [←hB] at he
      exact he
    have hpart : E∪N=O\B := by
      ext j
      have hz := cz_nn A j
      simp only [E,N,mem_union,mem_sdiff,mem_filter]
      have he : cz A j=0 ∨ 0<cz A j := by omega
      tauto
    have hBsub : B⊆O := filter_subset _ _
    have hcard := card_union_le E N
    rw [hpart,card_sdiff_of_subset hBsub] at hcard
    have hcard' : (O.card:ℤ)-(B.card:ℤ)≤(E.card:ℤ)+(N.card:ℤ) := by have hs := card_le_card hBsub; omega
    have hE : 4≤(E.card:ℤ)+3*R0 := by
      by_cases hKne:K.Nonempty
      · have hk := hRpos hKne
        omega
      · have he : K=∅ := not_nonempty_iff_eq_empty.mp hKne
        rw [he] at hN
        simp at hN
        by_cases hh6:h=6
        · have :=h6 hh6; omega
        · omega
    have hcol (j : ix n) (hj:j∈E) : 1≤g j := by
      have hjo := (mem_filter.mp (mem_sdiff.mp hj).1).1
      have hz := (mem_filter.mp (mem_sdiff.mp hj).1).2
      have hno := (mem_sdiff.mp hj).2
      have he := hLoss j
      have hl : loss j=0 := by
        by_contra hne
        exact hno (mem_filter.mpr ⟨hjo,by omega⟩)
      have hu := (hRes.dense j hjo hz).2
      have hcap := hRes.caps j hjo
      have hb2 : 2≤b0 j := by omega
      rw [(hgg j hjo).2 (Or.inl hb2)]
      have hz' : I (A i j=0)≤cz A j := single_le_sum (f:=fun k=>I (A k j=0)) (fun k _=>(ind_bounds _).1) (mem_univ i)
      have ha' := ha i j
      by_contra! h
      have he' : A i j=0 := by omega
      simp [I,he',hz] at hz'
    have hEs := sum_le_sum (s:=E) (fun j hj=>hcol j hj)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hEs
    have hEO : E⊆O := sdiff_subset.trans (filter_subset _ _)
    have hEs' := sum_le_sum_of_subset_of_nonneg hEO (fun j hj _=>(hgg j hj).1)
    omega
  · have htwo (j : ix n) (hj:j∈O) (hjJ:j∉J) : 2≤b0 j := by
      have hcap := hRes.caps j hj
      have hnn := hLoss j
      have hz := cz_nn A j
      by_cases hz0:cz A j=0
      · have hl : loss j=0 := by
          by_contra hne
          have hmem := (slot_image A M K c x y t L U V W Z φ D.weights j).1.mp (show 0<loss j by omega)
          obtain ⟨k,hk,hkj⟩ := mem_image.mp hmem
          exact hdense ⟨k,hk,hkj.symm ▸ hz0⟩
        have hu := (hRes.dense j hj hz0).2
        omega
      · have he := hRes.twoBase j hj hjJ (by omega)
        omega
    have hpoint (j : ix n) (hj:j∈O) : A i j-2*I (j∈J)≤g j := by
      by_cases hjJ:j∈J
      · have he := (hgg j hj).1
        have ha' := ha i j
        simp [I,hjJ]
        omega
      · rw [(hgg j hj).2 (Or.inl (htwo j hj hjJ))]
        simp [I,hjJ]
    have hs := sum_le_sum (s:=O) (fun j hj=>hpoint j hj)
    rw [sum_sub_distrib,←mul_sum,indicator_card_subset O J hRes.specialSub] at hs
    have hJR := hRes.countBudget
    have hOsum : (∑ j∈O,A i j)=a A c i+2*b A c i := by
      unfold a b
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      have h := ha i j
      have he : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
      rcases he with e|e|e <;> simp [e,I]
    have hp := D.plans i hiM
    obtain ⟨hF,hTw,ha',hb',hz',hfc,ho,h1,h2,hct,hsumr⟩ := row_counts A c i ha hc
    have hact := hQactive i (mem_singleton_self i)
    by_cases hsingle:F A c i+MyersonSupportSurplusAdmission.T A c i+a A c i+b A c i=1
    · have hmod := hm.1 i
      have hrow' : (∑ j,A i j)=1 := by omega
      have hr := hRpos (hprotect hrow')
      have hgsum : (∑ j∈O,g j)=∑ j∈O,A i j := by
        apply sum_congr rfl
        intro j hj
        have he := single_le_sum (s:=univ) (f:=A i) (fun k _=>(ha i k).1) (mem_univ j)
        exact (hgg j hj).2 (Or.inr (by omega))
      have he := hrow i hiM
      have hsplit : A i j0+∑ j∈O,A i j=∑ j,A i j := by
        have he := sum_add_sum_compl (Cset c) (A i)
        change (∑ j∈Cset c,A i j)+(∑ j∈(univ\Cset c),A i j)=_ at he
        rw [←complement c hc,hC,sum_singleton] at he
        exact he
      omega
    · have he := hp.residual hsingle
      omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f1_single_global
