module
public import BackwardF4NegativeActual
public import BackwardSingletonActual
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry MyersonSupportGlobalFrontier
variable {n : ℕ}

public theorem singleton_g (A : ix n→ix n→ℤ) (X O : Finset (ix n)) (b H : ix n→ℤ) (i j : ix n)
    (hi:i∈X) (hj:j∈O) (ha:Residues A) (hb:0≤b j) (hH:2≤H j) :
    let v := MyersonSupportSurplusNetwork.g A X O b H {i} j
    0≤v ∧ (2≤b j ∨ A i j≠2 → v=A i j) := by
  classical
  dsimp
  rw [MyersonSupportSurplusNetwork.raw A X O {i} b H ha (by simpa using hi) j hj]
  have h := ha i j
  have he : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
  rcases he with e|e|e <;> simp only [count,sum_singleton,e] <;> norm_num [I] <;> omega

set_option maxHeartbeats 0 in
theorem f4_single_cut (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf4 : 4≤cnt c 2)
    (K : Finset (ix n)) (hK:K.card≤1) (hKO:K⊆Oset c)
    (x y t d l L : ix n→ℤ) (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (J : Finset (ix n)) (i : ix n) (u b0 H : ix n→ℤ)
    (D : ActualCut A (MyersonSupportNested.ordRows A r c) (univ\MyersonSupportNested.ordRows A r c) K c x y t d l L U V W Z φ J {i} u b0 H true)
    (hprotect : (∑ j,A i j)=1 → ∃ j∈K,2≤cz A j) : False := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  let C := Cset c
  let O := Oset c
  let X := active M d
  let h : ℤ := R.card
  let f : ℤ := C.card
  let S := ∑ k∈M,excess A c k
  let G := fixed A M c U V W Z
  let R0 := ∑ j,(u j+reserveC A G M c h j)
  let loss := slotLoss W
  let g := MyersonSupportSurplusNetwork.g A X O b0 H {i}
  have hc := hw.2.1
  have hf : 4≤f := by rw [show f=cnt c 2 from cardC c]; exact hf4
  have hOeq : O=outsideCols C := complement c hc
  obtain ⟨hData,hTX,_,hbad⟩ := f4_data A r c m hn hm4 ha hm hw hb hf4 K x y t d l L U V W Z φ J {i} u b0 H D
  change MyersonSupportNoSurplusGeometry.Data A R C X J u b0 H loss S R0 at hData
  have hi : i∈X := hTX (mem_singleton_self i)
  have hiM : i∈M := (mem_filter.mp hi).1
  have hdi : 0<d i := (mem_filter.mp hi).2
  have hp := D.plans i hiM
  change Plan (F A c i) (MyersonSupportSurplusAdmission.T A c i) (a A c i) (b A c i) (rz A i) f (O.card:ℤ) (excess A c i) (x i) (y i) (t i) (d i) (l i) (L i) at hp
  obtain ⟨hF,hT,ha',hb',hz,hfc,ho,h1,h2,hct,hsumr⟩ := row_counts A c i ha hc
  have ht : t i=0 := by have ht' := hp.caps.2.2.2.2.1; by_contra ht0; have he := hp.twoSlot (by omega); omega
  have hL : L i=0 := by
    have he := hp.trim
    by_cases hf':F A c i>4
    · have h := he.2 hf'
      omega
    · omega
  have hx := hp.caps.1
  have hbal := hp.balance
  have hbad' : (∑ j∈O,g j)+3*R0<4-F A c i-x i := by
    rcases D.failed with hbad|hbad
    · have he := hp.mandatory (hbad.1 i (mem_singleton_self i))
      omega
    · simpa only [sum_singleton] using hbad
  have hRnn : 0≤R0 := by
    have hu := sum_nonneg (s:=outsideCols C) (fun j hj=>(hData.nonneg j hj).1)
    exact hu.trans hData.totalR
  have hgg (j : ix n) (hj:j∈O) : 0≤g j ∧ (2≤b0 j ∨ A i j≠2→g j=A i j) := by
    have he := hData.nonneg j (hOeq ▸ hj)
    exact singleton_g A X O b0 H i j hi hj ha he.2.1 (by omega)
  let B := O.filter (fun j=>0<loss j)
  let E := O.filter (fun j=>cz A j=0) \ B
  have hB : B=(twoRows M t).image φ := by
    ext j
    constructor
    · intro hj
      exact (slot_image A M K c x y t L U V W Z φ D.weights j).1.mp (mem_filter.mp hj).2
    · intro hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨(mem_sdiff.mp (D.weights.slot k hk).1).1,(slot_image A M K c x y t L U V W Z φ D.weights (φ k)).1.mpr (mem_image.mpr ⟨k,hk,rfl⟩)⟩
  have hBcard : B.card≤M.card-1 := by
    have he := blocked_cut A M K {i} c x y t d l L U V W Z φ D.plans D.weights hTX
    simpa [B,loss] using he
  have hMcard : (M.card:ℤ)=(n:ℤ)-h := by
    unfold M
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
  have hOcard : (O.card:ℤ)=(n:ℤ)-f := by rw [show O=Oset c from rfl,cardO c hc,←cardC c]
  have hhh : 2*f+3≤h := hData.hmin
  by_cases hdense : ∃ k∈twoRows M t,cz A (φ k)=0
  · obtain ⟨k,hk,hz0⟩ := hdense
    let N := O.filter (fun j=>0<cz A j)\B
    have hN : (N.card:ℤ)≤4 := by
      have he := D.weights.preferred k hk hz0
      change (((O.filter (fun j=>0<cz A j))\(twoRows M t).image φ).card:ℤ)≤3+(K.card:ℤ) at he
      rw [←hB] at he
      change (N.card:ℤ)≤3+(K.card:ℤ) at he
      omega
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
    have hB' : (B.card:ℤ)≤(M.card:ℤ)-1 := by
      have he : 1≤M.card := card_pos.mpr ⟨i,hiM⟩
      omega
    have hE : 4≤(E.card:ℤ) := by
      have hs := card_le_card hBsub
      omega
    have hcol (j : ix n) (hj:j∈E) : 1≤g j := by
      have hjo := (mem_filter.mp (mem_sdiff.mp hj).1).1
      have hz := (mem_filter.mp (mem_sdiff.mp hj).1).2
      have hno := (mem_sdiff.mp hj).2
      have he := hData.nonneg j (hOeq ▸ hjo)
      have hl : loss j=0 := by
        by_contra hne
        exact hno (mem_filter.mpr ⟨hjo,by omega⟩)
      have hu := (D.reserves.dense j hjo hz).2
      have hcap := hData.caps j (hOeq ▸ hjo)
      have hb2 : 2≤b0 j := by omega
      rw [(hgg j hjo).2 (Or.inl hb2)]
      have hz' : I (A i j=0)≤cz A j := single_le_sum (f:=fun k=>I (A k j=0)) (fun k _=>(ind_bounds _).1) (mem_univ i)
      have ha' := ha i j
      by_contra! h
      have he' : A i j=0 := by omega
      simp [I,he',hz] at hz'
    have hEs := sum_le_sum (s:=E) (fun j hj=>hcol j hj)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hEs
    have hEO : E⊆O := (sdiff_subset).trans (filter_subset _ _)
    have hEs' := sum_le_sum_of_subset_of_nonneg hEO (fun j hj _=>(hgg j hj).1)
    omega
  · have htwo (j : ix n) (hj:j∈O) (hjJ:j∉J) : 2≤b0 j := by
      have hcap := hData.caps j (hOeq ▸ hj)
      have hnn := hData.nonneg j (hOeq ▸ hj)
      have hz := cz_nn A j
      by_cases hz0:cz A j=0
      · have hl : loss j=0 := by
          by_contra hne
          have hmem := (slot_image A M K c x y t L U V W Z φ D.weights j).1.mp (show 0<loss j by omega)
          obtain ⟨k,hk,hkj⟩ := mem_image.mp hmem
          exact hdense ⟨k,hk,hkj.symm ▸ hz0⟩
        have hu := (D.reserves.dense j hj hz0).2
        omega
      · have he := D.reserves.twoBase j hj hjJ (by omega)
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
    have hJS : (∑ j∈O,I (j∈J))=(J.card:ℤ) := by
      calc
        _ = ∑ j∈J,I (j∈J) := by
          symm
          apply sum_subset D.reserves.specialSub
          intro j _ hj
          simp [I,hj]
        _ = _ := by simp [I]
    rw [sum_sub_distrib,←mul_sum,hJS] at hs
    have hJR := hData.specialR
    have hOsum : (∑ j∈O,A i j)=a A c i+2*b A c i := by
      unfold a b
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      have h := ha i j
      have he : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
      rcases he with e|e|e <;> simp [e,I]
    by_cases hsingle:F A c i+MyersonSupportSurplusAdmission.T A c i+a A c i+b A c i=1
    · have hmod := hm.1 i
      have hrow : (∑ j,A i j)=1 := by omega
      obtain ⟨j,hj,hz2⟩ := hprotect hrow
      have hjO : j∈O := hKO hj
      have hnn := hData.nonneg j (hOeq ▸ hjO)
      have hzero : loss j=0 := by
        by_contra hne
        have he := (slot_image A M K c x y t L U V W Z φ D.weights j).1.mp (show 0<loss j by omega)
        obtain ⟨k,hk,hkj⟩ := mem_image.mp he
        exact (mem_sdiff.mp (D.weights.slot k hk).1).2 (hkj.symm ▸ hj)
      have hRpos : 1≤R0 := by
        by_contra! h
        have hu := single_le_sum (s:=outsideCols C) (f:=u) (fun j hj=>(hData.nonneg j hj).1) (hOeq ▸ hjO)
        have hR := hData.totalR
        have he := hData.exhausted (by omega) j (hOeq ▸ hjO) hzero (by omega)
        omega
      have hgsum : (∑ j∈O,g j)=∑ j∈O,A i j := by
        apply sum_congr rfl
        intro j hj
        have he := single_le_sum (s:=univ) (f:=A i) (fun k _=>(ha i k).1) (mem_univ j)
        exact (hgg j hj).2 (Or.inr (by omega))
      omega
    · have he := hp.residual hsingle
      omega

set_option maxHeartbeats 0 in
public theorem actual_f4 (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf4 : 4≤cnt c 2)
    (hmax : repeatCount A r c≤(n:ℤ)-2) (hz:¬ZeroC A r c) (hs:NoSurplus A r c) :
    Within A (4*m) := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  by_cases h : ∃ j∈Oset c,2≤cz A j
  · obtain ⟨j,hj,hzj⟩ := h
    rcases actual_or_cut A r c m hn hm4 ha hm hw hb hz hs {j} (by simp) (by simpa using hj) true with h|⟨x,y,t,d,l,L,U,V,W,Z,φ,J,T,u,b,H,D⟩
    · exact h
    · by_cases hq:2≤(T.card:ℤ)
      · exact f4_large_cut A r c m hn hm4 ha hm hw hb hf4 {j} x y t d l L U V W Z φ J T u b H D hq
      · have hne := D.nonempty
        have hcard : T.card=1 := by have := card_pos.mpr hne; omega
        obtain ⟨i,rfl⟩ := card_eq_one.mp hcard
        exact False.elim (f4_single_cut A r c m hn hm4 ha hm hw hb hf4 {j} (by simp) (by simpa using hj) x y t d l L U V W Z φ J i u b H D (fun _=>⟨j,by simp,hzj⟩))
  · have hall : ∀ j∈Oset c,cz A j≤1 := fun j hj=>by by_contra! h'; exact h ⟨j,hj,by omega⟩
    by_cases he : ∃ i∈M,(∑ j,A i j)=1
    · obtain ⟨i,hi,hsum⟩ := he
      exact MyersonSupportExceptionalUniversal.backward_singleton_lowzeros A r c m hn (by omega) ha hm hw hb hmax i (mem_sdiff.mp hi).2 hsum hall
    · rcases actual_or_cut A r c m hn hm4 ha hm hw hb hz hs ∅ (by simp) (by simp) true with h|⟨x,y,t,d,l,L,U,V,W,Z,φ,J,T,u,b,H,D⟩
      · exact h
      · by_cases hq:2≤(T.card:ℤ)
        · exact f4_large_cut A r c m hn hm4 ha hm hw hb hf4 ∅ x y t d l L U V W Z φ J T u b H D hq
        · have hcard : T.card=1 := by have := card_pos.mpr D.nonempty; omega
          obtain ⟨i,rfl⟩ := card_eq_one.mp hcard
          exact False.elim (f4_single_cut A r c m hn hm4 ha hm hw hb hf4 ∅ (by simp) (by simp) x y t d l L U V W Z φ J i u b H D (fun hsum=>False.elim (he ⟨i,(mem_filter.mp (D.activeSub (mem_singleton_self i))).1,hsum⟩)))

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.actual_f4
