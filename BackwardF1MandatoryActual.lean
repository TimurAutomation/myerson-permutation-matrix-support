module
public import BackwardF1Mandatory
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry MyersonSupportZeroCUpper MyersonSupportSurplusAdmission MyersonSupportAReserve MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportGlobalFrontier
variable {n : ℕ}

-- All thirteen scalar exceptions are consumed on actual columns
-- of the same matrix. There is no finite matrix-size assumption.
set_option maxHeartbeats 0 in
public theorem f1_small_mandatory_actual (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf1 : cnt c 2=1)
    (hz:¬ZeroC A r c) (j0 : ix n) (hC:Cset c={j0})
    (K : Finset (ix n)) (x y t d l L : ix n→ℤ) (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (J Q T : Finset (ix n)) (u b0 H : ix n→ℤ) (extra:Bool)
    (D : ActualCut A (MyersonSupportNested.ordRows A r c) (univ\MyersonSupportNested.ordRows A r c) K c x y t d l L U V W Z φ J Q u b0 H extra)
    (hTX : T⊆active (univ\MyersonSupportNested.ordRows A r c) d)
    (hTm : ∀ i∈T,A i j0=0 ∧ rz A i≤3) (hq:1≤(T.card:ℤ) ∧ (T.card:ℤ)≤6)
    (hfree : let R := MyersonSupportNested.ordRows A r c
      let M := (univ:Finset (ix n))\R
      (R.card:ℤ)=7 → (M.card:ℤ)=8 → count A M j0 1=2 → count A M j0 2=0 → (T.card:ℤ)=6 → J=∅) :
    4*(T.card:ℤ)≤∑ j∈Oset c,MyersonSupportSurplusNetwork.g A (active (univ\MyersonSupportNested.ordRows A r c) d) (Oset c) b0 H T j := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  let O := Oset c
  let X := active M d
  let h : ℤ := R.card
  let rr : ℤ := M.card
  let q : ℤ := T.card
  let aC := count A M j0 1
  let bC := count A M j0 2
  let zC := count A M j0 0
  let G := fixed A M c U V W Z
  let C0 := ∑ j,reserveC A G M c h j
  let sm := max 0 (4-C0)
  let loss := slotLoss W
  let p j := I (0<loss j)
  let s j := I (j∈J)
  let g := MyersonSupportSurplusNetwork.g A X O b0 H T
  have hc := hw.2.1
  have hTM : T⊆M := hTX.trans (filter_subset _ _)
  have hrr : h+rr=(n:ℤ) := by
    have hR : R.card≤n := by simpa using card_le_univ R
    dsimp [rr,M,h]
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub hR]
    ring
  have hO : (O.card:ℤ)=h+rr-1 := by rw [show O=Oset c from rfl,cardO c hc,hf1]; omega
  have hrep (i : ix n) (hi:i∈R) : A i=word c := by funext j; exact ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
  obtain ⟨hh,hpos,hab,hmod,hcounts,_,hC0,hCnn,_,_,_,_,hLoss,_,_,_,hpbound,_⟩ :=
    f1_resources A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K x y t d l L U V W Z φ J Q u b0 H extra D
  change 6≤h at hh
  change 0<aC+bC at hpos
  change aC+2*bC≤h-5 at hab
  change (2*h+aC+2*bC)%3=1 at hmod
  change aC+bC+zC=rr at hcounts
  change C0=min ((h+4-aC-2*bC)/3) ((aC+2*zC-2)/3) at hC0
  change 0≤C0 at hCnn
  change ((O.filter (fun j=>0<loss j)).card:ℤ)≤aC+bC at hpbound
  have hqC : q≤zC := by
    have hs := sum_le_sum_of_subset_of_nonneg hTM (f:=fun i=>I (A i j0=0)) (fun i _ _=>(ind_bounds _).1)
    have hsum : (∑ i∈T,I (A i j0=0))=q := by
      calc
        _ = ∑ i∈T,(1:ℤ) := sum_congr rfl (fun i hi=>by simp [I,(hTm i hi).1])
        _ = q := by simp [q]
    rw [hsum] at hs
    exact hs
  have hqa := card_le_card hTM
  have hpp : (∑ j∈O,p j)≤aC+bC := by
    have he := indicator_card_subset O (O.filter (fun j=>0<loss j)) (filter_subset _ _)
    have he' : (∑ j∈O,p j)=∑ j∈O,I (j∈O.filter (fun k=>0<loss k)) := by
      apply sum_congr rfl
      intro j hj
      simp [p,I,hj]
    rw [he',he]
    exact hpbound
  have hpp2 : (∑ j∈O,p j)≤rr-q := by
    have he := blocked_cut A M K T c x y t d l L U V W Z φ D.plans D.weights hTX
    change (O.filter (fun j=>0<loss j)).card≤M.card-T.card at he
    have he' : (∑ j∈O,p j)=((O.filter (fun j=>0<loss j)).card:ℤ) := by
      calc
        _ = ∑ j∈O,I (j∈O.filter (fun k=>0<loss k)) := sum_congr rfl (fun j hj=>by simp [p,I,hj])
        _ = _ := indicator_card_subset O _ (filter_subset _ _)
    rw [he']
    change _≤(M.card:ℤ)-(T.card:ℤ)
    omega
  have hss : (∑ j∈O,s j)≤sm := by
    unfold s
    rw [indicator_card_subset O J D.reserves.specialSub]
    exact D.reserves.specialLimit
  have hcountsO := mandatory_counts A c T j0 ha hm (by omega) hc hC hTm
  have hsplit (j : ix n) (v : ℤ) : count A (M\T) j v+count A T j v=count A M j v := sum_sdiff hTM
  have hslot (j : ix n) (hj : 0<loss j) : 1≤count A (M\T) j 2 := by
    obtain ⟨i,hi,hij⟩ := mem_image.mp ((slot_image A M K c x y t L U V W Z φ D.weights j).1.mp hj)
    have hiM := (mem_filter.mp hi).1
    have ht := (mem_filter.mp hi).2
    have hslot := D.weights.slot i hi
    have hni : i∉T := by
      intro hiT
      have hd := (mem_filter.mp (hTX hiT)).2
      have he := (D.plans i hiM).twoSlot ht
      omega
    have he := single_le_sum (s:=M\T) (f:=fun k=>I (A k j=2)) (fun k _=>(ind_bounds _).1) (mem_sdiff.mpr ⟨hiM,hni⟩)
    have hj2 : A i j=2 := by rw [←hij]; exact hslot.2
    rw [show I (A i j=2)=1 by simp [I,hj2]] at he
    exact he
  have hzero (j : ix n) : count A (M\T) j 0+count A T j 0=count A M j 0 := hsplit j 0
  have hzeroO (j : ix n) (hj:j∈O) : count A M j 0=cz A j := (MyersonSupportSurplusColumns.column_counts A c R M j rfl hrep).2.2
  have hAd (j : ix n) (hj:j∈O) : MyersonSupportMandatorySmall.Admitted h rr q
      (count A T j 1) (count A T j 2) (count A T j 0)
      (count A (M\T) j 1) (count A (M\T) j 2) (count A (M\T) j 0) (p j) (s j) := by
    have hcounts := count_sum A T j ha
    have hcounts' := count_sum A (M\T) j ha
    have hcard : ((M\T).card:ℤ)=rr-q := by
      rw [card_sdiff_of_subset hTM,Nat.cast_sub hqa]
    have hj0 := (mem_filter.mp hj).2
    have hcol := MyersonSupportSurplusColumns.column_counts A c R M j rfl hrep
    have hc1 : cnt (fun i=>A i j) 1=count A M j 1+h := by
      have he : c j≠2 := by omega
      rw [show I (c j≠2)=1 by simp [I,he]] at hcol
      simpa only [MyersonSupportSurplusColumns.ac,count,h,mul_one] using hcol.1
    have hc2 : cnt (fun i=>A i j) 2=count A M j 2 := by
      have he : c j≠2 := by omega
      rw [show I (c j=2)=0 by simp [I,he]] at hcol
      simpa only [MyersonSupportSurplusColumns.bc,count,mul_zero,add_zero] using hcol.2.1
    have hcmod := hm.2 j
    rw [(MyersonSupportNineRows.mass_counts (fun i=>A i j) (fun i=>ha i j)).2,hc1,hc2,←hsplit j 1,←hsplit j 2] at hcmod
    have hp' : p j=0 ∨ (p j=1 ∧ 1≤count A (M\T) j 2) := by
      by_cases hl:0<loss j
      · exact Or.inr ⟨by simp [p,I,hl],hslot j hl⟩
      · exact Or.inl (by simp [p,I,hl])
    have hs' : s j=0 ∨ (s j=1 ∧ p j=0 ∧ (count A T j 0+count A (M\T) j 0=2 ∨ count A T j 0+count A (M\T) j 0=3)) := by
      by_cases hJ:j∈J
      · have he := D.reserves.special j hJ
        have hzero' := hzero j
        rw [hzeroO j hj] at hzero'
        exact Or.inr ⟨by simp [s,I,hJ],by simp [p,loss,I,he.2.2.2],by omega⟩
      · exact Or.inl (by simp [s,I,hJ])
    rw [hcard] at hcounts'
    exact ⟨count_nn A T j 1,count_nn A T j 2,count_nn A T j 0,count_nn A (M\T) j 1,count_nn A (M\T) j 2,count_nn A (M\T) j 0,by omega,by omega,by omega,hp',hs'⟩
  have hcost (j : ix n) (hj:j∈O) :
      MyersonSupportMandatorySmall.cost (count A T j 1) (count A T j 2) (count A T j 0) (count A (M\T) j 0) (p j) (s j)≤g j := by
    have he := D.reserves.caps j hj
    have hl := hLoss j
    have hnn := D.reserves.nonneg j
    change 5≤H j ∧ _ ∧ b0 j=2*cz A j+2-6*u j-loss j at he
    have hz := hzero j
    rw [hzeroO j hj] at hz
    change 0≤loss j ∧ loss j≤2 at hl
    have hp' : loss j≤2*p j := by
      by_cases hh:0<loss j
      · rw [show p j=1 by simp [p,I,hh]]
        omega
      · rw [show p j=0 by simp [p,I,hh]]
        omega
    have hcz := cz_nn A j
    unfold MyersonSupportMandatorySmall.cost
    change _≤MyersonSupportSurplusNetwork.g A X O b0 H T j
    rw [MyersonSupportSurplusNetwork.raw A X O T b0 H ha hTX j hj]
    by_cases hJ:j∈J
    · have hsp := D.reserves.special j hJ
      simp only [s,I,hJ,ite_true]
      omega
    · simp only [s,I,hJ,ite_false,show (0:ℤ)≠1 by decide]
      by_cases hz0:cz A j=0
      · have hu := (D.reserves.dense j hj hz0).2
        have hzz : count A T j 0+count A (M\T) j 0=0 := by omega
        rw [hzz]
        norm_num
        omega
      · have hbase := D.reserves.twoBase j hj hJ (by omega)
        have hzz : count A T j 0+count A (M\T) j 0≠0 := by omega
        rw [if_neg hzz]
        omega
  have hsmall := MyersonSupportMandatorySmall.all_small (ι:=↥O)
    (fun j=>count A T j.1 1) (fun j=>count A T j.1 2) (fun j=>count A T j.1 0)
    (fun j=>count A (M\T) j.1 1) (fun j=>count A (M\T) j.1 2) (fun j=>count A (M\T) j.1 0)
    (fun j=>p j.1) (fun j=>s j.1) h rr aC bC q sm hh (by omega)
    (count_nn A M j0 1) (count_nn A M j0 2) ⟨hpos,hab⟩ (by omega) hmod
    ⟨hq.1,hq.2,by omega⟩ (by unfold sm; rw [hC0]; congr 2; omega)
    (by dsimp [sm]; omega) (by rw [Fintype.card_coe]; exact hO)
    (by rw [sum_coe_sort O (fun j=>count A T j 0)]; exact hcountsO.1)
    (by rw [sum_coe_sort]; exact hpp) (by rw [sum_coe_sort]; exact hpp2)
    (by rw [sum_coe_sort]; exact hss) (by rw [sum_coe_sort O (fun j=>count A T j 0),sum_coe_sort O (fun j=>count A T j 1)]; exact hcountsO.2)
    (fun j=>hAd j.1 j.2)
    (by intro h7 r8 a2 b2 q6 j; have he := hfree h7 r8 a2 b2 q6; simp [s,I,he])
  rw [sum_coe_sort O (fun j=>MyersonSupportMandatorySmall.cost (count A T j 1) (count A T j 2) (count A T j 0) (count A (M\T) j 0) (p j) (s j))] at hsmall
  have hs := sum_le_sum (s:=O) (fun j hj=>hcost j hj)
  exact hsmall.trans hs

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f1_small_mandatory_actual
