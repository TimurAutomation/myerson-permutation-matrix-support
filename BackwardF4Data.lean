module
public import BackwardSlotCuts
public import NoSurplusRepair
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry MyersonSupportAReserve
variable {n : ℕ}

-- Nonnegative C credit follows from the actual column residue,
-- rather than from the existence of a positive factor.
public theorem reserveC_nn (A G : ix n→ix n→ℤ) (M R : Finset (ix n)) (c : ix n→ℤ) (m : ℕ)
    (ha : Residues A) (hm : Margins A 1) (hn : (n:ℤ)=3*(m:ℤ)) (hm2 : 2≤m)
    (hM : M=univ\R) (hrep : ∀ i∈R,A i=word c)
    (S : ℤ) (hS : S≤(R.card:ℤ)-4)
    (hδ : ∀ j∈Cset c,delta A G M j≤S) (j : ix n) :
    0≤reserveC A G M c (R.card:ℤ) j := by
  classical
  by_cases hj:j∈Cset c
  · have hc := (mem_filter.mp hj).2
    have hh := MyersonSupportSurplusColumns.column_counts A c R M j hM hrep
    simp [I,hc] at hh
    have ht := line_counts (fun i=>A i j) m hn hm2 (fun i=>ha i j) (hm.2 j)
    dsimp at ht
    have hz : cnt (fun i=>A i j) 0=cz A j := rfl
    have hac : 0≤MyersonSupportSurplusColumns.ac A M j := sum_nonneg (fun _ _=>(ind_bounds _).1)
    have hzn := cz_nn A j
    have hδ' := hδ j hj
    simp [reserveC,hj]
    omega
  · simp [reserveC,hj]

public theorem f4_data (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf4 : 4≤cnt c 2)
    (K : Finset (ix n)) (x y t d l L : ix n→ℤ) (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (J T : Finset (ix n)) (u b H : ix n→ℤ)
    (D : ActualCut A (MyersonSupportNested.ordRows A r c) (univ\MyersonSupportNested.ordRows A r c) K c x y t d l L U V W Z φ J T u b H true) :
    let R := MyersonSupportNested.ordRows A r c
    let M := (univ:Finset (ix n))\R
    let C := Cset c
    let X := active M d
    let S := ∑ i∈M,excess A c i
    let G := fixed A M c U V W Z
    let R0 := ∑ j,(u j+reserveC A G M c (R.card:ℤ) j)
    MyersonSupportNoSurplusGeometry.Data A R C X J u b H (slotLoss W) S R0 ∧
    T⊆X ∧ T.Nonempty ∧
    (∑ j∈outsideCols C,MyersonSupportSurplusNetwork.g A X (outsideCols C) b H T j)+3*R0<4*(T.card:ℤ) := by
  classical
  dsimp
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  let C := Cset c
  let O := Oset c
  let X := active M d
  let S := ∑ i∈M,excess A c i
  let G := fixed A M c U V W Z
  let R0 := ∑ j,(u j+reserveC A G M c (R.card:ℤ) j)
  let C0 := ∑ j,reserveC A G M c (R.card:ℤ) j
  let loss := slotLoss W
  have hc := hw.2.1
  have hC : (C.card:ℤ)=cnt c 2 := cardC c
  have hf : 4≤(C.card:ℤ) := by omega
  have hCne : C.card≠1 := by omega
  have hO : O=outsideCols C := complement c hc
  have hM : (M.card:ℤ)=(n:ℤ)-(R.card:ℤ) := by
    unfold M
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
  have hrep (i : ix n) (hi:i∈R) : A i=word c := by
    funext j
    exact ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
  obtain ⟨hEx,hS0,hSb,hh,_⟩ := MyersonSupportSurplusAdmission.actual_resource A r c m hn ha hm hw hb
  change (∀ i∈M,0≤excess A c i ∧ (rz A i=0→1≤excess A c i)) at hEx
  change S≤(R.card:ℤ)-2*(C.card:ℤ)-3 at hSb
  change 2*(C.card:ℤ)+3≤(R.card:ℤ) at hh
  have hp := D.plans
  have hzero := D.zero
  have hweights := D.weights
  have hres := D.reserves
  change (∀ i∈M,Plan (F A c i) (MyersonSupportSurplusAdmission.T A c i) (a A c i) (MyersonSupportSurplusAdmission.b A c i) (rz A i) (C.card:ℤ) (O.card:ℤ) (excess A c i) (x i) (y i) (t i) (d i) (l i) (L i)) at hp
  change Weights A M K c x y t L U V W Z φ at hweights
  change ReserveData A O J (slackO A G M (R.card:ℤ)) loss u b H C0 true at hres
  obtain ⟨hδ,hδC,hLoss,_,hLossSum,_,hLossCut⟩ := correction_budget A M K c x y t d l L U V W Z φ ha hc hp hEx hweights
  have hCnn (j : ix n) : 0≤reserveC A G M c (R.card:ℤ) j :=
    reserveC_nn A G M R c m ha hm hn (by omega) rfl hrep S (by omega) hδC j
  have hC0nn : 0≤C0 := sum_nonneg (fun j _=>hCnn j)
  have hR0 : R0=C0+∑ j∈O,u j := by
    unfold R0 C0
    rw [sum_add_distrib,add_comm]
    congr 1
    symm
    apply sum_subset (subset_univ O)
    intro j _ hj
    exact (hres.outside j hj).1
  have hXT : T⊆X := D.activeSub
  have hXm (i : ix n) (hi:i∈X) : i∈M := (mem_filter.mp hi).1
  have hmark (i : ix n) (hi:i∈X) : i∉R := (mem_sdiff.mp (hXm i hi)).2
  have hholes (i : ix n) (hi:i∈X) : ∃ j∈C,A i j=0 := by
    have hh' := (hp i (hXm i hi)).activeC hf (mem_filter.mp hi).2
    by_contra! h
    have he (j : ix n) (hj:j∈C) : I (A i j=1)+I (A i j=2)=1 := by
      have ha' := ha i j
      have hn := h j hj
      have hr : A i j=1 ∨ A i j=2 := by omega
      rcases hr with e|e <;> simp [I,e]
    have hs := sum_congr (s₁:=C) rfl he
    rw [sum_add_distrib] at hs
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    change F A c i+MyersonSupportSurplusAdmission.T A c i=(C.card:ℤ) at hs
    omega
  have hData : MyersonSupportNoSurplusGeometry.Data A R C X J u b H loss S R0 := by
    have hres' : ReserveData A (outsideCols C) J (slackO A G M (R.card:ℤ)) loss u b H C0 true := hO ▸ hres
    refine ⟨ha,hf,hh,hmark,hholes,hSb,?_,?_,?_,hres'.zero0,hres'.zero1,hres'.twoBase,hres'.specialSub,hres'.special,hres'.specialCount,?_,?_,?_,?_,?_,?_⟩
    · intro j hj
      have he := hres.nonneg j
      have he' := hres'.caps j hj
      exact ⟨he.1,he.2.1,he'.1,(hLoss j).1,(hLoss j).2⟩
    · intro j hj
      exact (hres'.caps j hj).2.2
    · intro j hj hz
      exact (hres'.dense j hj hz).1
    · rw [←hO,hR0]; omega
    · rw [hR0]; exact hres.countBudget
    · rw [←hO]; exact hLossSum hCne
    · intro T hT
      have he := hLossCut T (hT.trans (filter_subset _ _)) (fun i hi=>(mem_filter.mp (hT hi)).2)
      change (∑ j∈O,loss j)≤2*((M.card:ℤ)-(T.card:ℤ)) at he
      rw [←hO]; omega
    · intro T hT
      have he := blocked_cut A M K T c x y t d l L U V W Z φ hp hweights hT
      have hR : R.card≤n := by simpa using card_le_univ R
      have hM' : M.card=n-R.card := by unfold M; simp [card_sdiff,inter_univ]
      rw [←hO]; change ((O.filter (fun j=>0<loss j)).card)≤n-R.card-T.card
      change ((O.filter (fun j=>0<loss j)).card)≤M.card-T.card at he
      omega
    · intro h j hj hl hu
      exact hres.exhausted rfl (by omega) j (hO ▸ hj) hl hu
  refine ⟨hData,hXT,D.nonempty,?_⟩
  rcases D.failed with hbad|hbad
  · obtain ⟨i,hi⟩ := D.nonempty
    have he := (hp i (hXm i (hXT hi))).mandatory (hbad.1 i hi)
    omega
  · have he (i : ix n) (hi:i∈T) : 4-F A c i-x i≤4 := by
      have hh := (row_counts A c i ha hc).1
      have hx := (hp i (hXm i (hXT hi))).caps.1
      omega
    have hs := sum_le_sum (s:=T) he
    simp only [sum_const,nsmul_eq_mul] at hs
    rw [←hO]
    change (∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)+3*R0<4*(T.card:ℤ)
    change (∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)+3*R0<∑ i∈T,(4-F A c i-x i) at hbad
    omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.reserveC_nn
#print axioms MyersonSupportBackwardWeights.f4_data
