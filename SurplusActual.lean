module
public import SurplusColumns
public import SurplusFixedRows
namespace MyersonSupportSurplusActual
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportSurplusSlots MyersonSupportSurplusWeights MyersonSupportSurplusPreData MyersonSupportSurplusRecovery MyersonSupportSurplusColumns MyersonSupportSurplusFixedRows
variable {n : ℕ}

public theorem actual_backward_surplus (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m)
    (ha : Residues A) (hm : Margins A 1) (hw : WeakA A r c) (hb : Backward A r c)
    (hmulti : repeatCount A r c≤(n:ℤ)-2)
    (hs : ∃ i,i∉MyersonSupportNested.ordRows A r c ∧ hasSurplus A c i) :
    Within A (4*m) := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := univ\R
  let h : ℤ := R.card
  let f : ℤ := (Cset c).card
  let r' : ℤ := M.card
  let S := ∑ i∈M,excess A c i
  have hc := hw.2.1
  have hR : h=repeatCount A r c := MyersonSupportNested.ordRows_card A r c
  have hM : r'=(n:ℤ)-h := by
    unfold r' M h
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
  have hO : ((Oset c).card:ℤ)=h+r'-f := by
    rw [cardO c hc,←cardC]
    omega
  have hr2 : 2≤r' := by omega
  have hrep (i : ix n) (hi:i∈R) : A i=word c := by
    funext j
    exact ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
  obtain ⟨W,hW,hsur⟩ := hs
  have hWM : W∈M := by simp [M,R,hW]
  obtain ⟨hEx,hS0,hSb,hh,hresources⟩ := actual_resource A r c m hn ha hm hw hb
  obtain ⟨hf7,hh10,hz,hWs⟩ := hresources W hWM hsur
  have hF4 : 4<F A c W := by
    have hr := row_counts A c W ha hc
    unfold hasSurplus at hsur
    omega
  have hf7' : 7≤f := hf7
  have hh10' : 2*f+10≤h := hh10
  have hSb' : S≤h-2*f-3 := hSb
  have ho : 5≤((Oset c).card:ℤ) := by omega
  have hfP : f≤2*(m:ℤ)+2 := by omega
  have hRpos : 0<R.card := by omega
  obtain ⟨V,φ,hV,hV0,hVcard,hφ,hinj,hbudget⟩ :=
    slots A c M W h f r' S ha hc hm (by omega) rfl hO hh10' hf7' rfl hr2 rfl hSb' hEx hWM ⟨hz,hWs⟩
  obtain ⟨L,B,hL,hsL,hB,hsB⟩ := choose_weights A c M ha hc hm (by omega) hf7 ho
  have hdb (i : ix n) : db A c M i=0 ∨ db A c M i=2 := by
    by_cases hi:i∈M
    · exact (point_budget A c M i ha hc hm (by omega) hf7 ho hi (hEx i hi).1).2.2.2.1
    · simp [db,hi]
  have htr (i : ix n) : 0≤tr A c M i := by
    rw [←hsL]
    exact sum_nonneg (fun j _=>(hL i j).1)
  have hvr (i : ix n) : 0≤vr A c M i := by
    by_cases hi:i∈M
    · exact (point_budget A c M i ha hc hm (by omega) hf7 ho hi (hEx i hi).1).2.1
    · simp [vr,hi]
  have hD := predata A B c M V φ W h f r' S ha hc hf7' hh10' hr2 hO rfl hWM ⟨hz,hF4,hWs⟩ rfl hSb' hEx hV hV0 hVcard hφ hinj hbudget hdb htr hB hsB
  have hrows := fixed_rows A L B c M φ m hn hm4 ha hc hm hf7 ho hfP (fun i hi=>(hEx i hi).1)
    (fun i hi=>⟨(mem_sdiff.mp (hφ i hi).1).1,(hφ i hi).2⟩) hL hsL hB hsB
  have hcols := fixed_columns A L B c R M V φ m hn hm4 ha hc hm rfl hrep S rfl hSb' (by omega) hf7 (by omega) hEx hV hVcard hφ hbudget hdb hL hsL hB hsB
  dsimp at hrows hcols
  let G := fixed A L B c M φ
  let P : ℕ := 2*m+2
  let Q : ℕ := 2*m-2
  let vc (j : ix n) := I (j∈V)
  have hmod : ((P:ℤ)-(Q:ℤ))%3=1 := by
    dsimp [P,Q]
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    omega
  have hpq : P+Q≤4*m := by dsimp [P,Q]; omega
  have hv : (∑ i,vr A c M i)=∑ j,vc j := by
    have he : (∑ i,vr A c M i)=∑ i∈M,vr A c M i := by
      symm
      apply sum_subset (subset_univ M)
      intro i _ hi
      simp [vr,hi]
    rw [he,←hVcard]
    exact (MyersonSupportZeroBoost.sum_indicator V).symm
  have hword (j : ix n) : word c j=1 ∨ word c j=2 := by by_cases hj:c j=2 <;> simp [word,hj]
  have hmark (i : ix n) : i∈M ↔ i∉R := by simp [M]
  have hfcell (i j : ix n) : 0≤G i j ∧ G i j+MyersonSupportSurplusNetwork.cell A (active A c M) (Oset c) i j≤3 ∧ (A i j=0 → G i j=0) := by
    have he := hrows.1 i j
    refine ⟨he.1,?_,he.2.2⟩
    unfold MyersonSupportSurplusNetwork.cell
    split
    · rename_i h
      change fixed A L B c M φ i j+A i j≤3
      rw [hrows.2.2.1 i j h.1 h.2]
      have ht := ha i j
      have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
      rcases hh with e|e|e <;> norm_num [mass,e]
    · simpa only [add_zero] using he.2.1
  have hzero (i : ix n) (hi:i∈R) : vr A c M i=0 ∧ i∉active A c M ∧ ∀ j,G i j=0 := by
    have hnM : i∉M := by simp [M,hi]
    have he := hrows.2.1 i hnM
    exact ⟨he.1,by simp [active,hnM],he.2.2⟩
  have hrow' (i : ix n) (hi:i∉R) := hrows.2.2.2.2 i ((hmark i).2 hi)
  have hsigned := signed_of_preallocation A G R (active A c M) (mand A c M) (Oset c) W h f r' S
    (H0 A B c M φ h) (loss A c M V φ) P Q (word c) (vr A c M) vc (d A c M) (l A c M)
    hD hm hmod hRpos hword hrep (fun i=>⟨hvr i,(ind_bounds _).1⟩) hv hfcell hzero
    (fun i=>⟨(hrows.2.2.2.1 i).1,(hrows.2.2.2.1 i).2.1⟩)
    (fun i=>(hrows.2.2.2.1 i).2.2) (fun i hi=>by simp [d,hi]) (fun i hi=>by simp [l,hi])
    hrow' hcols.1 hcols.2.1 hcols.2.2
  exact ⟨P,Q,hpq,hsigned⟩

end MyersonSupportSurplusActual
#print axioms MyersonSupportSurplusActual.actual_backward_surplus
