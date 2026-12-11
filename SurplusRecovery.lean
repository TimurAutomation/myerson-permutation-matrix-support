module
public import SurplusReserve
public import SurplusSmall
namespace MyersonSupportSurplusRecovery
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportConcreteReserve MyersonSupportLaminarRound MyersonSupportProjectedNetwork MyersonSupportBoostFlow MyersonSupportPositiveFlow MyersonSupportSurplusNetwork MyersonSupportSurplusSmall MyersonSupportSurplusReserve
variable {n : ℕ}

theorem reduce_cut (A : ix n → ix n → ℤ) (X O T : Finset (ix n)) (b H : ix n → ℤ) (j : ix n) :
    g A X O b H T j=g A X O b H (T∩X) j := by
  have h1 : (∑ i∈T,if A i j=2 then 0 else MyersonSupportSurplusNetwork.cell A X O i j)=
    ∑ i∈T∩X,if A i j=2 then 0 else MyersonSupportSurplusNetwork.cell A X O i j := by
    symm
    apply sum_subset inter_subset_left
    intro i hi hnot
    have hno : i∉X := fun h=>hnot (mem_inter.mpr ⟨hi,h⟩)
    simp [MyersonSupportSurplusNetwork.cell,hno]
  have h2 : (∑ i∈T,if A i j=2 then MyersonSupportSurplusNetwork.cell A X O i j else 0)=
    ∑ i∈T∩X,if A i j=2 then MyersonSupportSurplusNetwork.cell A X O i j else 0 := by
    symm
    apply sum_subset inter_subset_left
    intro i hi hnot
    have hno : i∉X := fun h=>hnot (mem_inter.mpr ⟨hi,h⟩)
    simp [MyersonSupportSurplusNetwork.cell,hno]
  unfold g colCost
  rw [h1,h2]

theorem cut_mono (A : ix n → ix n → ℤ) (X O T U : Finset (ix n)) (b H : ix n → ℤ)
    (ha : Residues A) (hTU : T⊆U) (j : ix n) :
    g A X O b H T j≤g A X O b H U j := by
  have he (i : ix n) : 0≤MyersonSupportSurplusNetwork.cell A X O i j := by unfold MyersonSupportSurplusNetwork.cell; split <;> simp [(ha i j).1]
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun i=>if A i j=2 then 0 else MyersonSupportSurplusNetwork.cell A X O i j) hTU (fun i _ _=>by split <;> simp [he i])
  have h2 := sum_le_sum_of_subset_of_nonneg (f:=fun i=>if A i j=2 then MyersonSupportSurplusNetwork.cell A X O i j else 0) hTU (fun i _ _=>by split <;> simp [he i])
  unfold g colCost
  omega

theorem all_cuts (A : ix n → ix n → ℤ) (X Y O J : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (u b H loss d l : ix n → ℤ) (D : Data A X Y O J W h f r S u b H loss)
    (hl : ∀ i,0≤l i ∧ l i≤d i) (hd : ∀ i,d i≤4)
    (hd0 : ∀ i∉X,d i=0) (hl0 : ∀ i∉Y,l i=0)
    (hL : 0≤(∑ i,d i)-max 0 ((∑ i,d i)-3*(∑ j,u j))) :
    (∀ T : Finset (ix n),(∑ i∈T,l i)≤∑ j,g A X O b H T j) ∧
    (∀ T : Finset (ix n),(∑ i∈T,d i)≤(∑ j,g A X O b H T j)+(∑ i,d i)-max 0 ((∑ i,d i)-3*(∑ j,u j))) := by
  classical
  constructor
  · intro T
    let V := T∩Y
    have hV : V⊆Y := inter_subset_right
    have he : (∑ i∈T,l i)=∑ i∈V,l i := by
      symm
      apply sum_subset inter_subset_left
      intro i hi hnot
      exact hl0 i (fun h=>hnot (mem_inter.mpr ⟨hi,h⟩))
    rw [he]
    have hs := sum_le_sum (s:=V) (fun i _=>show l i≤4 by have :=hl i; have :=hd i; omega)
    simp only [sum_const,nsmul_eq_mul] at hs
    have hbound : 4*(V.card:ℤ)≤∑ j∈O,g A X O b H V j := by
      by_cases h0:V.card=0
      · rw [h0]
        simp only [Nat.cast_zero,mul_zero]
        exact sum_nonneg (fun j _=>g_nn A X Y O J V W h f r S u b H loss D j)
      · by_cases h1:V.card=1
        · exact mandatory_single A X Y O J V W h f r S u b H loss D hV h1
        · exact mandatory_many A X Y O J V W h f r S u b H loss D hV (by omega)
    have hmono := sum_le_sum (s:=O) (fun j _=>cut_mono A X O V T b H D.residues inter_subset_left j)
    have htot := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>g_nn A X Y O J T W h f r S u b H loss D j)
    omega
  · intro T
    let V := T∩X
    have hV : V⊆X := inter_subset_right
    have he : (∑ i∈T,d i)=∑ i∈V,d i := by
      symm
      apply sum_subset inter_subset_left
      intro i hi hnot
      exact hd0 i (fun h=>hnot (mem_inter.mpr ⟨hi,h⟩))
    have hrow := sum_le_sum (s:=V) (fun i _=>hd i)
    simp only [sum_const,nsmul_eq_mul] at hrow
    have hbound : 4*(V.card:ℤ)≤(∑ j∈O,g A X O b H V j)+3*(∑ j∈O,u j) := by
      by_cases h7:7≤(V.card:ℤ)
      · exact global_large A X Y O J V W h f r S u b H loss D hV h7
      · exact small_global A X Y O J V W h f r S u b H loss D hV (by omega)
    have hmono := sum_le_sum (s:=O) (fun j _=>cut_mono A X O V T b H D.residues inter_subset_left j)
    have htot := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>g_nn A X Y O J T W h f r S u b H loss D j)
    have hutot := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>(D.nonneg j).1)
    have hdnn (i : ix n) : 0≤d i := (hl i).1.trans (hl i).2
    have hdtot := sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _=>hdnn i)
    have hgn := sum_nonneg (s:=univ) (fun j _=>g_nn A X Y O J T W h f r S u b H loss D j)
    omega

-- No flow or integral selection is assumed. The construction of
-- reserves and both cut families is consumed by the original signed lift.
public theorem signed_of_preallocation (A F : ix n → ix n → ℤ) (R X Y O : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (H0 loss : ix n → ℤ) (P Q : ℕ) (v : ix n → ℤ) (vr vc d l : ix n → ℤ)
    (D : PreData A X Y O W h f r S H0 loss)
    (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1) (hR : 0<R.card)
    (hword : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hn : ∀ i,0≤vr i ∧ 0≤vc i) (hv : (∑ i,vr i)=∑ j,vc j)
    (hf : ∀ i j,0≤F i j ∧ F i j+MyersonSupportSurplusNetwork.cell A X O i j≤3 ∧ (A i j=0 → F i j=0))
    (hz : ∀ i∈R,vr i=0 ∧ i∉X ∧ ∀ j,F i j=0)
    (hl : ∀ i,0≤l i ∧ l i≤d i) (hd : ∀ i,d i≤4)
    (hd0 : ∀ i∉X,d i=0) (hl0 : ∀ i∉Y,l i=0)
    (hrows : ∀ i,i∉R →
      rr F i+d i=3*(target (A i) P Q+vr i) ∧
      (rr F i+l i)/3+rc (col A) F i false/3≥3*target (A i) P Q+3*vr i-(P:ℤ))
    (hcolsO : ∀ j∈O,v j=1 ∧ cr F j+H0 j≤3*(target (fun i=>A i j) P Q+vc j) ∧
      target (fun i=>A i j) P Q+vc j-cr F j/3≤(R.card:ℤ) ∧
      cc (col A) F j true+2*cz A j+2-loss j≤3*((P:ℤ)-target (fun i=>A i j) P Q-vc j))
    (hcolsC : ∀ j∉O,v j=2 ∧ cr F j≤3*(target (fun i=>A i j) P Q+vc j) ∧
      target (fun i=>A i j) P Q+vc j-cr F j/3≤(R.card:ℤ) ∧
      2*target (fun i=>A i j) P Q+2*vc j-(P:ℤ)≤cc (col A) F j false/3)
    (hblock : (∑ j,if v j=2 then target (fun i=>A i j) P Q+vc j else 0)-bb (grp v) F true/3≤
       (R.card:ℤ)*((P:ℤ)-target v P Q)) :
    Signed A P Q := by
  classical
  obtain ⟨J,u,b,H,D',hout,hHO⟩ := MyersonSupportSurplusReserve.choose A X Y O W h f r S H0 loss D
  let L := max 0 ((∑ i,d i)-3*(∑ j,u j))
  have hdnn (i : ix n) : 0≤d i := (hl i).1.trans (hl i).2
  have hdn := sum_nonneg (s:=univ) (fun i _=>hdnn i)
  have hun := sum_nonneg (s:=univ) (fun j _=>(D'.nonneg j).1)
  have hL : 0≤L ∧ L≤∑ i,d i := by dsimp [L]; omega
  obtain ⟨hmandatory,hglobal⟩ := all_cuts A X Y O J W h f r S u b H loss d l D' hl hd hd0 hl0 (by omega)
  apply signed_of_boost_cuts A F (MyersonSupportSurplusNetwork.cell A X O) R v P Q vr vc u l d b H L D.residues hm hmod hR hword hrep
    (fun i=>⟨(hn i).1,(hn i).2,(D'.nonneg i).1⟩) hv ?_ ?_ hl (fun j=>⟨(D'.nonneg j).2.1,(D'.nonneg j).2.2.1⟩) hL ?_ ?_ ?_ hblock hmandatory hglobal
  · intro i j
    have he := hf i j
    have hcell : 0≤MyersonSupportSurplusNetwork.cell A X O i j := by unfold MyersonSupportSurplusNetwork.cell; split <;> simp [(D.residues i j).1]
    refine ⟨he.1,hcell,he.2.1,?_⟩
    intro ha
    exact ⟨he.2.2 ha,by simp [MyersonSupportSurplusNetwork.cell,ha]⟩
  · intro i hi
    have he := hz i hi
    exact ⟨he.1,fun j=>⟨he.2.2 j,by simp [MyersonSupportSurplusNetwork.cell,he.2.1]⟩⟩
  · intro i hi
    exact ⟨le_of_eq (hrows i hi).1,(hrows i hi).2⟩
  · intro j
    by_cases hj:j∈O
    · obtain ⟨hv,hc,hup,htw⟩ := hcolsO j hj
      have hh := hHO j hj
      have hb := (D'.caps j hj).2
      have hu := (D'.nonneg j).1
      simp only [hv,show (1:ℤ)≠2 by decide,ite_false]
      omega
    · obtain ⟨hv,hc,hup,htw⟩ := hcolsC j hj
      obtain ⟨hu,hb,hH⟩ := hout j hj
      simp only [hv,ite_true,hu,hb,hH]
      omega
  · have he (i : ix n) : rr F i+d i=3*(if i∈R then 0 else target (A i) P Q+vr i) := by
      by_cases hi:i∈R
      · have h := hz i hi
        simp [rr,hi,h.2.2,hd0 i h.2.1]
      · simp [hi,(hrows i hi).1]
    have hs := sum_congr (s₁:=univ) rfl (fun i _=>he i)
    rw [sum_add_distrib,←mul_sum] at hs
    change total F+(∑ i,d i)=_ at hs
    dsimp [L]
    omega

end MyersonSupportSurplusRecovery
#print axioms MyersonSupportSurplusRecovery.all_cuts
#print axioms MyersonSupportSurplusRecovery.signed_of_preallocation
