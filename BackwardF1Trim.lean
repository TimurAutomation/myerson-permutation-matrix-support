module
public import BackwardF1RepairRows
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCUpper MyersonSupportLiftBridge MyersonSupportACutCompletion MyersonSupportUniformCompletion
variable {n : ℕ}

@[expose] public noncomputable def oneDelta (A : ix n→ix n→ℤ) (M Z : Finset (ix n)) (j0 i0 : ix n) (e : ℤ) (i : ix n) : ℤ :=
  I (i∈M ∧ A i j0=1)-I (i∈Z)-e*I (i=i0)

@[expose] public noncomputable def oneNegC (A : ix n→ix n→ℤ) (M Z : Finset (ix n)) (j0 i0 : ix n) (e : ℤ) (i j : ix n) : ℤ :=
  if i∈M ∧ j=j0 then mass (A i j)+oneDelta A M Z j0 i0 e i else 0

public structure OneTrim (A : ix n→ix n→ℤ) (M Z : Finset (ix n)) (j0 i0 : ix n) (e h aC bC : ℤ) : Prop where
  twos : ∀ i∈Z,i∈M ∧ A i j0=2
  one : 0<e → i0∈M ∧ A i0 j0=1
  nonneg : 0≤e
  trim : (Z.card:ℤ)+e=3*((h-aC)/3)-(h-2-aC)
  bound : (Z.card:ℤ)+e≤2

set_option maxHeartbeats 0 in
public theorem one_trim_exists (A : ix n→ix n→ℤ) (M : Finset (ix n)) (j0 : ix n) (h : ℤ)
    (ha : Residues A) (hh:6≤h)
    (hab:count A M j0 1+2*count A M j0 2≤h-5)
    (hmod:(2*h+count A M j0 1+2*count A M j0 2)%3=1) :
    ∃ Z i0 e,OneTrim A M Z j0 i0 e h (count A M j0 1) (count A M j0 2) := by
  classical
  let a := count A M j0 1
  let b := count A M j0 2
  let eps := 3*((h-a)/3)-(h-2-a)
  let B := M.filter (fun i=>A i j0=2)
  let k := min b eps
  have ha0 : 0≤a := count_nn A M j0 1
  have hb0 : 0≤b := count_nn A M j0 2
  have heps : 0≤eps ∧ eps≤2 := by dsimp [eps]; omega
  have hk : 0≤k ∧ k≤b := by dsimp [k]; omega
  have hB : (B.card:ℤ)=b := by unfold B b count; rw [MyersonSupportSurplusSlots.count_filter]
  obtain ⟨Z,hZ,hcard⟩ := exists_subset_card_eq (show k.toNat≤B.card by omega)
  have hc : (Z.card:ℤ)=k := by rw [hcard,Int.toNat_of_nonneg hk.1]
  let e := eps-k
  have he : 0≤e := by dsimp [e,k]; omega
  have htw (i : ix n) (hi:i∈Z) : i∈M ∧ A i j0=2 := mem_filter.mp (hZ hi)
  by_cases he0:e=0
  · exact ⟨Z,j0,e,⟨htw,by omega,he,by change _=eps; omega,by omega⟩⟩
  · have hapos : 0<a := by dsimp [e,k,eps] at *; omega
    obtain ⟨i0,hi,hi1⟩ : ∃ i∈M,A i j0=1 := by
      by_contra! hno
      have hzero : a=0 := by unfold a count; apply sum_eq_zero; intro i hi; simp [I,hno i hi]
      omega
    exact ⟨Z,i0,e,⟨htw,fun _=>⟨hi,hi1⟩,he,by change _=eps; omega,by omega⟩⟩

set_option maxHeartbeats 0 in
public theorem one_trim_properties (A : ix n→ix n→ℤ) (M Z : Finset (ix n)) (j0 i0 : ix n) (e h : ℤ)
    (ha : Residues A)
    (D : OneTrim A M Z j0 i0 e h (count A M j0 1) (count A M j0 2)) :
    let δ := oneDelta A M Z j0 i0 e
    let G := oneNegC A M Z j0 i0 e
    (∀ i,-1≤δ i ∧ δ i≤I (i∈M ∧ A i j0=1) ∧ (i∉M ∨ A i j0=0→δ i=0)) ∧
    (∀ S : Finset (ix n),-2≤∑ i∈S,δ i) ∧
    (∀ S : Finset (ix n),(∑ i∈S,δ i)≤-2→2≤count A S j0 2) ∧
    (∀ i j,0≤G i j ∧ G i j≤3 ∧ (A i j=0 ∨ i∉M ∨ j≠j0→G i j=0)) ∧
    (∀ i∈M,(∑ j,G i j)=mass (A i j0)+δ i) ∧
    (∀ i∈M,(∑ j,two (A i j) (G i j))=I (A i j0=2)-I (i∈Z)) ∧
    (∑ i,δ i)=count A M j0 1-(Z.card:ℤ)-e := by
  classical
  dsimp
  let δ := oneDelta A M Z j0 i0 e
  let G := oneNegC A M Z j0 i0 e
  have hZsub : Z⊆M := fun i hi=>(D.twos i hi).1
  have he := D.nonneg
  have hb := D.bound
  have hz0 : 0≤(Z.card:ℤ) := by positivity
  have he2 : e≤2 := by omega
  have hpt (i : ix n) :
      -1≤δ i ∧ δ i≤I (i∈M ∧ A i j0=1) ∧ (i∉M ∨ A i j0=0→δ i=0) := by
    by_cases hi:i∈Z
    · have h := D.twos i hi
      have h0 : e*I (i=i0)=0 := by
        by_cases h':i=i0
        · have hz : e=0 := by by_contra! hh; have :=D.one (by omega); subst i; omega
          simp [hz]
        · simp [I,h']
      have hδ : δ i= -1 := by unfold δ oneDelta; rw [h0]; simp [I,hi,h.1,h.2]
      rw [hδ]
      refine ⟨by omega,by have :=ind_bounds (i∈M ∧ A i j0=1); omega,?_⟩
      rintro (hn|hn)
      · exact False.elim (hn h.1)
      · omega
    · by_cases hi0:i=i0 ∧ 0<e
      · have ho := D.one hi0.2
        have hδ : δ i=1-e := by rw [hi0.1] at hi ⊢; simp [δ,oneDelta,I,hi,ho.1,ho.2]
        have hI : I (i∈M ∧ A i j0=1)=1 := by simp [I,hi0.1,ho.1,ho.2]
        rw [hδ,hI]
        refine ⟨by omega,by omega,?_⟩
        rintro (hn|hn)
        · exact False.elim (hn (hi0.1.symm ▸ ho.1))
        · rw [hi0.1,ho.2] at hn
          omega
      · have h0 : e*I (i=i0)=0 := by
          by_cases h':i=i0
          · have he0 : e=0 := by by_contra! hh; exact hi0 ⟨h',by omega⟩
            simp [he0]
          · simp [I,h']
        have hδ : δ i=I (i∈M ∧ A i j0=1) := by unfold δ oneDelta; rw [h0]; simp [I,hi]
        rw [hδ]
        refine ⟨by have :=ind_bounds (i∈M ∧ A i j0=1); omega,le_rfl,?_⟩
        rintro (hn|hn) <;> simp [I,hn]
  have hsumBounds (S : Finset (ix n)) : -2≤∑ i∈S,δ i := by
    have hZ : (∑ i∈S,I (i∈Z))≤(Z.card:ℤ) := by
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _=>(ind_bounds (i∈Z)).1)).trans_eq (MyersonSupportZeroBoost.sum_indicator Z)
    have hI : (∑ i∈S,I (i=i0))≤1 := by
      have hs := sum_le_sum_of_subset_of_nonneg (subset_univ S) (f:=fun i=>I (i=i0)) (fun i _ _=>(ind_bounds _).1)
      simpa [I] using hs
    have hnn := sum_nonneg (s:=S) (fun i _=>(ind_bounds (i∈M ∧ A i j0=1)).1)
    have hp := mul_le_mul_of_nonneg_left hI he
    unfold δ oneDelta
    rw [sum_sub_distrib,sum_sub_distrib,←mul_sum]
    omega
  have hstrong (S : Finset (ix n)) (hbad:(∑ i∈S,δ i)≤-2) : 2≤count A S j0 2 := by
    have he0 : e=0 := by
      by_contra! he0
      have ho := D.one (by omega)
      have hpt' (i : ix n) : -I (i∈Z)-max 0 (e-1)*I (i=i0)≤δ i := by
        by_cases hi:i=i0
        · subst i
          have hn : i0∉Z := fun hi=>by have :=(D.twos i0 hi).2; omega
          simp [δ,oneDelta,I,hn,ho.1,ho.2]; omega
        · simp [δ,oneDelta,I,hi]; split <;> (try split) <;> omega
      have hs := sum_le_sum (s:=S) (fun i _=>hpt' i)
      rw [sum_sub_distrib,sum_neg_distrib,←mul_sum] at hs
      have hZ : (∑ i∈S,I (i∈Z))≤(Z.card:ℤ) := by
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _=>(ind_bounds (i∈Z)).1)).trans_eq (MyersonSupportZeroBoost.sum_indicator Z)
      have hI : (∑ i∈S,I (i=i0))≤1 := by
        have hs := sum_le_sum_of_subset_of_nonneg (subset_univ S) (f:=fun i=>I (i=i0)) (fun i _ _=>(ind_bounds _).1)
        simpa [I] using hs
      have hp := mul_le_mul_of_nonneg_left hI (show 0≤max 0 (e-1) by omega)
      omega
    have hpt' (i : ix n) : -I (A i j0=2)≤δ i := by
      by_cases hi:i∈Z
      · have ho := D.twos i hi
        simp [δ,oneDelta,I,hi,ho.1,ho.2,he0]
      · simp [δ,oneDelta,I,hi,he0]; split <;> split <;> omega
    have hs := sum_le_sum (s:=S) (fun i _=>hpt' i)
    rw [sum_neg_distrib] at hs
    change -(count A S j0 2)≤_ at hs
    omega
  have hlocal (i j : ix n) : 0≤G i j ∧ G i j≤3 ∧ (A i j=0 ∨ i∉M ∨ j≠j0→G i j=0) := by
    by_cases h:i∈M ∧ j=j0
    · obtain ⟨hi,hj⟩ := h
      subst j
      have hp := hpt i
      have ha' := ha i j0
      have hc : A i j0=0 ∨ A i j0=1 ∨ A i j0=2 := by omega
      have hG : G i j0=mass (A i j0)+δ i := by simp [G,oneNegC,hi,δ]
      rw [hG]
      rcases hc with h0|h1|h2
      · have hδ := hp.2.2 (Or.inr h0)
        simp [h0,mass,hδ]
      · have hδ : δ i≤1 := hp.2.1.trans (ind_bounds _).2
        simp [h1,mass,hi]
        omega
      · have hδ : δ i≤0 := by simpa [I,h2] using hp.2.1
        simp [h2,mass,hi]
        omega
    · simp [G,oneNegC,h]
  have hsum (i : ix n) (hi:i∈M) : (∑ j,G i j)=mass (A i j0)+δ i := by
    rw [sum_eq_single j0]
    · simp [G,oneNegC,hi,δ]
    · intro j _ hj; simp [G,oneNegC,hj]
    · simp
  have htwo (i : ix n) (hi:i∈M) : (∑ j,two (A i j) (G i j))=I (A i j0=2)-I (i∈Z) := by
    rw [sum_eq_single j0]
    · by_cases h2:A i j0=2
      · have he' : e*I (i=i0)=0 := by
          by_cases h:i=i0
          · have he0 : e=0 := by by_contra! he0; have :=D.one (by omega); subst i; omega
            simp [he0]
          · simp [I,h]
        unfold G oneNegC
        simp only [hi,true_and,ite_true,two,h2,mass,show (2:ℤ)≠0 by decide,ite_false]
        unfold oneDelta
        rw [he']
        simp [I,h2,sub_eq_add_neg]
      · have hn : i∉Z := fun hi=>(h2 (D.twos i hi).2)
        simp [two,h2,I,hn]
    · intro j _ hj; simp [G,oneNegC,hj,two]
    · simp
  have hsumδ : (∑ i,δ i)=count A M j0 1-(Z.card:ℤ)-e := by
    unfold δ oneDelta
    rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,MyersonSupportZeroBoost.sum_indicator]
    have hI : (∑ i,I (i=i0))=1 := by simp [I]
    rw [hI,mul_one]
    have hs : (∑ i,I (i∈M ∧ A i j0=1))=count A M j0 1 := by
      unfold count
      symm
      calc
        _ = ∑ i∈M,I (i∈M ∧ A i j0=1) := sum_congr rfl (fun i hi=>by simp [I,hi])
        _ = _ := sum_subset (subset_univ M) (fun i _ hi=>by simp [I,hi])
    rw [hs]
  exact ⟨hpt,hsumBounds,hstrong,hlocal,hsum,htwo,hsumδ⟩

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.one_trim_exists
#print axioms MyersonSupportBackwardWeights.one_trim_properties
