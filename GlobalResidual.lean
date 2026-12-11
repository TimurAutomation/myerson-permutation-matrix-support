module
public import ASingleMark
public import ACutCompletion
public import ANegativeCuts
public import IntervalCombine
public import RoundedCertificate
public import MandatoryAdmissionFactored

namespace MyersonSupportGlobalFrontier
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportModOne MyersonSupportAReserve
variable {n : ℕ}

@[expose] public def SmallGoal : Prop :=
  ∀ m : ℕ, 2≤m → m≤3 → ∀ A : ix (3*m) → ix (3*m) → ℤ,
    Residues A → Margins A 1 → Within A (4*m)

def ForwardGoal : Prop :=
  ∀ m : ℕ, 4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Forward A r c → Within A (4*m)

def BackwardGoal : Prop :=
  ∀ m : ℕ, 4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Backward A r c → Within A (4*m)

-- Actual forward witness: retain the excess-zero bound even if the same
-- statuses also give a backward cut. No such inference from backward alone.
theorem forward_excess (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (ha : Residues A) (hw : WeakA A r c) (hF : Forward A r c) :
    (∑ j, I (c j=0)*max (cz A j-1) 0)≤repeatCount A r c-2*cnt c 2+2*cnt r 0-3 := by
  obtain ⟨hr,hc,he,hf,hmod,hG,hh,hd,hdir⟩ := hw
  have hq : cnt c 1=0 := by
    unfold cnt
    apply sum_eq_zero
    intro j _
    rcases hc j with h|h <;> simp [I,h]
  have hc' : ∀ j,0≤c j ∧ c j≤2 := fun j=>by rcases hc j with h|h <;> omega
  have hc0 := cnt_sum c hc'
  have hr0 := cnt_sum r hr
  have hb := defect_count_bound A r c ha hc
  have hE0 : 0≤MyersonSupportReserveCut.E A r c := by
    unfold MyersonSupportReserveCut.E outsideMass
    apply sum_nonneg
    intro i _
    apply mul_nonneg (ind_bounds _).1
    apply sum_nonneg
    intro j _
    apply mul_nonneg (ind_bounds _).1
    unfold base
    split <;> (try split) <;> omega
  have hcharge := forward_charge A r c ha hr hc
  unfold Forward at hF
  have hK : OutsideReserve A c≤repeatCount A r c-2*cnt c 2+2*cnt r 0-3 := by omega
  have hle : (∑ j,I (c j=0)*max (cz A j-1) 0)≤OutsideReserve A c := by
    unfold OutsideReserve
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (ind_bounds _).1
    have hk := k_w (cz A j) (cz_nn A j)
    omega
  exact hle.trans hK

-- Entire exact worst-case assertion is equivalent to these three tasks.
-- SmallGoal covers sizes 6 and 9 only; no use of numerical UNSAT.
theorem global_sharp_iff_three_goals :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
      SmallGoal ∧ ForwardGoal ∧ BackwardGoal := by
  rw [global_sharp_iff_residual]
  constructor
  · intro h
    exact ⟨fun m hm _ A ha hM=>h m hm A ha hM,
      fun m hm A r c ha hM hw hF=>h m (by omega) A ha hM,
      fun m hm A r c ha hM hw hB=>h m (by omega) A ha hM⟩
  · rintro ⟨hs,hF,hB⟩ m hm A ha hM
    by_cases hsmall : m≤3
    · exact hs m hm hsmall A ha hM
    have hm4 : 4≤m := by omega
    have localGoal (B : ix (3*m) → ix (3*m) → ℤ) (hBa : Residues B)
        (hBm : Margins B 1) (r c : ix (3*m) → ℤ) (hw : WeakA B r c) : Within B (4*m) := by
      have hdir := hw.2.2.2.2.2.2.2.2
      rcases hdir with h|h
      · exact hF m hm4 B r c hBa hBm hw h.1
      · exact hB m hm4 B r c hBa hBm hw h.1
    rcases signed_or_directional A m (by push_cast; ring) (by omega) ha hM with h|⟨r,c,hw⟩|⟨r,c,hw⟩
    · exact h
    · exact localGoal A ha hM r c hw
    · have ht : Within (trans A) (4*m) :=
        localGoal (trans A) (fun i j=>ha j i) ⟨hM.2,hM.1⟩ r c hw
      exact within_transpose (trans A) (4*m) (fun i j=>ha j i) ht

end MyersonSupportGlobalFrontier
#print axioms MyersonSupportGlobalFrontier.forward_excess
#print axioms MyersonSupportGlobalFrontier.global_sharp_iff_three_goals

namespace MyersonSupportGlobalFrontier
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportModOne MyersonSupportAReserve
variable {n : ℕ}

theorem not_all_repeated (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (m : ℕ) (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m)
    (hm : Margins A 1) : repeatCount A r c < (n:ℤ) := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  have hR : (R.card:ℤ)=repeatCount A r c := MyersonSupportNested.ordRows_card A r c
  have hle : R.card≤n := by simpa using card_le_univ R
  by_contra! h
  have he : R=univ := by
    apply eq_of_subset_of_card_le (subset_univ R)
    rw [card_univ,Fintype.card_fin]
    omega
  have hn0 : 0<n := by omega
  let j : ix n := ⟨0,hn0⟩
  have hp (i : ix n) : A i j=word c j := by
    have hi : i∈R := by simp [he]
    exact ((MyersonSupportNested.ordRows_mem A r c i).1 hi).2 j
  have hc := hm.2 j
  simp_rw [hp,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  have hw : word c j=1 ∨ word c j=2 := by unfold word; split <;> omega
  rcases hw with e|e <;> rw [e] at hc <;> omega

@[expose] public def ForwardMulti : Prop :=
  ∀ m : ℕ,4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Forward A r c →
    repeatCount A r c≤(3*(m:ℤ))-2 → Within A (4*m)

@[expose] public def BackwardMulti : Prop :=
  ∀ m : ℕ,4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Backward A r c →
    repeatCount A r c≤(3*(m:ℤ))-2 → Within A (4*m)

theorem forward_iff_multi : ForwardGoal ↔ ForwardMulti := by
  constructor
  · intro h m hm A r c ha hM hw hF _
    exact h m hm A r c ha hM hw hF
  · intro h m hm A r c ha hM hw hF
    have hn : ((3*m:ℕ):ℤ)=3*(m:ℤ) := by push_cast; ring
    have hh := not_all_repeated A r c m hn hm hM
    by_cases h1 : repeatCount A r c=((3*m:ℕ):ℤ)-1
    · exact MyersonSupportASingleMark.actual_one_mark A r c m hn hm ha hM hw h1
    · exact h m hm A r c ha hM hw hF (by omega)

theorem backward_iff_multi : BackwardGoal ↔ BackwardMulti := by
  constructor
  · intro h m hm A r c ha hM hw hB _
    exact h m hm A r c ha hM hw hB
  · intro h m hm A r c ha hM hw hB
    have hn : ((3*m:ℕ):ℤ)=3*(m:ℤ) := by push_cast; ring
    have hh := not_all_repeated A r c m hn hm hM
    by_cases h1 : repeatCount A r c=((3*m:ℕ):ℤ)-1
    · exact MyersonSupportASingleMark.actual_one_mark A r c m hn hm ha hM hw h1
    · exact h m hm A r c ha hM hw hB (by omega)

public theorem global_sharp_iff_multi : (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
    SmallGoal ∧ ForwardMulti ∧ BackwardMulti := by
  rw [global_sharp_iff_three_goals,forward_iff_multi,backward_iff_multi]

end MyersonSupportGlobalFrontier
#print axioms MyersonSupportGlobalFrontier.not_all_repeated
#print axioms MyersonSupportGlobalFrontier.forward_iff_multi
#print axioms MyersonSupportGlobalFrontier.backward_iff_multi
#print axioms MyersonSupportGlobalFrontier.global_sharp_iff_multi

#print axioms MyersonSupportClassB.sharp_all
#print axioms MyersonSupportModOne.sharp_modOne
#print axioms MyersonSupportASingleMark.actual_one_mark
#print axioms MyersonSupportIntervalFactor.combine_upper_lower
#print axioms MyersonSupportIntervalFactor.factor_of_normalized_cuts
#print axioms MyersonSupportACutCompletion.signed_of_normalized_cuts
#print axioms MyersonSupportANegativeCuts.negative_multiplicity
#print axioms MyersonSupportANegativeCuts.upper_all_of_positive_normal
#print axioms MyersonSupportRoundedCertificate.rounded_to_signed
#print axioms MyersonSupportMandatorySmall.crude_or_exception
