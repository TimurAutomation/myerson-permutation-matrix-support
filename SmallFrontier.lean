module
public import SmallDirectional
namespace MyersonSupportSmallDirectional
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportModOne MyersonSupportAReserve MyersonSupportGlobalFrontier
variable {n : ℕ}

public theorem not_all_repeated_all (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (m : ℕ) (hn : (n:ℤ)=3*(m:ℤ)) (hm2 : 2≤m)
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


-- Small sizes reduce to exactly one marked column, and at least two
-- exceptional rows; no finite enumeration is needed for this implication.
def SmallForward : Prop :=
  ∀ m : ℕ, 2≤m → m≤3 → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Forward A r c →
    cnt c 2=1 → repeatCount A r c≤3*(m:ℤ)-2 → Within A (4*m)

-- At n=6 there is no actual multi-mark Backward case. At n=9 it has
-- precisely one marked column and 5, 6, or 7 repeated rows.
def SmallBackward : Prop :=
  ∀ (A : ix 9 → ix 9 → ℤ) (r c : ix 9 → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Backward A r c →
    cnt c 2=1 → 5≤repeatCount A r c → repeatCount A r c≤7 → Within A 12

theorem smallGoal_iff_directional : SmallGoal ↔ SmallForward ∧ SmallBackward := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro m hm hm3 A r c ha hM _ _ _ _
      exact h m hm hm3 A ha hM
    · intro A r c ha hM _ _ _ _ _
      exact h 3 (by decide) (by decide) A ha hM
  · rintro ⟨hF,hB⟩ m hm hm3 A ha hM
    have hn : ((3*m:ℕ):ℤ)=3*(m:ℤ) := by push_cast; ring
    have localGoal (B : ix (3*m) → ix (3*m) → ℤ) (hBa : Residues B)
        (hBm : Margins B 1) (r c : ix (3*m) → ℤ) (hw : WeakA B r c) : Within B (4*m) := by
      have hh := not_all_repeated_all B r c m hn hm hBm
      by_cases h1 : repeatCount B r c=((3*m:ℕ):ℤ)-1
      · exact actual_one_mark_all B r c m hn hm hBa hBm hw h1
      have hmulti : repeatCount B r c≤3*(m:ℤ)-2 := by omega
      have hfpos := hw.2.2.2.1
      have hfmod := hw.2.2.2.2.1
      have hrep := hw.2.2.2.2.2.2.1
      have hf : cnt c 2=1 := by omega
      rcases hw.2.2.2.2.2.2.2.2 with h|h
      · exact hF m hm hm3 B r c hBa hBm hw h.1 hf hmulti
      · have hb := MyersonSupportBackwardAdmission.resource B r c hBa hw h.1
        have hmin : 5≤repeatCount B r c := by omega
        have hm_eq : m=3 := by omega
        subst m
        exact hB B r c hBa hBm hw h.1 hf hmin (by omega)
    rcases signed_or_directional_all A m hn (by omega) ha hM with h|⟨r,c,hw⟩|⟨r,c,hw⟩
    · exact h
    · exact localGoal A ha hM r c hw
    · have ht : Within (trans A) (4*m) :=
        localGoal (trans A) (fun i j=>ha j i) ⟨hM.2,hM.1⟩ r c hw
      exact within_transpose (trans A) (4*m) (fun i j=>ha j i) ht

theorem global_sharp_iff_small_directional :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
      (SmallForward ∧ SmallBackward) ∧ ForwardNonzero ∧ BackwardNonzeroNoSurplus := by
  rw [global_sharp_iff_no_surplus,smallGoal_iff_directional]

end MyersonSupportSmallDirectional
#print axioms MyersonSupportSmallDirectional.smallGoal_iff_directional
#print axioms MyersonSupportSmallDirectional.global_sharp_iff_small_directional
