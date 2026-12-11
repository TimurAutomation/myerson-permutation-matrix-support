module
public import SmallSixActual
public import ExceptionalSum
namespace MyersonSupportSmallDirectional
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportModOne MyersonSupportAReserve MyersonSupportGlobalFrontier

-- No residual actual witness at n=6. This is the full original upper
-- bound for margin 1, using the all-size cut and reconstruction.
theorem six_within (A : ix 6 → ix 6 → ℤ)
    (ha : Residues A) (hM : Margins A 1) : Within A 8 := by
  have localGoal (B : ix 6 → ix 6 → ℤ) (hBa : Residues B) (hBm : Margins B 1)
      (r c : ix 6 → ℤ) (hw : WeakA B r c) : Within B 8 := by
    have hh := not_all_repeated_all B r c 2 (by decide) (by decide) hBm
    by_cases h1 : repeatCount B r c=5
    · exact actual_one_mark_all B r c 2 (by decide) (by decide) hBa hBm hw (by simpa using h1)
    have hmulti : repeatCount B r c≤4 := by norm_num at hh; omega
    have hfpos := hw.2.2.2.1
    have hfmod := hw.2.2.2.2.1
    have hrep := hw.2.2.2.2.2.2.1
    have hf : cnt c 2=1 := by omega
    rcases hw.2.2.2.2.2.2.2.2 with h|h
    · exact actual_six_forward B r c hBa hBm hw h.1 hf hmulti
    · have hb := MyersonSupportBackwardAdmission.resource B r c hBa hw h.1
      omega
  rcases signed_or_directional_all A 2 (by decide) (by decide) ha hM with h|⟨r,c,hw⟩|⟨r,c,hw⟩
  · exact h
  · exact localGoal A ha hM r c hw
  · have ht : Within (trans A) 8 := localGoal (trans A) (fun i j=>ha j i) ⟨hM.2,hM.1⟩ r c hw
    exact within_transpose (trans A) 8 (fun i j=>ha j i) ht

-- Exact original finite-field support statement, including attained lower.
theorem sharp_six : SharpAt 6 8 := by
  constructor
  · apply field_from_within
    intro A ha hsm
    obtain ⟨s,hs⟩ := hsm
    have hs0 := hs.1 (0 : ix 6)
    have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hcases with h|h|h
    · rw [h] at hs
      exact zero_lift 6 (by decide) A ha hs
    · rw [h] at hs
      exact six_within A ha hs
    · rw [h] at hs
      exact within_from_opp A 8 ha (six_within (opp A) (opp_residues A) (neg_margin_two A ha hs))
  · obtain ⟨A,ha,hL⟩ := MyersonSupportWorkerB.field_lower 6 (by decide)
    refine ⟨A,ha,?_⟩
    intro S c hc hrep
    have h := hL S c hc hrep
    omega

@[expose] public def NineGoal : Prop := ∀ A : ix 9 → ix 9 → ℤ, Residues A → Margins A 1 → Within A 12

theorem smallGoal_iff_nine : SmallGoal ↔ NineGoal := by
  constructor
  · intro h A ha hM
    exact h 3 (by decide) (by decide) A ha hM
  · intro h m hm hm3 A ha hM
    have hc : m=2 ∨ m=3 := by omega
    rcases hc with h2|h3
    · subst m
      exact six_within A ha hM
    · subst m
      exact h A ha hM

public theorem global_sharp_iff_nine_exceptional_backward :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
      NineGoal ∧ ExceptionalNonzero ∧ BackwardNonzeroNoSurplus := by
  rw [global_sharp_iff_exceptional_backward,smallGoal_iff_nine]

end MyersonSupportSmallDirectional
#print axioms MyersonSupportSmallDirectional.six_within
#print axioms MyersonSupportSmallDirectional.sharp_six
#print axioms MyersonSupportSmallDirectional.smallGoal_iff_nine
#print axioms MyersonSupportSmallDirectional.global_sharp_iff_nine_exceptional_backward
