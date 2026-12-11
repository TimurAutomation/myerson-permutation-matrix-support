module
public import SixSharp
public import NineBackward

namespace MyersonSupportSmallDirectional
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportModOne MyersonSupportAReserve MyersonSupportGlobalFrontier

@[expose] public def NineExceptional : Prop :=
  ∀ (A : ix 9 → ix 9 → ℤ) (r c : ix 9 → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Forward A r c →
    cnt r 0=1 → cnt c 2=1 → repeatCount A r c≤7 → Within A 12

theorem nineGoal_iff_exceptional : NineGoal ↔ NineExceptional := by
  constructor
  · intro h A r c ha hm _ _ _ _ _
    exact h A ha hm
  · intro h A ha hM
    have localGoal (B : ix 9 → ix 9 → ℤ) (hBa : Residues B) (hBm : Margins B 1)
        (r c : ix 9 → ℤ) (hw : WeakA B r c) : Within B 12 := by
      have hh := not_all_repeated_all B r c 3 (by decide) (by decide) hBm
      by_cases h1 : repeatCount B r c=8
      · exact actual_one_mark_all B r c 3 (by decide) (by decide) hBa hBm hw (by simpa using h1)
      have hmulti : repeatCount B r c≤7 := by norm_num at hh; omega
      have hfpos := hw.2.2.2.1
      have hfmod := hw.2.2.2.2.1
      have hrep := hw.2.2.2.2.2.2.1
      have hf : cnt c 2=1 := by omega
      have back (hb : Backward B r c) : Within B 12 := by
        have hbr := MyersonSupportBackwardAdmission.resource B r c hBa hw hb
        exact MyersonSupportNineBackward.actual_nine_backward B r c hBa hBm hw hb hf (by omega) hmulti
      rcases hw.2.2.2.2.2.2.2.2 with he|he
      · by_cases hz : cnt r 0=0
        · exact back (backward_of_forward_no_exception B r c hw.2.1 hz he.1)
        · have hn := cnt_nn r 0
          have hle := hw.2.2.1
          exact h B r c hBa hBm hw he.1 (by omega) hf hmulti
      · exact back he.1
    rcases signed_or_directional_all A 3 (by decide) (by decide) ha hM with h|⟨r,c,hw⟩|⟨r,c,hw⟩
    · exact h
    · exact localGoal A ha hM r c hw
    · have ht : Within (trans A) 12 := localGoal (trans A) (fun i j=>ha j i) ⟨hM.2,hM.1⟩ r c hw
      exact within_transpose (trans A) 12 (fun i j=>ha j i) ht

public theorem global_sharp_iff_small_exceptional_backward :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
      NineExceptional ∧ ExceptionalNonzero ∧ BackwardNonzeroNoSurplus := by
  rw [global_sharp_iff_nine_exceptional_backward,nineGoal_iff_exceptional]
end MyersonSupportSmallDirectional
#print axioms MyersonSupportSmallDirectional.nineGoal_iff_exceptional
#print axioms MyersonSupportSmallDirectional.global_sharp_iff_small_exceptional_backward
