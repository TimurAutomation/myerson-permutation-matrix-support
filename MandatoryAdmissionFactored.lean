module
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega
namespace MyersonSupportMandatorySmall
-- Exhaustive arithmetic admission, not a sampled parameter search.
set_option maxHeartbeats 0 in
public theorem crude_or_exception (h r a b q : ℤ)
    (hh : 6≤h ∧ h≤12) (hr : 1≤r ∧ r≤13)
    (ha : 0≤a) (hb : 0≤b) (hab : 0<a+b ∧ a+2*b≤h-5)
    (hn : 12≤h+r ∧ (h+r)%3=0) (hc : (2*h+a+2*b)%3=1)
    (hq : 1≤q ∧ q≤6 ∧ q≤r-a-b)
    (sm : ℤ) (hs : sm=max 0 (4-min ((h+4-a-2*b)/3) ((a+2*(r-a-b)-2)/3)))
    (hf : (if q=1 then h+r-1-2-a-b-sm else 2*(h+r-1)-4-2*(a+b)-2*sm)<4*q) :
    (h=6 ∧ r=6 ∧ a=1 ∧ b=0 ∧ q=4 ∧ sm=1) ∨
    (h=6 ∧ r=6 ∧ a=1 ∧ b=0 ∧ q=5 ∧ sm=1) ∨
    (h=6 ∧ r=9 ∧ a=1 ∧ b=0 ∧ q=6 ∧ sm=1) ∨
    (h=7 ∧ r=5 ∧ a=0 ∧ b=1 ∧ q=4 ∧ sm=2) ∨
    (h=7 ∧ r=5 ∧ a=2 ∧ b=0 ∧ q=3 ∧ sm=2) ∨
    (h=7 ∧ r=8 ∧ a=0 ∧ b=1 ∧ q=6 ∧ sm=1) ∨
    (h=7 ∧ r=8 ∧ a=2 ∧ b=0 ∧ q=5 ∧ sm=1) ∨
    (h=7 ∧ r=8 ∧ a=2 ∧ b=0 ∧ q=6 ∧ sm=1) ∨
    (h=8 ∧ r=4 ∧ a=3 ∧ b=0 ∧ q=1 ∧ sm=3) ∨
    (h=8 ∧ r=7 ∧ a=1 ∧ b=1 ∧ q=5 ∧ sm=1) ∨
    (h=8 ∧ r=10 ∧ a=3 ∧ b=0 ∧ q=6 ∧ sm=1) ∨
    (h=9 ∧ r=3 ∧ a=0 ∧ b=2 ∧ q=1 ∧ sm=4) ∨
    (h=9 ∧ r=9 ∧ a=2 ∧ b=1 ∧ q=6 ∧ sm=1) := by
  have hh' : h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨ h=10 ∨ h=11 ∨ h=12 := by omega
  rcases hh' with e|e|e|e|e|e|e
  · subst h
    have hab' : (a=1 ∧ b=0) := by omega
    rcases hab' with ⟨ea,eb⟩ <;> subst a <;> subst b
    · have hr' : r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
  · subst h
    have hab' : (a=0 ∧ b=1) ∨ (a=2 ∧ b=0) := by omega
    rcases hab' with ⟨ea,eb⟩|⟨ea,eb⟩ <;> subst a <;> subst b
    · have hr' : r=5 ∨ r=8 ∨ r=11 := by omega
      rcases hr' with er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=5 ∨ r=8 ∨ r=11 := by omega
      rcases hr' with er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
  · subst h
    have hab' : (a=1 ∧ b=1) ∨ (a=3 ∧ b=0) := by omega
    rcases hab' with ⟨ea,eb⟩|⟨ea,eb⟩ <;> subst a <;> subst b
    · have hr' : r=4 ∨ r=7 ∨ r=10 ∨ r=13 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=4 ∨ r=7 ∨ r=10 ∨ r=13 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
  · subst h
    have hab' : (a=0 ∧ b=2) ∨ (a=1 ∧ b=0) ∨ (a=2 ∧ b=1) ∨ (a=4 ∧ b=0) := by omega
    rcases hab' with ⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩ <;> subst a <;> subst b
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
  · subst h
    have hab' : (a=0 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=3 ∧ b=1) ∨ (a=5 ∧ b=0) := by omega
    rcases hab' with ⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩ <;> subst a <;> subst b
    · have hr' : r=2 ∨ r=5 ∨ r=8 ∨ r=11 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=2 ∨ r=5 ∨ r=8 ∨ r=11 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=2 ∨ r=5 ∨ r=8 ∨ r=11 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=2 ∨ r=5 ∨ r=8 ∨ r=11 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=2 ∨ r=5 ∨ r=8 ∨ r=11 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
  · subst h
    have hab' : (a=0 ∧ b=3) ∨ (a=1 ∧ b=1) ∨ (a=2 ∧ b=2) ∨ (a=3 ∧ b=0) ∨ (a=4 ∧ b=1) ∨ (a=6 ∧ b=0) := by omega
    rcases hab' with ⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩ <;> subst a <;> subst b
    · have hr' : r=1 ∨ r=4 ∨ r=7 ∨ r=10 ∨ r=13 := by omega
      rcases hr' with er|er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=1 ∨ r=4 ∨ r=7 ∨ r=10 ∨ r=13 := by omega
      rcases hr' with er|er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=1 ∨ r=4 ∨ r=7 ∨ r=10 ∨ r=13 := by omega
      rcases hr' with er|er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=1 ∨ r=4 ∨ r=7 ∨ r=10 ∨ r=13 := by omega
      rcases hr' with er|er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=1 ∨ r=4 ∨ r=7 ∨ r=10 ∨ r=13 := by omega
      rcases hr' with er|er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=1 ∨ r=4 ∨ r=7 ∨ r=10 ∨ r=13 := by omega
      rcases hr' with er|er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
  · subst h
    have hab' : (a=0 ∧ b=2) ∨ (a=1 ∧ b=0) ∨ (a=1 ∧ b=3) ∨ (a=2 ∧ b=1) ∨ (a=3 ∧ b=2) ∨ (a=4 ∧ b=0) ∨ (a=5 ∧ b=1) ∨ (a=7 ∧ b=0) := by omega
    rcases hab' with ⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩ <;> subst a <;> subst b
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
    · have hr' : r=3 ∨ r=6 ∨ r=9 ∨ r=12 := by omega
      rcases hr' with er|er|er|er <;> subst r <;> norm_num at hs ⊢ <;> omega
end MyersonSupportMandatorySmall
#print axioms MyersonSupportMandatorySmall.crude_or_exception
