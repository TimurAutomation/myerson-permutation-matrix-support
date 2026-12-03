import ExceptionalNoSlotGeometryDev
import ThreeFrontierDev
namespace M10ExceptionalUniversal
open Finset BigOperators M10ReserveCut M10LiftBridge M10BAssembly M10SurplusAdmission M10SurplusRowPlan
variable {n : ℕ}

-- All exceptional cases reduce to a singleton with no reserve. This
-- is a disjunction on the actual input, not a conditional weight profile.
theorem actual_or_noslot (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m) (hh4 : 4≤(R.card:ℤ)) :
    Within A (4*m) ∨
      ((∑ j,A e j)=1 ∧
       (∀ j∈Cset c,M10SurplusColumns.ac A (univ\R) j+2*cz A j<5) ∧
       (∀ j∈Oset c,cz A j≤1)) := by
  classical
  have hr3 := at_least_three A R c e m P
  by_cases hs:(∑ j,A e j)=1
  · by_cases hC:∃ j∈Cset c,5≤M10SurplusColumns.ac A (univ\R) j+2*cz A j
    · obtain ⟨j,hj,hcred⟩ := hC
      left
      apply actual_with_slot A R {j} c e m P hh4 hr3
      · simp [singleton,I,hs]
      · intro k hk _
        have he : k=j := by simpa using hk
        subst k
        exact hcred
      · intro k hk ho
        have he : k=j := by simpa using hk
        subst k
        have hc := (mem_filter.mp hj).2
        have h0 := (mem_filter.mp ho).2
        omega
    · by_cases hO:∃ j∈Oset c,2≤cz A j
      · obtain ⟨j,hj,hcred⟩ := hO
        left
        apply actual_with_slot A R {j} c e m P hh4 hr3
        · simp [singleton,I,hs]
        · intro k hk hc
          have he : k=j := by simpa using hk
          subst k
          have hc' := (mem_filter.mp hc).2
          have h0 := (mem_filter.mp hj).2
          omega
        · intro k hk _
          have he : k=j := by simpa using hk
          subst k
          exact hcred
      · right
        push_neg at hC hO
        exact ⟨hs,hC,fun j hj=>by have :=hO j hj; omega⟩
  · left
    exact actual_with_slot A R ∅ c e m P hh4 hr3 (by simp [singleton,I,hs])
      (by simp) (by simp)

theorem no_slot_large_repeat (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m)
    (hs : (∑ j,A e j)=1)
    (hC : ∀ j∈Cset c,M10SurplusColumns.ac A (univ\R) j+2*cz A j<5)
    (hO : ∀ j∈Oset c,cz A j≤1) :
    2*(m:ℤ)≤(R.card:ℤ) := by
  classical
  obtain ⟨j0,_,_,_,_,_,hh⟩ := no_slot_geometry A R c e m P hs hC hO
  let M := (univ : Finset (ix n))\R
  have he : e∈M := by simp [M,P.exception]
  have hM : (M.card:ℤ)=(n:ℤ)-(R.card:ℤ) := by
    unfold M
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
  have hX : ((marks R e).card:ℤ)=(n:ℤ)-(R.card:ℤ)-1 := by
    change ((M.erase e).card:ℤ)=_
    rw [card_erase_of_mem he,Nat.cast_sub (card_pos.mpr ⟨e,he⟩)]
    omega
  have hn := P.nsize
  omega

theorem actual_small_repeat (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m)
    (hh4 : 4≤(R.card:ℤ)) (hh : (R.card:ℤ)<2*(m:ℤ)) :
    Within A (4*m) := by
  rcases actual_or_noslot A R c e m P hh4 with h|⟨hs,hC,hO⟩
  · exact h
  · have :=no_slot_large_repeat A R c e m P hs hC hO
    omega

end M10ExceptionalUniversal

namespace M10FewMarks
open Finset BigOperators M10ReserveCut M10BAssembly M10AReserve M10SurplusAdmission M10GlobalFrontier M10SmallDirectional M10ModOne

-- No finite matrix search: the universal actual construction plus
-- the no-reserve lower bound on h removes both n=9 residuals.
theorem nine_exceptional45 : NineExceptional45 := by
  intro A r c ha hm hw hF he hf h4 h5
  obtain ⟨e,P⟩ := M10ExceptionalUniversal.actual_data A r c 3 (by decide) (by decide) ha hm hw hF he (by omega)
  have hc := M10Nested.ordRows_card A r c
  simpa using M10ExceptionalUniversal.actual_small_repeat A (M10Nested.ordRows A r c) c e 3 P
    (by omega) (by omega)

theorem global_sharp_iff_two_actual :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔ ExceptionalAfterThree ∧ BackwardRestFew := by
  rw [global_sharp_iff_45]
  exact ⟨fun h=>h.2,fun h=>⟨nine_exceptional45,h⟩⟩

end M10FewMarks
#print axioms M10ExceptionalUniversal.actual_or_noslot
#print axioms M10ExceptionalUniversal.no_slot_large_repeat
#print axioms M10ExceptionalUniversal.actual_small_repeat
#print axioms M10FewMarks.nine_exceptional45
#print axioms M10FewMarks.global_sharp_iff_two_actual
