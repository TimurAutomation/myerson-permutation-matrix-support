module
public import SmallFrontier
namespace MyersonSupportGlobalFrontier
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportModOne MyersonSupportAReserve
variable {n : ℕ}

-- Exact identity on the same statuses, no zero-reserve assumption.
theorem score_difference (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hc : ∀ j,c j=0 ∨ c j=2) (he : cnt r 0=0) :
    score A r c=score (trans A) c r+OutsideReserve A c := by
  have hraw : (∑ j,∑ i,raw (trans A j i) (c j) (r i))=
      (∑ i,∑ j,raw (A i j) (r i) (c j)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact raw_sym _ _ _
  have hrc : (∑ j,rpay (trans A) c j)=0 := by
    apply sum_eq_zero
    intro j _
    rcases hc j with h|h <;> simp [rpay,h]
  have hcp : (∑ i,cpay (trans A) r i)=∑ i,rpay A r i := by
    apply sum_congr rfl
    intro i _
    have hz : cz (trans A) i=rz A i := rfl
    simp [cpay,rpay,cnt_zero r 0 he i,hz]
  have hc0 : (∑ j,cpay A c j)=OutsideReserve A c := by
    unfold OutsideReserve
    apply sum_congr rfl
    intro j _
    rcases hc j with h|h <;> simp [cpay,I,h]
  unfold score
  rw [hraw,hrc,hcp,hc0]
  omega

public theorem backward_of_forward_no_exception (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hc : ∀ j,c j=0 ∨ c j=2) (he : cnt r 0=0) (hF : Forward A r c) :
    Backward A r c := by
  have h := score_difference A r c hc he
  have hn : 0≤OutsideReserve A c :=
    sum_nonneg (fun j _=>mul_nonneg (ind_bounds _).1 (k_w _ (cz_nn A j)).1)
  unfold Forward at hF
  unfold Backward
  omega

@[expose] public def ExceptionalNonzero : Prop :=
  ∀ m : ℕ,4≤m → ∀ (A : ix (3*m) → ix (3*m) → ℤ) (r c : ix (3*m) → ℤ),
    Residues A → Margins A 1 → WeakA A r c → Forward A r c →
    cnt r 0=1 → repeatCount A r c≤3*(m:ℤ)-2 → ¬ZeroC A r c → Within A (4*m)

public theorem global_sharp_iff_exceptional_backward :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
      SmallGoal ∧ ExceptionalNonzero ∧ BackwardNonzeroNoSurplus := by
  rw [global_sharp_iff_no_surplus]
  constructor
  · rintro ⟨hs,hF,hB⟩
    exact ⟨hs,fun m hm A r c ha hM hw hf _ hmulti hz=>hF m hm A r c ha hM hw hf hmulti hz,hB⟩
  · rintro ⟨hs,hE,hB⟩
    refine ⟨hs,?_,hB⟩
    intro m hm A r c ha hM hw hf hmulti hz
    have he := hw.2.2.1
    have he0 := cnt_nn r 0
    by_cases h : cnt r 0=0
    · exact backward_iff_no_surplus.mpr hB m hm A r c ha hM hw
        (backward_of_forward_no_exception A r c hw.2.1 h hf) hmulti hz
    · exact hE m hm A r c ha hM hw hf (by omega) hmulti hz

end MyersonSupportGlobalFrontier

namespace MyersonSupportExceptionalCut
-- Universal pointwise lower estimates for the actual positive cut.
-- z = all marked zeros, x/y = active ones/twos, w = active zeros.
public theorem pointwise (q z x y w p v H : ℤ)
    (hq : 3≤q) (hn : 0≤x ∧ 0≤y ∧ 0≤w ∧ 0≤p ∧ 0≤v)
    (hs : x+y+w=q) (hz : w≤z) (hH : 4≤H) :
    2-max (z-1) 0-p-3*v ≤ min H (x+min (2*y) (2*z+2-p-3*v)) := by
  omega

public theorem pointwise_large (q z x y w p v H : ℤ)
    (hq : 5≤q) (hn : 0≤x ∧ 0≤y ∧ 0≤w ∧ 0≤p ∧ 0≤v)
    (hs : x+y+w=q) (hz : w≤z) (hz1 : 1≤z) (hH : 4≤H) :
    4-max (z-1) 0-p-3*v ≤ min H (x+min (2*y) (2*z+2-p-3*v)) := by
  omega

-- q>=3 global inequality. Variables are the exact counts/budgets in
-- MyersonSupport-UNIFIED-ANALYTIC-PROOF sections 3-4; g is summed cut capacity.
public theorem all_large_cuts (h r f D E L V0 B P2 V q g : ℤ)
    (hn : 12≤h+r) (hf : 1≤f) (hh : 2*f+1≤h)
    (hq : 3≤q) (hr : q+D≤r)
    (hpos : 0≤D ∧ 0≤E ∧ 0≤L ∧ 0≤V0)
    (hL : L≤E) (hDE : D+E≤h-2*f-1)
    (hV0 : 0<V0 → 3*V0≤f-4-E)
    (hbudget : B+P2+3*V≤h-2*f-1-E+D+3*V0)
    (hbase : 2*(h+r-f)-B-P2-3*V≤g)
    (hlarge : 5≤q → 4*(h+r-f)-2*L-B-P2-3*V≤g) :
    4*q≤g := by
  by_cases hq5 : 5≤q
  · have hh' := hlarge hq5
    by_cases hv : 0<V0
    · have := hV0 hv
      omega
    · omega
  · by_cases hv : 0<V0
    · have := hV0 hv
      omega
    · omega
end MyersonSupportExceptionalCut

#print axioms MyersonSupportGlobalFrontier.score_difference
#print axioms MyersonSupportGlobalFrontier.backward_of_forward_no_exception
#print axioms MyersonSupportGlobalFrontier.global_sharp_iff_exceptional_backward
#print axioms MyersonSupportExceptionalCut.pointwise
#print axioms MyersonSupportExceptionalCut.pointwise_large
#print axioms MyersonSupportExceptionalCut.all_large_cuts
