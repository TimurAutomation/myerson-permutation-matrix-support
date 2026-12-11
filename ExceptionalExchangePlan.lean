module
public import Mathlib.Tactic.ClearExcept
public import ExceptionalActualFrontier
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan
variable {n : ℕ}

-- All ordinary row profiles of the no-slot case, using their actual
-- modular margins. F+z<=1 is a proved global defect budget.
@[expose] public def cx (f F z : ℤ) := if F=1 then min 1 (2*(f-F)) else if z=0 then 2 else min 4 (2*f)
@[expose] public def oy (f F z a : ℤ) := min (4-F-cx f F z) a
@[expose] public def ot (f F z a : ℤ) := 4-F-cx f F z-oy f F z a

public theorem exchange_scalar (f F T a b z : ℤ)
    (hf : 1≤f) (hfmod : f%3=1)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b ∧ 0≤z)
    (hc : F+T=f) (hr : F+z≤1)
    (ha : (F+a)%3=(z-1)%3) (hb : (T+b)%3=(z+1)%3)
    (hneq : F=0 → z=0 → b≠0) :
    0≤cx f F z ∧ cx f F z≤2*T ∧
    0≤oy f F z a ∧ oy f F z a≤a ∧
    0≤ot f F z a ∧ ot f F z a≤2*(F+z) ∧
    cx f F z+ot f F z a≤2*z+2 ∧
    (b=1 ∨ 3≤b) ∧ (b=1 → 1≤F+z) := by
  have hc' : (F=0 ∧ z=0) ∨ (F=1 ∧ z=0) ∨ (F=0 ∧ z=1) := by omega
  rcases hc' with ⟨hF,hz⟩|⟨hF,hz⟩|⟨hF,hz⟩
  · subst F; subst z
    have hne := hneq rfl rfl
    simp [cx,oy,ot]
    omega
  · subst F; subst z
    simp [cx,oy,ot]
    omega
  · subst F; subst z
    simp [cx,oy,ot]
    omega

-- Choose the exchange column outside the singleton and the only
-- possible ordinary row having exactly one outside two. Then
-- select two distinct ordinary twos on that column.
public theorem exchange_slots (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m) (j0 : ix n)
    (hrare : (∑ i∈marks R e,(F A c i+rz A i))≤1)
    (hgood : ∀ j∈Oset c,j≠j0 → 1≤cz A j ∧ 2≤MyersonSupportZeroCGeometry.count A (marks R e) j 2)
    (hclass : ∀ i∈marks R e,b A c i=1 → 1≤F A c i+rz A i) :
    ∃ j∈Oset c, j≠j0 ∧
      (∀ i∈marks R e,b A c i=1 → A i j≠2) ∧
      ∃ U : Finset (ix n), U.card=2 ∧ U⊆marks R e ∧ ∀ i∈U,A i j=2 := by
  classical
  let X := marks R e
  let O := Oset c
  have hnn (i : ix n) : 0≤F A c i+rz A i :=
    add_nonneg (row_counts A c i P.residues P.status).1 (rz_nn A i)
  have hunique (i k : ix n) (hi:i∈X) (hk:k∈X) (h1:b A c i=1) (h2:b A c k=1) : i=k := by
    by_contra hne
    have hsub : ({i,k}:Finset (ix n))⊆X := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact hi
      · exact hk
    have hsum := sum_le_sum_of_subset_of_nonneg (f:=fun i=>F A c i+rz A i) hsub (fun i _ _=>hnn i)
    rw [sum_insert (by simpa using hne),sum_singleton] at hsum
    have ha := hclass i hi h1
    have hb := hclass k hk h2
    change (∑ i∈X, (F A c i+rz A i))≤1 at hrare
    omega
  let Bad := O.filter (fun j=>∃ i∈X,b A c i=1 ∧ A i j=2)
  have hBad : Bad.card≤1 := by
    by_cases h : ∃ i∈X,b A c i=1
    · obtain ⟨i,hi,hb⟩ := h
      have he : Bad=O.filter (fun j=>A i j=2) := by
        ext j
        simp only [Bad,mem_filter]
        constructor
        · rintro ⟨hj,k,hk,hb',h2⟩
          have hki := hunique k i hk hi hb' hb
          exact ⟨hj,hki ▸ h2⟩
        · intro hj
          exact ⟨hj.1,i,hi,hb,hj.2⟩
      have hcard := MyersonSupportSurplusSlots.count_filter O (fun j=>A i j=2)
      change b A c i= _ at hcard
      rw [he]
      omega
    · have he : Bad=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨i,hi,hb,_⟩ := (mem_filter.mp hj).2
        exact h ⟨i,hi,hb⟩
      simp [he]
  have hO : 5≤O.card := by
    have h := cardO c P.status
    have hC := cardC c
    have h1 := P.nsize
    have h2 := P.hmin
    have h3 := P.rmin
    have h4 := P.mmin
    change (O.card:ℤ)=_ at h
    omega
  have hex : ∃ j∈O, j≠j0 ∧ j∉Bad := by
    by_contra! h
    have hsub : O⊆insert j0 Bad := by
      intro j hj
      by_cases he:j=j0
      · simp [he]
      · exact mem_insert_of_mem (h j hj he)
    have hle := card_le_card hsub
    have hle' := card_insert_le j0 Bad
    omega
  obtain ⟨j,hj,hne,hno⟩ := hex
  let W := X.filter (fun i=>A i j=2)
  have hW : 2≤W.card := by
    have hc := (hgood j hj hne).2
    unfold MyersonSupportZeroCGeometry.count at hc
    rw [MyersonSupportSurplusSlots.count_filter] at hc
    exact_mod_cast hc
  obtain ⟨U,hU,hUc⟩ := exists_subset_card_eq hW
  refine ⟨j,hj,hne,?_,U,hUc,?_,?_⟩
  · intro i hi hb ht
    exact hno (mem_filter.mpr ⟨hj,i,hi,hb,ht⟩)
  · exact hU.trans (filter_subset _ _)
  · intro i hi
    exact (mem_filter.mp (hU hi)).2

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.exchange_scalar
#print axioms MyersonSupportExceptionalUniversal.exchange_slots
