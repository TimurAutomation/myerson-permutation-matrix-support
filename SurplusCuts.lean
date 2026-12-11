module
public import ZeroCGeometry
namespace MyersonSupportSurplusCuts
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportBoostFlow MyersonSupportZeroCGeometry
variable {n : ℕ}

-- Nonzero-C preallocation has column two-cap losses from fixed boosts
-- and V-slots. Work with the remaining capacity, not the zero-C model.
public theorem local_cut (q a b t z u H loss special : ℤ)
    (hq : 0≤q) (ha : 0≤a) (hb : 0≤b) (ht : 0≤t ∧ t≤z)
    (hc : a+b+t=q) (hu : 0≤u) (hH : 5≤H)
    (hl : 0≤loss) (hs : 0≤special ∧ special≤1)
    (hcap : 0≤2*z+2-6*u-loss)
    (h0 : special=0 → u=0 → z≤3)
    (h1 : special=0 → u=1 → z≤6)
    (hb2 : special=0 → z≥1 → 4≤2*z+2-6*u)
    (hsp : special=1 → u=1 ∧ 2≤z ∧ z≤3 ∧ loss=0) :
    let g := min H (a+min (2*z+2-6*u-loss) (2*b))
    0≤g ∧
    min 2 (q-t)-loss-2*special≤g ∧
    min 4 (q-t)-2*I (z=0)-loss-4*special≤g ∧
    (7≤q → 4-2*I (z=0)-loss-special≤g+3*u) ∧
    (z=1 → u=0 → loss=0 → t=0 → min q 4≤g) := by
  dsimp
  let g := min H (a+min (2*z+2-6*u-loss) (2*b))
  have hg : 0≤g := by dsimp [g]; omega
  have hcase : special=0 ∨ special=1 := by omega
  have h2 : min 2 (q-t)-loss-2*special≤g := by
    rcases hcase with e|e
    · by_cases hz:z=0
      · dsimp [g]; omega
      · have := hb2 e (by omega)
        try dsimp [g]
        omega
    · omega
  have h4 : min 4 (q-t)-2*I (z=0)-loss-4*special≤g := by
    rcases hcase with e|e
    · by_cases hz:z=0
      · simp [I,hz,g]; omega
      · have := hb2 e (by omega)
        simp [I,hz,g]; omega
    · have := ind_bounds (z=0)
      omega
  refine ⟨hg,h2,h4,?_,?_⟩
  · intro hq7
    rcases hcase with e|e
    · by_cases hz:z=0
      · simp [I,hz,g]; omega
      · simp [I,hz]
        by_cases h:u=0
        · have := h0 e h
          have := hb2 e (by omega)
          try dsimp [g]
          omega
        · by_cases h':u=1
          · have := h1 e h'
            try dsimp [g]
            omega
          · omega
    · have hh := hsp e
      simp [I,show z≠0 by omega]
      omega
  · intro hz h0 hl ht
    omega

-- Scalar aggregate with the true hole budget (not q repetitions of
-- each column's worst individual hole count).
public theorem scaled_min (q t k : ℤ) (hq : 0<q) (ht : 0≤t ∧ t≤q)
    (hk : 0≤k ∧ k≤q) : q*k-k*t≤q*min k (q-t) := by
  by_cases h : k≤q-t
  · rw [min_eq_left h]
    have := mul_nonneg hk.1 ht.1
    linarith
  · rw [min_eq_right (by omega : q-t≤k)]
    have := mul_nonneg (show 0≤q-k by omega) (show 0≤q-t by omega)
    nlinarith only [this]

end MyersonSupportSurplusCuts
#print axioms MyersonSupportSurplusCuts.local_cut
#print axioms MyersonSupportSurplusCuts.scaled_min
