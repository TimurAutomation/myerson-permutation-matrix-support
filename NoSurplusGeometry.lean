module
public import SurplusNetwork
public import ZeroCUpper
namespace MyersonSupportNoSurplusGeometry
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportSurplusCuts MyersonSupportSurplusNetwork MyersonSupportZeroCUpper
variable {n : ℕ}

-- All estimates refer to the ideal outside cut before subtraction
-- of fixed active one boosts; those costs cancel on both sides.
@[expose] public def charge (A : ix n → ix n → ℤ) (X O T : Finset (ix n)) (b H u : ix n → ℤ) (j : ix n) :=
  MyersonSupportSurplusNetwork.g A X O b H T j+3*u j

public theorem local_bound (q a b t z u H loss special : ℤ)
    (hq : 0≤q) (ha : 0≤a) (hb : 0≤b) (ht : 0≤t ∧ t≤z)
    (hc : a+b+t=q) (hu : 0≤u) (hH : 5≤H)
    (hl : 0≤loss ∧ loss≤2) (hs : 0≤special ∧ special≤1)
    (hcap : 0≤2*z+2-6*u-loss)
    (h0 : special=0 → u=0 → z≤3)
    (h1 : special=0 → u=1 → z≤6)
    (hb2 : special=0 → z≥1 → 4≤2*z+2-6*u)
    (hsp : special=1 → u=1 ∧ 2≤z ∧ z≤3 ∧ loss=0)
    (hdense : z=0 → 6≤H) :
    let g := min H (a+min (2*z+2-6*u-loss) (2*b))
    0≤g ∧
    (u=0 → loss=0 → z≤1 → min 2 (q-1)≤g) ∧
    (4≤q → 1+2*u-loss≤g+3*u) ∧
    (5≤q → 2+u-loss≤g+3*u) ∧
    (7≤q → 2-loss≤g+3*u ∧
      4-2*I (z=0 ∧ a≤1)-loss-special≤g+3*u) ∧
    (z=0 → 7≤q → min 6 (a+2)-loss≤g) := by
  dsimp
  let g := min H (a+min (2*z+2-6*u-loss) (2*b))
  have hg : 0≤g := by dsimp [g]; omega
  have hs' : special=0 ∨ special=1 := by omega
  have hzu : z=0 → u=0 := by omega
  have hpos : u=0 → special=0 := by intro hu0; rcases hs' with h|h; exact h; have :=hsp h; omega
  have hq4 : 4≤q → 1+2*u-loss≤g+3*u := by
    intro hq4
    by_cases hu0:u=0
    · have hsp0 := hpos hu0
      have hz := h0 hsp0 hu0
      try dsimp [g]
      omega
    · omega
  have hq5 : 5≤q → 2+u-loss≤g+3*u := by
    intro hq5
    by_cases hu0:u=0
    · have hsp0 := hpos hu0
      have hz := h0 hsp0 hu0
      try dsimp [g]
      omega
    · omega
  have hsmall : u=0 → loss=0 → z≤1 → min 2 (q-1)≤g := by
    intro hu0 hl0 hz
    try dsimp [g]
    omega
  have hraw : z=0 → 7≤q → min 6 (a+2)-loss≤g := by
    intro hz hq7
    have hu0 := hzu hz
    have hh := hdense hz
    try dsimp [g]
    omega
  refine ⟨hg,hsmall,hq4,hq5,?_,hraw⟩
  intro hq7
  have htwo : 2-loss≤g+3*u := by
    have he := hq5 (by omega)
    omega
  refine ⟨htwo,?_⟩
  by_cases hz:z=0
  · have hh := hraw hz hq7
    have hu0 := hzu hz
    by_cases ha1:a≤1 <;> simp [I,hz,ha1] <;> omega
  · simp [I,hz]
    rcases hs' with hs0|hs1
    · by_cases hu0:u=0
      · have hz' := h0 hs0 hu0
        have hcap' := hb2 hs0 (by omega)
        try dsimp [g]
        omega
      · by_cases hu1:u=1
        · have hz' := h1 hs0 hu1
          have hcap' := hb2 hs0 (by omega)
          try dsimp [g]
          omega
        · omega
    · have hh := hsp hs1
      omega

public structure Data (A : ix n → ix n → ℤ) (R C X J : Finset (ix n))
    (u b H loss : ix n → ℤ) (S R0 : ℤ) : Prop where
  residues : Residues A
  fmin : 4≤(C.card:ℤ)
  hmin : 2*(C.card:ℤ)+3≤(R.card:ℤ)
  marked : ∀ i∈X,i∉R
  Czero : ∀ i∈X,∃ j∈C,A i j=0
  budget : S≤(R.card:ℤ)-2*(C.card:ℤ)-3
  nonneg : ∀ j∈outsideCols C,0≤u j ∧ 0≤b j ∧ 5≤H j ∧ 0≤loss j ∧ loss j≤2
  caps : ∀ j∈outsideCols C,b j=2*cz A j+2-6*u j-loss j
  denseH : ∀ j∈outsideCols C,cz A j=0 → 6≤H j
  zero0 : ∀ j∈outsideCols C,j∉J → u j=0 → cz A j≤3
  zero1 : ∀ j∈outsideCols C,j∉J → u j=1 → cz A j≤6
  twoBase : ∀ j∈outsideCols C,j∉J → 1≤cz A j → 4≤2*cz A j+2-6*u j
  specialSub : J⊆outsideCols C
  special : ∀ j∈J,u j=1 ∧ 2≤cz A j ∧ cz A j≤3 ∧ loss j=0
  special4 : (J.card:ℤ)≤4
  totalR : (∑ j∈outsideCols C,u j)≤R0
  specialR : (J.card:ℤ)≤R0
  lossSum : (∑ j∈outsideCols C,loss j)≤S
  lossCut : ∀ T⊆X,(∑ j∈outsideCols C,loss j)≤2*((n:ℤ)-(R.card:ℤ)-(T.card:ℤ))
  blockedCut : ∀ T⊆X,((outsideCols C).filter (fun j=>0<loss j)).card≤n-R.card-T.card
  exhausted : R0<4 → ∀ j∈outsideCols C,loss j=0 → u j=0 → cz A j≤1

public theorem col_bound (A : ix n → ix n → ℤ) (R C X J T : Finset (ix n))
    (u b H loss : ix n → ℤ) (S R0 : ℤ) (D : Data A R C X J u b H loss S R0)
    (hT : T⊆X) (j : ix n) (hj : j∈outsideCols C) :
    let q := (T.card:ℤ)
    let g := MyersonSupportSurplusNetwork.g A X (outsideCols C) b H T j
    let c := charge A X (outsideCols C) T b H u j
    0≤g ∧
    (u j=0 → loss j=0 → cz A j≤1 → min 2 (q-1)≤g) ∧
    (4≤q → 1+2*u j-loss j≤c) ∧
    (5≤q → 2+u j-loss j≤c) ∧
    (7≤q → 2-loss j≤c ∧
      4-2*I (j∈badDense A C T)-loss j-I (j∈J)≤c) ∧
    (cz A j=0 → 7≤q → min 6 (count A T j 1+2)-loss j≤g) := by
  have hn := D.nonneg j hj
  have hcap := D.caps j hj
  have he := local_bound (T.card:ℤ) (count A T j 1) (count A T j 2) (count A T j 0) (cz A j)
    (u j) (H j) (loss j) (I (j∈J)) (by positivity)
    (count_nn A T j 1) (count_nn A T j 2) ⟨count_nn A T j 0,count_zero_le A T j⟩
    (by have := count_sum A T j D.residues; omega) hn.1 hn.2.2.1 ⟨hn.2.2.2.1,hn.2.2.2.2⟩
    (ind_bounds _) (by omega)
    (fun hs hu=>D.zero0 j hj (by intro h; simp [I,h] at hs) hu)
    (fun hs hu=>D.zero1 j hj (by intro h; simp [I,h] at hs) hu)
    (fun hs hz=>D.twoBase j hj (by intro h; simp [I,h] at hs) hz)
    (fun hs=>D.special j (by by_contra hn; simp [I,hn] at hs))
    (D.denseH j hj)
  dsimp at he ⊢
  have heq : I (cz A j=0 ∧ count A T j 1≤1)=I (j∈badDense A C T) := by simp [badDense,hj,I]
  rw [heq] at he
  unfold charge
  rw [MyersonSupportSurplusNetwork.raw A X (outsideCols C) T b H D.residues hT j hj,hcap]
  exact he

theorem total_small (A : ix n → ix n → ℤ) (R C X J T : Finset (ix n))
    (u b H loss : ix n → ℤ) (S R0 : ℤ) (D : Data A R C X J u b H loss S R0)
    (hT : T⊆X) (hq2 : 2≤(T.card:ℤ)) (hq6 : (T.card:ℤ)≤6) :
    4*(T.card:ℤ)≤(∑ j∈outsideCols C,MyersonSupportSurplusNetwork.g A X (outsideCols C) b H T j)+3*R0 := by
  classical
  let O := outsideCols C
  let q : ℤ := T.card
  let h : ℤ := R.card
  let f : ℤ := C.card
  let r : ℤ := (n:ℤ)-h
  let G := MyersonSupportSurplusNetwork.g A X O b H T
  have hO : (O.card:ℤ)=h+r-f := by unfold O outsideCols; rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ C)]; dsimp [h,r,f]; ring
  have hqle : q≤r := by
    have he := card_le_card (show T⊆univ\R from fun i hi=>mem_sdiff.mpr ⟨mem_univ i,D.marked i (hT hi)⟩)
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at he
    dsimp [q,r,h]
    omega
  have hh : 2*f+3≤h := D.hmin
  have hf : 4≤f := D.fmin
  have hR0 : (∑ j∈O,u j)≤R0 := D.totalR
  have hRnn : 0≤R0 := (sum_nonneg (s:=O) (fun j hj=>(D.nonneg j hj).1)).trans hR0
  have hloss : (∑ j∈O,loss j)≤2*(r-q) := D.lossCut T hT
  have hls : (∑ j∈O,loss j)≤S := D.lossSum
  have hS : S≤h-2*f-3 := D.budget
  have hGnn (j : ix n) (hj : j∈O) : 0≤G j := (col_bound A R C X J T u b H loss S R0 D hT j hj).1
  have hgn := sum_nonneg (s:=O) hGnn
  by_cases hR : 4≤R0
  · by_cases hq4 : 4≤q
    · by_cases hq5 : 5≤q
      · have hp (j : ix n) (hj : j∈O) := (col_bound A R C X J T u b H loss S R0 D hT j hj).2.2.2.1 hq5
        have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
        unfold charge at hs
        rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum] at hs
        simp only [sum_const,nsmul_eq_mul] at hs
        change _≤(∑ j∈O,G j)+3*R0
        change _≤(∑ j∈O,G j)+3*(∑ j∈O,u j) at hs
        omega
      · have hp (j : ix n) (hj : j∈O) := (col_bound A R C X J T u b H loss S R0 D hT j hj).2.2.1 hq4
        have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
        unfold charge at hs
        rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at hs
        simp only [sum_const,nsmul_eq_mul,mul_one] at hs
        change _≤(∑ j∈O,G j)+3*R0
        change _≤(∑ j∈O,G j)+3*(∑ j∈O,u j) at hs
        omega
    · change 4*q≤(∑ j∈O,G j)+3*R0
      omega
  · let B := O.filter (fun j=>0<loss j)
    let V := O.filter (fun j=>0<u j)
    let E := O\(B∪V)
    have hB : B⊆O := filter_subset _ _
    have hV : V⊆O := filter_subset _ _
    have hBV : B∪V⊆O := union_subset hB hV
    have hBcard : (B.card:ℤ)≤r-q := by
      have he := D.blockedCut T hT
      have hr : R.card≤n := by simpa using card_le_univ R
      have hTcard : T.card≤n-R.card := by omega
      have he' : (B.card:ℤ)≤(n-R.card-T.card:ℕ) := by exact_mod_cast he
      rw [Nat.cast_sub hTcard,Nat.cast_sub hr] at he'
      exact he'
    have hVcard : (V.card:ℤ)≤R0 := by
      have hp (j : ix n) (hj : j∈O) : I (j∈V)≤u j := by
        have hn := (D.nonneg j hj).1
        by_cases he:j∈V
        · have hu := (mem_filter.mp he).2
          simp [I,he]; omega
        · simp [I,he,hn]
      have hs := sum_le_sum (s:=O) (fun j hj=>hp j hj)
      rw [indicator_card_subset O V hV] at hs
      exact hs.trans hR0
    have hE : (E.card:ℤ)≥h-f+q-R0 := by
      have he := card_union_le B V
      have hsd := card_sdiff_of_subset hBV
      change E.card=O.card-(B∪V).card at hsd
      have hcast : (E.card:ℤ)=(O.card:ℤ)-((B∪V).card:ℤ) := by rw [hsd,Nat.cast_sub (card_le_card hBV)]
      omega
    have hpoint (j : ix n) (hj : j∈E) : min 2 (q-1)≤G j := by
      have ho := (mem_sdiff.mp hj).1
      have hno := (mem_sdiff.mp hj).2
      have hl0 : loss j=0 := by
        have hn := D.nonneg j ho
        have he : ¬0<loss j := fun h=>hno (mem_union.mpr (Or.inl (mem_filter.mpr ⟨ho,h⟩)))
        omega
      have hu0 : u j=0 := by
        have hn := D.nonneg j ho
        have he : ¬0<u j := fun h=>hno (mem_union.mpr (Or.inr (mem_filter.mpr ⟨ho,h⟩)))
        omega
      exact (col_bound A R C X J T u b H loss S R0 D hT j ho).2.1 hu0 hl0 (D.exhausted (by omega) j ho hl0 hu0)
    have hs := sum_le_sum (s:=E) (fun j hj=>hpoint j hj)
    simp only [sum_const,nsmul_eq_mul] at hs
    have ht := sum_le_sum_of_subset_of_nonneg (sdiff_subset : E⊆O) (fun j hj _=>hGnn j hj)
    change (∑ j∈E,G j)≤∑ j∈O,G j at ht
    change (E.card:ℤ)*min 2 (q-1)≤∑ j∈E,G j at hs
    change 4*q≤(∑ j∈O,G j)+3*R0
    by_cases hq : q=2
    · rw [hq] at hs
      norm_num at hs
      omega
    · have he : min 2 (q-1)=2 := by omega
      rw [he] at hs
      omega

public theorem failure_geometry (A : ix n → ix n → ℤ) (R C X J T : Finset (ix n))
    (u b H loss : ix n → ℤ) (S R0 : ℤ) (D : Data A R C X J u b H loss S R0)
    (hT : T⊆X) (hq2 : 2≤(T.card:ℤ))
    (hbad : (∑ j∈outsideCols C,MyersonSupportSurplusNetwork.g A X (outsideCols C) b H T j)+3*R0<4*(T.card:ℤ)) :
    7≤(T.card:ℤ) ∧ (R.card:ℤ)-(C.card:ℤ)<(T.card:ℤ) ∧
      2*((R.card:ℤ)-(C.card:ℤ))-2<(badDense A C T).card := by
  let O := outsideCols C
  let q : ℤ := T.card
  let h : ℤ := R.card
  let f : ℤ := C.card
  let r : ℤ := (n:ℤ)-h
  let G := MyersonSupportSurplusNetwork.g A X O b H T
  let B := badDense A C T
  have hq7 : 7≤q := by
    by_contra! h
    have hs := total_small A R C X J T u b H loss S R0 D hT hq2 (by omega)
    omega
  have hO : (O.card:ℤ)=h+r-f := by unfold O outsideCols; rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ C)]; dsimp [h,r,f]; ring
  have hqle : q≤r := by
    have he := card_le_card (show T⊆univ\R from fun i hi=>mem_sdiff.mpr ⟨mem_univ i,D.marked i (hT hi)⟩)
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at he
    dsimp [q,r,h]
    omega
  have hB : B⊆O := filter_subset _ _
  have h1 := sum_le_sum (s:=O) (fun j hj=>((col_bound A R C X J T u b H loss S R0 D hT j hj).2.2.2.2.1 hq7).1)
  have h2 := sum_le_sum (s:=O) (fun j hj=>((col_bound A R C X J T u b H loss S R0 D hT j hj).2.2.2.2.1 hq7).2)
  unfold charge at h1 h2
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum] at h1
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,indicator_card_subset O B hB,indicator_card_subset O J D.specialSub,sum_add_distrib,←mul_sum] at h2
  simp only [sum_const,nsmul_eq_mul] at h1 h2
  have hR : (∑ j∈O,u j)≤R0 := D.totalR
  have hl : (∑ j∈O,loss j)≤2*(r-q) := D.lossCut T hT
  change _≤(∑ j∈O,G j)+3*(∑ j∈O,u j) at h1 h2
  have hJ := D.special4
  have hh := D.hmin
  have hf := D.fmin
  change (∑ j∈O,G j)+3*R0<4*q at hbad
  change 7≤q ∧ h-f<q ∧ 2*(h-f)-2<(B.card:ℤ)
  omega

end MyersonSupportNoSurplusGeometry
#print axioms MyersonSupportNoSurplusGeometry.local_bound
#print axioms MyersonSupportNoSurplusGeometry.total_small
#print axioms MyersonSupportNoSurplusGeometry.failure_geometry
