module
public import ZeroCFlow
public import RepairSupply
namespace MyersonSupportZeroCGeometry
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportBoostFlow MyersonSupportZeroCFlow MyersonSupportRepairSupply
variable {n : ℕ}

@[expose] public def count (A : ix n → ix n → ℤ) (T : Finset (ix n)) (j : ix n) (a : ℤ) : ℤ :=
  ∑ i∈T,I (A i j=a)
@[expose] public def charge (A : ix n → ix n → ℤ) (R C T : Finset (ix n)) (j : ix n) : ℤ :=
  colCost A (cellCap A R C) (twoCap A R C) (totalCap A R C) T j+3*reserve A R C j

public theorem count_nn (A : ix n → ix n → ℤ) (T : Finset (ix n)) (j : ix n) (a : ℤ) :
    0≤count A T j a := sum_nonneg (fun i _=>(ind_bounds (A i j=a)).1)
public theorem count_sum (A : ix n → ix n → ℤ) (T : Finset (ix n)) (j : ix n)
    (ha : Residues A) : count A T j 0+count A T j 1+count A T j 2=(T.card:ℤ) := by
  unfold count
  rw [←sum_add_distrib,←sum_add_distrib]
  calc
    _ = ∑ i∈T,(1:ℤ) := by
      apply sum_congr rfl
      intro i _
      have h : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := ha i j; omega
      rcases h with e|e|e <;> simp [I,e]
    _ = _ := by simp

public theorem count_zero_le (A : ix n → ix n → ℤ) (T : Finset (ix n)) (j : ix n) :
    count A T j 0≤cz A j :=
  sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _=>(ind_bounds (A i j=0)).1)

theorem charge_C (A : ix n → ix n → ℤ) (R C T : Finset (ix n)) (j : ix n) (hj : j∈C) :
    charge A R C T j=3*reserve A R C j := by
  simp [charge,colCost,cellCap,twoCap,totalCap,hj]

public theorem charge_O (A : ix n → ix n → ℤ) (R C T : Finset (ix n)) (j : ix n)
    (ha : Residues A) (hj : j∉C) (hT : ∀ i∈T,i∉R) :
    charge A R C T j=
      min (2*(R.card:ℤ)+4-3*reserve A R C j)
        (count A T j 1+min (2*cz A j+2-6*reserve A R C j) (2*count A T j 2))+
        3*reserve A R C j := by
  have h1 : (∑ i∈T,if A i j=2 then 0 else cellCap A R C i j)=count A T j 1 := by
    unfold count
    apply sum_congr rfl
    intro i hi
    have h : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := ha i j; omega
    rcases h with e|e|e <;> simp [cellCap,hT i hi,hj,e,I]
  have h2 : (∑ i∈T,if A i j=2 then cellCap A R C i j else 0)=2*count A T j 2 := by
    unfold count
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    by_cases h : A i j=2 <;> simp [cellCap,hT i hi,hj,h,I]
  unfold charge colCost
  rw [h1,h2]
  simp [twoCap,totalCap,hj]

-- The quantitative core of the zero-C complementary construction.
-- All q>=7 cuts have at least four units per outside column, except
-- dense columns with <=1 one, which can lose at most two.
public theorem column_charge_bound (h q a b zt z : ℤ)
    (hh : 5≤h) (hq : 7≤q) (ha : 0≤a) (hb : 0≤b) (hz : 0≤zt ∧ zt≤z)
    (hs : a+b+zt=q) :
    let u := min ((2*h)/3) (max 0 ((z-1)/3))
    let g := min (2*h+4-3*u) (a+min (2*z+2-6*u) (2*b))+3*u
    2≤g ∧ (if z=0 ∧ a≤1 then 2 else 4)≤g ∧
    (7≤z → 4+min (2*h-6) (z-7)≤g) := by
  dsimp
  let u := min ((2*h)/3) (max 0 ((z-1)/3))
  let g := min (2*h+4-3*u) (a+min (2*z+2-6*u) (2*b))+3*u
  have hu : 0≤u ∧ 3*u≤2*h ∧ 6*u≤2*z+2 := by dsimp [u]; omega
  have hg : 3*u≤g := by dsimp [g]; omega
  have hz0 : z=0 → u=0 := by intro hz'; dsimp [u]; omega
  have h0 : u=0 → z≤3 := by intro he; dsimp [u] at he; omega
  have h1 : u=1 → z≤6 := by intro he; dsimp [u] at he; omega
  have hc : u=0 → z≥1 → 4≤g := by
    intro he hz'
    have hz'' := h0 he
    dsimp [g]
    omega
  have hc1 : u=1 → 4≤g := by
    intro he
    have hz'' := h1 he
    dsimp [g]
    have hzz : 4≤z := by dsimp [u] at he; omega
    omega
  have hd : z=0 → 2≤g ∧ (2≤a→4≤g) := by
    intro hz'
    have he := hz0 hz'
    dsimp [g]
    omega
  refine ⟨?_,?_,?_⟩
  · by_cases he : z=0
    · exact (hd he).1
    · by_cases hu0 : u=0
      · have := hc hu0 (by omega)
        omega
      · by_cases hu1 : u=1
        · have := hc1 hu1
          omega
        · omega
  · by_cases he : z=0
    · have h := hd he
      by_cases ha' : a≤1 <;> simp [he,ha'] <;> omega
    · simp [he]
      by_cases hu0 : u=0
      · exact hc hu0 (by omega)
      · by_cases hu1 : u=1
        · exact hc1 hu1
        · omega
  · intro hz'
    have hbound : min (2*h-2) (z-3)≤3*u := by dsimp [u]; omega
    omega

theorem cost_marked_only (A : ix n → ix n → ℤ) (R C T : Finset (ix n)) (j : ix n) :
    colCost A (cellCap A R C) (twoCap A R C) (totalCap A R C) (T\R) j =
    colCost A (cellCap A R C) (twoCap A R C) (totalCap A R C) T j := by
  classical
  have h1 : (∑ i∈T\R,if A i j=2 then 0 else cellCap A R C i j)=
      ∑ i∈T,if A i j=2 then 0 else cellCap A R C i j := by
    apply sum_subset (sdiff_subset)
    intro i hi hno
    have h : i∈R := by by_contra hn; exact hno (mem_sdiff.mpr ⟨hi,hn⟩)
    simp [cellCap,h]
  have h2 : (∑ i∈T\R,if A i j=2 then cellCap A R C i j else 0)=
      ∑ i∈T,if A i j=2 then cellCap A R C i j else 0 := by
    apply sum_subset (sdiff_subset)
    intro i hi hno
    have h : i∈R := by by_contra hn; exact hno (mem_sdiff.mpr ⟨hi,hn⟩)
    simp [cellCap,h]
  simp [colCost,h1,h2]

public theorem bad_marked_subset (A : ix n → ix n → ℤ) (R C : Finset (ix n))
    (hbad : ¬CutOK A R C) :
    ∃ T : Finset (ix n),(∀ i∈T,i∉R) ∧ (∑ j,charge A R C T j)<4*(T.card:ℤ) := by
  classical
  unfold CutOK at hbad
  push_neg at hbad
  obtain ⟨T,hT⟩ := hbad
  have hd : (∑ i∈T,demand R i)=4*((T\R).card:ℤ) := by
    have he : (∑ i∈T\R,demand R i)=∑ i∈T,demand R i := by
      apply sum_subset sdiff_subset
      intro i hi hno
      have h : i∈R := by by_contra hn; exact hno (mem_sdiff.mpr ⟨hi,hn⟩)
      simp [demand,h]
    rw [←he]
    calc
      _ = ∑ i∈T\R,(4:ℤ) := by apply sum_congr rfl; intro i hi; simp [demand,(mem_sdiff.mp hi).2]
      _ = _ := by simp [mul_comm]
  refine ⟨T\R,fun i hi=>(mem_sdiff.mp hi).2,?_⟩
  simp_rw [charge,cost_marked_only,sum_add_distrib,←mul_sum]
  omega


@[expose] public def outsideCols (C : Finset (ix n)) := univ\C
@[expose] public def badDense (A : ix n → ix n → ℤ) (C T : Finset (ix n)) :=
  (outsideCols C).filter (fun j=>cz A j=0 ∧ count A T j 1≤1)

public theorem reserve_nn (A : ix n → ix n → ℤ) (R C : Finset (ix n))
    (hh : 5≤(R.card:ℤ)) (hr : 4≤(n:ℤ)-(R.card:ℤ)) (j : ix n) :
    0≤reserve A R C j := by
  have hz := cz_nn A j
  unfold reserve
  split <;> omega
public theorem charge_nn (A : ix n → ix n → ℤ) (R C T : Finset (ix n))
    (ha : Residues A) (hh : 5≤(R.card:ℤ)) (hr : 4≤(n:ℤ)-(R.card:ℤ))
    (hT : ∀ i∈T,i∉R) (j : ix n) : 0≤charge A R C T j := by
  by_cases hj : j∈C
  · rw [charge_C A R C T j hj]
    have := reserve_nn A R C hh hr j
    omega
  · rw [charge_O A R C T j ha hj hT]
    have h1 := count_nn A T j 1
    have h2 := count_nn A T j 2
    have hz := cz_nn A j
    simp [reserve,hj]
    omega

public theorem bad_cut_geometry (A : ix n → ix n → ℤ) (R C T : Finset (ix n))
    (ha : Residues A) (hf : 4≤(C.card:ℤ)) (hh : 2*(C.card:ℤ)+3≤(R.card:ℤ))
    (hr : 4≤(n:ℤ)-(R.card:ℤ)) (hT : ∀ i∈T,i∉R)
    (hbad : (∑ j,charge A R C T j)<4*(T.card:ℤ)) :
    7≤(T.card:ℤ) ∧ (n:ℤ)-(C.card:ℤ)<2*(T.card:ℤ) ∧
    2*((R.card:ℤ)-(C.card:ℤ))<(badDense A C T).card := by
  classical
  let h : ℤ := R.card
  let f : ℤ := C.card
  let r : ℤ := (n:ℤ)-h
  let q : ℤ := T.card
  let O := outsideCols C
  let D := badDense A C T
  have hO : (O.card:ℤ)=(n:ℤ)-f := by
    unfold O outsideCols
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
    have hc : C.card≤n := by simpa using card_le_univ C
    rw [Nat.cast_sub hc]
  have hq : q≤r := by
    have hs : T⊆univ\R := fun i hi=>mem_sdiff.mpr ⟨mem_univ i,hT i hi⟩
    have hc := card_le_card hs
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at hc
    have hh := card_le_univ R
    dsimp [q,r,h]
    omega
  have hC (j : ix n) (hj : j∈C) : 6≤charge A R C T j := by
    rw [charge_C A R C T j hj]
    simp [reserve,hj]
    omega
  have hchargeC : 6*f≤∑ j∈C,charge A R C T j := by
    have hs := sum_le_sum (s:=C) (fun j hj=>hC j hj)
    simpa [f,mul_comm] using hs
  have hsum : (∑ j,charge A R C T j)=(∑ j∈C,charge A R C T j)+(∑ j∈O,charge A R C T j) := by
    exact (sum_add_sum_compl C (charge A R C T)).symm
  have hchargeO : 0≤∑ j∈O,charge A R C T j :=
    sum_nonneg (fun j _=>charge_nn A R C T ha (by omega) hr hT j)
  have hq7 : 7≤q := by
    change (∑ j,charge A R C T j)<4*q at hbad
    omega
  have hcol (j : ix n) (hj : j∈O) :
      2≤charge A R C T j ∧ (if j∈D then 2 else 4)≤charge A R C T j := by
    have hno : j∉C := (mem_sdiff.mp hj).2
    have hz := count_zero_le A T j
    have hz0 := count_nn A T j 0
    have ha0 := count_nn A T j 1
    have hb0 := count_nn A T j 2
    have hcounts := count_sum A T j ha
    have he := column_charge_bound h q (count A T j 1) (count A T j 2) (count A T j 0) (cz A j)
      (by dsimp [h]; omega) hq7 ha0 hb0 ⟨hz0,hz⟩ (by omega)
    rw [charge_O A R C T j ha hno hT]
    simp only [reserve,hno,ite_false]
    have hd : j∈D ↔ cz A j=0 ∧ count A T j 1≤1 := by
      change j∈O.filter _ ↔ _
      simp [hj]
    simp only [hd]
    exact ⟨he.1,he.2.1⟩
  have hO2 : 2*(O.card:ℤ)≤∑ j∈O,charge A R C T j := by
    have hs := sum_le_sum (s:=O) (fun j hj=>(hcol j hj).1)
    simpa [mul_comm] using hs
  have hO4 : 4*(O.card:ℤ)-2*(D.card:ℤ)≤∑ j∈O,charge A R C T j := by
    have hpt (j : ix n) (hj : j∈O) : 4-2*I (j∈D)≤charge A R C T j := by
      have hh := (hcol j hj).2
      by_cases hd : j∈D <;> simpa [I,hd] using hh
    have hsum := sum_le_sum (s:=O) (fun j hj=>hpt j hj)
    have hsub : D⊆O := filter_subset _ _
    have hI : (∑ j∈O,I (j∈D))=(D.card:ℤ) := by
      unfold I
      rw [←sum_filter]
      have hfil : O.filter (fun j=>j∈D)=D := by ext j; simp only [mem_filter]; exact ⟨And.right,fun hj=>⟨hsub hj,hj⟩⟩
      rw [hfil]
      simp
    rw [sum_sub_distrib,←mul_sum,hI] at hsum
    simpa [mul_comm] using hsum
  change 7≤q ∧ (n:ℤ)-f<2*q ∧ 2*(h-f)<(D.card:ℤ)
  change (∑ j,charge A R C T j)<4*q at hbad
  omega


-- Every failing positive cut supplies K eligible repair rows directly.
-- This is actual matrix-level admission; no assumed supply of repairs.
public theorem repair_supply (A : ix n → ix n → ℤ) (R C T : Finset (ix n))
    (ha : Residues A) (hf : 4≤(C.card:ℤ)) (hh : 2*(C.card:ℤ)+3≤(R.card:ℤ))
    (hr : 4≤(n:ℤ)-(R.card:ℤ)) (hT : ∀ i∈T,i∉R)
    (hbad : (∑ j,charge A R C T j)<4*(T.card:ℤ)) :
    ∃ U : Finset (ix n),U⊆T ∧
      (U.card:ℤ)=((R.card:ℤ)-2*(C.card:ℤ))/3 ∧
      ∀ i∈U,5≤∑ j∈outsideCols C,I (A i j=2) := by
  classical
  obtain ⟨hq,hN,hd⟩ := bad_cut_geometry A R C T ha hf hh hr hT hbad
  let D := badDense A C T
  let O := outsideCols C
  let K := ((R.card:ℤ)-2*(C.card:ℤ))/3
  have hK0 : 0≤K := by dsimp [K]; omega
  have hq' : (T.card:ℤ)≤(n:ℤ)-(R.card:ℤ) := by
    have hs : T⊆univ\R := fun i hi=>mem_sdiff.mpr ⟨mem_univ i,hT i hi⟩
    have hc := card_le_card hs
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at hc
    have hh := card_le_univ R
    omega
  have hKq : K.toNat+1≤T.card := by dsimp [K]; omega
  have hDO : D⊆O := filter_subset _ _
  have hd' : 2*(4:ℤ)<(D.card:ℤ) := by dsimp [D]; omega
  have hcol (j : ix n) (hj : j∈D) : (∑ i∈T,I (A i j=1))≤1 := (mem_filter.mp hj).2.2
  have hdense (i : ix n) (hi : i∈T) (j : ix n) (hj : j∈D) : A i j=1 ∨ A i j=2 := by
    have hz : cz A j=0 := (mem_filter.mp hj).2.1
    have hne := cnt_zero (fun i=>A i j) 0 hz i
    have h := ha i j
    omega
  obtain ⟨U,hUT,hUK,hU⟩ := exists_repairs A T D O 4 K.toNat hDO (by decide) hd' hdense hcol hKq
  refine ⟨U,hUT,?_,?_⟩
  · rw [hUK,Int.toNat_of_nonneg hK0]
  · intro i hi
    exact hU i hi

end MyersonSupportZeroCGeometry
#print axioms MyersonSupportZeroCGeometry.column_charge_bound
#print axioms MyersonSupportZeroCGeometry.bad_marked_subset
#print axioms MyersonSupportZeroCGeometry.bad_cut_geometry

#print axioms MyersonSupportZeroCGeometry.repair_supply
