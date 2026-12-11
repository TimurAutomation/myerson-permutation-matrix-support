module
public import AReserve
namespace MyersonSupportRepairSupply
open Finset BigOperators MyersonSupportReserveCut
variable {n : ℕ}

-- Two different low-two rows cannot coexist on many dense columns
-- with at most one one per column. Exact finite double-counting;
-- no assumption on the rest of the matrix.
theorem low_two_unique (A : ix n → ix n → ℤ) (T D O : Finset (ix n)) (k : ℤ)
    (hDO : D⊆O) (hk : 0≤k) (hd : 2*k<(D.card:ℤ))
    (hdense : ∀ i∈T,∀ j∈D,A i j=1 ∨ A i j=2)
    (hcol : ∀ j∈D,(∑ i∈T,I (A i j=1))≤1) :
    (T.filter (fun i=>(∑ j∈O,I (A i j=2))≤k)).card≤1 := by
  classical
  let L := T.filter (fun i=>(∑ j∈O,I (A i j=2))≤k)
  have hL : L⊆T := filter_subset _ _
  have hrow (i : ix n) (hi : i∈L) :
      (D.card:ℤ)-k≤∑ j∈D,I (A i j=1) := by
    have htwo : (∑ j∈D,I (A i j=2))≤∑ j∈O,I (A i j=2) :=
      sum_le_sum_of_subset_of_nonneg hDO (fun j _ _=>(ind_bounds (A i j=2)).1)
    have hbudget : (∑ j∈O,I (A i j=2))≤k := (mem_filter.mp hi).2
    have he : (∑ j∈D,I (A i j=1))+(∑ j∈D,I (A i j=2))=(D.card:ℤ) := by
      rw [←sum_add_distrib]
      calc
        _ = ∑ j∈D,(1:ℤ) := by
          apply sum_congr rfl
          intro j hj
          rcases hdense i (hL hi) j hj with h|h <;> simp [I,h]
        _ = _ := by simp
    omega
  have hc (j : ix n) (hj : j∈D) :
      (∑ i∈L,I (A i j=1))≤1 :=
    (sum_le_sum_of_subset_of_nonneg hL (fun i _ _=>(ind_bounds (A i j=1)).1)).trans (hcol j hj)
  have h1 := sum_le_sum (s:=L) (fun i hi=>hrow i hi)
  have h2 := sum_le_sum (s:=D) (fun j hj=>hc j hj)
  rw [sum_comm] at h1
  simp only [sum_const,nsmul_eq_mul,mul_one] at h1 h2
  have hmul : (L.card:ℤ)*((D.card:ℤ)-k)≤(D.card:ℤ) := h1.trans h2
  by_contra! h
  have hcard : 2≤(L.card:ℤ) := by exact_mod_cast h
  have hpos : 0≤(D.card:ℤ)-k := by omega
  have hh := mul_le_mul_of_nonneg_right hcard hpos
  omega

-- Uniform repair admission for the large bad dense groups in all
-- opposite-sign complement cases. k=4 or5 yields >=5 or6 twos.
public theorem exists_repairs (A : ix n → ix n → ℤ) (T D O : Finset (ix n))
    (k : ℤ) (K : ℕ)
    (hDO : D⊆O) (hk : 0≤k) (hd : 2*k<(D.card:ℤ))
    (hdense : ∀ i∈T,∀ j∈D,A i j=1 ∨ A i j=2)
    (hcol : ∀ j∈D,(∑ i∈T,I (A i j=1))≤1)
    (hK : K+1≤T.card) :
    ∃ U : Finset (ix n),U⊆T ∧ U.card=K ∧ ∀ i∈U,k+1≤∑ j∈O,I (A i j=2) := by
  classical
  let L := T.filter (fun i=>(∑ j∈O,I (A i j=2))≤k)
  let H := T.filter (fun i=>k<(∑ j∈O,I (A i j=2)))
  have hL : L.card≤1 := low_two_unique A T D O k hDO hk hd hdense hcol
  have he : H=T\L := by
    ext i
    simp only [H,L,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨ht,hk⟩
      exact ⟨ht,fun h=>not_le.mpr hk h.2⟩
    · rintro ⟨ht,hnot⟩
      exact ⟨ht,lt_of_not_ge (fun h=>hnot ⟨ht,h⟩)⟩
  have hsub : L⊆T := filter_subset _ _
  have hc : H.card=T.card-L.card := by
    rw [he,card_sdiff]
    have hh : L∩T=L := inter_eq_left.mpr hsub
    rw [hh]
  obtain ⟨U,hUH,hcard⟩ := exists_subset_card_eq (show K≤H.card by omega)
  refine ⟨U,hUH.trans (filter_subset _ _),hcard,?_⟩
  intro i hi
  have hh := (mem_filter.mp (hUH hi)).2
  omega

end MyersonSupportRepairSupply
#print axioms MyersonSupportRepairSupply.low_two_unique
#print axioms MyersonSupportRepairSupply.exists_repairs
