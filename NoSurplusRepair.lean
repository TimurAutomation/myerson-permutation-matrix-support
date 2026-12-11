module
public import ZeroCOneAdmission
namespace MyersonSupportNoSurplusRepair
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportRepairSupply MyersonSupportZeroCOneAdmission
variable {n : ℕ}

-- All repair choices are on the same failed positive cut.  The C
-- allocations are integer and balanced, not a fractional certificate.
public theorem negative_admission (A : ix n → ix n → ℤ) (R C T : Finset (ix n))
    (ha : Residues A) (hf : 4≤(C.card:ℤ))
    (hh : 2*(C.card:ℤ)+3≤(R.card:ℤ)) (hT : ∀ i∈T,i∉R)
    (hholes : ∀ i∈T,∃ j∈C,A i j=0)
    (hq : (R.card:ℤ)-(C.card:ℤ)<(T.card:ℤ))
    (hd : 2*((R.card:ℤ)-(C.card:ℤ))-2<(badDense A C T).card) :
    let K := ((R.card:ℤ)-2*(C.card:ℤ)+2)/3
    ∃ (U : Finset (ix n)) (uc : ix n→ℤ),
      U⊆T ∧ (U.card:ℤ)=K ∧
      (∀ i∈U,6≤∑ j∈outsideCols C,I (A i j=2)) ∧
      (∀ j,0≤uc j ∧ (if j∈C then
          uc j≤min (((R.card:ℤ)-2)/3) ((2*cz A j+1)/3) else uc j=0)) ∧
      (∑ j,uc j)=K := by
  classical
  dsimp
  let h : ℤ := R.card
  let f : ℤ := C.card
  let q : ℤ := T.card
  let K := (h-2*f+2)/3
  let D := badDense A C T
  let O := outsideCols C
  have hK0 : 0≤K := by dsimp [K,h,f]; omega
  have hKq : K.toNat+1≤T.card := by dsimp [K,h,f]; omega
  have hd' : 2*(5:ℤ)<(D.card:ℤ) := by dsimp [D]; omega
  have hDO : D⊆O := filter_subset _ _
  have hcol (j : ix n) (hj : j∈D) : (∑ i∈T,I (A i j=1))≤1 := (mem_filter.mp hj).2.2
  have hdense (i : ix n) (hi : i∈T) (j : ix n) (hj : j∈D) : A i j=1 ∨ A i j=2 := by
    have hz : cz A j=0 := (mem_filter.mp hj).2.1
    have hnz := cnt_zero (fun i=>A i j) 0 hz i
    have he :=ha i j
    omega
  obtain ⟨U,hUT,hUK,hU⟩ := exists_repairs A T D O 5 K.toNat hDO (by decide) hd' hdense hcol hKq
  let cap (j : ix n) := if j∈C then min ((h-2)/3) ((2*cz A j+1)/3) else 0
  have hcap (j : ix n) : 0≤cap j := by
    have hz := cz_nn A j
    unfold cap
    split <;> omega
  have hzsum : q≤∑ j∈C,cz A j := by
    have hp (i : ix n) (hi : i∈T) : 1≤∑ j∈C,I (A i j=0) := by
      obtain ⟨j,hj,hz⟩ := hholes i hi
      have he := single_le_sum (f:=fun k=>I (A i k=0)) (fun k _=>(ind_bounds _).1) hj
      simpa [I,hz] using he
    have hs := sum_le_sum (s:=T) (fun i hi=>hp i hi)
    rw [sum_comm] at hs
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    have ht := sum_le_sum (s:=C) (fun j _=>count_zero_le A T j)
    exact hs.trans ht
  have hsum : K≤∑ j,cap j := by
    by_cases hclip : ∃ j∈C,(h-2)/3≤(2*cz A j+1)/3
    · obtain ⟨j,hj,hclip⟩ := hclip
      have hs := single_le_sum (f:=cap) (fun i _=>hcap i) (mem_univ j)
      have he : cap j=(h-2)/3 := by simp [cap,hj,min_eq_left hclip]
      rw [he] at hs
      change K≤_ 
      dsimp [K,h,f] at *
      omega
    · push_neg at hclip
      have hp (j : ix n) (hj : j∈C) : 2*cz A j-1≤3*cap j := by
        have hh := hclip j hj
        simp [cap,hj,min_eq_right (le_of_lt hh)]
        omega
      have hs := sum_le_sum (s:=C) (fun j hj=>hp j hj)
      rw [sum_sub_distrib,←mul_sum,←mul_sum] at hs
      simp only [sum_const,nsmul_eq_mul,mul_one] at hs
      have ht := sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun j _ _=>hcap j)
      change q≤∑ j∈C,cz A j at hzsum
      dsimp [K,h,f,q] at *
      omega
  obtain ⟨uc,huc,_,hs⟩ := MyersonSupportNested.allocate_int (univ : Finset (ix n)) cap K
    (fun j _=>hcap j) ⟨hK0,hsum⟩
  refine ⟨U,uc,hUT,?_,hU,?_,hs⟩
  · rw [hUK,Int.toNat_of_nonneg hK0]
  · intro j
    have he := huc j (mem_univ j)
    refine ⟨he.1,?_⟩
    by_cases hj:j∈C
    · simpa [cap,hj,h] using he.2
    · simp [cap,hj] at he ⊢
      omega

end MyersonSupportNoSurplusRepair
#print axioms MyersonSupportNoSurplusRepair.negative_admission
