module
public import BackwardPositiveDichotomy
public import NoSurplusReserve
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusNetwork MyersonSupportSurplusReserve MyersonSupportZeroCGeometry
variable {n : ℕ}

-- All local reserve facts needed by the two Backward cut regimes.
-- extra=false is the distinguished special-free case.
public structure ReserveData (A : ix n→ix n→ℤ) (O J : Finset (ix n))
    (H0 loss u b H : ix n→ℤ) (C0 : ℤ) (extra : Bool) : Prop where
  specialSub : J⊆O
  specialCount : (J.card:ℤ)≤4
  specialFree : extra=false → J=∅
  nonneg : ∀ j,0≤u j ∧ 0≤b j ∧ 0≤H j
  outside : ∀ j∉O,u j=0 ∧ b j=0 ∧ H j=0
  caps : ∀ j∈O,5≤H j ∧ H j=H0 j-3*u j ∧ b j=2*cz A j+2-6*u j-loss j
  dense : ∀ j∈O,cz A j=0 → 6≤H j ∧ u j=0
  zero0 : ∀ j∈O,j∉J → u j=0 → cz A j≤3
  zero1 : ∀ j∈O,j∉J → u j=1 → cz A j≤6
  twoBase : ∀ j∈O,j∉J → 1≤cz A j → 4≤2*cz A j+2-6*u j
  special : ∀ j∈J,u j=1 ∧ 2≤cz A j ∧ cz A j≤3 ∧ loss j=0
  countBudget : (J.card:ℤ)≤C0+∑ j∈O,u j
  exhausted : extra=true → (∑ j∈O,u j)+C0<4 → ∀ j∈O,loss j=0 → u j=0 → cz A j≤1
  large : ∀ j∈O,7≤cz A j→min 9 (cz A j-3)≤3*u j
  specialLimit : (J.card:ℤ)≤max 0 (4-C0)

public theorem choose_reserves (A : ix n→ix n→ℤ) (O : Finset (ix n)) (H0 loss : ix n→ℤ)
    (C0 : ℤ) (extra : Bool) (hc0:0≤C0)
    (hHmin : ∀ j∈O,14≤H0 j) (hLossNN : ∀ j,0≤loss j)
    (hLossMax : ∀ j∈O,loss j≤2) :
    ∃ (J : Finset (ix n)) (u b H : ix n→ℤ),ReserveData A O J H0 loss u b H C0 extra := by
  classical
  let B := ∑ j∈O,MyersonSupportSurplusReserve.base A O H0 j
  have hb (j : ix n) (hj : j∈O) : 0≤MyersonSupportSurplusReserve.base A O H0 j := by
    have hh := hHmin j hj
    simp [MyersonSupportSurplusReserve.base,hj]
    omega
  have hB : 0≤B := sum_nonneg hb
  let k := if extra then min (avail A O loss).card (max 0 (4-B-C0)).toNat else 0
  obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq (show k≤(avail A O loss).card by dsimp [k]; split <;> omega)
  have hJO : J⊆O := fun j hj=>(mem_filter.mp (hJ hj)).1
  have hJ8 : (J.card:ℤ)≤4 := by rw [hcard]; dsimp [k]; split <;> omega
  let u j := MyersonSupportSurplusReserve.base A O H0 j+I (j∈J)
  let H j := if j∈O then H0 j-3*u j else 0
  let b j := if j∈O then 2*cz A j+2-6*u j-loss j else 0
  have hsum : (∑ j∈O,u j)=B+(J.card:ℤ) := by simp [u,sum_add_distrib,indicator_sub O J hJO,B]
  have hsat : extra=true → (∑ j∈O,u j)+C0<4 → J=avail A O loss := by
    intro he hs
    rw [hsum] at hs
    apply eq_of_subset_of_card_le hJ
    rw [hcard]
    simp [k,he] at *
    omega
  have hsp (j : ix n) (hj : j∈J) : u j=1 ∧ 2≤cz A j ∧ cz A j≤3 ∧ loss j=0 := by
    have he := (mem_filter.mp (hJ hj)).2
    have hh := hHmin j (hJO hj)
    simp [u,MyersonSupportSurplusReserve.base,hJO hj,I,hj]
    omega
  have hout (j : ix n) (hj : j∉O) : u j=0 ∧ b j=0 ∧ H j=0 := by
    have hn : j∉J := fun he=>hj (hJO he)
    simp [u,b,H,MyersonSupportSurplusReserve.base,I,hj,hn]
  have hH (j : ix n) (hj : j∈O) : 5≤H j := by
    have hh := hHmin j hj
    by_cases hJ:j∈J
    · have he := hsp j hJ
      simp [H,hj]
      omega
    · simp [H,u,MyersonSupportSurplusReserve.base,I,hj,hJ]
      omega
  have htwo (j : ix n) (hj : j∈O) (hn : j∉J) (hz : 1≤cz A j) :
      4≤2*cz A j+2-6*u j := by
    simp [u,MyersonSupportSurplusReserve.base,I,hj,hn]
    omega
  have hnn (j : ix n) : 0≤u j ∧ 0≤b j ∧ 0≤H j ∧ 0≤loss j := by
    by_cases hj:j∈O
    · have h1 := hb j hj
      have h2 := ind_bounds (j∈J)
      have h3 := hH j hj
      have hl := hLossNN j
      have hl' := hLossMax j hj
      have hz := cz_nn A j
      have hu : 0≤u j := by dsimp [u]; omega
      refine ⟨hu,?_,by omega,hl⟩
      by_cases hjJ:j∈J
      · have he := hsp j hjJ
        simp [b,hj]
        omega
      · by_cases hz0:cz A j=0
        · simp [b,u,MyersonSupportSurplusReserve.base,I,hj,hjJ,hz0]
          have he := hl'
          omega
        · have he := htwo j hj hjJ (by omega)
          simp [b,hj]
          omega
    · have he := hout j hj
      have hl := hLossNN j
      omega
  have hJr : (J.card:ℤ)≤C0+∑ j∈O,u j := by rw [hsum]; omega
  refine ⟨J,u,b,H,⟨hJO,hJ8,?_,fun j=>⟨(hnn j).1,(hnn j).2.1,(hnn j).2.2.1⟩,hout,?_,?_,?_,?_,htwo,hsp,hJr,?_,?_,?_⟩⟩
  · intro he
    have hc : J.card=0 := by rw [hcard]; simp [k,he]
    exact card_eq_zero.mp hc
  · intro j hj
    exact ⟨hH j hj,by simp [H,hj],by simp [b,hj]⟩
  · intro j hj hz
    have hh := hHmin j hj
    have hno : j∉J := fun he=>by have := (hsp j he).2.1; omega
    simp [H,u,MyersonSupportSurplusReserve.base,I,hj,hno,hz]
    omega
  · intro j hj hn hu
    have hh := hHmin j hj
    simp [u,MyersonSupportSurplusReserve.base,I,hj,hn] at hu
    omega
  · intro j hj hn hu
    have hh := hHmin j hj
    simp [u,MyersonSupportSurplusReserve.base,I,hj,hn] at hu
    omega
  · intro he hs j hj hl hu
    have hn : j∉J := fun he=>by have := hsp j he; omega
    have hz : cz A j≤3 := by
      have hh := hHmin j hj
      simp [u,MyersonSupportSurplusReserve.base,I,hj,hn] at hu
      omega
    by_contra! h
    apply hn
    rw [hsat he hs]
    exact mem_filter.mpr ⟨hj,by omega,hz,hl⟩
  · intro j hj hz
    have hh := hHmin j hj
    have hno : j∉J := fun he=>by have := (hsp j he).2.2.1; omega
    simp [u,MyersonSupportSurplusReserve.base,I,hj,hno]
    omega

  · rw [hcard]
    dsimp [k]
    split <;> omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.choose_reserves
