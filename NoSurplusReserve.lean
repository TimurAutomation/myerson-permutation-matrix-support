module
public import NoSurplusGeometry
public import SurplusReserve
namespace MyersonSupportNoSurplusReserve
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusNetwork MyersonSupportSurplusReserve MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry
variable {n : ℕ}

public structure PreData (A : ix n → ix n → ℤ) (R C X : Finset (ix n))
    (S : ℤ) (H0 loss : ix n → ℤ) : Prop where
  residues : Residues A
  fmin : 4≤(C.card:ℤ)
  hmin : 2*(C.card:ℤ)+3≤(R.card:ℤ)
  marked : ∀ i∈X,i∉R
  Czero : ∀ i∈X,∃ j∈C,A i j=0
  budget : S≤(R.card:ℤ)-2*(C.card:ℤ)-3
  lossNN : ∀ j,0≤loss j
  lossMax : ∀ j∈outsideCols C,loss j≤2
  Hmin : ∀ j∈outsideCols C,14≤H0 j
  lossSum : (∑ j∈outsideCols C,loss j)≤S
  lossCut : ∀ T⊆X,(∑ j∈outsideCols C,loss j)≤2*((n:ℤ)-(R.card:ℤ)-(T.card:ℤ))
  blockedCut : ∀ T⊆X,((outsideCols C).filter (fun j=>0<loss j)).card≤n-R.card-T.card

theorem choose (A : ix n → ix n → ℤ) (R C X : Finset (ix n))
    (S C0 : ℤ) (H0 loss : ix n → ℤ) (D : PreData A R C X S H0 loss)
    (hc0 : 0≤C0) :
    ∃ (J : Finset (ix n)) (u b H : ix n → ℤ) (R0 : ℤ),
      MyersonSupportNoSurplusGeometry.Data A R C X J u b H loss S R0 ∧
      R0=C0+∑ j∈outsideCols C,u j ∧
      (∀ j∉outsideCols C,u j=0 ∧ b j=0 ∧ H j=0) ∧
      (∀ j∈outsideCols C,H j=H0 j-3*u j) ∧
      (∀ j∈outsideCols C,7≤cz A j→min 9 (cz A j-3)≤3*u j) := by
  classical
  let O := outsideCols C
  let B := ∑ j∈O,MyersonSupportSurplusReserve.base A O H0 j
  have hb (j : ix n) (hj : j∈O) : 0≤MyersonSupportSurplusReserve.base A O H0 j := by
    have hh := D.Hmin j hj
    simp [MyersonSupportSurplusReserve.base,hj]
    omega
  have hB : 0≤B := sum_nonneg hb
  let k := min (avail A O loss).card (max 0 (4-B-C0)).toNat
  obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq (show k≤(avail A O loss).card by dsimp [k]; omega)
  have hJO : J⊆O := fun j hj=>(mem_filter.mp (hJ hj)).1
  have hJ8 : (J.card:ℤ)≤4 := by rw [hcard]; dsimp [k]; omega
  let u j := MyersonSupportSurplusReserve.base A O H0 j+I (j∈J)
  let H j := if j∈O then H0 j-3*u j else 0
  let b j := if j∈O then 2*cz A j+2-6*u j-loss j else 0
  have hsum : (∑ j∈O,u j)=B+(J.card:ℤ) := by simp [u,sum_add_distrib,indicator_sub O J hJO,B]
  have hsat : (∑ j∈O,u j)+C0<4 → J=avail A O loss := by
    intro hs
    rw [hsum] at hs
    apply eq_of_subset_of_card_le hJ
    rw [hcard]
    dsimp [k] at *
    omega
  have hsp (j : ix n) (hj : j∈J) : u j=1 ∧ 2≤cz A j ∧ cz A j≤3 ∧ loss j=0 := by
    have he := (mem_filter.mp (hJ hj)).2
    have hh := D.Hmin j (hJO hj)
    simp [u,MyersonSupportSurplusReserve.base,hJO hj,I,hj]
    omega
  have hout (j : ix n) (hj : j∉O) : u j=0 ∧ b j=0 ∧ H j=0 := by
    have hn : j∉J := fun he=>hj (hJO he)
    simp [u,b,H,MyersonSupportSurplusReserve.base,I,hj,hn]
  have hH (j : ix n) (hj : j∈O) : 5≤H j := by
    have hh := D.Hmin j hj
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
      have hl := D.lossNN j
      have hl' := D.lossMax j hj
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
      have hl := D.lossNN j
      omega
  let R0 := C0+∑ j∈O,u j
  have hR : (∑ j∈O,u j)≤R0 := by dsimp [R0]; omega
  have hJr : (J.card:ℤ)≤R0 := by dsimp [R0]; rw [hsum]; omega
  refine ⟨J,u,b,H,R0,⟨D.residues,D.fmin,D.hmin,D.marked,D.Czero,D.budget,
    ?_,?_,?_,?_,?_,htwo,hJO,hsp,hJ8,hR,hJr,D.lossSum,D.lossCut,D.blockedCut,?_⟩,rfl,hout,?_,?_⟩
  · intro j hj
    change j∈O at hj
    have hn := hnn j
    exact ⟨hn.1,hn.2.1,hH j hj,hn.2.2.2,D.lossMax j hj⟩
  · intro j hj
    change j∈O at hj
    simp [b,hj]
  · intro j hj hz
    change j∈O at hj
    have hh := D.Hmin j hj
    have hno : j∉J := fun he=>by have := (hsp j he).2.1; omega
    simp [H,u,MyersonSupportSurplusReserve.base,I,hj,hno,hz]
    omega
  · intro j hj hn hu
    change j∈O at hj
    have hh := D.Hmin j hj
    simp [u,MyersonSupportSurplusReserve.base,I,hj,hn] at hu
    omega
  · intro j hj hn hu
    change j∈O at hj
    have hh := D.Hmin j hj
    simp [u,MyersonSupportSurplusReserve.base,I,hj,hn] at hu
    omega
  · intro hs j hj hl hu
    change j∈O at hj
    have hn : j∉J := fun he=>by have := hsp j he; omega
    have hz : cz A j≤3 := by
      have hh := D.Hmin j hj
      simp [u,MyersonSupportSurplusReserve.base,I,hj,hn] at hu
      omega
    by_contra! h
    apply hn
    rw [hsat (by dsimp [R0] at hs; omega)]
    exact mem_filter.mpr ⟨hj,by omega,hz,hl⟩
  · intro j hj
    change j∈O at hj
    simp [H,hj]
  · intro j hj hz
    change j∈O at hj
    have hh := D.Hmin j hj
    have hno : j∉J := fun he=>by have := (hsp j he).2.2.1; omega
    simp [u,MyersonSupportSurplusReserve.base,I,hj,hno]
    omega

end MyersonSupportNoSurplusReserve
#print axioms MyersonSupportNoSurplusReserve.choose
