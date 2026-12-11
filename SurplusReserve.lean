module
public import SurplusNetwork
namespace MyersonSupportSurplusReserve
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusNetwork
variable {n : ℕ}

@[expose] public def base (A : ix n → ix n → ℤ) (O : Finset (ix n)) (H0 : ix n → ℤ) (j : ix n) : ℤ :=
  if j∈O then min ((H0 j-5)/3) (max 0 ((cz A j-1)/3)) else 0
@[expose] public def avail (A : ix n → ix n → ℤ) (O : Finset (ix n)) (loss : ix n → ℤ) :=
  O.filter (fun j=>2≤cz A j ∧ cz A j≤3 ∧ loss j=0)

public structure PreData (A : ix n → ix n → ℤ) (X Y O : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (H0 loss : ix n → ℤ) : Prop where
  residues : Residues A
  fmin : 7≤f
  hmin : 2*f+10≤h
  rmin : 2≤r
  oc : (O.card:ℤ)=h+r-f
  xc : (X.card:ℤ)≤r-1
  ym : Y⊆X
  winactive : W∉X
  wsmall : (∑ j∈O,I (A W j≠0))≤f-7
  holes : ∀ i∈Y,(∑ j∈O,I (A i j=0))≤3
  budget : S≤h-2*f-3
  lossNN : ∀ j,0≤loss j
  lossMax : ∀ j∈O,loss j≤3 ∧ (cz A j=0 → loss j≤2)
  Hmin : ∀ j∈O,11≤H0 j
  lossSum : (∑ j∈O,loss j)≤S
  lossCount : Y.Nonempty → ((O.filter (fun j=>0<loss j)).card:ℤ)≤r-2+S/3

-- All special reserves are constructed, rather than supplied as
-- existentially guessed column slots. At most 8, saturated if needed.
public theorem choose (A : ix n → ix n → ℤ) (X Y O : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (H0 loss : ix n → ℤ) (D : PreData A X Y O W h f r S H0 loss) :
    ∃ (J : Finset (ix n)) (u b H : ix n → ℤ),
      Data A X Y O J W h f r S u b H loss ∧
      (∀ j∉O,u j=0 ∧ b j=0 ∧ H j=0) ∧
      (∀ j∈O,H j=H0 j-3*u j) := by
  classical
  let B := ∑ j∈O,base A O H0 j
  have hb (j : ix n) (hj : j∈O) : 0≤base A O H0 j := by
    have hh := D.Hmin j hj
    simp [base,hj]
    omega
  have hB : 0≤B := sum_nonneg hb
  let k := min (avail A O loss).card (max 0 (8-B)).toNat
  obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq (show k≤(avail A O loss).card by dsimp [k]; omega)
  have hJO : J⊆O := fun j hj=>(mem_filter.mp (hJ hj)).1
  have hJ8 : (J.card:ℤ)≤8 := by rw [hcard]; dsimp [k]; omega
  let u j := base A O H0 j+I (j∈J)
  let H j := if j∈O then H0 j-3*u j else 0
  let b j := if j∈O then 2*cz A j+2-6*u j-loss j else 0
  have hsum : (∑ j∈O,u j)=B+(J.card:ℤ) := by simp [u,sum_add_distrib,indicator_sub O J hJO,B]
  have hsat : (∑ j∈O,u j)<8 → J=avail A O loss := by
    intro hs
    rw [hsum] at hs
    apply eq_of_subset_of_card_le hJ
    rw [hcard]
    dsimp [k] at *
    omega
  have hsp (j : ix n) (hj : j∈J) : u j=1 ∧ 2≤cz A j ∧ cz A j≤3 ∧ loss j=0 := by
    have he := (mem_filter.mp (hJ hj)).2
    have hh := D.Hmin j (hJO hj)
    simp [u,base,hJO hj,I,hj]
    omega
  have hout (j : ix n) (hj : j∉O) : u j=0 ∧ b j=0 ∧ H j=0 := by
    have hn : j∉J := fun he=>hj (hJO he)
    simp [u,b,H,base,I,hj,hn]
  have hH (j : ix n) (hj : j∈O) : 5≤H j := by
    have hh := D.Hmin j hj
    by_cases hJ:j∈J
    · have he := hsp j hJ
      simp [H,hj]
      omega
    · simp [H,u,base,I,hj,hJ]
      omega
  have htwo (j : ix n) (hj : j∈O) (hn : j∉J) (hz : 1≤cz A j) :
      4≤2*cz A j+2-6*u j := by
    simp [u,base,I,hj,hn]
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
        · simp [b,u,base,I,hj,hjJ,hz0]
          have he := hl'.2 hz0
          omega
        · have he := htwo j hj hjJ (by omega)
          simp [b,hj]
          omega
    · have he := hout j hj
      have hl := D.lossNN j
      omega
  refine ⟨J,u,b,H,⟨D.residues,D.fmin,D.hmin,D.rmin,D.oc,D.xc,D.ym,D.winactive,D.wsmall,D.holes,D.budget,
    hJO,hJ8,hnn,?_,?_,?_,htwo,hsp,D.lossSum,D.lossCount,?_⟩,hout,?_⟩
  · intro j hj
    exact ⟨hH j hj,by simp [b,hj]⟩
  · intro j hj hn hu
    have hh := D.Hmin j hj
    simp [u,base,I,hj,hn] at hu
    omega
  · intro j hj hn hu
    have hh := D.Hmin j hj
    simp [u,base,I,hj,hn] at hu
    omega
  · intro hs j hj hl hu
    have hn : j∉J := fun he=>by have := hsp j he; omega
    have hz : cz A j≤3 := by
      have hh := D.Hmin j hj
      simp [u,base,I,hj,hn] at hu
      omega
    by_contra! h
    apply hn
    rw [hsat hs]
    exact mem_filter.mpr ⟨hj,by omega,hz,hl⟩
  · intro j hj
    simp [H,hj]

end MyersonSupportSurplusReserve
#print axioms MyersonSupportSurplusReserve.choose
