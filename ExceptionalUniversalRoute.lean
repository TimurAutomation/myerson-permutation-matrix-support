module
public import ExceptionalUniversalGeometry
public import GoodColumns
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusAdmission
variable {n : ℕ}

-- All ordinary demands at once, with arbitrary repair exclusions.
theorem route_all (A : ix n → ix n → ℤ) (R X J : Finset (ix n))
    (c : ix n → ℤ) (e : ix n) (m : ℕ) (P : Data A R c e m)
    (hX : X⊆marks R e)
    (hJ : (J.card:ℤ)≤((dense A R e).card:ℤ)+(∑ i∈marks R e,Vrow A c i)+Vrow A c e)
    (d : ix n → ℤ) (hd : ∀ i,0≤d i ∧ d i≤4) (hzero : ∀ i,i∉X → d i=0) :
    let S := good A c e\J
    ∃ F : ix n → ix n → ℤ,
      (∀ i j,0≤F i j ∧ F i j≤MyersonSupportSurplusNetwork.cell A X S i j) ∧
      (∀ i,(∑ j,F i j)=d i) ∧
      (∀ j,(∑ i,F i j)≤4*I (j∈S)) := by
  classical
  obtain ⟨hb,hs,hxs,hholes⟩ := good_geometry A R X J c e m P hX hJ
  have hr := P.rmin
  exact MyersonSupportGoodColumns.route A X (good A c e\J) d (loss A c) P.residues hb (by omega) hxs hholes hd hzero

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.route_all
