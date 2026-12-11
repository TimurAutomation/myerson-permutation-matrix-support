module
public import ExceptionalUniversalRoute
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportSurplusAdmission
variable {n : ℕ}

public theorem good_geometry_extra (A : ix n → ix n → ℤ) (R X J : Finset (ix n))
    (c : ix n → ℤ) (e : ix n) (m : ℕ) (P : Data A R c e m)
    (hX : X⊆marks R e)
    (hr3 : (R.card:ℤ)≤(n:ℤ)-3)
    (hJ : (J.card:ℤ)≤((dense A R e).card:ℤ)+(∑ i∈marks R e,Vrow A c i)+Vrow A c e+1) :
    let S := good A c e\J
    0≤loss A c ∧ loss A c+((n:ℤ)-(R.card:ℤ))+1≤(S.card:ℤ) ∧
    (X.card:ℤ)+loss A c≤(S.card:ℤ) ∧
    (∑ j∈S,count A X j 0)≤loss A c := by
  classical
  let G := good A c e
  let S := G\J
  let O := Oset c
  let Bad := O.filter (fun j=>A e j≠0)
  have hO : (O.card:ℤ)=(n:ℤ)-((Cset c).card:ℤ) := by
    rw [cardO c P.status,←cardC]
  have hpart : G.card+Bad.card=O.card := by
    have hd : Disjoint G Bad := disjoint_left.mpr (fun j hj hk=>(mem_filter.mp hk).2 (mem_filter.mp hj).2)
    have he : G∪Bad=O := by
      ext j
      by_cases h : A e j=0 <;> simp [G,Bad,good,O,h]
    rw [←card_union_of_disjoint hd,he]
  have hpart' : (G.card:ℤ)+(Bad.card:ℤ)=(O.card:ℤ) := by exact_mod_cast hpart
  have hB : 0≤loss A c := sum_nonneg (fun _ _=>le_max_right _ _)
  have hmass (j : ix n) : I (A e j≠0)≤base (A e j) := by
    have h := P.residues e j
    have hh : A e j=0 ∨ A e j=1 ∨ A e j=2 := by omega
    rcases hh with h|h|h <;> simp [h,I,base]
  have hbad : (Bad.card:ℤ)≤emass A c e := by
    have hcard : (Bad.card:ℤ)=∑ j∈O,I (A e j≠0) := by
      unfold Bad I
      rw [←sum_filter]
      simp
    rw [hcard]
    exact sum_le_sum (fun j _=>hmass j)
  have hsize : (S.card:ℤ)≥(G.card:ℤ)-(J.card:ℤ) := by
    have hh := card_le_card (show G∩J⊆J from inter_subset_right)
    have hG := card_le_card (show G∩J⊆G from inter_subset_left)
    have he : (S.card:ℤ)=(G.card:ℤ)-((G∩J).card:ℤ) := by
      unfold S
      rw [card_sdiff,inter_comm J G,Nat.cast_sub hG]
    have hj : ((G∩J).card:ℤ)≤(J.card:ℤ) := by exact_mod_cast hh
    omega
  obtain ⟨hS0,hE0,hB0,hcharge,hVnn,hV0,heSparse⟩ := basic A R c e m P
  have hbudget := P.budget
  have hV : 0≤∑ i∈marks R e,Vrow A c i := sum_nonneg (fun i _=>hVnn i)
  have hD0 : 0≤((dense A R e).card:ℤ) := by positivity
  have hGbound : (n:ℤ)-((Cset c).card:ℤ)-emass A c e-(J.card:ℤ)≤(S.card:ℤ) := by omega
  have hp := pool_scalar (R.card:ℤ) ((n:ℤ)-(R.card:ℤ)) ((Cset c).card:ℤ)
    ((dense A R e).card:ℤ) (emass A c e) (loss A c) (Vrow A c e)
    (∑ i∈marks R e,Vrow A c i) (exsum A R c e) ((J.card:ℤ)-1) ((S.card:ℤ)+1)
    P.fmin P.hmin (by have :=P.rmin; omega) ⟨hD0,hE0,hB0,hVnn e,hV,hS0⟩
    hbudget hcharge hV0 (by omega) (by omega)
  have hS : loss A c+((n:ℤ)-(R.card:ℤ))+1≤(S.card:ℤ) := by omega
  have hXR : X⊆univ\R := fun i hi=>mem_of_mem_erase (hX hi)
  have hXcard : (X.card:ℤ)≤(n:ℤ)-(R.card:ℤ) := by
    have he : (X.card:ℤ)≤((univ\R : Finset (ix n)).card:ℤ) := by exact_mod_cast card_le_card hXR
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)] at he
    exact he
  have heX : e∉X := by intro hi; exact (mem_erase.mp (hX hi)).1 rfl
  have hlocal (j : ix n) (hj : j∈S) : count A X j 0≤max (cz A j-1) 0 := by
    have hjG : j∈G := (mem_sdiff.mp hj).1
    have he0 : A e j=0 := (mem_filter.mp hjG).2
    have he := count_zero_le A (insert e X) j
    unfold count at he
    rw [sum_insert heX,show I (A e j=0)=1 by simp [I,he0]] at he
    change 1+count A X j 0≤cz A j at he
    omega
  have hSO : S⊆O := fun j hj=>(mem_filter.mp ((mem_sdiff.mp hj).1)).1
  have hholes := sum_le_sum (s:=S) (fun j hj=>hlocal j hj)
  have htot := sum_le_sum_of_subset_of_nonneg hSO (fun j _ _=>le_max_right (cz A j-1) 0)
  change (∑ j∈S,max (cz A j-1) 0)≤loss A c at htot
  change 0≤loss A c ∧ loss A c+((n:ℤ)-(R.card:ℤ))+1≤(S.card:ℤ) ∧
    (X.card:ℤ)+loss A c≤(S.card:ℤ) ∧ (∑ j∈S,count A X j 0)≤loss A c
  exact ⟨hB,hS,by omega,by omega⟩

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.good_geometry_extra

namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusAdmission
variable {n : ℕ}

-- All ordinary demands at once, with arbitrary repair exclusions.
public theorem route_extra (A : ix n → ix n → ℤ) (R X J : Finset (ix n))
    (c : ix n → ℤ) (e : ix n) (m : ℕ) (P : Data A R c e m)
    (hX : X⊆marks R e)
    (hr3 : (R.card:ℤ)≤(n:ℤ)-3)
    (hJ : (J.card:ℤ)≤((dense A R e).card:ℤ)+(∑ i∈marks R e,Vrow A c i)+Vrow A c e+1)
    (d : ix n → ℤ) (hd : ∀ i,0≤d i ∧ d i≤4) (hzero : ∀ i,i∉X → d i=0) :
    let S := good A c e\J
    ∃ F : ix n → ix n → ℤ,
      (∀ i j,0≤F i j ∧ F i j≤MyersonSupportSurplusNetwork.cell A X S i j) ∧
      (∀ i,(∑ j,F i j)=d i) ∧
      (∀ j,(∑ i,F i j)≤4*I (j∈S)) := by
  classical
  obtain ⟨hb,hs,hxs,hholes⟩ := good_geometry_extra A R X J c e m P hX hr3 hJ
  have hr := hr3
  exact MyersonSupportGoodColumns.route A X (good A c e\J) d (loss A c) P.residues hb (by omega) hxs hholes hd hzero

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.route_extra
