module
public import ExceptionalExchangeActual
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission
variable {n : ℕ}

-- Admit a singleton directly from the actual backward resource, not from
-- a circular assertion that the backward matrix is already solved.
public theorem backward_singleton_lowzeros (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (m : ℕ) (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m)
    (ha : Residues A) (hm : Margins A 1) (hw : WeakA A r c)
    (hb : Backward A r c) (hmax : repeatCount A r c≤(n:ℤ)-2)
    (e : ix n) (he : e∉MyersonSupportNested.ordRows A r c)
    (hs : (∑ j,A e j)=1) (hz : ∀ j∈Oset c,cz A j≤1) :
    Within A (4*m) := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ : Finset (ix n))\R
  let X := marks R e
  have heM : e∈M := by simp [M,R,he]
  have hR : (R.card:ℤ)=repeatCount A r c := MyersonSupportNested.ordRows_card A r c
  have hC := cardC c
  have hf := hw.2.2.2.1
  have hfmod := hw.2.2.2.2.1
  obtain ⟨hch,hnn,hbud,hh,_⟩ := MyersonSupportSurplusAdmission.actual_resource A r c m hn ha hm hw hb
  change (∀ i∈M,0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i)) at hch
  change (∑ i∈M,excess A c i)≤(R.card:ℤ)-2*((Cset c).card:ℤ)-3 at hbud
  change 2*((Cset c).card:ℤ)+3≤(R.card:ℤ) at hh
  have hzero := (MyersonSupportBackwardAdmission.resource A r c ha hw hb).1
  have hrep (i : ix n) (hi : i∈R) (j : ix n) : A i j=word c j :=
    ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
  have hx (i : ix n) (hi : i∈X) : i∈M := (mem_erase.mp hi).2
  have hdistinct (i : ix n) (hi : i∈X) : ¬repeated (A i) c := by
    intro hr
    exact (mem_sdiff.mp (hx i hi)).2 ((MyersonSupportNested.ordRows_mem A r c i).mpr ⟨cnt_zero r 0 hzero i,hr⟩)
  have hsplit : (∑ i∈X,excess A c i)+excess A c e=∑ i∈M,excess A c i :=
    sum_erase_add M _ heM
  have heex := (hch e heM).1
  have hE : emass A c e≤2 := by
    unfold emass
    have h1 : (∑ j∈Oset c,base (A e j))≤∑ j∈Oset c,2*A e j := by
      apply sum_le_sum
      intro j _
      have h := ha e j
      have hh : A e j=0 ∨ A e j=1 ∨ A e j=2 := by omega
      rcases hh with h|h|h <;> simp [h,base]
    have h2 := sum_le_sum_of_subset_of_nonneg (f:=fun j=>2*A e j)
      (subset_univ (Oset c)) (fun j _ _=>by have := (ha e j).1; omega)
    rw [←mul_sum,←mul_sum,hs] at h2
    rw [←mul_sum] at h1
    omega
  have hL : loss A c=0 := by
    unfold loss
    exact sum_eq_zero (fun j hj=>max_eq_right (by have :=hz j hj; omega))
  have P : Data A R c e m := by
    refine ⟨ha,hm,hw.2.1,hn,hm3,by omega,by omega,by omega,by omega,he,hrep,hdistinct,fun i hi=>hch i (hx i hi),?_⟩
    unfold exsum
    change (∑ i∈X,excess A c i)+emass A c e+loss A c≤_
    omega
  exact actual_all A R c e m P (by omega)

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.backward_singleton_lowzeros
