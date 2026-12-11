module
public import ExceptionalOneData
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission
variable {n : ℕ}

@[expose] public def marks (R : Finset (ix n)) (e : ix n) := (univ\R).erase e
@[expose] public def good (A : ix n → ix n → ℤ) (c : ix n → ℤ) (e : ix n) := (Oset c).filter (fun j=>A e j=0)
@[expose] public def dense (A : ix n → ix n → ℤ) (R : Finset (ix n)) (e : ix n) :=
  (marks R e).filter (fun i=>rz A i=0)
@[expose] public def loss (A : ix n → ix n → ℤ) (c : ix n → ℤ) := ∑ j∈Oset c,max (cz A j-1) 0
@[expose] public def emass (A : ix n → ix n → ℤ) (c : ix n → ℤ) (e : ix n) := ∑ j∈Oset c,base (A e j)
@[expose] public def exsum (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ) (e : ix n) := ∑ i∈marks R e,excess A c i

public structure Data (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ) (e : ix n) (m : ℕ) : Prop where
  residues : Residues A
  margins : Margins A 1
  status : ∀ j,c j=0 ∨ c j=2
  nsize : (n:ℤ)=3*(m:ℤ)
  mmin : 3≤m
  fmin : 1≤((Cset c).card:ℤ)
  fmod : ((Cset c).card:ℤ)%3=1
  hmin : 2*((Cset c).card:ℤ)+1≤(R.card:ℤ)
  rmin : (R.card:ℤ)≤(n:ℤ)-2
  exception : e∉R
  rep : ∀ i∈R,∀ j,A i j=word c j
  distinct : ∀ i∈marks R e,¬repeated (A i) c
  charges : ∀ i∈marks R e,0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i)
  budget : exsum A R c e+emass A c e+loss A c≤(R.card:ℤ)-2*((Cset c).card:ℤ)-1

public theorem actual_data (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hF : Forward A r c) (he : cnt r 0=1)
    (hmax : repeatCount A r c≤(n:ℤ)-2) :
    ∃ e,Data A (MyersonSupportNested.ordRows A r c) c e m := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let Z := (univ : Finset (ix n)).filter (fun i=>r i=0)
  let C := Cset c
  let O := Oset c
  have hc := hw.2.1
  have hR : (R.card:ℤ)=repeatCount A r c := MyersonSupportNested.ordRows_card A r c
  have hZ : (Z.card:ℤ)=cnt r 0 := by
    rw [←MyersonSupportZeroBoost.sum_indicator Z]
    unfold cnt
    apply sum_congr rfl
    intro i _
    simp [Z]
  have hZ1 : Z.card=1 := by omega
  obtain ⟨e,he0⟩ := card_eq_one.mp hZ1
  have hstatus (i : ix n) : r i=0 ↔ i=e := by
    have hh : i∈Z ↔ i=e := by rw [he0]; simp
    simpa [Z] using hh
  have heR : e∉R := fun h=>((MyersonSupportNested.ordRows_mem A r c e).mp h).1 ((hstatus e).2 rfl)
  have heM : e∈(univ\R : Finset (ix n)) := by simp [heR]
  have hC : ((Cset c).card:ℤ)=cnt c 2 := cardC c
  let X := marks R e
  have hXmem (i : ix n) : i∈X ↔ i∉R ∧ i≠e := by simp [X,marks,and_comm]
  have hX : (X.card:ℤ)=(n:ℤ)-(R.card:ℤ)-1 := by
    dsimp [X,marks]
    have hRc : R.card≤n := by simpa using card_le_univ R
    have hlt : R.card<n := by
      exact_mod_cast (show (R.card:ℤ)<(n:ℤ) by omega)
    have hpos : 1≤n-R.card := Nat.sub_pos_of_lt hlt
    rw [card_erase_of_mem heM,card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub hpos,Nat.cast_sub hRc]
    norm_num
  have hnot (i : ix n) (hi : i∈X) : ¬repeated (A i) c := by
    intro hh
    have hi' := (hXmem i).1 hi
    have hr : r i≠0 := fun h=>hi'.2 ((hstatus i).1 h)
    exact hi'.1 ((MyersonSupportNested.ordRows_mem A r c i).mpr ⟨hr,hh⟩)
  have hex (i : ix n) (hi : i∈X) : 0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i) := by
    have hd := defect_nonneg (A i) c
    have hne : defect (A i) c≠0 := fun h=>hnot i hi ((defect_zero_iff (A i) c (ha i) hc).mp h)
    constructor
    · unfold excess; omega
    · intro hz
      have hmod : (∑ j,A i j)%3=((n:ℤ)+cnt c 2)%3 := by have :=hm.1 i; have :=hw.2.2.2.2.1; omega
      have h := dense_defect_ge_two (A i) c (ha i) hc hz hw.2.2.2.1 hmod (hnot i hi)
      unfold excess
      omega
  have hG : G A r c=∑ i∈X,defect (A i) c := by
    unfold G
    symm
    calc
      _ = ∑ i∈X,I (r i≠0)*defect (A i) c := by
        apply sum_congr rfl
        intro i hi
        have hne : r i≠0 := fun h=>((hXmem i).1 hi).2 ((hstatus i).1 h)
        simp [I,hne]
      _ = ∑ i,I (r i≠0)*defect (A i) c := by
        apply sum_subset (subset_univ X)
        intro i _ hi
        by_cases h : i=e
        · subst i; simp [I,(hstatus e).2 rfl]
        · have hir : i∈R := by by_contra hn'; exact hi ((hXmem i).2 ⟨hn',h⟩)
          have hz := (defect_zero_iff (A i) c (ha i) hc).mpr ((MyersonSupportNested.ordRows_mem A r c i).mp hir).2
          simp [hz]
  have hS : (∑ i∈X,excess A c i)=G A r c-((n:ℤ)-repeatCount A r c-1) := by
    unfold excess
    rw [sum_sub_distrib,←hG,sum_const,nsmul_eq_mul,hX,hR,mul_one]
  have hE : MyersonSupportReserveCut.E A r c=emass A c e := by
    unfold MyersonSupportReserveCut.E
    rw [sum_eq_single e]
    · simp [I,(hstatus e).2 rfl]
      unfold outsideMass emass Oset
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj:c j=0 <;> simp [I,hj]
    · intro i _ hne
      have h : r i≠0 := fun h=>hne ((hstatus i).1 h)
      simp [I,h]
    · simp
  have hB : loss A c≤OutsideReserve A c := by
    unfold loss OutsideReserve
    have hh : (∑ j∈Oset c,3*k (cz A j))=∑ j,I (c j=0)*(3*k (cz A j)) := by
      unfold Oset
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj:c j=0 <;> simp [I,hj]
    rw [←hh]
    apply sum_le_sum
    intro j _
    have h := k_w (cz A j) (cz_nn A j)
    omega
  have hbud := MyersonSupportExceptionalCut.actual_resource A r c ha hw hF he
  rw [←hS,hE,←hC] at hbud
  have hrep (i : ix n) (hi : i∈R) (j : ix n) : A i j=word c j := by
    exact ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
  have hhmin := hw.2.2.2.2.2.2.1
  have hf := hw.2.2.2.1
  have hfmod := hw.2.2.2.2.1
  refine ⟨e,?_⟩
  change Data A R c e m
  refine ⟨ha,hm,hc,hn,hm3,by omega,by omega,by omega,by omega,heR,hrep,hnot,hex,?_⟩
  change (∑ i∈X,excess A c i)+emass A c e+loss A c≤(R.card:ℤ)-2*((Cset c).card:ℤ)-1
  omega

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.actual_data
