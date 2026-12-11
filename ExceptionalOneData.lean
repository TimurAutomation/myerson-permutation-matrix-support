module
public import NineBackward
public import ExceptionalSum
namespace MyersonSupportExceptionalOne
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission
variable {n : ℕ}

@[expose] public def marks (R : Finset (ix n)) (e : ix n) := (univ\R).erase e
@[expose] public def outside (j0 : ix n) := (univ : Finset (ix n)).erase j0
@[expose] public def good (A : ix n → ix n → ℤ) (e j0 : ix n) := (outside j0).filter (fun j=>A e j=0)
@[expose] public def dense (A : ix n → ix n → ℤ) (R : Finset (ix n)) (e : ix n) :=
  (marks R e).filter (fun i=>rz A i=0)
@[expose] public def loss (A : ix n → ix n → ℤ) (j0 : ix n) := ∑ j∈outside j0,max (cz A j-1) 0
@[expose] public def emass (A : ix n → ix n → ℤ) (e j0 : ix n) := ∑ j∈outside j0,base (A e j)

public structure Data (A : ix n → ix n → ℤ) (R : Finset (ix n)) (e j0 : ix n) (m : ℕ) : Prop where
  residues : Residues A
  margins : Margins A 1
  nsize : (n:ℤ)=3*(m:ℤ)
  mmin : 3≤m
  hmin : 3≤(R.card:ℤ)
  rmin : (R.card:ℤ)≤(n:ℤ)-2
  exception : e∉R
  repeated : ∀ i∈R,∀ j,A i j=if j=j0 then 2 else 1
  budget : ((dense A R e).card:ℤ)+emass A e j0+loss A j0≤(R.card:ℤ)-3
  cbudget : (∑ i∈marks R e,A i j0)+emass A e j0+loss A j0≤(R.card:ℤ)-3

public theorem actual_data (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hF : Forward A r c) (he : cnt r 0=1) (hf : cnt c 2=1)
    (hmax : repeatCount A r c≤(n:ℤ)-2) :
    ∃ e j0,Data A (MyersonSupportNested.ordRows A r c) e j0 m := by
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
  have hC : C.card=1 := by have hh:=cardC c; change (C.card:ℤ)=cnt c 2 at hh; omega
  obtain ⟨j0,hj0⟩ := card_eq_one.mp hC
  have hCmem (j : ix n) : c j=2 ↔ j=j0 := by
    have hh : j∈C ↔ j=j0 := by rw [hj0]; simp
    simpa [C,Cset] using hh
  have hOmem (j : ix n) : c j=0 ↔ j≠j0 := by
    constructor
    · intro h0 heq
      have h2 := (hCmem j).2 heq
      omega
    · intro hne
      rcases hc j with h0|h2
      · exact h0
      · exact False.elim (hne ((hCmem j).1 h2))
  have hOeq : O=outside j0 := by ext j; simp [O,Oset,outside,hOmem]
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
      have hmod : (∑ j,A i j)%3=((n:ℤ)+cnt c 2)%3 := by have :=hm.1 i; omega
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
  have hE : MyersonSupportReserveCut.E A r c=emass A e j0 := by
    unfold MyersonSupportReserveCut.E
    rw [sum_eq_single e]
    · simp [I,(hstatus e).2 rfl]
      unfold outsideMass emass outside
      have heq : univ.filter (fun j=>c j=0)=(univ : Finset (ix n)).erase j0 := by ext j; simp [hOmem]
      rw [←heq,sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj:c j=0 <;> simp [I,hj]
    · intro i _ hne
      have h : r i≠0 := fun h=>hne ((hstatus i).1 h)
      simp [I,h]
    · simp
  have hB : loss A j0≤OutsideReserve A c := by
    unfold loss OutsideReserve
    have hh : (∑ j∈outside j0,3*k (cz A j))=∑ j,I (c j=0)*(3*k (cz A j)) := by
      rw [←show O=outside j0 from hOeq]
      unfold O Oset
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj:c j=0 <;> simp [I,hj]
    rw [←hh]
    apply sum_le_sum
    intro j _
    have h := k_w (cz A j) (cz_nn A j)
    omega
  have hD : ((dense A R e).card:ℤ)≤∑ i∈X,excess A c i := by
    rw [←MyersonSupportZeroBoost.sum_indicator (dense A R e)]
    have heq : (∑ i,I (i∈dense A R e))=∑ i∈X,I (rz A i=0) := by
      change (∑ i,I (i∈X.filter (fun i=>rz A i=0)))=∑ i∈X,I (rz A i=0)
      symm
      calc
        _ = ∑ i∈X,I (i∈X.filter (fun i=>rz A i=0)) := sum_congr rfl (fun i hi=>by simp [I,hi])
        _ = _ := sum_subset (subset_univ X) (fun i _ hi=>by simp [I,hi])
    rw [heq]
    apply sum_le_sum
    intro i hi
    have hh := hex i hi
    by_cases h : rz A i=0 <;> simp [I,h] <;> omega
  have hCmass : (∑ i∈X,A i j0)≤∑ i∈X,excess A c i :=
    sum_le_sum (fun i hi=>MyersonSupportNineBackward.singleton_charge A c i j0 ha hm hc hj0 (by omega) (hnot i hi))
  have hbud := MyersonSupportExceptionalCut.actual_resource A r c ha hw hF he
  rw [←hS,hE,hf] at hbud
  have hrep (i : ix n) (hi : i∈R) (j : ix n) : A i j=if j=j0 then 2 else 1 := by
    rw [((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j]
    simp [word,hCmem]
  have hhmin := hw.2.2.2.2.2.2.1
  refine ⟨e,j0,?_⟩
  change Data A R e j0 m
  refine ⟨ha,hm,hn,hm3,by omega,by omega,heR,hrep,?_,?_⟩
  · omega
  · change (∑ i∈X,A i j0)+emass A e j0+loss A j0≤(R.card:ℤ)-3
    omega

end MyersonSupportExceptionalOne
#print axioms MyersonSupportExceptionalOne.actual_data
