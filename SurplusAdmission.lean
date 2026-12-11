module
public import SurplusRowPlan
namespace MyersonSupportBackwardAdmission
open Finset BigOperators MyersonSupportReserveCut MyersonSupportAReserve MyersonSupportBAssembly
variable {n : ℕ}

-- Not merely the disjunction stored in WeakA: actual Backward itself
-- excludes every status-zero row and yields the stronger defect budget.
public theorem resource (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (ha : Residues A) (hw : WeakA A r c) (hb : Backward A r c) :
    cnt r 0=0 ∧ G A r c-((n:ℤ)-repeatCount A r c)≤repeatCount A r c-2*cnt c 2-3 ∧
    0≤G A r c-((n:ℤ)-repeatCount A r c) ∧ 2*cnt c 2+3≤repeatCount A r c := by
  obtain ⟨hr,hc,he,hf,hmod,hG,hh,hD,hdir⟩ := hw
  have hc' (j : ix n) : 0≤c j ∧ c j≤2 := by rcases hc j with h|h <;> omega
  have hc1 : cnt c 1=0 := by
    unfold cnt
    apply sum_eq_zero
    intro j _
    rcases hc j with h|h <;> simp [I,h]
  have hcs := cnt_sum c hc'
  have he0 := cnt_nn r 0
  have hm := total_mass_bound A r c ha
  have hch := backward_weak_charge A r c ha hr hc
  have hgn := G_nonneg A r c
  unfold Backward at hb
  have hez : cnt r 0=0 := by
    by_contra hne
    have he1 : cnt r 0=1 := by omega
    have hx := hm.2.2
    rw [he1,one_mul] at hx
    omega
  have hE : MyersonSupportReserveCut.E A r c=0 := by
    unfold MyersonSupportReserveCut.E
    apply sum_eq_zero
    intro i _
    simp [I,cnt_zero r 0 hez i]
  have hP : penalty A r=0 := by
    unfold penalty
    apply sum_eq_zero
    intro i _
    simp [I,cnt_zero r 0 hez i]
  have hge := defect_count_bound A r c ha hc
  omega

-- When no excess outside zeros and no exceptional row, the two
-- oriented scores are identical. This justifies the singleton fallback.
theorem forward_of_backward_noreserve (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hc : ∀ j,c j=0 ∨ c j=2) (he : cnt r 0=0)
    (hK : OutsideReserve A c=0) (hb : Backward A r c) :
    Forward A r c := by
  have hraw : (∑ j,∑ i,raw (trans A j i) (c j) (r i))=
      (∑ i,∑ j,raw (A i j) (r i) (c j)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact raw_sym _ _ _
  have hrc : (∑ j,rpay (trans A) c j)=0 := by
    apply sum_eq_zero
    intro j _
    rcases hc j with h|h <;> simp [rpay,h]
  have hcp : (∑ i,cpay (trans A) r i)=∑ i,rpay A r i := by
    apply sum_congr rfl
    intro i _
    have hz : cz (trans A) i=rz A i := rfl
    simp [cpay,rpay,cnt_zero r 0 he i,hz]
  have hc0 : (∑ j,cpay A c j)=OutsideReserve A c := by
    unfold OutsideReserve
    apply sum_congr rfl
    intro j _
    rcases hc j with h|h <;> simp [cpay,I,h]
  unfold Forward Backward score at *
  rw [hraw,hrc,hcp] at hb
  rw [hc0,hK]
  omega

end MyersonSupportBackwardAdmission
#print axioms MyersonSupportBackwardAdmission.resource
#print axioms MyersonSupportBackwardAdmission.forward_of_backward_noreserve

namespace MyersonSupportSurplusAdmission
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusRowPlan
variable {n : ℕ}

@[expose] public def Cset (c : ix n → ℤ) := univ.filter (fun j=>c j=2)
@[expose] public def Oset (c : ix n → ℤ) := univ.filter (fun j=>c j=0)
@[expose] public def F (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n) := ∑ j∈Cset c,I (A i j=1)
@[expose] public def T (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n) := ∑ j∈Cset c,I (A i j=2)
@[expose] public def a (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n) := ∑ j∈Oset c,I (A i j=1)
@[expose] public def b (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n) := ∑ j∈Oset c,I (A i j=2)

public theorem complement (c : ix n → ℤ) (hc : ∀ j,c j=0 ∨ c j=2) : Oset c=univ\Cset c := by
  ext j
  rcases hc j with h|h <;> simp [Cset,Oset,h]

public theorem cardC (c : ix n → ℤ) : ((Cset c).card:ℤ)=cnt c 2 := by
  rw [←MyersonSupportZeroBoost.sum_indicator]
  unfold cnt
  apply sum_congr rfl
  intro j _
  simp [Cset]

public theorem cardO (c : ix n → ℤ) (hc : ∀ j,c j=0 ∨ c j=2) : ((Oset c).card:ℤ)=(n:ℤ)-cnt c 2 := by
  rw [complement c hc,card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ (Cset c)),cardC]

public theorem row_counts (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n)
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2) :
    0≤F A c i ∧ 0≤T A c i ∧ 0≤a A c i ∧ 0≤b A c i ∧ 0≤rz A i ∧
    F A c i+T A c i≤((Cset c).card:ℤ) ∧
    a A c i+b A c i≤((Oset c).card:ℤ) ∧
    F A c i+a A c i=cnt (A i) 1 ∧ T A c i+b A c i=cnt (A i) 2 ∧
    F A c i+T A c i+a A c i+b A c i+rz A i=(n:ℤ) ∧
    F A c i+2*T A c i+a A c i+2*b A c i=∑ j,A i j := by
  have hn (S : Finset (ix n)) (k : ℤ) : 0≤∑ j∈S,I (A i j=k) := sum_nonneg (fun _ _=>(ind_bounds _).1)
  have he (S : Finset (ix n)) : (∑ j∈S,I (A i j=1))+(∑ j∈S,I (A i j=2))≤(S.card:ℤ) := by
    rw [←sum_add_distrib]
    have hh := sum_le_sum (s:=S) (fun j _=>show I (A i j=1)+I (A i j=2)≤(1:ℤ) by
      by_cases h:A i j=1 <;> by_cases k:A i j=2 <;> simp [I,h,k] at * <;> omega)
    simpa using hh
  have h1 : F A c i+a A c i=cnt (A i) 1 := by
    unfold F a cnt
    rw [complement c hc]
    exact sum_add_sum_compl _ _
  have h2 : T A c i+b A c i=cnt (A i) 2 := by
    unfold T b cnt
    rw [complement c hc]
    exact sum_add_sum_compl _ _
  have hsum := cnt_sum (A i) (ha i)
  have hmass : (∑ j,A i j)=cnt (A i) 1+2*cnt (A i) 2 := by
    unfold cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have he : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases he with e|e|e <;> simp [I,e]
  have hz : rz A i=cnt (A i) 0 := rfl
  exact ⟨hn _ _,hn _ _,hn _ _,hn _ _,rz_nn A i,he _,he _,h1,h2,by omega,by omega⟩

public theorem defect_eq (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n)
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2) :
    defect (A i) c=charge (F A c i) (T A c i) (b A c i) (rz A i) := by
  have h1 (j : ix n) : raw (A i j) 1 (c j)=I (c j=2 ∧ A i j=1)+I (c j=0 ∧ A i j=2) := by
    have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases hh with e|e|e <;> rcases hc j with h|h <;> simp [raw,I,e,h]
  have h2 (j : ix n) : raw (A i j) 2 (c j)=I (c j=2 ∧ A i j=1)+2*I (c j=2 ∧ A i j=2) := by
    have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases hh with e|e|e <;> rcases hc j with h|h <;> simp [raw,I,e,h]
  have hC (k : ℤ) : (∑ j,I (c j=2 ∧ A i j=k))=∑ j∈Cset c,I (A i j=k) := by
    rw [show (fun j=>I (c j=2 ∧ A i j=k))=(fun j=>if c j=2 then I (A i j=k) else 0) by funext j; by_cases h:c j=2 <;> simp [I,h]]
    rw [←sum_filter]
    rfl
  have hO (k : ℤ) : (∑ j,I (c j=0 ∧ A i j=k))=∑ j∈Oset c,I (A i j=k) := by
    rw [show (fun j=>I (c j=0 ∧ A i j=k))=(fun j=>if c j=0 then I (A i j=k) else 0) by funext j; by_cases h:c j=0 <;> simp [I,h]]
    rw [←sum_filter]
    rfl
  unfold defect charge
  simp_rw [h1,h2,sum_add_distrib,←mul_sum,hC,hO]
  change min (F A c i+b A c i+w (rz A i)) (F A c i+2*T A c i+1)=_
  omega

@[expose] public def excess (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n) := defect (A i) c-1
@[expose] public def hasSurplus (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n) : Prop :=
  F A c i>4+2*a A c i+b A c i+T A c i

public theorem actual_resource (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) :
    let R := MyersonSupportNested.ordRows A r c
    let M := univ\R
    let h : ℤ := R.card
    let f : ℤ := (Cset c).card
    let S := ∑ i∈M,excess A c i
    (∀ i∈M,0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i)) ∧
    0≤S ∧ S≤h-2*f-3 ∧ 2*f+3≤h ∧
    (∀ i∈M,hasSurplus A c i → 7≤f ∧ 2*f+10≤h ∧ 0<rz A i ∧ a A c i+b A c i≤f-7) := by
  classical
  dsimp
  let R := MyersonSupportNested.ordRows A r c
  let M := univ\R
  let h : ℤ := R.card
  let f : ℤ := (Cset c).card
  let S := ∑ i∈M,excess A c i
  have hR : h=repeatCount A r c := MyersonSupportNested.ordRows_card A r c
  have hC : f=cnt c 2 := cardC c
  have hc := hw.2.1
  obtain ⟨he,hbud,hnn,hh⟩ := MyersonSupportBackwardAdmission.resource A r c ha hw hb
  have hnonzero (i : ix n) : r i≠0 := cnt_zero r 0 he i
  have hmark (i : ix n) (hi : i∈M) : ¬repeated (A i) c := by
    intro hr
    have hh := (mem_sdiff.mp hi).2
    exact hh ((MyersonSupportNested.ordRows_mem A r c i).mpr ⟨hnonzero i,hr⟩)
  have hnn' (i : ix n) (hi : i∈M) : 0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i) := by
    have hd := defect_nonneg (A i) c
    have hne : defect (A i) c≠0 := fun h=>hmark i hi ((defect_zero_iff (A i) c (ha i) hc).mp h)
    constructor
    · unfold excess; omega
    · intro hz
      have hf := hw.2.2.2.1
      have hfmod := hw.2.2.2.2.1
      have hmod : (∑ j,A i j)%3=((n:ℤ)+cnt c 2)%3 := by have :=hm.1 i; omega
      have h := dense_defect_ge_two (A i) c (ha i) hc hz hf hmod (hmark i hi)
      unfold excess
      omega
  have hG : G A r c=∑ i∈M,defect (A i) c := by
    unfold G
    simp_rw [show ∀ i,I (r i≠0)=1 from fun i=>by simp [I,hnonzero i],one_mul]
    symm
    apply sum_subset (subset_univ M)
    intro i _ hi
    have hir : i∈R := by simpa [M] using hi
    exact (defect_zero_iff (A i) c (ha i) hc).mpr ((MyersonSupportNested.ordRows_mem A r c i).mp hir).2
  have hM : (M.card:ℤ)=(n:ℤ)-h := by
    unfold M
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
  have hsum : S=G A r c-((n:ℤ)-h) := by
    unfold S excess
    rw [sum_sub_distrib,←hG]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    rw [hM]
  have hSn : 0≤S := sum_nonneg (fun i hi=>(hnn' i hi).1)
  have hSb : S≤h-2*f-3 := by omega
  have hhh : 2*f+3≤h := by omega
  refine ⟨hnn',hSn,hSb,hhh,?_⟩
  intro i hi hsur
  have heS : excess A c i≤S := single_le_sum (fun i hi=>(hnn' i hi).1) hi
  have hcounts := row_counts A c i ha hc
  obtain ⟨hF,hT,ha',hb',hz,hfc,ho,h1,h2,hct,hsumr⟩ := hcounts
  have hO := cardO c hc
  have hN : ((Oset c).card:ℤ)≥f+3 := by
    change h=repeatCount A r c at hR
    change f=cnt c 2 at hC
    omega
  have he := surplus_admission (F A c i) (T A c i) (a A c i) (b A c i) (rz A i)
    f h ((Oset c).card:ℤ) ⟨hF,hT,ha',hb',hz⟩ hfc ho (by omega) hN (by rw [hsumr]; exact hm.1 i)
    (by omega) hsur (by unfold excess at heS; rw [defect_eq A c i ha hc] at heS; omega)
  exact he.2

end MyersonSupportSurplusAdmission
#print axioms MyersonSupportSurplusAdmission.defect_eq
#print axioms MyersonSupportSurplusAdmission.actual_resource
