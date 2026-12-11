module
public import UniformCompletion
public import LaminarScaled

namespace MyersonSupportProjectedNetwork
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportUniformCompletion MyersonSupportLaminarRound
variable {n : ℕ}

public abbrev Edge (n : ℕ) := LE (ix n) (ix n) Bool Bool
abbrev Vertex (n : ℕ) := LV (ix n) (ix n) Bool Bool
noncomputable local instance : DecidableEq (Vertex n) := Classical.decEq _
@[expose] public def col (A : ix n → ix n → ℤ) (i j : ix n) : Bool := decide (A i j=2)
@[expose] public def grp (v : ix n → ℤ) (j : ix n) : Bool := decide (v j=2)
@[expose] public def dr (A : ix n → ix n → ℤ) (R : Finset (ix n)) (P Q : ℕ) (u v : ix n → ℤ) (i : ix n) :=
  if i∈R then 0 else deg (A i) P Q (u i) (v i)
@[expose] public def dc (A : ix n → ix n → ℤ) (P Q : ℕ) (u v : ix n → ℤ) (j : ix n) :=
  deg (fun i=>A i j) P Q (u j) (v j)
@[expose] public def bc (A : ix n → ix n → ℤ) (P Q : ℕ) (u v : ix n → ℤ) (j : ix n) :=
  cap (fun i=>A i j) P Q (u j) (v j)
@[expose] public def lo (A : ix n → ix n → ℤ) (R : Finset (ix n)) (v : ix n → ℤ)
    (P Q : ℕ) (ur uc vr vc : ix n → ℤ) : Edge n → ℤ :=
  arcs (fun _ _=>0) (fun _ _=>0)
    (fun j k=>if v j=2 ∧ k=false then max 0 (dc A P Q uc vc j-bc A P Q uc vc j) else 0)
    (dr A R P Q ur vr)
    (fun j=>max 0 (dc A P Q uc vc j-(R.card:ℤ)))
    (fun k=>if k=true then max 0 ((∑ j, if v j=2 then dc A P Q uc vc j else 0)-
      (R.card:ℤ)*((P:ℤ)-target v P Q)) else 0)
    (∑ i,dr A R P Q ur vr i)
@[expose] public def hi (A : ix n → ix n → ℤ) (R : Finset (ix n)) (v : ix n → ℤ)
    (P Q : ℕ) (ur uc vr vc : ix n → ℤ) : Edge n → ℤ :=
  arcs (fun i k=>if i∉R ∧ k=true then cap (A i) P Q (ur i) (vr i) else (n:ℤ))
    (fun i j=>if i∈R ∨ A i j=0 then 0 else 1)
    (fun j k=>if v j≠2 ∧ k=true then bc A P Q uc vc j else (n:ℤ))
    (dr A R P Q ur vr) (dc A P Q uc vc)
    (fun _=>(n:ℤ)*n) (∑ i,dr A R P Q ur vr i)

public theorem cc_true (A B : ix n → ix n → ℤ) (j : ix n) :
    cc (col A) B j true=∑ i,two (A i j) (B i j) := by
  simp [cc,col,two]
public theorem rc_true (A B : ix n → ix n → ℤ) (i : ix n) :
    rc (col A) B i true=∑ j,two (A i j) (B i j) := by
  simp [rc,col,two]
public theorem cc_false (A B : ix n → ix n → ℤ) (j : ix n) :
    cc (col A) B j false=cr B j-(∑ i,two (A i j) (B i j)) := by
  have he := MyersonSupport.sum_category (fun i=>col A i j) (fun i=>B i j)
  simp only [←show cc (col A) B j true=(∑ i,two (A i j) (B i j)) from cc_true A B j]
  change (∑ k:Bool,cc (col A) B j k)=cr B j at he
  simp at he
  omega
public theorem block_true (v : ix n → ℤ) (B : ix n → ix n → ℤ) :
    bb (grp v) B true=∑ j,if v j=2 then cr B j else 0 := by
  simp [bb,grp]

theorem projected_iff_arcs (A B : ix n → ix n → ℤ) (R : Finset (ix n)) (v : ix n → ℤ)
    (P Q : ℕ) (ur uc vr vc : ix n → ℤ) :
    Projected A B R v P Q ur uc vr vc ↔
      ∀ e,lo A R v P Q ur uc vr vc e≤scaled (col A) (grp v) B e ∧
        scaled (col A) (grp v) B e≤hi A R v P Q ur uc vr vc e := by
  classical
  constructor
  · intro hp
    have hbit (i j : ix n) : 0≤B i j ∧ B i j≤1 := by have hh:=(hp.1 i j).1; omega
    have hrow (i : ix n) : rr B i=dr A R P Q ur vr i := by
      by_cases h : i∈R
      · simp [rr,dr,h,hp.2.1 i h]
      · simpa [rr,dr,h] using (hp.2.2.1 i h).1
    have hcol (j : ix n) : dc A P Q uc vc j-(R.card:ℤ)≤cr B j ∧ cr B j≤dc A P Q uc vc j :=
      ⟨(hp.2.2.2.1 j).1,(hp.2.2.2.1 j).2.1⟩
    have hrc (i : ix n) (k : Bool) : 0≤rc (col A) B i k ∧ rc (col A) B i k≤(n:ℤ) := by
      unfold rc
      constructor
      · apply sum_nonneg; intro j _; split <;> simp [(hbit i j).1]
      · calc
          _ ≤ ∑ j:ix n,(1:ℤ) := by apply sum_le_sum; intro j _; split <;> simp [(hbit i j).2]
          _ = _ := by simp
    have hcc (j : ix n) (k : Bool) : 0≤cc (col A) B j k ∧ cc (col A) B j k≤(n:ℤ) := by
      unfold cc
      constructor
      · apply sum_nonneg; intro i _; split <;> simp [(hbit i j).1]
      · calc
          _ ≤ ∑ i:ix n,(1:ℤ) := by apply sum_le_sum; intro i _; split <;> simp [(hbit i j).2]
          _ = _ := by simp
    have hcr (j : ix n) : 0≤cr B j ∧ cr B j≤(n:ℤ) := by
      unfold cr
      constructor
      · exact sum_nonneg (fun i _=>(hbit i j).1)
      · calc
          _ ≤ ∑ i:ix n,(1:ℤ) := sum_le_sum (fun i _=>(hbit i j).2)
          _ = _ := by simp
    have hbb (k : Bool) : 0≤bb (grp v) B k ∧ bb (grp v) B k≤(n:ℤ)*n := by
      unfold bb
      constructor
      · apply sum_nonneg; intro j _; split <;> simp [(hcr j).1]
      · calc
          _ ≤ ∑ j:ix n,(n:ℤ) := by apply sum_le_sum; intro j _; split <;> simp [(hcr j).2]
          _ = _ := by simp
    have hblock : (∑ j,if v j=2 then dc A P Q uc vc j else 0)-(R.card:ℤ)*((P:ℤ)-target v P Q)≤bb (grp v) B true := by
      have hh := hp.2.2.2.2
      change (∑ j,two (v j) (dc A P Q uc vc j-cr B j))≤_ at hh
      unfold two at hh
      have he (j : ix n) : (if v j=2 then dc A P Q uc vc j-cr B j else 0)=
        (if v j=2 then dc A P Q uc vc j else 0)-(if v j=2 then cr B j else 0) := by split <;> simp
      simp_rw [he,sum_sub_distrib] at hh
      rw [block_true]
      omega
    intro e
    rcases e with ⟨⟨i,k⟩|⟨⟨i,j⟩|⟨j,k⟩⟩⟩|⟨i|⟨j|⟨k|u⟩⟩⟩
    · simp only [lo,hi,scaled,arcs]
      by_cases he : i∉R ∧ k=true
      · rw [ite_eq_left he,he.2,rc_true]
        exact ⟨by simpa [he.2,rc_true] using (hrc i k).1,(hp.2.2.1 i he.1).2⟩
      · rw [ite_eq_right he]; exact hrc i k
    · simp only [lo,hi,scaled,arcs]
      by_cases he : i∈R ∨ A i j=0
      · have hb : B i j=0 := he.elim (fun h=>hp.2.1 i h j) (hp.1 i j).2
        simp [he,hb]
      · simpa [he] using hbit i j
    · simp only [lo,hi,scaled,arcs]
      have hpj := (hp.2.2.2.1 j).2.2
      constructor
      · by_cases he : v j=2 ∧ k=false
        · rw [ite_eq_left he,he.2,cc_false]
          have h0 := (hcc j false).1
          rw [cc_false] at h0
          simp [he.1] at hpj
          simp only [dc,bc,cr] at h0 ⊢
          omega
        · rw [ite_eq_right he]; exact (hcc j k).1
      · by_cases he : v j≠2 ∧ k=true
        · rw [ite_eq_left he,he.2,cc_true]
          simpa [he.1,bc] using hpj
        · rw [ite_eq_right he]; exact (hcc j k).2
    · simp [lo,hi,scaled,arcs,hrow]
    · simp only [lo,hi,scaled,arcs]; exact ⟨max_le (hcr j).1 (hcol j).1,(hcol j).2⟩
    · simp only [lo,hi,scaled,arcs]
      constructor
      · cases k
        · simpa using (hbb false).1
        · simpa using max_le (hbb true).1 hblock
      · exact (hbb k).2
    · have he : total B=∑ i,dr A R P Q ur vr i := by simp [total,hrow]
      simp [lo,hi,scaled,arcs,he]
  · intro hb
    have hc (i j : ix n) : 0≤B i j ∧ B i j≤(if i∈R ∨ A i j=0 then 0 else 1) :=
      hb (.inl (.inr (.inl (i,j))))
    have hz (i : ix n) (hi : i∈R) (j : ix n) : B i j=0 := by
      have hh:=hc i j; simp [hi] at hh; omega
    refine ⟨?_,hz,?_,?_,?_⟩
    · intro i j
      have hh := hc i j
      by_cases h : i∈R ∨ A i j=0
      · simp [h] at hh
        have h0 : B i j=0 := by omega
        simp [Bit,h0]
      · simp [h] at hh
        have h0 : A i j≠0 := fun h0=>h (Or.inr h0)
        exact ⟨by omega,fun he=>False.elim (h0 he)⟩
    · intro i h
      have hr := hb (.inr (.inl i))
      have ht := hb (.inl (.inl (i,true)))
      simp only [lo,hi,scaled,arcs,dr,h,ite_false,ite_true,not_false_eq_true,true_and,rc_true] at hr ht
      exact ⟨by unfold rr at hr; omega,ht.2⟩
    · intro j
      have h := hb (.inr (.inr (.inl j)))
      change max 0 (dc A P Q uc vc j-(R.card:ℤ))≤cr B j ∧ cr B j≤dc A P Q uc vc j at h
      refine ⟨(le_max_right _ _).trans h.1,h.2,?_⟩
      by_cases he : v j=2
      · have hx := hb (.inl (.inr (.inr (j,false))))
        simp [lo,hi,scaled,arcs,he,cc_false] at hx
        have hh := hx.1.2
        simp [he,dc,bc,cr] at hh ⊢
        omega
      · have hx := hb (.inl (.inr (.inr (j,true))))
        simp [lo,hi,scaled,arcs,he,cc_true] at hx
        simpa [he,bc] using hx.2
    · have hx := hb (.inr (.inr (.inr (.inl true))))
      simp [lo,hi,scaled,arcs,block_true] at hx
      have he (j : ix n) : two (v j) (dc A P Q uc vc j-cr B j)=
          (if v j=2 then dc A P Q uc vc j else 0)-(if v j=2 then cr B j else 0) := by unfold two; split <;> simp
      change (∑ j,two (v j) (dc A P Q uc vc j-cr B j))≤_
      simp_rw [he,sum_sub_distrib]
      have hh := hx.1.2
      omega

theorem profile_iff_cuts (A : ix n → ix n → ℤ) (R : Finset (ix n)) (v : ix n → ℤ)
    (P Q : ℕ) (ur uc vr vc : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1)
    (hR : 0<R.card) (hword : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hn : ∀ i,0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i)
    (hu : (∑ i,ur i)=∑ j,uc j) (hv : (∑ i,vr i)=∑ j,vc j)
    (hzero : ∀ i∈R,ur i=0 ∧ vr i=0)
    (hcap : ∀ e,0≤lo A R v P Q ur uc vr vc e ∧ lo A R v P Q ur uc vr vc e≤hi A R v P Q ur uc vr vc e) :
    (∃ X,Profile A X ur uc vr vc P Q) ↔
    ∀ S : Finset (Vertex n),
      MyersonSupportLiftBridge.outCut (ls (col A) (grp v)) (ld (col A) (grp v)) (lo A R v P Q ur uc vr vc) S ≤
      MyersonSupportLiftBridge.inCut (ls (col A) (grp v)) (ld (col A) (grp v)) (hi A R v P Q ur uc vr vc) S := by
  rw [←projected_iff_profile A R v P Q ur uc vr vc ha hm hmod hR hword hrep hn hu hv hzero]
  simp_rw [projected_iff_arcs]
  exact MyersonSupportLaminarRound.factor_iff_cuts (col A) (grp v) _ _ hcap

end MyersonSupportProjectedNetwork
#print axioms MyersonSupportProjectedNetwork.projected_iff_arcs
#print axioms MyersonSupportProjectedNetwork.profile_iff_cuts
