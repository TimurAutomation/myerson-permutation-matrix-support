module
public import ProjectedNetwork
namespace MyersonSupportRoundedCertificate
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportConcreteReserve MyersonSupportUniformCompletion MyersonSupportLaminarRound MyersonSupportProjectedNetwork
variable {n : ℕ}

public theorem row_split (A B : ix n → ix n → ℤ) (i : ix n) :
    rc (col A) B i false=rr B i-(∑ j,two (A i j) (B i j)) := by
  have he := MyersonSupport.sum_category (col A i) (B i)
  change (∑ k:Bool,rc (col A) B i k)=rr B i at he
  simp at he
  rw [rc_true] at he
  omega

-- One actual matrix-level rounding/recovery theorem for BOTH signs.
-- Inputs are integer scaled cell weights and scalar line budgets,
-- NOT an assumed feasible integral selection or existential repair.
-- V is fixed before rounding, U is allocated AFTER joint rounding.
public theorem rounded_to_signed (A F : ix n → ix n → ℤ) (R : Finset (ix n))
    (v : ix n → ℤ) (P Q : ℕ) (vr vc reserve : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1)
    (hR : 0<R.card) (hword : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hn : ∀ i,0≤vr i ∧ 0≤vc i ∧ 0≤reserve i)
    (hv : (∑ i,vr i)=∑ j,vc j)
    (hf : ∀ i j,0≤F i j ∧ F i j≤3 ∧ (A i j=0 → F i j=0))
    (hz : ∀ i∈R,vr i=0 ∧ ∀ j,F i j=0)
    (hrows : ∀ i,i∉R →
      rr F i≤3*(target (A i) P Q+vr i) ∧
      rr F i/3+rc (col A) F i false/3≥3*target (A i) P Q+3*vr i-(P:ℤ))
    (hcols : ∀ j,
      (cr F j+2)/3+reserve j≤target (fun i=>A i j) P Q+vc j ∧
      target (fun i=>A i j) P Q+vc j-cr F j/3≤(R.card:ℤ) ∧
      (if v j=2 then
        2*target (fun i=>A i j) P Q+2*vc j+reserve j-(P:ℤ)≤cc (col A) F j false/3
      else (cc (col A) F j true+2)/3+2*reserve j+vc j≤(P:ℤ)-target (fun i=>A i j) P Q))
    (hbudget : (∑ i,if i∈R then 0 else target (A i) P Q+vr i)-total F/3≤∑ j,reserve j)
    (hblock : (∑ j,if v j=2 then target (fun i=>A i j) P Q+vc j else 0)-bb (grp v) F true/3≤
       (R.card:ℤ)*((P:ℤ)-target v P Q)) :
    Signed A P Q := by
  classical
  obtain ⟨X,hx,hxr,hxc,hrr,hcr,hbb,htot⟩ :=
    round_laminar (col A) (grp v) F (fun i j=>⟨(hf i j).1,(hf i j).2.1⟩)
  have hcell (i j : ix n) : 0≤X i j ∧ X i j≤1 ∧ (A i j=0 → X i j=0) := by
    have hh := hx i j
    unfold MyersonSupportLaminarRound.Bracket at hh
    have h := hf i j
    refine ⟨by omega,by omega,?_⟩
    intro he
    have h0 := h.2.2 he
    omega
  have hX0 (i : ix n) (hi : i∈R) (j : ix n) : X i j=0 := by
    have hh := hx i j
    unfold MyersonSupportLaminarRound.Bracket at hh
    rw [(hz i hi).2 j] at hh
    omega
  let ur i := if i∈R then 0 else target (A i) P Q+vr i-rr X i
  have hrow (i : ix n) (hi : i∉R) :
      0≤ur i ∧ (∑ j,X i j)=target (A i) P Q+vr i-ur i ∧
      (∑ j,two (A i j) (X i j))≤(P:ℤ)-target (A i) P Q-2*ur i-vr i := by
    have h1 := hrows i hi
    have h2 := hrr i
    have h3 := hxr i false
    unfold MyersonSupportLaminarRound.Bracket at h2 h3
    simp only [row_split] at h3 h1
    simp only [ur,hi,ite_false]
    change 0≤target (A i) P Q+vr i-rr X i ∧ rr X i=target (A i) P Q+vr i-(target (A i) P Q+vr i-rr X i) ∧ _
    omega
  have hu0 (i : ix n) : 0≤ur i := by
    by_cases hi : i∈R
    · simp [ur,hi]
    · exact (hrow i hi).1
  have he (i : ix n) : ur i=(if i∈R then 0 else target (A i) P Q+vr i)-rr X i := by
    by_cases hi : i∈R
    · simp [ur,hi,rr,hX0 i hi]
    · simp [ur,hi]
  have hsum : (∑ i,ur i)≤∑ j,reserve j := by
    simp_rw [he,sum_sub_distrib]
    change _-total X≤_
    unfold MyersonSupportLaminarRound.Bracket at htot
    omega
  obtain ⟨uc,huc,_,hsumU⟩ := MyersonSupportNested.allocate_int (univ : Finset (ix n)) reserve (∑ i,ur i)
    (fun j _=>(hn j).2.2) ⟨sum_nonneg (fun i _=>hu0 i),hsum⟩
  let d j := target (fun i=>A i j) P Q+vc j-uc j-cr X j
  have hcol (j : ix n) : 0≤d j ∧ d j≤(R.card:ℤ) ∧
     (∑ i,two (A i j) (X i j))+two (v j) (d j)≤(P:ℤ)-target (fun i=>A i j) P Q-2*uc j-vc j := by
    have h1 := hcols j
    have h2 := hcr j
    have h3 := hxc j false
    have h4 := hxc j true
    have h5 := huc j (mem_univ j)
    unfold MyersonSupportLaminarRound.Bracket at h2 h3 h4
    simp only [cc_false,cc_true] at h1 h3 h4
    by_cases hj : v j=2
    · simp only [hj,ite_true] at h1
      rw [show two (v j) (d j)=d j by simp [two,hj]]
      dsimp [d]
      omega
    · simp only [hj,ite_false] at h1
      rw [show two (v j) (d j)=0 by simp [two,hj]]
      dsimp [d]
      omega
  have hblock' : (∑ j,two (v j) (d j))≤(R.card:ℤ)*((P:ℤ)-target v P Q) := by
    have hh := hbb true
    unfold MyersonSupportLaminarRound.Bracket at hh
    rw [block_true,block_true] at hh
    have hpoint (j : ix n) :
        two (v j) (d j)≤(if v j=2 then target (fun i=>A i j) P Q+vc j else 0)-
          (if v j=2 then cr X j else 0) := by
      have h := (huc j (mem_univ j)).1
      unfold two d
      by_cases hj : v j=2 <;> simp [hj] <;> omega
    have hsum' := sum_le_sum (s:=univ) (fun j _=>hpoint j)
    rw [sum_sub_distrib] at hsum'
    rw [block_true] at hblock
    omega
  apply complete_scaled A X R v P Q 1 (by omega) ur uc vr vc d ha hm hmod hR hword hrep
    (fun i=>⟨hu0 i,(huc i (mem_univ i)).1,(hn i).1,(hn i).2.1⟩) hsumU.symm hv
    (fun i hi=>⟨by simp [ur,hi],(hz i hi).1,hX0 i hi⟩) hcell
  · intro i hi
    simpa using (hrow i hi).2
  · intro j
    simpa using ⟨(hcol j).1,(hcol j).2.1⟩
  · intro j
    refine ⟨?_,?_⟩
    · unfold d cr
      simp
    · simpa using (hcol j).2.2
  · simpa using hblock'

end MyersonSupportRoundedCertificate
#print axioms MyersonSupportRoundedCertificate.rounded_to_signed
