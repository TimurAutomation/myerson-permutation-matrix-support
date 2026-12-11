module
public import BoostFlow
public import RoundedCertificate
namespace MyersonSupportPositiveFlow
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportConcreteReserve MyersonSupportLaminarRound MyersonSupportProjectedNetwork MyersonSupportRoundedCertificate MyersonSupportBoostFlow
variable {n : ℕ}

-- All fixed weights (including preboosts and trims) are F.
-- The remaining integral boost has cell caps C, row interval [l,d],
-- two-column cap b, total-column cap H and global lower bound L.
-- This composes actual simultaneous circulation with actual rounding
-- and signed permutation recovery; no assumed feasible boost.
public theorem signed_of_boost_cuts (A F C : ix n → ix n → ℤ) (R : Finset (ix n))
    (v : ix n → ℤ) (P Q : ℕ) (vr vc reserve l d b H : ix n → ℤ) (L : ℤ)
    (ha : Residues A) (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1)
    (hR : 0<R.card) (hword : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hn : ∀ i,0≤vr i ∧ 0≤vc i ∧ 0≤reserve i)
    (hv : (∑ i,vr i)=∑ j,vc j)
    (hf : ∀ i j,0≤F i j ∧ 0≤C i j ∧ F i j+C i j≤3 ∧
       (A i j=0 → F i j=0 ∧ C i j=0))
    (hz : ∀ i∈R,vr i=0 ∧ ∀ j,F i j=0 ∧ C i j=0)
    (hl : ∀ i,0≤l i ∧ l i≤d i) (hb : ∀ j,0≤b j ∧ 0≤H j)
    (hL : 0≤L ∧ L≤∑ i,d i)
    (hrows : ∀ i,i∉R →
      rr F i+d i≤3*(target (A i) P Q+vr i) ∧
      (rr F i+l i)/3+rc (col A) F i false/3≥3*target (A i) P Q+3*vr i-(P:ℤ))
    (hcols : ∀ j,
      (cr F j+H j+2)/3+reserve j≤target (fun i=>A i j) P Q+vc j ∧
      target (fun i=>A i j) P Q+vc j-cr F j/3≤(R.card:ℤ) ∧
      (if v j=2 then
        2*target (fun i=>A i j) P Q+2*vc j+reserve j-(P:ℤ)≤cc (col A) F j false/3
      else (cc (col A) F j true+b j+2)/3+2*reserve j+vc j≤(P:ℤ)-target (fun i=>A i j) P Q))
    (hbudget : (∑ i,if i∈R then 0 else target (A i) P Q+vr i)-(total F+L)/3≤∑ j,reserve j)
    (hblock : (∑ j,if v j=2 then target (fun i=>A i j) P Q+vc j else 0)-bb (grp v) F true/3≤
       (R.card:ℤ)*((P:ℤ)-target v P Q))
    (mandatory : ∀ T : Finset (ix n), (∑ i∈T,l i)≤∑ j,colCost A C b H T j)
    (global : ∀ T : Finset (ix n), (∑ i∈T,d i)≤(∑ j,colCost A C b H T j)+(∑ i,d i)-L) :
    Signed A P Q := by
  classical
  obtain ⟨B,hB,hrB,hcB,htB⟩ := boost_cut A C l d b H L hl hb (fun i j=>(hf i j).2.1) hL mandatory global
  let G i j := F i j+B i j
  have hcell (i j : ix n) : 0≤G i j ∧ G i j≤3 ∧ (A i j=0 → G i j=0) := by
    have h := hf i j
    have h' := hB i j
    dsimp [G]
    refine ⟨by omega,by omega,?_⟩
    intro he
    have hz' := h.2.2.2 he
    omega
  have hzero (i : ix n) (hi : i∈R) : vr i=0 ∧ ∀ j,G i j=0 := by
    refine ⟨(hz i hi).1,?_⟩
    intro j
    have h := (hz i hi).2 j
    have h' := hB i j
    dsimp [G]
    omega
  have hrr (i : ix n) : rr G i=rr F i+rr B i := by simp [rr,G,sum_add_distrib]
  have hcr (j : ix n) : cr G j=cr F j+cr B j := by simp [cr,G,sum_add_distrib]
  have hrc (i : ix n) (k : Bool) : rc (col A) G i k=rc (col A) F i k+rc (col A) B i k := by
    unfold rc
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold G
    split <;> simp
  have hcc (j : ix n) (k : Bool) : cc (col A) G j k=cc (col A) F j k+cc (col A) B j k := by
    unfold cc
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold G
    split <;> simp
  have hrnn (i : ix n) (k : Bool) : 0≤rc (col A) B i k := by
    unfold rc
    apply sum_nonneg
    intro j _
    split <;> simp [(hB i j).1]
  have hcnn (j : ix n) (k : Bool) : 0≤cc (col A) B j k := by
    unfold cc
    apply sum_nonneg
    intro i _
    split <;> simp [(hB i j).1]
  have hcn (j : ix n) : 0≤cr B j := sum_nonneg (fun i _=>(hB i j).1)
  have hc2 (j : ix n) : cc (col A) B j true≤b j := by
    simpa [cc,col] using (hcB j).2
  have ht : total G=total F+total B := by simp [total,hrr,sum_add_distrib]
  have hbb : bb (grp v) F true≤bb (grp v) G true := by
    unfold bb
    apply sum_le_sum
    intro j _
    rw [hcr]
    split <;> simp [hcn j]
  apply rounded_to_signed A G R v P Q vr vc reserve ha hm hmod hR hword hrep hn hv hcell hzero
  · intro i hi
    have h := hrows i hi
    have hr := hrB i
    change l i≤rr B i ∧ rr B i≤d i at hr
    rw [hrr,hrc]
    have hnn := hrnn i false
    omega
  · intro j
    have h := hcols j
    have hc' := (hcB j).1
    change cr B j≤H j at hc'
    rw [hcr,hcc,hcc]
    by_cases hj : v j=2
    · simp only [hj,ite_true] at h ⊢
      have hh := hcnn j false
      have hc0 := hcn j
      omega
    · simp only [hj,ite_false] at h ⊢
      have hh := hc2 j
      have hc0 := hcn j
      omega
  · rw [ht]
    change L≤total B at htB
    omega
  · omega

end MyersonSupportPositiveFlow
#print axioms MyersonSupportPositiveFlow.signed_of_boost_cuts
