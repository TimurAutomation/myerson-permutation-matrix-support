module
public import BackwardColumnsActual
public import PositiveFlow
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportProjectedNetwork MyersonSupportLaminarRound MyersonSupportBoostFlow MyersonSupportPositiveFlow MyersonSupportSurplusNetwork
variable {n : ℕ}

-- All capacities belong to the same actual preallocation. If a
-- feasible positive flow does not exist, expose one of its exact cuts.
-- No assumed signed certificate, hidden cut hypothesis, or dimension cap.
public theorem positive_or_cut (A G B : ix n→ix n→ℤ) (c : ix n→ℤ) (R M : Finset (ix n)) (m : ℕ)
    (l d b H reserve : ix n→ℤ)
    (ha : Residues A) (hm : Margins A 1) (hM : M=univ\R)
    (hm2 : 2≤m) (hR : 0<R.card) (hrep : ∀ i∈R,A i=word c)
    (hn : ∀ j,0≤reserve j)
    (hcell : ∀ i j,0≤G i j ∧ 0≤B i j ∧ G i j+B i j≤3 ∧ (A i j=0→G i j=0 ∧ B i j=0))
    (hzero : ∀ i∉M,l i=0 ∧ d i=0 ∧ ∀ j,G i j=0 ∧ B i j=0)
    (hrows : ∀ i∈M,rr G i+d i=3*target (A i) (2*m+2) (2*m-2) ∧
       (rr G i+l i)/3+rc (col A) G i false/3≥3*target (A i) (2*m+2) (2*m-2)-(2*(m:ℤ)+2))
    (hcols : ∀ j,(cr G j+H j+2)/3+reserve j≤target (fun i=>A i j) (2*m+2) (2*m-2) ∧
       target (fun i=>A i j) (2*m+2) (2*m-2)-cr G j/3≤(R.card:ℤ) ∧
       (if word c j=2 then 2*target (fun i=>A i j) (2*m+2) (2*m-2)+reserve j-(2*(m:ℤ)+2)≤cc (col A) G j false/3
        else (cc (col A) G j true+b j+2)/3+2*reserve j≤2*(m:ℤ)+2-target (fun i=>A i j) (2*m+2) (2*m-2)))
    (hblock : (∑ j,if word c j=2 then target (fun i=>A i j) (2*m+2) (2*m-2) else 0)-bb (grp (word c)) G true/3≤
       (R.card:ℤ)*(2*(m:ℤ)+2-target (word c) (2*m+2) (2*m-2)))
    (hl : ∀ i,0≤l i ∧ l i≤d i) (hb : ∀ j,0≤b j ∧ 0≤H j) :
    Within A (4*m) ∨
    (∃ J : Finset (ix n), (∑ j,colCost A B b H J j)<∑ i∈J,l i) ∨
    (∃ J : Finset (ix n), (∑ j,colCost A B b H J j)+3*(∑ j,reserve j)<∑ i∈J,d i) := by
  classical
  let L := max 0 ((∑ i,d i)-3*(∑ j,reserve j))
  have hd : 0≤∑ i,d i := sum_nonneg (fun i _=>by have :=hl i; omega)
  have hres : 0≤∑ j,reserve j := sum_nonneg (fun j _=>hn j)
  have hL : 0≤L ∧ L≤∑ i,d i := by dsimp [L]; omega
  by_cases hmandatory : ∀ J : Finset (ix n), (∑ i∈J,l i)≤∑ j,colCost A B b H J j
  · by_cases hglobal : ∀ J : Finset (ix n), (∑ i∈J,d i)≤(∑ j,colCost A B b H J j)+(∑ i,d i)-L
    · left
      have hsum : (∑ i,(rr G i+d i))=∑ i,if i∈R then 0 else 3*target (A i) (2*m+2) (2*m-2) := by
        apply sum_congr rfl
        intro i _
        by_cases hi:i∈R
        · have hm' : i∉M := by simp [hM,hi]
          obtain ⟨hl,hd,hz⟩ := hzero i hm'
          simp [hi,hd,rr,hz]
        · have hm' : i∈M := by simp [hM,hi]
          simpa [hi] using (hrows i hm').1
      have hsum' : (∑ i,rr G i)+(∑ i,d i)=3*(∑ i,if i∈R then 0 else target (A i) (2*m+2) (2*m-2)) := by
        rw [←sum_add_distrib,hsum,mul_sum]
        apply sum_congr rfl
        intro i _
        split <;> simp
      have hbudget : (∑ i,if i∈R then 0 else target (A i) (2*m+2) (2*m-2))-(total G+L)/3≤∑ j,reserve j := by
        change total G+(∑ i,d i)=_ at hsum'
        dsimp [L]
        omega
      have hp : (↑(2*m+2):ℤ)=2*(m:ℤ)+2 := by simp
      have hq : (↑(2*m-2):ℤ)=2*(m:ℤ)-2 := by omega
      have hs := signed_of_boost_cuts A G B R (word c) (2*m+2) (2*m-2)
        (fun _=>0) (fun _=>0) reserve l d b H L ha hm (by rw [hp,hq]; omega)
        hR (fun j=>by by_cases h:c j=2 <;> simp [word,h]) hrep
        (fun i=>by simpa using hn i) (by simp) hcell
        (fun i hi=>by have hh:=hzero i (by simp [hM,hi]); exact ⟨by simp,hh.2.2⟩)
        hl hb hL
        (fun i hi=>by have hh:=hrows i (by simp [hM,hi]); rw [hp]; simp; omega)
        (fun j=>by rw [hp]; simpa using hcols j)
        (by simpa using hbudget)
        (by rw [hp]; simpa using hblock) hmandatory hglobal
      exact ⟨2*m+2,2*m-2,by omega,hs⟩
    · right; right
      push_neg at hglobal
      obtain ⟨J,hJ⟩ := hglobal
      refine ⟨J,?_⟩
      have hJle : (∑ i∈J,d i)≤∑ i,d i := sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _=>by have :=hl i; omega)
      have hcost : 0≤∑ j,colCost A B b H J j := by
        apply sum_nonneg
        intro j _
        unfold colCost
        have h1 := sum_nonneg (s:=J) (fun i _=>show 0≤(if A i j=2 then 0 else B i j) by split <;> simp [(hcell i j).2.1])
        have h2 := sum_nonneg (s:=J) (fun i _=>show 0≤(if A i j=2 then B i j else 0) by split <;> simp [(hcell i j).2.1])
        have hh := hb j
        omega
      dsimp [L] at hJ
      omega
  · right; left
    push_neg at hmandatory
    exact hmandatory

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.positive_or_cut
