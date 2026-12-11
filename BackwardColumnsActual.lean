module
public import BackwardColumnBudget
public import SurplusColumns
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportProjectedNetwork MyersonSupportLaminarRound MyersonSupportSurplusColumns
variable {n : ℕ}

-- Slack and reserve formulas apply to the real matrix. C reserves
-- use both the capacity and the rounded one-cell restriction.
@[expose] public def reserveC (A G : ix n→ix n→ℤ) (M : Finset (ix n)) (c : ix n→ℤ) (h : ℤ) (j : ix n) :=
  if j∈Cset c then min ((h+4-delta A G M j)/3) ((ac A M j+2*cz A j-2)/3) else 0
@[expose] public def slackO (A G : ix n→ix n→ℤ) (M : Finset (ix n)) (h : ℤ) (j : ix n) :=
  2*h+4-delta A G M j

public theorem scalar_outside (h P v a b z q p loss u H B S : ℤ)
    (hh:5≤h) (hS:S≤h-4) (hp:-S≤p)
    (hq:q=2*a+b+p) (ht:3*v=2*h+2*a+b+4)
    (htwo:3*(P-v)=b+2*z+2)
    (hH:H=2*h+4-p-3*u) (hB:B=2*z+2-6*u-loss)
    (hcc:0≤u) :
    (q+H+2)/3+u≤v ∧ v-q/3≤h ∧ (b+loss+B+2)/3+2*u≤P-v := by omega

public theorem scalar_inside (h P v a b z q p u S : ℤ)
    (hh:5≤h) (hS:S≤h-4) (hp:-S≤p) (hp':p≤S)
    (hq:q=2*a+b+p) (ht:3*v=h+2*a+b+4)
    (htwo:3*(P-2*v)=2*z-2*a-2)
    (hamod:(a+2*z)%3=2) (hann:0≤a) (hzn:0≤z)
    (hu:u=min ((h+4-p)/3) ((a+2*z-2)/3)) :
    0≤u ∧ (q+2)/3+u≤v ∧ v-q/3≤h ∧ 2*v+u-P≤a := by omega

set_option maxHeartbeats 0 in
public theorem actual_columns (A G : ix n→ix n→ℤ) (c : ix n→ℤ) (R M : Finset (ix n)) (m : ℕ)
    (ha : Residues A) (hm : Margins A 1) (hc : ∀ j,c j=0 ∨ c j=2)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm2 : 2≤m) (hM : M=univ\R)
    (hrep : ∀ i∈R,A i=word c)
    (hmin : 6≤(R.card:ℤ)) (hf : 1≤((Cset c).card:ℤ))
    (hHf : 2*((Cset c).card:ℤ)+1≤(R.card:ℤ))
    (S : ℤ) (hS:S≤(R.card:ℤ)-2*((Cset c).card:ℤ)-3)
    (hG0 : ∀ i∉M,∀ j,G i j=0)
    (hGnz : ∀ i j,A i j=0→G i j=0)
    (hC1 : ∀ i∈M,∀ j∈Cset c,A i j=1→G i j=3)
    (hδ : ∀ j,-S≤delta A G M j ∧ delta A G M j≤S+1)
    (hδC : ∀ j∈Cset c,delta A G M j≤S)
    (hblock : ∀ i∈M,0≤∑ j∈Cset c,(G i j-mass (A i j)))
    (loss : ix n→ℤ) (htwo : ∀ j∈Oset c,cc (col A) G j true≤bc A M j+loss j)
    (u b H : ix n→ℤ)
    (hu : ∀ j,0≤u j)
    (hout : ∀ j∈Oset c,H j=slackO A G M (R.card:ℤ) j-3*u j ∧ b j=2*cz A j+2-6*u j-loss j)
    (hin : ∀ j∉Oset c,u j=0 ∧ b j=0 ∧ H j=0) :
    let P : ℕ := 2*m+2
    let Q : ℕ := 2*m-2
    let res j := u j+reserveC A G M c (R.card:ℤ) j
    (∀ j,0≤res j) ∧
    (∀ j∈Oset c,14≤slackO A G M (R.card:ℤ) j) ∧
    (∀ j,(cr G j+H j+2)/3+res j≤target (fun i=>A i j) P Q ∧
       target (fun i=>A i j) P Q-cr G j/3≤(R.card:ℤ) ∧
       (if word c j=2 then 2*target (fun i=>A i j) P Q+res j-(P:ℤ)≤cc (col A) G j false/3
        else (cc (col A) G j true+b j+2)/3+2*res j≤(P:ℤ)-target (fun i=>A i j) P Q)) ∧
    (∑ j,if word c j=2 then target (fun i=>A i j) P Q else 0)-bb (grp (word c)) G true/3≤
       (R.card:ℤ)*((P:ℤ)-target (word c) P Q) := by
  classical
  dsimp
  let P : ℕ := 2*m+2
  let Q : ℕ := 2*m-2
  let h : ℤ := R.card
  let f : ℤ := (Cset c).card
  let v (j : ix n) := target (fun i=>A i j) P Q
  let res (j : ix n) := u j+reserveC A G M c h j
  have hp : (P:ℤ)=2*(m:ℤ)+2 := by simp [P]
  have hS' : S≤h-4 := by omega
  have hcount (j : ix n) := column_counts A c R M j hM hrep
  have hline (j : ix n) := line_counts (fun i=>A i j) m hn hm2 (fun i=>ha i j) (hm.2 j)
  have hmass (j : ix n) : (∑ i∈M,mass (A i j))=2*ac A M j+bc A M j := by
    unfold ac MyersonSupportSurplusColumns.bc
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases hh with e|e|e <;> simp [mass,I,e]
  have hq (j : ix n) : cr G j=2*ac A M j+bc A M j+delta A G M j := by
    unfold delta cr
    rw [sum_sub_distrib,hmass]
    have he : (∑ i∈M,G i j)=∑ i,G i j :=
      sum_subset (subset_univ M) (fun i _ hi=>hG0 i hi j)
    rw [he]
    ring
  have hcone (j : ix n) (hj:j∈Cset c) : cc (col A) G j false=3*ac A M j := by
    have he (i : ix n) : (if col A i j=false then G i j else 0)=if i∈M then 3*I (A i j=1) else 0 := by
      by_cases hi:i∈M
      · have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
        rcases hh with e|e|e
        · simp [col,e,I,hGnz i j e,hi]
        · simp [col,e,I,hC1 i hi j hj e,hi]
        · simp [col,e,I,hi]
      · simp [hi,hG0 i hi j]
    unfold cc
    simp_rw [he]
    rw [←sum_filter]
    simp [ac,mul_sum]
  have hcolsum (j : ix n) (hj:j∈Cset c) : (ac A M j+2*cz A j)%3=2 := by
    have hj2 := (mem_filter.mp hj).2
    have hh := hcount j
    simp [I,hj2] at hh
    have ht := hline j
    dsimp at ht
    have hz : cnt (fun i=>A i j) 0=cz A j := rfl
    omega
  have hin' (j : ix n) (hj:j∈Cset c) : u j=0 ∧ b j=0 ∧ H j=0 :=
    hin j (by have he: c j=2 := (mem_filter.mp hj).2; simp [Oset,he])
  have hinside (j : ix n) (hj:j∈Cset c) :
      0≤res j ∧ (cr G j+H j+2)/3+res j≤v j ∧
      v j-cr G j/3≤h ∧ 2*v j+res j-(P:ℤ)≤cc (col A) G j false/3 := by
    have hj2 := (mem_filter.mp hj).2
    have hh := hcount j
    simp [I,hj2] at hh
    have ht := hline j
    dsimp at ht
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*v j=_ ∧ 3*((P:ℤ)-v j)=_ at ht
    have hz : cnt (fun i=>A i j) 0=cz A j := rfl
    have hcn := cnt_nn (fun i=>A i j) 0
    have hac : 0≤ac A M j := sum_nonneg (fun _ _=>(ind_bounds _).1)
    have hbc : 0≤bc A M j := sum_nonneg (fun _ _=>(ind_bounds _).1)
    have hres : res j=min ((h+4-delta A G M j)/3) ((ac A M j+2*cz A j-2)/3) := by simp [res,reserveC,hj,(hin' j hj).1]
    have he := scalar_inside h (P:ℤ) (v j) (ac A M j) (bc A M j) (cz A j) (cr G j) (delta A G M j) (res j) S
      (by omega) hS' (hδ j).1 (hδC j hj) (hq j) (by omega) (by omega) (hcolsum j hj) hac (by omega) hres
    have h1 := hcone j hj
    have hH := (hin' j hj).2.2
    omega
  have houtside (j : ix n) (hj:j∈Oset c) :
      0≤res j ∧ 14≤slackO A G M h j ∧
      (cr G j+H j+2)/3+res j≤v j ∧ v j-cr G j/3≤h ∧
      (cc (col A) G j true+b j+2)/3+2*res j≤(P:ℤ)-v j := by
    have hj0 := (mem_filter.mp hj).2
    have hh := hcount j
    simp [I,hj0] at hh
    have ht := hline j
    dsimp at ht
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*v j=_ ∧ 3*((P:ℤ)-v j)=_ at ht
    have hz : cnt (fun i=>A i j) 0=cz A j := rfl
    have hres : res j=u j := by simp [res,reserveC,Cset,hj0]
    have he := scalar_outside h (P:ℤ) (v j) (ac A M j) (bc A M j) (cz A j) (cr G j) (delta A G M j)
      (loss j) (u j) (H j) (b j) S (by omega) hS' (hδ j).1 (hq j) (by omega) (by omega)
      (by have :=(hout j hj).1; simpa [slackO,h] using this) (hout j hj).2 (hu j)
    have hδ' := (hδ j).2
    have htwo' := htwo j hj
    have hu' := hu j
    have hsl : slackO A G M h j=2*h+4-delta A G M j := rfl
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    change 0≤res j
    rcases hc j with e|e
    · exact (houtside j (by simp [Oset,e])).1
    · exact (hinside j (by simp [Cset,e])).1
  · intro j hj
    exact (houtside j hj).2.1
  · intro j
    change (cr G j+H j+2)/3+res j≤v j ∧ v j-cr G j/3≤h ∧ _
    rcases hc j with e|e
    · have he := (houtside j (by simp [Oset,e])).2.2
      rw [show word c j=1 by simp [word,e]]
      change _ ∧ _ ∧ (if (1:ℤ)=2 then _ else (cc (col A) G j true+b j+2)/3+2*res j≤(P:ℤ)-v j)
      simpa only [show (1:ℤ)≠2 by decide,ite_false] using he
    · have he := (hinside j (by simp [Cset,e])).2
      rw [show word c j=2 by simp [word,e]]
      change _ ∧ _ ∧ (if (2:ℤ)=2 then 2*v j+res j-(P:ℤ)≤cc (col A) G j false/3 else _)
      simpa only [ite_true] using he
  · have hδsum : 0≤∑ j∈Cset c,delta A G M j := by
      unfold delta
      rw [sum_comm]
      exact sum_nonneg (fun i hi=>hblock i hi)
    have hcolident (j : ix n) (hj:j∈Cset c) : 3*v j-cr G j=h+4-delta A G M j := by
      have hj2 := (mem_filter.mp hj).2
      have ht := hline j
      dsimp at ht
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*v j=_ ∧ _ at ht
      have hc' := hcount j
      simp [I,hj2] at hc'
      have hq' := hq j
      omega
    have hsum := sum_congr (s₁:=Cset c) rfl hcolident
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hsum
    have hbound : 3*(∑ j∈Cset c,v j)-(∑ j∈Cset c,cr G j)≤f*(h+4) := by
      dsimp [f]
      linarith only [hsum,hδsum]
    have hwrep : ∀ j,word c j=1 ∨ word c j=2 := by intro j; by_cases h:c j=2 <;> simp [word,h]
    have hwordcnt : cnt (word c) 2=f ∧ cnt (word c) 0=0 := by
      constructor
      · calc
          cnt (word c) 2 = cnt c 2 := by
            unfold cnt
            apply sum_congr rfl
            intro j _
            by_cases hj:c j=2 <;> simp [I,word,hj]
          _ = f := (cardC c).symm
      · unfold cnt
        apply sum_eq_zero
        intro j _
        rcases hwrep j with e|e <;> simp [e,I]
    have hwordm : (∑ j,word c j)%3=1 := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<R.card by omega)
      simpa [hrep i hi] using hm.1 i
    have hwordline := line_counts (word c) m hn hm2 (fun j=>by rcases hwrep j with e|e <;> omega) hwordm
    dsimp at hwordline
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*((P:ℤ)-target (word c) P Q)=_ at hwordline
    have hwordP : 3*((P:ℤ)-target (word c) P Q)=f+2 := by omega
    have htC : (∑ j,if word c j=2 then v j else 0)=∑ j∈Cset c,v j := by
      have he (j : ix n) : (if word c j=2 then v j else 0)=if j∈Cset c then v j else 0 := by
        by_cases hj:c j=2 <;> simp [word,hj,Cset]
      simp_rw [he]
      rw [←sum_filter]
      simp
    have hbC : bb (grp (word c)) G true=∑ j∈Cset c,cr G j := by
      unfold bb
      simp [grp,word,Cset,cr,sum_filter]
    change (∑ j,if word c j=2 then v j else 0)-bb (grp (word c)) G true/3≤h*((P:ℤ)-target (word c) P Q)
    rw [htC,hbC]
    have hQ : 3*((∑ j∈Cset c,v j)-(∑ j∈Cset c,cr G j)/3)≤f*(h+4)+2 := by omega
    have hfinal := block_scalar h f (P:ℤ) (target (word c) P Q) _ (by positivity) hHf hwordP hQ
    linarith

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.scalar_outside
#print axioms MyersonSupportBackwardWeights.scalar_inside
#print axioms MyersonSupportBackwardWeights.actual_columns
