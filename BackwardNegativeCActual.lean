module
public import BackwardF4NegativeChoices
public import ACutCompletion
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportACutCompletion MyersonSupportUniformCompletion
variable {n : ℕ}

@[expose] public noncomputable def negC (A : ix n→ix n→ℤ) (M C Z : Finset (ix n)) (pos neg : ix n→ix n) (i j : ix n) : ℤ :=
  if i∈M ∧ j∈C then mass (A i j)+I (i∈Z ∧ j=pos i)-I (i∈Z ∧ j=neg i) else 0

-- The two C corrections occur in the same row, on different residue
-- colors.  The degree is unchanged; the two-weight falls by one.
set_option maxHeartbeats 0 in
public theorem negC_local (A : ix n→ix n→ℤ) (M C Z : Finset (ix n)) (pos neg : ix n→ix n)
    (ha : Residues A) (hZM : Z⊆M)
    (hp : ∀ i∈Z,pos i∈C ∧ A i (pos i)=1 ∧ neg i∈C ∧ A i (neg i)=2) :
    (∀ i j,0≤negC A M C Z pos neg i j ∧ negC A M C Z pos neg i j≤3 ∧
       (A i j=0 ∨ i∉M ∨ j∉C → negC A M C Z pos neg i j=0)) ∧
    (∀ i∈M,(∑ j,negC A M C Z pos neg i j)=∑ j∈C,mass (A i j)) ∧
    (∀ i∈M,(∑ j,two (A i j) (negC A M C Z pos neg i j))=(∑ j∈C,I (A i j=2))-I (i∈Z)) := by
  classical
  let G := negC A M C Z pos neg
  have hpos (i j : ix n) : i∈Z ∧ j=pos i → i∈M ∧ j∈C ∧ A i j=1 := by
    rintro ⟨hi,rfl⟩
    exact ⟨hZM hi,(hp i hi).1,(hp i hi).2.1⟩
  have hneg (i j : ix n) : i∈Z ∧ j=neg i → i∈M ∧ j∈C ∧ A i j=2 := by
    rintro ⟨hi,rfl⟩
    exact ⟨hZM hi,(hp i hi).2.2.1,(hp i hi).2.2.2⟩
  have hG (i j : ix n) : G i j=(if i∈M ∧ j∈C then mass (A i j) else 0)+I (i∈Z ∧ j=pos i)-I (i∈Z ∧ j=neg i) := by
    by_cases h:i∈M ∧ j∈C
    · simp [G,negC,h]
    · have hp' : ¬(i∈Z ∧ j=pos i) := fun e=>h ⟨(hpos i j e).1,(hpos i j e).2.1⟩
      have hn' : ¬(i∈Z ∧ j=neg i) := fun e=>h ⟨(hneg i j e).1,(hneg i j e).2.1⟩
      simp [G,negC,h,I,hp',hn']
  have htwo (i j : ix n) : two (A i j) (G i j)=(if i∈M ∧ j∈C then I (A i j=2) else 0)-I (i∈Z ∧ j=neg i) := by
    rw [hG]
    by_cases h2:A i j=2
    · have hp0 : ¬(i∈Z ∧ j=pos i) := fun h=>by have := (hpos i j h).2.2; omega
      simp [two,h2,I,hp0,mass]
    · have hn0 : ¬(i∈Z ∧ j=neg i) := fun h=>h2 (hneg i j h).2.2
      simp [two,h2,I,hn0]
  have hnn (i j : ix n) : 0≤G i j ∧ G i j≤3 ∧ (A i j=0 ∨ i∉M ∨ j∉C → G i j=0) := by
    by_cases h:i∈M ∧ j∈C
    · have hb := ha i j
      have hp' := ind_bounds (i∈Z ∧ j=pos i)
      have hn' := ind_bounds (i∈Z ∧ j=neg i)
      have he := hG i j
      rw [if_pos h] at he
      by_cases h0:A i j=0
      · have hp0 : ¬(i∈Z ∧ j=pos i) := fun e=>by have :=(hpos i j e).2.2; omega
        have hn0 : ¬(i∈Z ∧ j=neg i) := fun e=>by have :=(hneg i j e).2.2; omega
        simp [h0,mass,I,hp0,hn0] at he
        simp [he]
      · by_cases h1:A i j=1
        · have hn0 : ¬(i∈Z ∧ j=neg i) := fun e=>by have :=(hneg i j e).2.2; omega
          rw [show I (i∈Z ∧ j=neg i)=0 by simp [I,hn0]] at he
          rw [h1] at he
          norm_num [mass] at he
          refine ⟨by omega,by omega,?_⟩
          simp [h1,h.1,h.2]
        · have h2:A i j=2 := by omega
          have hp0 : ¬(i∈Z ∧ j=pos i) := fun e=>by have :=(hpos i j e).2.2; omega
          rw [show I (i∈Z ∧ j=pos i)=0 by simp [I,hp0],h2] at he
          norm_num [mass] at he
          refine ⟨by omega,by omega,?_⟩
          simp [h2,h.1,h.2]
    · simp [G,negC,h]
  have hsumI (i : ix n) (q : ix n→ix n) : (∑ j,I (i∈Z ∧ j=q i))=I (i∈Z) := by
    by_cases hi:i∈Z <;> simp [I,hi]
  refine ⟨hnn,?_,?_⟩
  · intro i hi
    change (∑ j,G i j)=_
    simp_rw [hG]
    rw [sum_sub_distrib,sum_add_distrib,hsumI,hsumI,add_sub_cancel_right]
    simp only [hi,true_and]
    rw [←sum_filter]
    simp
  · intro i hi
    change (∑ j,two (A i j) (G i j))=_
    simp_rw [htwo]
    rw [sum_sub_distrib,hsumI]
    simp only [hi,true_and]
    rw [←sum_filter]
    simp

set_option maxHeartbeats 0 in
public theorem negC_columns (A : ix n→ix n→ℤ) (R C Z : Finset (ix n)) (pos neg : ix n→ix n)
    (uc : ix n→ℤ) (m : ℕ) (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m)
    (ha : Residues A) (hm : Margins A 1)
    (hf : 4≤(C.card:ℤ)) (hh : 2*(C.card:ℤ)+3≤(R.card:ℤ))
    (hrep : ∀ i∈R,A i=fun j=>if j∈C then 2 else 1)
    (hZ : Z⊆univ\R) (hZb : (Z.card:ℤ)≤(R.card:ℤ)-2)
    (hp : ∀ i∈Z,pos i∈C ∧ A i (pos i)=1 ∧ (Z.card:ℤ)≤(R.card:ℤ)-2-3*uc (pos i) ∧ neg i∈C ∧ A i (neg i)=2)
    (hu : ∀ j,0≤uc j ∧ (if j∈C then uc j≤min (((R.card:ℤ)-2)/3) ((2*cz A j+1)/3) else uc j=0))
    (hs : (∑ j,uc j)=((R.card:ℤ)-2*(C.card:ℤ)+2)/3) :
    let G := negC A (univ\R) C Z pos neg
    let P := 2*m-1
    let Q := 2*m+1
    (∀ j∈C,let d := 3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,G i j)
      0≤d ∧ d≤3*(R.card:ℤ) ∧ (∑ i,two (A i j) (G i j))+d≤3*cap (fun i=>A i j) P Q (uc j) 0) ∧
    ((∑ j∈C,(3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,G i j)))≤
        3*(R.card:ℤ)*((P:ℤ)-target (fun j=>if j∈C then 2 else 1) P Q)) := by
  classical
  dsimp
  let M := (univ:Finset (ix n))\R
  let G := negC A M C Z pos neg
  let h : ℤ := R.card
  let f : ℤ := C.card
  let P : ℕ := 2*m-1
  let Q : ℕ := 2*m+1
  let v (j : ix n) : ℤ := if j∈C then 2 else 1
  let plus (j : ix n) := ∑ i∈Z,I (pos i=j)
  let minus (j : ix n) := ∑ i∈Z,I (neg i=j)
  have hP : (P:ℤ)=2*(m:ℤ)-1 := by dsimp [P]; omega
  have hPQ : (P:ℤ)-(Q:ℤ)= -2 := by rw [hP]; simp [Q]; ring
  have hmod : ((P:ℤ)-(Q:ℤ))%3=1 := by omega
  have hR : 0<R.card := by omega
  obtain ⟨i0,hi0⟩ := card_pos.mp hR
  have hplus (j : ix n) : 0≤plus j ∧ plus j≤(Z.card:ℤ) := by
    unfold plus
    exact ⟨sum_nonneg (fun _ _=>(ind_bounds _).1),by simpa using sum_le_sum (s:=Z) (fun i _=>(ind_bounds (pos i=j)).2)⟩
  have hminus (j : ix n) : 0≤minus j ∧ minus j≤(Z.card:ℤ) := by
    unfold minus
    exact ⟨sum_nonneg (fun _ _=>(ind_bounds _).1),by simpa using sum_le_sum (s:=Z) (fun i _=>(ind_bounds (neg i=j)).2)⟩
  have hsafe (j : ix n) (hj:j∈C) : plus j≤h-2-3*uc j := by
    by_cases hp0:plus j=0
    · have hb := (hu j).2
      simp [hj] at hb
      omega
    · have hex : ∃ i∈Z,pos i=j := by
        by_contra! h
        have h0 : plus j=0 := sum_eq_zero (fun i hi=>by simp [I,h i hi])
        exact hp0 h0
      obtain ⟨i,hi,hij⟩ := hex
      have hh := (hp i hi).2.2.1
      rw [hij] at hh
      exact (hplus j).2.trans hh
  have hsumcol (j : ix n) (hj:j∈C) :
      (∑ i,G i j)=(∑ i∈M,mass (A i j))+plus j-minus j := by
    have he (i : ix n) : G i j=(if i∈M then mass (A i j) else 0)+(if i∈Z then I (pos i=j) else 0)-(if i∈Z then I (neg i=j) else 0) := by
      by_cases hi:i∈M
      · by_cases hz:i∈Z <;> simp [G,negC,hi,hj,hz,I,eq_comm]
      · have hz:i∉Z := fun h=>hi (hZ h)
        simp [G,negC,hi,hj,hz]
    simp_rw [he,sum_sub_distrib,sum_add_distrib,←sum_filter]
    simp [plus,minus]
  have hsumtwo (j : ix n) (hj:j∈C) :
      (∑ i,two (A i j) (G i j))=MyersonSupportSurplusColumns.bc A M j-minus j := by
    have he (i : ix n) : two (A i j) (G i j)=(if i∈M then I (A i j=2) else 0)-(if i∈Z then I (neg i=j) else 0) := by
      by_cases hi:i∈M
      · by_cases hz:i∈Z
        · have hp' := hp i hz
          by_cases h2:A i j=2
          · have hpos : j≠pos i := fun e=>by rw [e] at h2; omega
            simp [G,negC,two,mass,I,hi,hj,hz,h2,hpos,Ne.symm hpos,eq_comm]
          · have hneg : j≠neg i := fun e=>by apply h2; rw [e]; exact hp'.2.2.2.2
            simp [G,negC,two,mass,I,hi,hj,hz,h2,hneg,Ne.symm hneg,eq_comm]
        · by_cases h2:A i j=2 <;> simp [G,negC,two,mass,I,hi,hj,hz,h2]
      · have hz:i∉Z := fun h=>hi (hZ h)
        simp [G,negC,two,hi,hj,hz]
    simp_rw [he,sum_sub_distrib,←sum_filter]
    simp [MyersonSupportSurplusColumns.bc,minus]
  have hmass (j : ix n) (hj:j∈C) : (∑ i,mass (A i j))=h+∑ i∈M,mass (A i j) := by
    have he : (∑ i∈R,mass (A i j))=h := by
      calc
        _ = ∑ i∈R,(1:ℤ) := sum_congr rfl (fun i hi=>by simp [hrep i hi,hj,mass])
        _ = h := by simp [h]
    have hs := sum_add_sum_compl R (fun i=>mass (A i j))
    change (∑ i∈R,mass (A i j))+(∑ i∈M,mass (A i j))=_ at hs
    omega
  have htarget (j : ix n) (hj:j∈C) : 3*target (fun i=>A i j) P Q=h+ (∑ i∈M,mass (A i j))-2 := by
    have ht:=target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)
    rw [add_sub_assoc,hPQ,hmass j hj] at ht
    omega
  have hd (j : ix n) (hj:j∈C) : 3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,G i j)=h-2-3*uc j-plus j+minus j := by
    rw [hsumcol j hj]
    have ht := htarget j hj
    unfold deg
    omega
  refine ⟨?_,?_⟩
  · intro j hj
    change 0≤3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,G i j) ∧ _ ∧ _
    have ht := target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)
    have hcnt := MyersonSupportNineRows.mass_counts (fun i=>A i j) (fun i=>ha i j)
    have hcs := cnt_sum (fun i=>A i j) (fun i=>ha i j)
    rw [hcnt.1,add_sub_assoc,hPQ] at ht
    have htw : cnt (fun i=>A i j) 2=h+MyersonSupportSurplusColumns.bc A M j := by
      have hs := sum_add_sum_compl R (fun i=>I (A i j=2))
      change (∑ i∈R,I (A i j=2))+(∑ i∈M,I (A i j=2))=cnt (fun i=>A i j) 2 at hs
      have hR2 : (∑ i∈R,I (A i j=2))=h := by
        calc
          _ = ∑ i∈R,(1:ℤ) := sum_congr rfl (fun i hi=>by rw [hrep i hi]; simp [I,hj])
          _ = h := by simp [h]
      rw [hR2] at hs
      unfold MyersonSupportSurplusColumns.bc
      omega
    have hz : cnt (fun i=>A i j) 0=cz A j := rfl
    have huc := hu j
    simp [hj] at huc
    have hp := hplus j
    have hm := hminus j
    have hsf := hsafe j hj
    rw [hd j hj,hsumtwo j hj]
    change _ ∧ _ ∧ _≤3*((P:ℤ)-target (fun i=>A i j) P Q-2*uc j+0)
    omega
  · have hsum (q : ix n→ix n) (hq : ∀ i∈Z,q i∈C) : (∑ j∈C,∑ i∈Z,I (q i=j))=(Z.card:ℤ) := by
      rw [sum_comm]
      have he (i : ix n) (hi:i∈Z) : (∑ j∈C,I (q i=j))=1 := by simp [I,hq i hi]
      rw [sum_congr rfl he]
      simp
    have hpS : (∑ j∈C,plus j)=(Z.card:ℤ) := hsum pos (fun i hi=>(hp i hi).1)
    have hnS : (∑ j∈C,minus j)=(Z.card:ℤ) := hsum neg (fun i hi=>(hp i hi).2.2.2.1)
    have hucS : (∑ j∈C,uc j)=∑ j,uc j := by
      apply sum_subset (subset_univ C)
      intro j _ hj
      simpa [hj] using (hu j).2
    have hmassv : (∑ j,mass (v j))=2*(n:ℤ)-f := by
      have he (j : ix n) : mass (v j)=2-I (j∈C) := by by_cases hj:j∈C <;> simp [v,I,hj,mass]
      simp_rw [he,sum_sub_distrib,MyersonSupportZeroBoost.sum_indicator]
      simp [f,mul_comm]
    have htv : 3*target v P Q=2*(n:ℤ)-f-2 := by
      have hv : A i0=v := hrep i0 hi0
      have ht := target_exact v P Q (fun j=>by unfold v; split <;> omega) (by rw [←hv]; exact (hm.1 i0).trans hmod.symm)
      rw [hmassv,add_sub_assoc,hPQ] at ht
      exact ht
    change (∑ j∈C,(3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,G i j)))≤3*h*((P:ℤ)-target v P Q)
    rw [sum_congr rfl hd,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,hucS,hs,hpS,hnS]
    simp only [sum_const,nsmul_eq_mul]
    change f*(h-2)-3*((h-2*f+2)/3)-(Z.card:ℤ)+(Z.card:ℤ)≤3*h*((P:ℤ)-target v P Q)
    have hK : h-2*f≤3*((h-2*f+2)/3) := by omega
    have hpt : 3*((P:ℤ)-target v P Q)=f-1 := by omega
    nlinarith only [hK,congrArg (fun x:ℤ=>h*x) hpt]

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.negC_local
#print axioms MyersonSupportBackwardWeights.negC_columns
