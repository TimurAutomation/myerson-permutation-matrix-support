module
public import BackwardF1Trim
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportLiftBridge MyersonSupportACutCompletion MyersonSupportUniformCompletion
variable {n : ℕ}

-- The marked C column is completely filled by the negative profile.
-- Its repeat quota is zero, not merely bounded above.
set_option maxHeartbeats 0 in
public theorem one_neg_column (A : ix n→ix n→ℤ) (R Z : Finset (ix n)) (j0 i0 : ix n) (e : ℤ)
    (m : ℕ) (hn:(n:ℤ)=3*(m:ℤ)) (hm4:4≤m)
    (ha:Residues A) (hm:Margins A 1)
    (hrep:∀ i∈R,A i=fun j=>if j=j0 then 2 else 1)
    (hh:6≤(R.card:ℤ))
    (hbudget:count A (univ\R) j0 1+2*count A (univ\R) j0 2≤(R.card:ℤ)-5)
    (hz:(R.card:ℤ)<2*count A (univ\R) j0 0)
    (D:OneTrim A (univ\R) Z j0 i0 e (R.card:ℤ) (count A (univ\R) j0 1) (count A (univ\R) j0 2)) :
    let M := (univ:Finset (ix n))\R
    let G := oneNegC A M Z j0 i0 e
    let K := ((R.card:ℤ)-count A M j0 1)/3
    let uc := fun j=>K*I (j=j0)
    let P := 2*m-1
    let Q := 2*m+1
    (∀ j∈({j0}:Finset (ix n)),let d := 3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,G i j)
      0≤d ∧ d≤3*(R.card:ℤ) ∧ (∑ i,two (A i j) (G i j))+d≤3*cap (fun i=>A i j) P Q (uc j) 0) ∧
    ((∑ j∈({j0}:Finset (ix n)),(3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,G i j)))≤
        3*(R.card:ℤ)*((P:ℤ)-target (fun j=>if j=j0 then 2 else 1) P Q)) := by
  classical
  dsimp
  let M := (univ:Finset (ix n))\R
  let δ := oneDelta A M Z j0 i0 e
  let G := oneNegC A M Z j0 i0 e
  let h : ℤ := R.card
  let a := count A M j0 1
  let b := count A M j0 2
  let z := count A M j0 0
  let K := (h-a)/3
  let uc (j : ix n) := K*I (j=j0)
  let P : ℕ := 2*m-1
  let Q : ℕ := 2*m+1
  let v (j : ix n) : ℤ := if j=j0 then 2 else 1
  obtain ⟨hδ,_,_,hG,hrow,htwo,hδsum⟩ := one_trim_properties A M Z j0 i0 e h ha D
  have ha0 : 0≤a := count_nn A M j0 1
  have hb0 : 0≤b := count_nn A M j0 2
  change a+2*b≤h-5 at hbudget
  have hK0 : 0≤K := by dsimp [K]; omega
  have htrim := D.trim
  change (Z.card:ℤ)+e=3*K-(h-2-a) at htrim
  have he := D.nonneg
  have hbound := D.bound
  have hpos : 0≤(Z.card:ℤ) := by positivity
  have hC1 : cnt (fun i=>A i j0) 1=a := by
    unfold a count cnt
    symm
    apply sum_subset (subset_univ M)
    intro i _ hi
    have hir : i∈R := by simpa [M] using hi
    simp [hrep i hir,I]
  have hC2 : cnt (fun i=>A i j0) 2=b+h := by
    have hs := sum_add_sum_compl R (fun i=>I (A i j0=2))
    have hr : (∑ i∈R,I (A i j0=2))=h := by
      calc
        _ = ∑ i∈R,(1:ℤ) := sum_congr rfl (fun i hi=>by simp [hrep i hi,I])
        _ = _ := by simp [h]
    change (∑ i∈R,I (A i j0=2))+b=cnt (fun i=>A i j0) 2 at hs
    omega
  have hC0 : cnt (fun i=>A i j0) 0=z := by
    unfold z count cnt
    symm
    apply sum_subset (subset_univ M)
    intro i _ hi
    have hir : i∈R := by simpa [M] using hi
    simp [hrep i hir,I]
  have hmass (i : ix n) : mass (A i j0)=2*I (A i j0=1)+I (A i j0=2) := by
    have hv := ha i j0
    have hh : A i j0=0 ∨ A i j0=1 ∨ A i j0=2 := by omega
    rcases hh with hh|hh|hh <;> simp [mass,I,hh]
  have hmM : (∑ i∈M,mass (A i j0))=2*a+b := by simp_rw [hmass,sum_add_distrib,←mul_sum]; rfl
  have hsum : (∑ i,G i j0)=3*a+b-(Z.card:ℤ)-e := by
    have hs : (∑ i,G i j0)=∑ i∈M,G i j0 := by
      symm
      apply sum_subset (subset_univ M)
      intro i _ hi; simp [G,oneNegC,hi]
    rw [hs]
    have hpt (i : ix n) (hi:i∈M) : G i j0=mass (A i j0)+δ i := by simp [G,oneNegC,hi,δ]
    rw [sum_congr rfl hpt,sum_add_distrib,hmM]
    have hd : (∑ i∈M,δ i)=∑ i,δ i := by
      apply sum_subset (subset_univ M)
      intro i _ hi
      exact (hδ i).2.2 (Or.inl hi)
    rw [hd,hδsum]
    change _=3*a+b-(Z.card:ℤ)-e
    omega
  have htw : (∑ i,two (A i j0) (G i j0))=b-(Z.card:ℤ) := by
    have hs : (∑ i,two (A i j0) (G i j0))=∑ i∈M,two (A i j0) (G i j0) := by
      symm
      apply sum_subset (subset_univ M)
      intro i _ hi; simp [G,oneNegC,hi,two]
    rw [hs]
    have hpt (i : ix n) (hi:i∈M) : two (A i j0) (G i j0)=I (A i j0=2)-I (i∈Z) := by
      have hh := htwo i hi
      rw [sum_eq_single j0] at hh
      · exact hh
      · intro j _ hj; simp [G,oneNegC,hj,two]
      · simp
    rw [sum_congr rfl hpt,sum_sub_distrib]
    have hZsub : Z⊆M := fun i hi=>(D.twos i hi).1
    rw [MyersonSupportZeroCUpper.indicator_card_subset M Z hZsub]
    rfl
  have hP : (P:ℤ)=2*(m:ℤ)-1 := by dsimp [P]; omega
  have hPQ : (P:ℤ)-(Q:ℤ)= -2 := by rw [hP]; simp [Q]; ring
  have hmod : ((P:ℤ)-(Q:ℤ))%3=1 := by omega
  have ht := target_exact (fun i=>A i j0) P Q (fun i=>ha i j0) ((hm.2 j0).trans hmod.symm)
  rw [(MyersonSupportNineRows.mass_counts (fun i=>A i j0) (fun i=>ha i j0)).1,hC1,hC2,add_sub_assoc,hPQ] at ht
  have huc : uc j0=K := by simp [uc,I]
  have hd : 3*deg (fun i=>A i j0) P Q (uc j0) 0-(∑ i,G i j0)=0 := by
    unfold deg
    rw [huc,hsum]
    omega
  have hcs := cnt_sum (fun i=>A i j0) (fun i=>ha i j0)
  rw [hC0,hC1,hC2] at hcs
  have hcap : (∑ i,two (A i j0) (G i j0))≤3*cap (fun i=>A i j0) P Q (uc j0) 0 := by
    rw [htw,huc]
    unfold cap
    have hKle : 3*K≤h-a := by dsimp [K]; omega
    have he' : e=0 ∨ 1≤a := by
      by_cases he0:e=0
      · exact Or.inl he0
      · right
        have ho := D.one (by omega)
        have h1 := single_le_sum (s:=M) (f:=fun i=>I (A i j0=1)) (fun i _=>(ind_bounds _).1) ho.1
        change I (A i0 j0=1)≤a at h1
        simpa [I,ho.2] using h1
    change h<2*z at hz
    rcases he' with he'|he' <;> omega
  have hmassv : (∑ j,mass (v j))=2*(n:ℤ)-1 := by
    have he (j : ix n) : mass (v j)=2-I (j=j0) := by by_cases hj:j=j0 <;> simp [v,I,hj,mass]
    simp_rw [he,sum_sub_distrib]
    simp [I]
    <;> ring
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<R.card by omega)
  have htv : 3*target v P Q=2*(n:ℤ)-3 := by
    have hv : A i=v := hrep i hi
    have ht := target_exact v P Q (fun j=>by unfold v; split <;> omega) (by rw [←hv]; exact (hm.1 i).trans hmod.symm)
    rw [hmassv,add_sub_assoc,hPQ] at ht
    omega
  have hblock : (P:ℤ)-target v P Q=0 := by omega
  change (∀ j∈({j0}:Finset (ix n)),let d := 3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,G i j)
    0≤d ∧ d≤3*h ∧ (∑ i,two (A i j) (G i j))+d≤3*cap (fun i=>A i j) P Q (uc j) 0) ∧
    ((∑ j∈({j0}:Finset (ix n)),(3*deg (fun i=>A i j) P Q (uc j) 0-(∑ i,G i j)))≤3*h*((P:ℤ)-target v P Q))
  refine ⟨?_,?_⟩
  · intro j hj
    have hj0 : j=j0 := by simpa using hj
    subst j
    dsimp
    rw [hd]
    simp only [add_zero]
    exact ⟨le_rfl,by omega,hcap⟩
  · rw [sum_singleton,hd,hblock,mul_zero]

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.one_neg_column
