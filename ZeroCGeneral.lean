module
public import ZeroCFlow
namespace MyersonSupportZeroCGeneral
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportConcreteReserve MyersonSupportLaminarRound MyersonSupportProjectedNetwork MyersonSupportPositiveFlow MyersonSupportBoostFlow MyersonSupportZeroCReserve MyersonSupportZeroCFlow
variable {n : ℕ}

@[expose] public def reserve (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) (j : ix n) : ℤ :=
  if j∈C then MyersonSupportZeroCFlow.reserve A R C j else MyersonSupportZeroCFlow.reserve A R C j+I (j∈S)
@[expose] public def mandatory (A : ix n → ix n → ℤ) (R : Finset (ix n)) (i : ix n) : ℤ :=
  if i∉R ∧ rz A i≤3 then 4 else 0
@[expose] public def twoCap (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) (j : ix n) : ℤ :=
  if j∈C then 0 else 2*cz A j+2-6*reserve A R C S j
@[expose] public def totalCap (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) (j : ix n) : ℤ :=
  if j∈C then 0 else 2*(R.card:ℤ)+4-3*reserve A R C S j
@[expose] public def CutOK (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) : Prop :=
  ∀ T : Finset (ix n), (∑ i∈T,demand R i)≤
    (∑ j,colCost A (cellCap A R C) (twoCap A R C S) (totalCap A R C S) T j)+3*(∑ j,reserve A R C S j)
@[expose] public def MandatoryOK (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) : Prop :=
  ∀ T : Finset (ix n), (∑ i∈T,mandatory A R i)≤
    ∑ j,colCost A (cellCap A R C) (twoCap A R C S) (totalCap A R C S) T j

-- The actual zero-C positive scheme. No assumed flow, rounded profile,
-- or reserve assignment: the sole remaining global premise is CutOK.
public theorem zeroC_general_positive (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m)
    (ha : Residues A) (hm : Margins A 1)
    (hf : 1≤(C.card:ℤ)) (hh : 2*(C.card:ℤ)+1≤(R.card:ℤ))
    (hr : 4≤(n:ℤ)-(R.card:ℤ))
    (hs : ∀ j∈S,j∉C ∧ 2≤cz A j ∧ cz A j≤3)
    (hcut : CutOK A R C S) (hmandatory : MandatoryOK A R C S)
    (hrep : ∀ i∈R,∀ j,A i j=if j∈C then 2 else 1)
    (hzero : ∀ i∉R,∀ j∈C,A i j=0) :
    Within A (4*m) := by
  classical
  let h : ℤ := R.card
  let f : ℤ := C.card
  let r : ℤ := (n:ℤ)-h
  let P : ℕ := 2*m+2
  let Q : ℕ := 2*m-2
  let v (j : ix n) : ℤ := if j∈C then 2 else 1
  let F (i j : ix n) := if i∈R then 0 else mass (A i j)
  let u := min ((h+4)/3) ((2*r-2)/3)
  let res := reserve A R C S
  let E := cellCap A R C
  let d := demand R
  let b := twoCap A R C S
  let H := totalCap A R C S
  let ell := mandatory A R
  let L := max 0 (4*r-3*(∑ j,res j))
  have hP : (P:ℤ)=2*(m:ℤ)+2 := by simp [P]
  have hPQ : (P:ℤ)-(Q:ℤ)=4 := by
    dsimp [P,Q]
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    ring
  have hmod : ((P:ℤ)-(Q:ℤ))%3=1 := by omega
  have hf' : 1≤f := hf
  have hh' : 2*f+1≤h := hh
  have hr' : 4≤r := hr
  have hsumcol (j : ix n) :
      (∑ i,mass (A i j))=cr F j+h*mass (v j) := by
    have he (i : ix n) : mass (A i j)=F i j+I (i∈R)*mass (v j) := by
      by_cases hi : i∈R
      · simp [F,I,hi,hrep i hi j,v]
      · simp [F,I,hi]
    simp_rw [he,sum_add_distrib,←sum_mul,MyersonSupportZeroBoost.sum_indicator]
    rfl
  have hC0 (j : ix n) (hj : j∈C) (i : ix n) : F i j=0 := by
    by_cases hi : i∈R
    · simp [F,hi]
    · simp [F,hi,hzero i hi j hj,mass]
  have htc (j : ix n) := target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)
  simp_rw [hsumcol,add_sub_assoc,hPQ] at htc
  have hCcard : ∃ j,j∈C := by
    by_contra! hno
    have he : C=∅ := by ext j; simp [hno j]
    simp [f,he] at hf'
  obtain ⟨j0,hj0⟩ := hCcard
  have hCt (j : ix n) (hj : j∈C) : 3*target (fun i=>A i j) P Q=h+4 := by
    have ht := htc j
    simp [cr,hC0 j hj,v,hj,mass] at ht
    omega
  have hhm : h%3=2 := by have := hCt j0 hj0; omega
  have huf : 3*u=min (h+4) (2*r-2) := by
    have hhdiv : (h+4)%3=0 := by omega
    have hrdiv : (2*r-2)%3=0 := by dsimp [r]; omega
    dsimp [u]
    omega
  have hu0 : 0≤u := by dsimp [u]; omega
  have hresC (j : ix n) (hj : j∈C) : res j=u := by simp [res,reserve,MyersonSupportZeroCFlow.reserve,hj,u,h,r]
  have hresO (j : ix n) (hj : j∉C) : res j=min ((2*h)/3) (max 0 ((cz A j-1)/3))+I (j∈S) := by simp [res,reserve,MyersonSupportZeroCFlow.reserve,hj,h]
  have hresnn (j : ix n) : 0≤res j := by
    by_cases hj : j∈C
    · rw [hresC j hj]; exact hu0
    · rw [hresO j hj]; have := ind_bounds (j∈S); omega
  have hbo (j : ix n) (hj : j∉C) : b j=2*cz A j+2-6*res j := by simp [b,twoCap,hj,res]
  have hHo (j : ix n) (hj : j∉C) : H j=2*h+4-3*res j := by simp [H,totalCap,hj,h,res]
  have hcaps (j : ix n) : 0≤b j ∧ 0≤H j := by
    by_cases hj : j∈C
    · simp [b,H,twoCap,totalCap,hj]
    · have hcz := cz_nn A j
      have hh := hresO j hj
      rw [hbo j hj,hHo j hj]
      by_cases hjS : j∈S
      · have hz := hs j hjS
        simp [I,hjS] at hh
        omega
      · simp [I,hjS] at hh
        omega
  have hdtotal : (∑ i,d i)=4*r := by
    have he (i : ix n) : d i=4*(1-I (i∈R)) := by by_cases hi : i∈R <;> simp [d,MyersonSupportZeroCFlow.demand,I,hi]
    simp_rw [he,←mul_sum,sum_sub_distrib,MyersonSupportZeroBoost.sum_indicator]
    simp [r,h]
  have hL : 0≤L ∧ L≤∑ i,d i := by
    rw [hdtotal]
    have hn' := sum_nonneg (s:=univ) (fun j _=>hresnn j)
    dsimp [L]
    omega
  have hrow0 (i : ix n) (hi : i∉R) : 1≤cnt (A i) 0 := by
    have hpoint (j : ix n) : I (j∈C)≤I (A i j=0) := by
      by_cases hj : j∈C
      · simp [I,hj,hzero i hi j hj]
      · simpa [I,hj] using (ind_bounds (A i j=0)).1
    have hs := sum_le_sum (s:=univ) (fun j _=>hpoint j)
    rw [MyersonSupportZeroBoost.sum_indicator] at hs
    exact hf.trans hs
  have hrows (i : ix n) (hi : i∉R) :
      rr F i+d i≤3*(target (A i) P Q) ∧
      (rr F i+ell i)/3+rc (col A) F i false/3≥3*target (A i) P Q-(P:ℤ) := by
    have hmc := mass_counts (A i) (ha i)
    have hct := cnt_sum (A i) (ha i)
    have hm' := hm.1 i
    rw [hmc.2] at hm'
    have hz := hrow0 i hi
    have ht := target_exact (A i) P Q (ha i) ((hm.1 i).trans hmod.symm)
    rw [hmc.1,add_sub_assoc,hPQ] at ht
    have hrF : rr F i=2*cnt (A i) 1+cnt (A i) 2 := by simpa [rr,F,hi] using hmc.1
    have hcF : rc (col A) F i false=2*cnt (A i) 1 := by
      rw [cnt,mul_sum]
      apply sum_congr rfl
      intro j _
      have h : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := ha i j; omega
      rcases h with e|e|e <;> simp [rc,col,F,hi,mass,I,e]
    rw [hrF,hcF,hP]
    simp [d,MyersonSupportZeroCFlow.demand,hi]
    have he : ell i=if cnt (A i) 0≤3 then 4 else 0 := by by_cases hz : cnt (A i) 0≤3 <;> simp [ell,mandatory,hi,show rz A i=cnt (A i) 0 from rfl,hz]
    rw [he]
    split <;> omega
  have hcols (j : ix n) :
      (cr F j+H j+2)/3+res j≤target (fun i=>A i j) P Q ∧
      target (fun i=>A i j) P Q-cr F j/3≤h ∧
      (if v j=2 then 2*target (fun i=>A i j) P Q+res j-(P:ℤ)≤cc (col A) F j false/3
      else (cc (col A) F j true+b j+2)/3+2*res j≤(P:ℤ)-target (fun i=>A i j) P Q) := by
    by_cases hj : j∈C
    · have ht := hCt j hj
      simp [cr,cc,hC0 j hj,v,hj,hresC j hj,H,totalCap,hP]
      omega
    · have ht := htc j
      simp [v,hj,mass] at ht
      have hmc := mass_counts (fun i=>A i j) (fun i=>ha i j)
      have hct := cnt_sum (fun i=>A i j) (fun i=>ha i j)
      have hmass := hsumcol j
      rw [hmc.1] at hmass
      simp [v,hj,mass] at hmass
      have htwo' : cc (col A) F j true=cnt (fun i=>A i j) 2 := by
        unfold cc cnt
        apply sum_congr rfl
        intro i _
        by_cases hi : i∈R
        · simp [col,F,hi,hrep i hi j,hj,I]
        · by_cases he : A i j=2 <;> simp [col,F,hi,he,mass,I]
      have hzero' := cnt_nn (fun i=>A i j) 0
      simp [v,hj,hP,htwo',hbo j hj,hHo j hj]
      have hz : cnt (fun i=>A i j) 0=cz A j := rfl
      rw [hz] at hct hzero'
      omega
  have hbudget :
      (∑ i,if i∈R then 0 else target (A i) P Q)-(total F+L)/3≤∑ j,res j := by
    have he (i : ix n) : 3*(if i∈R then 0 else target (A i) P Q)=rr F i+4*(1-I (i∈R)) := by
      by_cases hi : i∈R
      · simp [rr,F,hi,I]
      · have ht := target_exact (A i) P Q (ha i) ((hm.1 i).trans hmod.symm)
        rw [add_sub_assoc,hPQ] at ht
        simpa [rr,F,hi,I] using ht
    have hs := sum_congr (s₁:=univ) rfl (fun i _=>he i)
    rw [←mul_sum,sum_add_distrib,←mul_sum,sum_sub_distrib,MyersonSupportZeroBoost.sum_indicator] at hs
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
    change 3*(∑ i,if i∈R then 0 else target (A i) P Q)=total F+4*r at hs
    dsimp [L]
    omega
  have hblock :
      (∑ j,if v j=2 then target (fun i=>A i j) P Q else 0)-bb (grp v) F true/3≤h*((P:ℤ)-target v P Q) := by
    have hbb : bb (grp v) F true=0 := by
      unfold bb
      apply sum_eq_zero
      intro j _
      by_cases hj : j∈C
      · simp [grp,v,hj,cr,hC0 j hj]
      · simp [grp,v,hj]
    have ht (j : ix n) : (if v j=2 then target (fun i=>A i j) P Q else 0)=I (j∈C)*((h+4)/3) := by
      by_cases hj : j∈C
      · have ht := hCt j hj
        simp [v,hj,I]
        omega
      · simp [v,hj,I]
    have hmassv : (∑ j,mass (v j))=2*(n:ℤ)-f := by
      have he (j : ix n) : mass (v j)=2-I (j∈C) := by by_cases hj : j∈C <;> simp [v,hj,mass,I]
      simp_rw [he,sum_sub_distrib,MyersonSupportZeroBoost.sum_indicator]
      simp [f,mul_comm]
    have htv : 3*target v P Q=2*(n:ℤ)-f+4 := by
      unfold target
      rw [hmassv,add_sub_assoc,hPQ]
      have hvm : (∑ j,v j)%3=1 := by
        obtain ⟨i0,hi0⟩ : ∃ i,i∈R := by
          by_contra! he
          have hr0 : R=∅ := by ext i; simp [he i]
          simp [h,hr0] at hh'
          omega
        have he : A i0=v := funext (hrep i0 hi0)
        exact he ▸ hm.1 i0
      have hvm' : (∑ j,v j)=(n:ℤ)+f := by
        have he (j : ix n) : v j=1+I (j∈C) := by by_cases hj : j∈C <;> simp [v,hj,I]
        simp_rw [he,sum_add_distrib,MyersonSupportZeroBoost.sum_indicator]
        simp [f]
      rw [hvm'] at hvm
      omega
    simp_rw [ht,←sum_mul,MyersonSupportZeroBoost.sum_indicator,hbb]
    change f*((h+4)/3)-0/3≤h*((P:ℤ)-target v P Q)
    have he : 3*((h+4)/3)=h+4 := by omega
    have hp : 3*((P:ℤ)-target v P Q)=f+2 := by omega
    have hb : f*(h+4)≤h*(f+2) := by nlinarith only [hh']
    have hb1 : 3*(f*((h+4)/3))=f*(h+4) := by
      calc
        _ = f*(3*((h+4)/3)) := by ring
        _ = _ := congrArg (fun x : ℤ=>f*x) he
    have hb2 : 3*(h*((P:ℤ)-target v P Q))=h*(f+2) := by
      calc
        _ = h*(3*((P:ℤ)-target v P Q)) := by ring
        _ = _ := congrArg (fun x : ℤ=>h*x) hp
    have hmul : 3*(f*((h+4)/3))≤3*(h*((P:ℤ)-target v P Q)) := by rw [hb1,hb2]; exact hb
    norm_num
    omega
  have hcNN (i j : ix n) : 0≤E i j := by
    unfold E cellCap
    split <;> simp [(ha i j).1]
  have hcostNN (T : Finset (ix n)) (j : ix n) :
      0≤colCost A E b H T j := by
    unfold colCost
    have h1 : 0≤∑ i∈T,if A i j=2 then 0 else E i j := by
      apply sum_nonneg; intro i _; split <;> simp [hcNN i j]
    have h2 : 0≤∑ i∈T,if A i j=2 then E i j else 0 := by
      apply sum_nonneg; intro i _; split <;> simp [hcNN i j]
    have hh := hcaps j
    omega
  have hglobal (T : Finset (ix n)) :
      (∑ i∈T,d i)≤(∑ j,colCost A E b H T j)+(∑ i,d i)-L := by
    have h := hcut T
    change (∑ i∈T,d i)≤(∑ j,colCost A E b H T j)+3*(∑ j,res j) at h
    have h0 := sum_nonneg (s:=univ) (fun j _=>hcostNN T j)
    have h1 : (∑ i∈T,d i)≤∑ i,d i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _=>by unfold d MyersonSupportZeroCFlow.demand; split <;> omega)
    rw [hdtotal] at h1 ⊢
    dsimp [L]
    omega
  refine ⟨P,Q,by dsimp [P,Q]; omega,?_⟩
  apply signed_of_boost_cuts A F E R v P Q (fun _=>0) (fun _=>0) res ell d b H L ha hm hmod
    (by change 0<R.card; omega) (fun j=>by unfold v; split <;> simp) (fun i hi=>funext (hrep i hi))
    (fun j=>⟨le_rfl,le_rfl,hresnn j⟩) (by simp)
  · intro i j
    by_cases hi : i∈R
    · simp [F,E,cellCap,hi]
    · have h := ha i j
      have he : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
      rcases he with e|e|e <;> by_cases hj : j∈C <;> norm_num [F,E,cellCap,hi,hj,mass,e]
  · intro i hi
    simp [F,E,cellCap,hi]
  · intro i
    change 0≤(if i∉R ∧ rz A i≤3 then 4 else 0) ∧ (if i∉R ∧ rz A i≤3 then 4 else 0)≤(if i∈R then 0 else 4)
    by_cases hi : i∈R <;> by_cases hz : rz A i≤3 <;> simp [hi,hz]
  · exact hcaps
  · exact hL
  · intro i hi
    simpa using hrows i hi
  · intro j
    simpa [h] using hcols j
  · simpa using hbudget
  · simpa [h] using hblock
  · exact hmandatory
  · exact hglobal

end MyersonSupportZeroCGeneral
#print axioms MyersonSupportZeroCGeneral.zeroC_general_positive
