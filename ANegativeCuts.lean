module
public import IntervalCuts
namespace MyersonSupportANegativeCuts
open Finset BigOperators MyersonSupportReserveCut MyersonSupportIntervalFactor
variable {n : ℕ}

@[expose] public def one (A : ix n → ix n → ℤ) (i j : ix n) := I (A i j=1)
@[expose] public def tw (A : ix n → ix n → ℤ) (i j : ix n) := I (A i j=2)
@[expose] public def Rmass (A : ix n → ix n → ℤ) (i : ix n) := ∑ j,(2*one A i j+tw A i j)
@[expose] public def Cmass (A : ix n → ix n → ℤ) (j : ix n) := ∑ i,(2*one A i j+tw A i j)
@[expose] public def Rtwo (A : ix n → ix n → ℤ) (i : ix n) := ∑ j,tw A i j
@[expose] public def Ctwo (A : ix n → ix n → ℤ) (j : ix n) := ∑ i,tw A i j

-- Local cancellation. The flags describe normalized source-side cuts.
-- J: c=c2=true; K: c=false,c2=true; L: both false.
theorem cancel_cell (a : ℤ) (ha : 0≤a ∧ a≤2) (r r2 c c2 : Bool)
    (hr : r2=true → r=true) (hc : c=true → c2=true) :
    -(if r then 2*I (a=1)+I (a=2) else 0)+(if r && !r2 then I (a=2) else 0)+
      (if c then 2*I (a=1)+I (a=2) else 0)+(if c2 && !c then I (a=2) else 0)+
      (if (if a=2 then r2 && !c2 else r && !c) then 3*I (a≠0) else 0)=
    (if c then (if r then 0 else 2*I (a=1))+(if r2 then 0 else I (a=2))
     else if c2 then (if r then I (a=1) else 0)+(if r2 then 0 else I (a=2))
     else (if r then I (a=1) else 0)+(if r2 then 2*I (a=2) else 0)) := by
  have he : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases he with e|e|e <;> subst a <;> cases r <;> cases r2 <;> cases c <;> cases c2 <;>
    norm_num [I] at *

@[expose] public def cost (A : ix n → ix n → ℤ) (r r2 c c2 : ix n → Bool) (i j : ix n) : ℤ :=
  if c j then (if r i then 0 else 2*one A i j)+(if r2 i then 0 else tw A i j)
  else if c2 j then (if r i then one A i j else 0)+(if r2 i then 0 else tw A i j)
  else (if r i then one A i j else 0)+(if r2 i then 2*tw A i j else 0)

-- Exact matrix cancellation for every fixed C correction and both repair
-- choices: rho=2+3U+delta, sigma=2z-1-6U-delta2, eta=2h-2,
-- zeta=2z_col-1 on the active rows/columns, zero off the mask.
theorem negative_cut_expansion (A : ix n → ix n → ℤ)
    (rho sigma eta zeta : ix n → ℤ)
    (ha : ∀ i j,0≤A i j ∧ A i j≤2)
    (r r2 c c2 : ix n → Bool) (hn : Normalized r r2 c c2) :
    upperSlack A (fun i j=>3*I (A i j≠0))
      (fun i=>Rmass A i-rho i) (fun i=>Rtwo A i+sigma i)
      (fun j=>Ctwo A j+zeta j) (fun j=>Cmass A j+eta j) r r2 c c2 =
      (∑ i, ((if r i then rho i else 0)+(if r i && !r2 i then sigma i else 0)))+
      (∑ j, ((if c j then eta j else 0)+(if c2 j && !c j then zeta j else 0)))+
      ∑ i,∑ j,cost A r r2 c c2 i j := by
  classical
  let R (i j : ix n) := -(if r i then 2*one A i j+tw A i j else 0)+
      (if r i && !r2 i then tw A i j else 0)
  let C (i j : ix n) := (if c j then 2*one A i j+tw A i j else 0)+
      (if c2 j && !c j then tw A i j else 0)
  let X (i j : ix n) := if (if A i j=2 then r2 i && !c2 j else r i && !c j) then 3*I (A i j≠0) else 0
  have hr (i : ix n) :
      (if r i && !r2 i then Rtwo A i+sigma i else 0)-
        (if r i then Rmass A i-rho i else 0)=
      (if r i then rho i else 0)+(if r i && !r2 i then sigma i else 0)+∑ j,R i j := by
    cases h : r i <;> cases h2 : r2 i <;>
      simp [h,h2,R,Rmass,Rtwo,sum_add_distrib,sum_sub_distrib,sum_neg_distrib] <;> ring
  have hc (j : ix n) :
      (if c2 j && !c j then Ctwo A j+zeta j else 0)+
        (if c j then Cmass A j+eta j else 0)=
      (if c j then eta j else 0)+(if c2 j && !c j then zeta j else 0)+∑ i,C i j := by
    cases h : c j <;> cases h2 : c2 j <;>
      simp [h,h2,C,Cmass,Ctwo,sum_add_distrib] <;> ring
  have hx (i j : ix n) : R i j+C i j+X i j=cost A r r2 c c2 i j := by
    have hh := cancel_cell (A i j) (ha i j) (r i) (r2 i) (c j) (c2 j) (hn.1 i) (hn.2 j)
    unfold R C X cost one tw
    linarith
  unfold upperSlack
  simp_rw [hr,hc]
  simp only [sum_add_distrib]
  have hsum : (∑ i,∑ j,R i j)+(∑ i,∑ j,C i j)+(∑ i,∑ j,X i j)=∑ i,∑ j,cost A r r2 c c2 i j := by
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun j _=>hx i j)
  rw [sum_comm (f:=fun j i=>C i j)]
  change _+_+_ = _
  dsimp [X] at hsum
  linarith


@[expose] public def markedZeros (A : ix n → ix n → ℤ) (M : Finset (ix n)) (j : ix n) : ℤ :=
  ∑ i∈M,I (A i j=0)
@[expose] public def rowCharge (rho sigma : ix n → ℤ) (r r2 : ix n → Bool) (i : ix n) : ℤ :=
  (if r i then rho i else 0)+(if r i && !r2 i then sigma i else 0)
@[expose] public def colCharge (A : ix n → ix n → ℤ) (M O : Finset (ix n))
    (eta : ix n → ℤ) (r r2 c c2 : ix n → Bool) (j : ix n) : ℤ :=
  (if c j then eta j else 0)+(if c2 j && !c j then (if j∈O then 2*markedZeros A M j-1 else 0) else 0)+
    ∑ i,cost A r r2 c c2 i j

public theorem cost_nn (A : ix n → ix n → ℤ) (r r2 c c2 : ix n → Bool) (i j : ix n) :
    0≤cost A r r2 c c2 i j := by
  have ha := ind_bounds (A i j=1)
  have hb := ind_bounds (A i j=2)
  unfold cost one tw
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

-- A negative column charge is exactly -1, with no marked zeros,
-- and has the precise two-support of the cut on the marked rectangle.
public theorem negative_column (A : ix n → ix n → ℤ) (M O : Finset (ix n))
    (eta : ix n → ℤ) (r r2 c c2 : ix n → Bool) (j : ix n)
    (ha : ∀ i j,0≤A i j ∧ A i j≤2) (he : 0≤eta j)
    (hn : Normalized r r2 c c2)
    (hb : colCharge A M O eta r r2 c c2 j<0) :
    j∈O ∧ c j=false ∧ c2 j=true ∧
      colCharge A M O eta r r2 c c2 j= -1 ∧
      ∀ i∈M,A i j=(if r i then 2 else 1) ∧ r2 i=r i := by
  classical
  have hz : 0≤markedZeros A M j := sum_nonneg (fun i _=>(ind_bounds (A i j=0)).1)
  have hk : 0≤∑ i,cost A r r2 c c2 i j := sum_nonneg (fun i _=>cost_nn A r r2 c c2 i j)
  have hc : c j=false := by
    cases e : c j <;> simp [colCharge,e] at hb ⊢
    exact False.elim (by omega)
  have hc2 : c2 j=true := by
    cases e : c2 j <;> simp [colCharge,hc,e] at hb ⊢
    exact False.elim (by omega)
  have hO : j∈O := by
    by_contra hno
    simp [colCharge,hc,hc2,hno] at hb
    omega
  have hneg : colCharge A M O eta r r2 c c2 j= -1 := by
    simp [colCharge,hc,hc2,hO] at hb ⊢
    omega
  have hz0 : markedZeros A M j=0 := by
    simp [colCharge,hc,hc2,hO] at hb
    omega
  have hk0 : (∑ i,cost A r r2 c c2 i j)=0 := by
    simp [colCharge,hc,hc2,hO,hz0] at hb
    omega
  refine ⟨hO,hc,hc2,hneg,?_⟩
  intro i hi
  have hzi : I (A i j=0)≤markedZeros A M j :=
    single_le_sum (fun k _=>(ind_bounds (A k j=0)).1) hi
  have hki : cost A r r2 c c2 i j≤∑ i,cost A r r2 c c2 i j :=
    single_le_sum (fun k _=>cost_nn A r r2 c c2 k j) (mem_univ i)
  have h0 := ha i j
  have hr := hn.1 i
  have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
  rcases hv with e|e|e <;> cases h : r i <;> cases h2 : r2 i <;>
    simp [cost,one,tw,I,e,h,h2,hc,hc2,hz0,hk0] at * <;> omega

public theorem upper_obstruction (A : ix n → ix n → ℤ) (M O : Finset (ix n))
    (rho sigma eta : ix n → ℤ) (r r2 c c2 : ix n → Bool)
    (ha : ∀ i j,0≤A i j ∧ A i j≤2)
    (he : ∀ j,0≤eta j) (hr : ∀ i,0≤rowCharge rho sigma r r2 i)
    (hn : Normalized r r2 c c2)
    (hbad : upperSlack A (fun i j=>3*I (A i j≠0))
      (fun i=>Rmass A i-rho i) (fun i=>Rtwo A i+sigma i)
      (fun j=>Ctwo A j+(if j∈O then 2*markedZeros A M j-1 else 0))
      (fun j=>Cmass A j+eta j) r r2 c c2<0) :
    ∃ j∈O, c j=false ∧ c2 j=true ∧
      colCharge A M O eta r r2 c c2 j= -1 ∧
      ∀ i∈M,A i j=(if r i then 2 else 1) ∧ r2 i=r i := by
  classical
  rw [negative_cut_expansion A rho sigma eta (fun j=>if j∈O then 2*markedZeros A M j-1 else 0) ha r r2 c c2 hn] at hbad
  have hsum : (∑ i,rowCharge rho sigma r r2 i)+(∑ j,colCharge A M O eta r r2 c c2 j)<0 := by
    unfold rowCharge colCharge
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun i j=>cost A r r2 c c2 i j)] at hbad
    simp only [sum_add_distrib] at hbad
    linarith
  have hrow : 0≤∑ i,rowCharge rho sigma r r2 i := sum_nonneg (fun i _=>hr i)
  have hj : ∃ j,colCharge A M O eta r r2 c c2 j<0 := by
    by_contra! h
    have hc := sum_nonneg (s:=univ) (fun j _=>h j)
    omega
  obtain ⟨j,hj⟩ := hj
  exact ⟨j,negative_column A M O eta r r2 c c2 j ha (he j) hn hj⟩


-- Multiplicity inequality used by the opposite-sign complement.
public theorem negative_multiplicity (A : ix n → ix n → ℤ) (M O : Finset (ix n))
    (rho sigma eta : ix n → ℤ) (r r2 c c2 : ix n → Bool)
    (ha : ∀ i j,0≤A i j ∧ A i j≤2)
    (he : ∀ j,0≤eta j) (hn : Normalized r r2 c c2)
    (hbad : upperSlack A (fun i j=>3*I (A i j≠0))
      (fun i=>Rmass A i-rho i) (fun i=>Rtwo A i+sigma i)
      (fun j=>Ctwo A j+(if j∈O then 2*markedZeros A M j-1 else 0))
      (fun j=>Cmass A j+eta j) r r2 c c2<0) :
    (∑ i,rowCharge rho sigma r r2 i)+(∑ j,I (0<colCharge A M O eta r r2 c c2 j)) <
      ∑ j,I (colCharge A M O eta r r2 c c2 j<0) := by
  classical
  rw [negative_cut_expansion A rho sigma eta (fun j=>if j∈O then 2*markedZeros A M j-1 else 0) ha r r2 c c2 hn] at hbad
  have hsum : (∑ i,rowCharge rho sigma r r2 i)+(∑ j,colCharge A M O eta r r2 c c2 j)<0 := by
    unfold rowCharge colCharge
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun i j=>cost A r r2 c c2 i j)] at hbad
    simp only [sum_add_distrib] at hbad
    linarith
  have hp (j : ix n) : I (0<colCharge A M O eta r r2 c c2 j)-
      I (colCharge A M O eta r r2 c c2 j<0)≤colCharge A M O eta r r2 c c2 j := by
    by_cases h : colCharge A M O eta r r2 c c2 j<0
    · have h1 := (negative_column A M O eta r r2 c c2 j ha (he j) hn h).2.2.2.1
      simp [I,h1]
    · by_cases hp : 0<colCharge A M O eta r r2 c c2 j <;> simp [I,h,hp] <;> omega
  have hh := sum_le_sum (s:=univ) (fun j _=>hp j)
  rw [sum_sub_distrib] at hh
  omega

-- Zero lower-demand columns are irrelevant to a minimum reverse cut.
-- This reduction justifies replacing max(0,T-3h) by T-3h only on J.
theorem remove_zero_demand (A C : ix n → ix n → ℤ) (d br bc H : ix n → ℤ)
    (r r2 c c2 : ix n → Bool) (hC : ∀ i j,0≤C i j) (hbr : ∀ i,0≤br i) :
    upperSlack A C d br bc H (fun i=>r i && decide (d i≠0)) (fun i=>r2 i && decide (d i≠0)) c c2≤
      upperSlack A C d br bc H r r2 c c2 := by
  have hr (i : ix n) :
      ((if (r i && decide (d i≠0)) && !(r2 i && decide (d i≠0)) then br i else 0)-
       (if r i && decide (d i≠0) then d i else 0))≤
      ((if r i && !r2 i then br i else 0)-(if r i then d i else 0)) := by
    have hh := hbr i
    by_cases hd : d i=0 <;> cases r i <;> cases r2 i <;> simp [hd,hh]
  have hx (i j : ix n) :
      (if (if A i j=2 then (r2 i && decide (d i≠0)) && !c2 j else (r i && decide (d i≠0)) && !c j) then C i j else 0)≤
      (if (if A i j=2 then r2 i && !c2 j else r i && !c j) then C i j else 0) := by
    have hh := hC i j
    by_cases hd : d i=0 <;> by_cases he : A i j=2 <;> cases r i <;> cases r2 i <;> cases c j <;> cases c2 j <;> simp [hd,he,hh]
  unfold upperSlack
  have h1 := sum_le_sum (s:=univ) (fun i _=>hr i)
  have h2 := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>hx i j))
  linarith

public theorem upper_all_of_positive_normal (A C : ix n → ix n → ℤ) (d br bc H : ix n → ℤ)
    (hC : ∀ i j,0≤C i j) (hbr : ∀ i,0≤br i)
    (h : ∀ r r2 c c2,Normalized r r2 c c2 → (∀ i,r i=true → d i≠0) →
      0≤upperSlack A C d br bc H r r2 c c2)
    (r r2 c c2 : ix n → Bool) (hn : Normalized r r2 c c2) :
    0≤upperSlack A C d br bc H r r2 c c2 := by
  apply le_trans (h (fun i=>r i && decide (d i≠0)) (fun i=>r2 i && decide (d i≠0)) c c2 ?_ ?_)
    (remove_zero_demand A C d br bc H r r2 c c2 hC hbr)
  · constructor
    · intro i hi
      by_cases hd : d i=0 <;> simp [hd] at hi ⊢
      exact hn.1 i hi
    · exact hn.2
  · intro i hi
    by_contra hd
    simp [hd] at hi


-- On a positive-demand reverse cut the clipping in max(0,T-3h)
-- disappears exactly. This gives the lower-cut cancellation by the SAME
-- cell identity, transposed, with the appropriate row/column constants.
public theorem clipped_cut_expansion (A : ix n → ix n → ℤ)
    (rho sigma eta zeta : ix n → ℤ)
    (ha : ∀ i j,0≤A i j ∧ A i j≤2)
    (r r2 c c2 : ix n → Bool) (hn : Normalized r r2 c c2)
    (hp : ∀ i,r i=true → max 0 (Rmass A i-rho i)≠0) :
    upperSlack A (fun i j=>3*I (A i j≠0))
      (fun i=>max 0 (Rmass A i-rho i)) (fun i=>Rtwo A i+sigma i)
      (fun j=>Ctwo A j+zeta j) (fun j=>Cmass A j+eta j) r r2 c c2 =
      (∑ i,rowCharge rho sigma r r2 i)+
      (∑ j, ((if c j then eta j else 0)+(if c2 j && !c j then zeta j else 0)))+
      ∑ i,∑ j,cost A r r2 c c2 i j := by
  have he (i : ix n) : (if r i then max 0 (Rmass A i-rho i) else 0)=
      (if r i then Rmass A i-rho i else 0) := by
    cases e : r i
    · simp [e]
    · have h := hp i e
      simp only [e,ite_true]
      omega
  have hh : upperSlack A (fun i j=>3*I (A i j≠0))
      (fun i=>max 0 (Rmass A i-rho i)) (fun i=>Rtwo A i+sigma i)
      (fun j=>Ctwo A j+zeta j) (fun j=>Cmass A j+eta j) r r2 c c2 =
      upperSlack A (fun i j=>3*I (A i j≠0))
      (fun i=>Rmass A i-rho i) (fun i=>Rtwo A i+sigma i)
      (fun j=>Ctwo A j+zeta j) (fun j=>Cmass A j+eta j) r r2 c c2 := by
    unfold upperSlack
    simp_rw [he]
  rw [hh,negative_cut_expansion A rho sigma eta zeta ha r r2 c c2 hn]
  rfl

end MyersonSupportANegativeCuts
#print axioms MyersonSupportANegativeCuts.cancel_cell
#print axioms MyersonSupportANegativeCuts.negative_cut_expansion

#print axioms MyersonSupportANegativeCuts.negative_column
#print axioms MyersonSupportANegativeCuts.upper_obstruction

#print axioms MyersonSupportANegativeCuts.negative_multiplicity
#print axioms MyersonSupportANegativeCuts.remove_zero_demand
#print axioms MyersonSupportANegativeCuts.upper_all_of_positive_normal

#print axioms MyersonSupportANegativeCuts.clipped_cut_expansion
