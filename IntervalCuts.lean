module
public import IntervalFactor
namespace MyersonSupportIntervalFactor
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportConcreteReserve
variable {n : ℕ}

-- Source-side flags for the four layers. The reverse lower cut is
-- literally the same expression on the transposed capacitated graph.
@[expose] public def upperSlack (A C : ix n → ix n → ℤ) (d br bc H : ix n → ℤ)
    (r r2 c c2 : ix n → Bool) : ℤ :=
  (∑ i, ((if r i && !r2 i then br i else 0) - (if r i then d i else 0))) +
  (∑ j, ((if c2 j && !c j then bc j else 0) + (if c j then H j else 0))) +
  ∑ i, ∑ j, if (if A i j=2 then r2 i && !c2 j else r i && !c j) then C i j else 0

@[expose] public def Normalized (r r2 c c2 : ix n → Bool) : Prop :=
  (∀ i,r2 i=true → r i=true) ∧ (∀ j,c j=true → c2 j=true)

theorem normalize_upper (A C : ix n → ix n → ℤ) (d br bc H : ix n → ℤ)
    (r r2 c c2 : ix n → Bool) (hC : ∀ i j,0≤C i j) :
    upperSlack A C d br bc H r (fun i=>r i && r2 i) c (fun j=>c j || c2 j)≤
      upperSlack A C d br bc H r r2 c c2 := by
  have hr (i : ix n) : (if r i && !(r i && r2 i) then br i else 0)=(if r i && !r2 i then br i else 0) := by
    cases r i <;> cases r2 i <;> rfl
  have hc (j : ix n) : (if (c j || c2 j) && !c j then bc j else 0)=(if c2 j && !c j then bc j else 0) := by
    cases c j <;> cases c2 j <;> rfl
  have hx (i j : ix n) :
      (if (if A i j=2 then (r i && r2 i) && !(c j || c2 j) else r i && !c j) then C i j else 0)≤
      (if (if A i j=2 then r2 i && !c2 j else r i && !c j) then C i j else 0) := by
    have hh := hC i j
    by_cases h : A i j=2 <;> cases r i <;> cases r2 i <;> cases c j <;> cases c2 j <;> simp [h,hh]
  unfold upperSlack
  simp_rw [hr,hc]
  exact add_le_add_right (sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>hx i j))) _

theorem upper_all_of_normal (A C : ix n → ix n → ℤ) (d br bc H : ix n → ℤ)
    (hC : ∀ i j,0≤C i j)
    (h : ∀ r r2 c c2,Normalized r r2 c c2 → 0≤upperSlack A C d br bc H r r2 c c2)
    (r r2 c c2 : ix n → Bool) :
    0≤upperSlack A C d br bc H r r2 c c2 := by
  apply le_trans (h r (fun i=>r i && r2 i) c (fun j=>c j || c2 j) ?_)
    (normalize_upper A C d br bc H r r2 c c2 hC)
  constructor
  · intro i hi
    by_cases he : r i=true <;> simp_all
  · intro j hj
    simp [hj]

def memberFlag (S : Finset (V n)) (a : Fin 4) (i : ix n) : Bool := decide (node a i∈S)
def outsideFlag (S : Finset (V n)) (a : Fin 4) (i : ix n) : Bool := decide (node a i∉S)

theorem cut_slack (A C : ix n → ix n → ℤ) (d br bc L H : ix n → ℤ) (S : Finset (V n)) :
    inCut (src A) (dst A) (hi C d br bc H) S-outCut (src A) (dst A) (lo d (fun _=>0) (fun _=>0) L) S =
    if sink∈S then
      upperSlack A C d br bc H (outsideFlag S 0) (outsideFlag S 1) (outsideFlag S 3) (outsideFlag S 2)
    else
      upperSlack (fun j i=>A i j) (fun j i=>C i j) L bc br d
        (memberFlag S 3) (memberFlag S 2) (memberFlag S 0) (memberFlag S 1) := by
  classical
  let delta (e : E n) :=
    (if src A e∉S ∧ dst A e∈S then hi C d br bc H e else 0)-
    (if src A e∈S ∧ dst A e∉S then lo d (fun _=>0) (fun _=>0) L e else 0)
  have he : (∑ e,delta e)=inCut (src A) (dst A) (hi C d br bc H) S-outCut (src A) (dst A) (lo d (fun _=>0) (fun _=>0) L) S := by simp [delta,inCut,outCut,sum_sub_distrib]
  rw [←he,sum_edges]
  by_cases ht : sink∈S
  · rw [if_pos ht]
    have hr (i : ix n) : delta (edge 0 i)+delta (edge 1 i)=
        (if outsideFlag S 0 i && !outsideFlag S 1 i then br i else 0)-
        (if outsideFlag S 0 i then d i else 0)+(if source∉S then d i else 0) := by
      by_cases hs : source∈S <;> by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
        norm_num [delta,lo,hi,src,dst,edge,outsideFlag,hs,h0,h1] <;> ring
    have hc (j : ix n) : delta (edge 2 j)+delta (edge 3 j)=
        (if outsideFlag S 2 j && !outsideFlag S 3 j then bc j else 0)+
        (if outsideFlag S 3 j then H j else 0) := by
      by_cases h0 : node 3 j∈S <;> by_cases h1 : node 2 j∈S <;>
        norm_num [delta,lo,hi,src,dst,edge,outsideFlag,ht,h0,h1] <;> ring
    have hx (i j : ix n) : delta (cell i j)=
        if (if A i j=2 then outsideFlag S 1 i && !outsideFlag S 2 j else outsideFlag S 0 i && !outsideFlag S 3 j)
        then C i j else 0 := by
      by_cases he : A i j=2 <;> by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
        by_cases h2 : node 2 j∈S <;> by_cases h3 : node 3 j∈S <;>
        norm_num [delta,lo,hi,src,dst,cell,outsideFlag,he,h0,h1,h2,h3]
    have hret : delta ret= -(if source∉S then ∑ i,d i else 0) := by
      by_cases hs : source∈S <;> simp [delta,lo,hi,src,dst,ret,hs,ht]
    have hrr := sum_congr (s₁:=univ) rfl (fun i _=>hr i)
    have hcc := sum_congr (s₁:=univ) rfl (fun j _=>hc j)
    simp only [sum_add_distrib,sum_sub_distrib] at hrr hcc
    unfold upperSlack
    simp only [hx,hret,sum_add_distrib,sum_sub_distrib]
    by_cases hs : source∈S <;> simp only [hs,not_true_eq_false,not_false_eq_true,ite_true,ite_false,sum_const_zero] at hrr ⊢ <;>
      linarith only [hrr,hcc]
  · rw [if_neg ht]
    have hr (i : ix n) : delta (edge 0 i)+delta (edge 1 i)=
        (if memberFlag S 1 i && !memberFlag S 0 i then br i else 0)+
        (if memberFlag S 0 i then d i else 0)-(if source∈S then d i else 0) := by
      by_cases hs : source∈S <;> by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
        norm_num [delta,lo,hi,src,dst,edge,memberFlag,hs,h0,h1] <;> ring
    have hc (j : ix n) : delta (edge 2 j)+delta (edge 3 j)=
        (if memberFlag S 3 j && !memberFlag S 2 j then bc j else 0)-
        (if memberFlag S 3 j then L j else 0) := by
      by_cases h0 : node 3 j∈S <;> by_cases h1 : node 2 j∈S <;>
        norm_num [delta,lo,hi,src,dst,edge,memberFlag,ht,h0,h1] <;> ring
    have hx (i j : ix n) : delta (cell i j)=
        if (if A i j=2 then memberFlag S 2 j && !memberFlag S 1 i else memberFlag S 3 j && !memberFlag S 0 i)
        then C i j else 0 := by
      by_cases he : A i j=2 <;> by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
        by_cases h2 : node 2 j∈S <;> by_cases h3 : node 3 j∈S <;>
        norm_num [delta,lo,hi,src,dst,cell,memberFlag,he,h0,h1,h2,h3]
    have hret : delta ret= (if source∈S then ∑ i,d i else 0) := by
      by_cases hs : source∈S <;> simp [delta,lo,hi,src,dst,ret,hs,ht]
    have hrr := sum_congr (s₁:=univ) rfl (fun i _=>hr i)
    have hcc := sum_congr (s₁:=univ) rfl (fun j _=>hc j)
    simp only [sum_add_distrib,sum_sub_distrib] at hrr hcc
    unfold upperSlack
    simp only [hx,hret,sum_add_distrib,sum_sub_distrib]
    rw [sum_comm (f:=fun i j=>if (if A i j=2 then memberFlag S 2 j && !memberFlag S 1 i else memberFlag S 3 j && !memberFlag S 0 i) then C i j else 0)]
    by_cases hs : source∈S <;> simp only [hs,ite_true,ite_false,sum_const_zero] at hrr ⊢ <;>
      linarith only [hrr,hcc]

-- The full factor now needs just the two normalized count inequalities.
-- No appeal to an unformalized augmenting-path procedure.
public theorem factor_of_normalized_cuts (A C : ix n → ix n → ℤ) (d br bc L H : ix n → ℤ)
    (hcap : ∀ e,0≤lo d (fun _=>0) (fun _=>0) L e ∧ lo d (fun _=>0) (fun _=>0) L e≤hi C d br bc H e)
    (hup : ∀ r r2 c c2,Normalized r r2 c c2 → 0≤upperSlack A C d br bc H r r2 c c2)
    (hdown : ∀ r r2 c c2,Normalized r r2 c c2 →
      0≤upperSlack (fun j i=>A i j) (fun j i=>C i j) L bc br d r r2 c c2) :
    ∃ Z,Factor A C Z d (fun _=>0) br (fun _=>0) bc L H := by
  classical
  have hC (i j : ix n) : 0≤C i j := by simpa [lo,hi,cell] using (hcap (cell i j)).2
  apply (factor_iff_cuts A C d (fun _=>0) br (fun _=>0) bc L H hcap).mpr
  intro S
  have h := cut_slack A C d br bc L H S
  by_cases ht : sink∈S
  · rw [if_pos ht] at h
    have hh := upper_all_of_normal A C d br bc H hC hup (outsideFlag S 0) (outsideFlag S 1) (outsideFlag S 3) (outsideFlag S 2)
    omega
  · rw [if_neg ht] at h
    have hh := upper_all_of_normal (fun j i=>A i j) (fun j i=>C i j) L bc br d (fun j i=>hC i j) hdown
      (memberFlag S 3) (memberFlag S 2) (memberFlag S 0) (memberFlag S 1)
    omega

end MyersonSupportIntervalFactor
#print axioms MyersonSupportIntervalFactor.normalize_upper
#print axioms MyersonSupportIntervalFactor.cut_slack
#print axioms MyersonSupportIntervalFactor.factor_of_normalized_cuts
