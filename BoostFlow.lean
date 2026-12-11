module
public import IntervalCuts
namespace MyersonSupportBoostFlow
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportConcreteReserve
variable {n : ℕ}

-- All boosts leave the same row node. Only the column two-degree is capped.
def bs (A : ix n → ix n → ℤ) (e : E n) : V n :=
  match e with
  | .inr (.inl (i,j)) => node 0 i
  | _ => src A e
def blo (l : ix n → ℤ) (L : ℤ) (e : E n) : ℤ :=
  match e with
  | .inl (a,i) => if a=0 then l i else 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => L
def bhi (C : ix n → ix n → ℤ) (d b H : ix n → ℤ) (e : E n) : ℤ :=
  match e with
  | .inl (a,i) => if a=0 then d i else if a=2 then b i else if a=3 then H i else 0
  | .inr (.inl (i,j)) => C i j
  | .inr (.inr _) => ∑ i,d i
@[expose] public def colCost (A C : ix n → ix n → ℤ) (b H : ix n → ℤ) (T : Finset (ix n)) (j : ix n) : ℤ :=
  min (H j) ((∑ i∈T,if A i j=2 then 0 else C i j)+
    min (b j) (∑ i∈T,if A i j=2 then C i j else 0))

public theorem boost_cut (A C : ix n → ix n → ℤ) (l d b H : ix n → ℤ) (L : ℤ)
    (hl : ∀ i,0≤l i ∧ l i≤d i) (hb : ∀ j,0≤b j ∧ 0≤H j)
    (hc : ∀ i j,0≤C i j) (hL : 0≤L ∧ L≤∑ i,d i)
    (mandatory : ∀ T : Finset (ix n), (∑ i∈T,l i)≤∑ j,colCost A C b H T j)
    (global : ∀ T : Finset (ix n), (∑ i∈T,d i)≤(∑ j,colCost A C b H T j)+(∑ i,d i)-L) :
    ∃ B : ix n → ix n → ℤ,
      (∀ i j,0≤B i j ∧ B i j≤C i j) ∧
      (∀ i,l i≤(∑ j,B i j) ∧ (∑ j,B i j)≤d i) ∧
      (∀ j,(∑ i,B i j)≤H j ∧ (∑ i,if A i j=2 then B i j else 0)≤b j) ∧
      L≤∑ i,∑ j,B i j := by
  classical
  let lo := blo l L
  let hi := bhi C d b H
  have hcap (e : E n) : 0≤lo e ∧ lo e≤hi e := by
    rcases e with ⟨a,i⟩|(⟨i,j⟩|u)
    · have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases ha with e|e|e|e <;> subst a <;> norm_num [lo,hi,blo,bhi] <;> first | exact hl i | exact (hb i).1 | exact (hb i).2
    · simpa [lo,hi,blo,bhi] using hc i j
    · simpa [lo,hi,blo,bhi] using hL
  let Ln e := (lo e).toNat
  let Hn e := (hi e).toNat
  have hLn (e : E n) : (Ln e:ℤ)=lo e := Int.toNat_of_nonneg (hcap e).1
  have hHn (e : E n) : (Hn e:ℤ)=hi e := Int.toNat_of_nonneg ((hcap e).1.trans (hcap e).2)
  have hLH (e : E n) : Ln e≤Hn e := by have := hLn e; have := hHn e; have := hcap e; omega
  have hcut (S : Finset (V n)) : outCut (bs A) (dst A) lo S ≤ inCut (bs A) (dst A) hi S := by
    let delta (e : E n) := (if bs A e∉S ∧ dst A e∈S then hi e else 0)-
      (if bs A e∈S ∧ dst A e∉S then lo e else 0)
    have he : (∑ e,delta e)=inCut (bs A) (dst A) hi S-outCut (bs A) (dst A) lo S := by
      simp [delta,inCut,outCut,sum_sub_distrib]
    have hn (e : E n) : (bs A e∉S ∧ dst A e∈S → 0≤delta e) := by
      intro h
      have hh := hcap e
      simp [delta,h.1,h.2]
      omega
    have hr1 (i : ix n) : delta (edge 1 i)=0 := by simp [delta,lo,hi,blo,bhi,edge]
    have hc2 (j : ix n) : delta (edge 2 j)=(if node 2 j∉S ∧ node 3 j∈S then b j else 0) := by
      simp [delta,lo,hi,blo,bhi,bs,src,dst,edge]
    have hx (i j : ix n) : delta (cell i j)=(if node 0 i∉S ∧ (if A i j=2 then node 2 j∈S else node 3 j∈S) then C i j else 0) := by
      by_cases h : A i j=2 <;> simp [delta,lo,hi,blo,bhi,bs,src,dst,cell,h]
    have hs : 0≤∑ e,delta e := by
      by_cases ht : sink∈S
      · let T : Finset (ix n) := univ.filter (fun i=>node 0 i∉S)
        have hT (i : ix n) : i∈T ↔ node 0 i∉S := by simp [T]
        have hfilter : univ.filter (fun i=>i∈T)=T := by ext i; simp
        have hcol3 (j : ix n) : delta (edge 3 j)=(if node 3 j∉S then H j else 0) := by
          simp [delta,lo,hi,blo,bhi,bs,src,dst,edge,ht]
        have hcol (j : ix n) : colCost A C b H T j≤delta (edge 2 j)+delta (edge 3 j)+∑ i,delta (cell i j) := by
          rw [hc2,hcol3]
          have hcell (i : ix n) : delta (cell i j)=(if i∈T then
              (if A i j=2 then if node 2 j∈S then C i j else 0
               else if node 3 j∈S then C i j else 0) else 0) := by
            rw [hx]
            simp only [hT]
            by_cases h : A i j=2 <;> by_cases h0 : node 0 i∈S <;>
              by_cases h2 : node 2 j∈S <;> by_cases h3 : node 3 j∈S <;> simp [h,h0,h2,h3]
          let x := ∑ i∈T,if A i j=2 then 0 else C i j
          let y := ∑ i∈T,if A i j=2 then C i j else 0
          have hx0 : 0≤x := sum_nonneg (fun i _=>by split <;> simp [hc i j])
          have hy0 : 0≤y := sum_nonneg (fun i _=>by split <;> simp [hc i j])
          have hsum : (∑ i,delta (cell i j))=(if node 3 j∈S then x else 0)+(if node 2 j∈S then y else 0) := by
            simp_rw [hcell,←sum_filter]
            rw [hfilter]
            have hp (i : ix n) :
                (if A i j=2 then (if node 2 j∈S then C i j else 0)
                   else (if node 3 j∈S then C i j else 0)) =
                (if node 3 j∈S then (if A i j=2 then 0 else C i j) else 0)+
                (if node 2 j∈S then (if A i j=2 then C i j else 0) else 0) := by
              by_cases h : A i j=2 <;> by_cases h2 : node 2 j∈S <;> by_cases h3 : node 3 j∈S <;> simp [h,h2,h3]
            simp_rw [hp,sum_add_distrib]
            by_cases h2 : node 2 j∈S <;> by_cases h3 : node 3 j∈S <;> simp only [h2,h3,ite_true,ite_false,sum_const_zero,x,y]
          rw [hsum]
          change min (H j) (x+min (b j) y)≤_
          have hb0 := hb j
          by_cases h2 : node 2 j∈S <;> by_cases h3 : node 3 j∈S <;> simp only [h2,h3,not_true_eq_false,not_false_eq_true,false_and,true_and,ite_true,ite_false] <;> omega
        have hcols := sum_le_sum (s:=univ) (fun j _=>hcol j)
        simp only [sum_add_distrib] at hcols
        rw [sum_comm (f:=fun j i=>delta (cell i j))] at hcols
        rw [sum_edges]
        simp only [hr1,sum_const_zero,add_zero]
        by_cases hsource : source∈S
        · have hrow (i : ix n) : delta (edge 0 i)=if i∈T then -l i else 0 := by
            by_cases h : node 0 i∈S <;> simp [delta,lo,hi,blo,bhi,bs,src,dst,edge,hsource,hT,h]
          have hret : delta ret=0 := by simp [delta,lo,hi,blo,bhi,bs,src,dst,ret,hsource,ht]
          simp_rw [hrow,hret,←sum_filter,sum_neg_distrib]
          have h := mandatory T
          rw [hfilter]
          linarith only [h,hcols]
        · have hrow (i : ix n) : delta (edge 0 i)=d i-(if i∈T then d i else 0) := by
            by_cases h : node 0 i∈S <;> simp [delta,lo,hi,blo,bhi,bs,src,dst,edge,hsource,hT,h]
          have hret : delta ret= -L := by simp [delta,lo,hi,blo,bhi,bs,src,dst,ret,hsource,ht]
          simp_rw [hrow,hret,sum_sub_distrib,←sum_filter]
          have h := global T
          rw [hfilter]
          linarith only [h,hcols]
      · have hother (e : E n) (h : e≠ret) (h0 : ∀ i,e≠edge 0 i) : 0≤delta e := by
          have hlo : lo e=0 := by
            rcases e with ⟨a,i⟩|(⟨i,j⟩|u)
            · have hh : a≠0 := by intro hh; subst a; exact h0 i rfl
              simp [lo,blo,hh]
            · rfl
            · cases u; exact False.elim (h rfl)
          have hh := hcap e
          unfold delta
          rw [hlo]
          simp only [ite_self,sub_zero]
          split <;> omega
        have h1 : ∀ i,0≤delta (edge 1 i) := by simp [hr1]
        have h2 : ∀ j,0≤delta (edge 2 j) := fun j=>hother _ (by simp [edge,ret]) (fun i=>by simp [edge])
        have h3 : ∀ j,0≤delta (edge 3 j) := fun j=>hother _ (by simp [edge,ret]) (fun i=>by simp [edge])
        have h4 : ∀ i j,0≤delta (cell i j) := fun i j=>hother _ (by simp [cell,ret]) (fun k=>by simp [cell,edge])
        have hsum2 := sum_nonneg (s:=univ) (fun j _=>h2 j)
        have hsum3 := sum_nonneg (s:=univ) (fun j _=>h3 j)
        have hsum4 := sum_nonneg (s:=univ) (fun i _=>sum_nonneg (s:=univ) (fun j _=>h4 i j))
        rw [sum_edges]
        simp only [hr1,sum_const_zero,add_zero]
        by_cases hsource : source∈S
        · have hrow (i : ix n) : -d i≤delta (edge 0 i) := by
            have hh := hl i
            by_cases h : node 0 i∈S <;> simp [delta,lo,hi,blo,bhi,bs,src,dst,edge,hsource,h] <;> omega
          have hret : delta ret=∑ i,d i := by simp [delta,lo,hi,blo,bhi,bs,src,dst,ret,hsource,ht]
          have hsum := sum_le_sum (s:=univ) (fun i _=>hrow i)
          rw [sum_neg_distrib] at hsum
          rw [hret]
          linarith only [hsum,hsum2,hsum3,hsum4]
        · have hrow (i : ix n) : 0≤delta (edge 0 i) := by
            have hh := hl i
            by_cases h : node 0 i∈S <;> simp [delta,lo,hi,blo,bhi,bs,src,dst,edge,hsource,h] <;> omega
          have hret : delta ret=0 := by simp [delta,lo,hi,blo,bhi,bs,src,dst,ret,hsource,ht]
          have hsum := sum_nonneg (s:=univ) (fun i _=>hrow i)
          rw [hret]
          linarith only [hsum,hsum2,hsum3,hsum4]
    rw [he] at hs
    omega
  obtain ⟨x,hx,hbal⟩ := bounded_flow_of_cuts (bs A) (dst A) Ln Hn (fun _=>0) hLH (by simp)
    (fun S=>by simpa only [hLn,hHn,sum_const_zero,neg_zero,zero_add] using hcut S)
  have hx' (e : E n) : lo e≤x e ∧ x e≤hi e := by simpa only [hLn,hHn] using hx e
  let B i j := x (cell i j)
  have hrow (i : ix n) : (∑ j,B i j)=x (edge 0 i) := by
    have h := hbal (node 0 i)
    have hz : x (edge 1 i)=0 := by have hh := hx' (edge 1 i); simpa [lo,hi,blo,bhi,edge] using le_antisymm hh.2 hh.1
    unfold balance at h
    rw [sum_edges,sum_edges] at h
    simp [bs,src,dst,node,source,sink,edge,cell,ret,ite_eq_iff] at h
    change x (edge 1 i)+(∑ j,B i j)-x (edge 0 i)=0 at h
    omega
  have hcol2 (j : ix n) : (∑ i,if A i j=2 then B i j else 0)=x (edge 2 j) := by
    have h := hbal (node 2 j)
    unfold balance at h
    rw [sum_edges,sum_edges] at h
    simp [bs,src,dst,node,source,sink,edge,cell,ret,ite_eq_iff] at h
    have hp := pick_col (fun a b=>A a b=2) (fun a b=>x (cell a b)) j
    unfold cell at hp
    rw [hp] at h
    change x (edge 2 j)-(∑ i,if A i j=2 then B i j else 0)=0 at h
    omega
  have hcol (j : ix n) : (∑ i,B i j)=x (edge 3 j) := by
    have h := hbal (node 3 j)
    unfold balance at h
    rw [sum_edges,sum_edges] at h
    simp [bs,src,dst,node,source,sink,edge,cell,ret,ite_eq_iff] at h
    have hp := pick_col (fun a b=>A a b≠2) (fun a b=>x (cell a b)) j
    unfold cell at hp
    rw [hp] at h
    have he : (∑ i,B i j)=(∑ i,if A i j=2 then B i j else 0)+(∑ i,if A i j≠2 then B i j else 0) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hh : A i j=2 <;> simp [hh]
    have ht := hcol2 j
    change x (edge 3 j)-(x (edge 2 j)+(∑ i,if A i j≠2 then B i j else 0))=0 at h
    linarith only [h,he,ht]
  have htot : (∑ i,∑ j,B i j)=x ret := by
    have h := hbal source
    unfold balance at h
    rw [sum_edges,sum_edges] at h
    simp [bs,src,dst,node,source,sink,edge,cell,ret,ite_eq_iff] at h
    simp_rw [hrow]
    exact sub_eq_zero.mp h
  refine ⟨B,fun i j=>hx' (cell i j),?_,?_,?_⟩
  · intro i
    rw [hrow]
    exact hx' (edge 0 i)
  · intro j
    rw [hcol,hcol2]
    exact ⟨(hx' (edge 3 j)).2,(hx' (edge 2 j)).2⟩
  · rw [htot]
    exact (hx' ret).1

end MyersonSupportBoostFlow
#print axioms MyersonSupportBoostFlow.boost_cut
