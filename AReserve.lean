module
public import ModOne

namespace MyersonSupportAReserve
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportConcreteReserve MyersonSupportBAssembly
public abbrev E := MyersonSupportConcreteReserve.E
public abbrev V := MyersonSupportConcreteReserve.V
variable {n : ℕ}

theorem line_nonneg (v : ix n → ℤ) (m : ℕ) (hn : (n:ℤ)=3*(m:ℤ))
    (hv : ∀ j,0≤v j ∧ v j≤2) (hres : (∑ j,v j)%3=1) :
    0≤tA v ∧ 0≤k (zcount v) ∧ 0≤2*(m:ℤ)-1-tA v-k (zcount v) := by
  have hne : ∃ j,v j≠0 := by
    by_contra! h
    simp [h] at hres
  have hb := line_budgetA v (m:ℤ) hn hv hres hne
  let z := zcount v
  let b := cnt v 2
  have hz : 0≤z := cnt_nn v 0
  have hb0 : 0≤b := cnt_nn v 2
  have hline : (∑ j,line1 (v j))=2*z+b := by
    unfold z b zcount cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h : v j=0 ∨ v j=1 ∨ v j=2 := by have := hv j; omega
    rcases h with h|h|h <;> norm_num [line1,I,h]
  rw [hline] at hb
  change 0≤tA v ∧ 0≤k z ∧ 0≤2*(m:ℤ)-1-tA v-k z
  have hk := k_w z hz
  have he : 0≤2*(m:ℤ)-1-tA v := by omega
  have hcap : 3*k z≤2*z+b-1 := by
    unfold k
    split
    · omega
    · by_cases h : z=2 <;> omega
  omega

@[expose] public def loZ (A : ix n → ix n → ℤ) : E n → ℤ
  | .inl (a,i) => if a=0 ∨ a=3 then tA (rows A a i) else 0
  | .inr _ => 0
@[expose] public def D (A : ix n → ix n → ℤ) : ℤ := ∑ i, tA (A i)
@[expose] public def hiZ (A : ix n → ix n → ℤ) (m : ℕ) : E n → ℤ
  | .inl (a,i) => if a=0 ∨ a=3 then tA (rows A a i)+k (zcount (rows A a i))
    else 2*(m:ℤ)-1-tA (rows A a i)-k (zcount (rows A a i))
  | .inr (.inl (i,j)) => I (A i j≠0)
  | .inr (.inr _) => D A+D (trans A)

@[expose] public def Good (A : ix n → ix n → ℤ) (m : ℕ) : Prop :=
  (∀ i j, 0≤A i j ∧ A i j≤2) ∧
  (∀ i, 0≤tA (A i) ∧ 0≤k (zcount (A i)) ∧ 0≤2*(m:ℤ)-1-tA (A i)-k (zcount (A i))) ∧
  (∀ j, 0≤tA (fun i => A i j) ∧ 0≤k (zcount (fun i => A i j)) ∧
    0≤2*(m:ℤ)-1-tA (fun i => A i j)-k (zcount (fun i => A i j)))

public theorem good_of_margins (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hR : ∀ i, (∑ j,A i j)%3=1) (hC : ∀ j, (∑ i,A i j)%3=1)
    (hRn : ∀ i, ∃ j,A i j≠0) (hCn : ∀ j, ∃ i,A i j≠0) : Good A m :=
  ⟨hA,fun i => line_nonneg (A i) m hn (hA i) (hR i),
    fun j => line_nonneg (fun i => A i j) m hn (fun i => hA i j) (hC j)⟩

theorem caps_valid (A : ix n → ix n → ℤ) (m : ℕ) (h : Good A m) (e : E n) :
    0≤loZ A e ∧ loZ A e≤hiZ A m e := by
  rcases e with ⟨a,i⟩ | (⟨i,j⟩ | u)
  · have hr := h.2.1 i
    have hc := h.2.2 i
    have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    rcases ha with h0|h0|h0|h0 <;> subst a <;> norm_num [loZ,hiZ,rows] <;> omega
  · simp [loZ,hiZ,(ind_bounds (A i j≠0)).1]
  · have h1 : 0≤D A := sum_nonneg (fun i _ => (h.2.1 i).1)
    have h2 : 0≤D (trans A) := sum_nonneg (fun i _ => (h.2.2 i).1)
    simp [loZ,hiZ]; omega

@[expose] public def Net (A : ix n → ix n → ℤ) (m : ℕ) (x : E n → ℤ) : Prop :=
  (∀ e, loZ A e≤x e ∧ x e≤hiZ A m e) ∧
  ∀ v, balance (src A) (dst A) x v=0

public theorem network_or_bad_cut (A : ix n → ix n → ℤ) (m : ℕ) (h : Good A m) :
    (∃ x, Net A m x) ∨
    ∃ S : Finset (V n), inCut (src A) (dst A) (hiZ A m) S <
       outCut (src A) (dst A) (loZ A) S := by
  classical
  let lo (e : E n) := (loZ A e).toNat
  let hi (e : E n) := (hiZ A m e).toNat
  have hlo (e : E n) : (lo e:ℤ)=loZ A e := Int.toNat_of_nonneg (caps_valid A m h e).1
  have hhi (e : E n) : (hi e:ℤ)=hiZ A m e := Int.toNat_of_nonneg (by have := caps_valid A m h e; omega)
  have hle (e : E n) : lo e≤hi e := by have hh := caps_valid A m h e; have := hlo e; have := hhi e; omega
  by_cases hh : ∀ S : Finset (V n), outCut (src A) (dst A) (loZ A) S ≤ inCut (src A) (dst A) (hiZ A m) S
  · left
    have hc (S : Finset (V n)) : -(∑ v∈S, (0:ℤ))+outCut (src A) (dst A) (fun e => (lo e:ℤ)) S ≤
        inCut (src A) (dst A) (fun e => (hi e:ℤ)) S := by simpa only [sum_const_zero,neg_zero,zero_add,hlo,hhi] using hh S
    obtain ⟨x,hx,hb⟩ := bounded_flow_of_cuts (src A) (dst A) lo hi (fun _ => 0) hle (by simp) hc
    exact ⟨x,fun e => by simpa only [hlo,hhi] using hx e,hb⟩
  · right
    push_neg at hh
    exact hh

theorem target_eq_t (v : ix n → ℤ) (m : ℕ) (hm : 1≤m) (hv : ∀ i, 0≤v i ∧ v i≤2) :
    target v (2*m-1) (2*m+1)=tA v := by
  have he : (∑ i, mass (v i))=∑ i, base (v i) := by
    apply sum_congr rfl
    intro i _
    have h : v i=0 ∨ v i=1 ∨ v i=2 := by have := hv i; omega
    rcases h with h|h|h <;> norm_num [mass,base,h]
  unfold target tA
  rw [Nat.cast_sub (by omega : 1≤2*m)]
  push_cast
  rw [he]
  congr 1
  ring

public theorem network_to_signed (A : ix n → ix n → ℤ) (m : ℕ) (hm : 1≤m)
    (h : Good A m) (hR : ∀ i, (∑ j,A i j)%3=1) (hC : ∀ j, (∑ i,A i j)%3=1)
    (x : E n → ℤ) (hx : Net A m x) :
    ∃ L R : List (Equiv.Perm (ix n)), L.length=2*m-1 ∧ R.length=2*m+1 ∧
      ∀ i j, (MyersonSupport.countEntry L i j-MyersonSupport.countEntry R i j)%3=A i j := by
  let X (i j : ix n) := x (cell i j)
  have hb (i j : ix n) : Bit (A i j) (X i j) := by
    have hh := hx.1 (cell i j)
    change 0≤X i j ∧ X i j≤I (A i j≠0) at hh
    by_cases h0 : A i j=0 <;> simp [I,h0] at hh <;> unfold Bit <;> omega
  have hrow (i : ix n) : (∑ j, X i j)=x (edge 0 i) ∧
      (∑ j, two (A i j) (X i j))=x (edge 1 i) := by
    have h0 := hx.2 (node 0 i)
    have h1 := hx.2 (node 1 i)
    rw [row0_balance] at h0
    rw [row1_balance] at h1
    have he : (∑ j, (if A i j=2 then 0 else X i j))+(∑ j, two (A i j) (X i j))=∑ j,X i j := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases h : A i j=2 <;> simp [two,h]
    change x (edge 1 i)+(∑ j, if A i j=2 then 0 else X i j)-x (edge 0 i)=0 at h0
    change (∑ j, two (A i j) (X i j))-x (edge 1 i)=0 at h1
    omega
  have hcol (j : ix n) : (∑ i, X i j)=x (edge 3 j) ∧
      (∑ i, two (A i j) (X i j))=x (edge 2 j) := by
    have h0 := hx.2 (node 3 j)
    have h1 := hx.2 (node 2 j)
    rw [col3_balance] at h0
    rw [col2_balance] at h1
    have he : (∑ i, (if A i j=2 then 0 else X i j))+(∑ i, two (A i j) (X i j))=∑ i,X i j := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : A i j=2 <;> simp [two,h]
    change x (edge 3 j)-x (edge 2 j)-(∑ i, if A i j=2 then 0 else X i j)=0 at h0
    change x (edge 2 j)-(∑ i, two (A i j) (X i j))=0 at h1
    omega
  apply reserve_to_signed A X (fun i => k (zcount (A i))) (fun j => k (zcount (fun i => A i j))) (2*m-1) (2*m+1) h.1
  · intro i
    rw [hR i, Nat.cast_sub (by omega : 1≤2*m)]; push_cast; omega
  · intro j
    rw [hC j, Nat.cast_sub (by omega : 1≤2*m)]; push_cast; omega
  · exact hb
  · intro i
    unfold ReserveLine
    rw [target_eq_t (A i) m hm (h.1 i),(hrow i).1,(hrow i).2]
    have h0 := hx.1 (edge 0 i)
    have h1 := hx.1 (edge 1 i)
    norm_num [edge,loZ,hiZ,rows] at h0 h1
    unfold edge
    rw [Nat.cast_sub (by omega : 1≤2*m)]
    push_cast
    omega
  · intro j
    unfold ReserveLine
    rw [target_eq_t (fun i => A i j) m hm (fun i => h.1 i j),(hcol j).1,(hcol j).2]
    have h0 := hx.1 (edge 3 j)
    have h1 := hx.1 (edge 2 j)
    norm_num [edge,loZ,hiZ,rows] at h0 h1
    unfold edge
    rw [Nat.cast_sub (by omega : 1≤2*m)]
    push_cast
    omega

@[expose] public def graphRowCostA (m : ℤ) (v : ix n → ℤ) (r r2 : Bool) : ℤ :=
  I (r=false)*tA v+I (r=true ∧ r2=false)*(2*m-1-tA v-k (zcount v))
@[expose] public def graphColCostA (m : ℤ) (v : ix n → ℤ) (c c2 : Bool) : ℤ :=
  I (c=true)*(tA v+k (zcount v))+I (c2=true ∧ c=false)*(2*m-1-tA v-k (zcount v))
theorem graph_row_normalizationA (m : ℤ) (v : ix n → ℤ) (r r2 : Bool) :
    graphRowCostA m v r r2=capRA m v (rowStatus r r2) := by
  cases r <;> cases r2 <;> simp [graphRowCostA,capRA,rowStatus,I]
theorem graph_col_normalizationA (m : ℤ) (v : ix n → ℤ) (c c2 : Bool) :
    graphColCostA m v c c2=capCA m v (colStatus c c2) := by
  cases c <;> cases c2 <;> simp [graphColCostA,capCA,colStatus,I]
@[expose] public def graphCutA (A : ix n → ix n → ℤ) (m : ℤ)
    (r r2 c c2 : ix n → Bool) : ℤ :=
  (∑ i, graphRowCostA m (A i) (r i) (r2 i))+
  (∑ j, graphColCostA m (fun i => A i j) (c j) (c2 j))+
  ∑ i, ∑ j, graphCellCost (A i j) (r i) (r2 i) (c j) (c2 j)

public theorem graph_cut_normalizationA (A : ix n → ix n → ℤ) (m : ℤ)
    (r r2 c c2 : ix n → Bool) :
    (∑ i, capRA m (A i) (rowStatus (r i) (r2 i)))+
    (∑ j, capCA m (fun i => A i j) (colStatus (c j) (c2 j)))+
    (∑ i, ∑ j, cross (A i j) (rowStatus (r i) (r2 i)) (colStatus (c j) (c2 j)))≤
    graphCutA A m r r2 c c2 := by
  have hr : (∑ i, graphRowCostA m (A i) (r i) (r2 i)) = ∑ i, capRA m (A i) (rowStatus (r i) (r2 i)) :=
    sum_congr rfl (fun i _ => graph_row_normalizationA m (A i) (r i) (r2 i))
  have hc : (∑ j, graphColCostA m (fun i => A i j) (c j) (c2 j)) = ∑ j, capCA m (fun i => A i j) (colStatus (c j) (c2 j)) :=
    sum_congr rfl (fun j _ => graph_col_normalizationA m (fun i => A i j) (c j) (c2 j))
  have hx := sum_le_sum (s:=univ) (fun i (_ : i ∈ univ) =>
    sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => graph_cell_normalization (A i j) (r i) (r2 i) (c j) (c2 j)))
  unfold graphCutA
  omega

@[expose] public def delta (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n)) (e : E n) : ℤ :=
  (if src A e∉S ∧ dst A e∈S then hiZ A m e else 0)-
  (if src A e∈S ∧ dst A e∉S then loZ A e else 0)

public theorem delta_sum (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n)) :
    (∑ e, delta A m S e)=inCut (src A) (dst A) (hiZ A m) S-outCut (src A) (dst A) (loZ A) S := by
  unfold delta inCut outCut
  rw [sum_sub_distrib]

public theorem cut_both_inside (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hs : source∈S) (ht : sink∈S) :
    (∑ e, delta A m S e) =
    graphCutA A (m:ℤ) (outside S 0) (outside S 1) (outside S 3) (outside S 2)-D A := by
  classical
  have hr (i : ix n) : delta A m S (edge 0 i)+delta A m S (edge 1 i)=
      graphRowCostA (m:ℤ) (A i) (outside S 0 i) (outside S 1 i)-tA (A i) := by
    by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,edge,rows,hs,h0,h1,graphRowCostA,outside,I] <;> ring
  have hc (j : ix n) : delta A m S (edge 2 j)+delta A m S (edge 3 j)=
      graphColCostA (m:ℤ) (fun i => A i j) (outside S 3 j) (outside S 2 j) := by
    by_cases h0 : node 3 j∈S <;> by_cases h1 : node 2 j∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,edge,rows,ht,h0,h1,graphColCostA,outside,I] <;> ring
  have hx (i j : ix n) : delta A m S (cell i j)=graphCellCost (A i j)
       (outside S 0 i) (outside S 1 i) (outside S 3 j) (outside S 2 j) := by
    have h : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := hA i j; omega
    rcases h with h|h|h <;>
      by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      by_cases h2 : node 3 j∈S <;> by_cases h3 : node 2 j∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,cell,graphCellCost,outside,I,h,h0,h1,h2,h3]
  have hret : delta A m S ret=0 := by simp [delta,src,dst,loZ,hiZ,ret,hs,ht]
  rw [sum_edges,hret]
  unfold graphCutA D
  have hrr : (∑ i, (delta A m S (edge 0 i)+delta A m S (edge 1 i))) =
      ∑ i, (graphRowCostA (m:ℤ) (A i) (outside S 0 i) (outside S 1 i)-tA (A i)) :=
    sum_congr rfl (fun i _ => hr i)
  have hcc : (∑ j, (delta A m S (edge 2 j)+delta A m S (edge 3 j))) =
      ∑ j, graphColCostA (m:ℤ) (fun i => A i j) (outside S 3 j) (outside S 2 j) :=
    sum_congr rfl (fun j _ => hc j)
  simp only [sum_add_distrib,sum_sub_distrib] at hrr hcc
  simp only [hx]
  linarith

public theorem cut_both_outside (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hs : source∉S) (ht : sink∉S) :
    (∑ e, delta A m S e) =
    graphCutA (trans A) (m:ℤ) (inside S 3) (inside S 2) (inside S 0) (inside S 1)-D (trans A) := by
  classical
  have hr (i : ix n) : delta A m S (edge 0 i)+delta A m S (edge 1 i)=
      graphColCostA (m:ℤ) (A i) (inside S 0 i) (inside S 1 i) := by
    by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,edge,rows,hs,h0,h1,graphColCostA,inside,I] <;> ring
  have hc (j : ix n) : delta A m S (edge 2 j)+delta A m S (edge 3 j)=
      graphRowCostA (m:ℤ) (fun i => A i j) (inside S 3 j) (inside S 2 j)-tA (fun i => A i j) := by
    by_cases h0 : node 3 j∈S <;> by_cases h1 : node 2 j∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,edge,rows,ht,h0,h1,graphRowCostA,inside,I] <;> ring
  have hx (i j : ix n) : delta A m S (cell i j)=graphCellCost (A i j)
       (inside S 3 j) (inside S 2 j) (inside S 0 i) (inside S 1 i) := by
    have h : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := hA i j; omega
    rcases h with h|h|h <;>
      by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      by_cases h2 : node 3 j∈S <;> by_cases h3 : node 2 j∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,cell,graphCellCost,inside,I,h,h0,h1,h2,h3]
  have hret : delta A m S ret=0 := by simp [delta,src,dst,loZ,hiZ,ret,hs,ht]
  have hrr : (∑ i, (delta A m S (edge 0 i)+delta A m S (edge 1 i))) =
      ∑ i, graphColCostA (m:ℤ) (A i) (inside S 0 i) (inside S 1 i) :=
    sum_congr rfl (fun i _ => hr i)
  have hcc : (∑ j, (delta A m S (edge 2 j)+delta A m S (edge 3 j))) =
      ∑ j, (graphRowCostA (m:ℤ) (fun i => A i j) (inside S 3 j) (inside S 2 j)-tA (fun i => A i j)) :=
    sum_congr rfl (fun j _ => hc j)
  rw [sum_add_distrib] at hrr
  rw [sum_add_distrib,sum_sub_distrib] at hcc
  rw [sum_edges,hret]
  unfold graphCutA D MyersonSupportReserveCut.trans
  simp only [hx]
  rw [sum_comm (f:=fun i j => graphCellCost (A i j) (inside S 3 j) (inside S 2 j) (inside S 0 i) (inside S 1 i))]
  linarith

public theorem mixed_cut_nonneg (A : ix n → ix n → ℤ) (m : ℕ) (h : Good A m) (S : Finset (V n))
    (hmix : (source∈S ∧ sink∉S) ∨ (source∉S ∧ sink∈S)) :
    outCut (src A) (dst A) (loZ A) S ≤ inCut (src A) (dst A) (hiZ A m) S := by
  classical
  have hhi (e : E n) : 0≤hiZ A m e := by have := caps_valid A m h e; omega
  have hlo (e : E n) : 0≤loZ A e := (caps_valid A m h e).1
  rcases hmix with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · have hbound : outCut (src A) (dst A) (loZ A) S ≤ ∑ e, loZ A e := by
      unfold outCut
      apply sum_le_sum
      intro e _
      split <;> simp [hlo e]
    have htotal : (∑ e, loZ A e)=D A+D (trans A) := by
      rw [sum_edges]
      simp [loZ,rows,edge,cell,ret,D]
      rfl
    have hret : hiZ A m ret ≤ inCut (src A) (dst A) (hiZ A m) S := by
      unfold inCut
      have hh := single_le_sum (s:=univ) (f:=fun e => if src A e∉S ∧ dst A e∈S then hiZ A m e else 0)
        (fun e _ => by split <;> simp [hhi e]) (mem_univ ret)
      simpa [src,dst,ret,hs,ht] using hh
    change D A+D (trans A) ≤ _ at hret
    omega
  · have hz : outCut (src A) (dst A) (loZ A) S=0 := by
      unfold outCut
      rw [sum_edges]
      simp [src,dst,loZ,edge,cell,ret,hs,ht]
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      split <;> split <;> rfl
    rw [hz]
    exact sum_nonneg (fun e _ => by split <;> simp [hhi e])


-- Retain the direction of the original negative demand cut. Merely storing
-- G loses the outside zero reserve in the forward case.
@[expose] public def Forward (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : Prop :=
  score A r c+cnt r 2+cnt c 2-cnt r 0-cnt c 0≤ -3
@[expose] public def Backward (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : Prop :=
  score (trans A) c r+cnt r 2+cnt c 2-cnt r 0-cnt c 0≤ -3

@[expose] public def OutsideReserve (A : ix n → ix n → ℤ) (c : ix n → ℤ) : ℤ :=
  ∑ j,I (c j=0)*(3*k (cz A j))

@[expose] public def WeakA (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : Prop :=
  (∀ i,0≤r i ∧ r i≤2) ∧ (∀ j,c j=0 ∨ c j=2) ∧ cnt r 0≤1 ∧
  1≤cnt c 2 ∧ cnt c 2%3=1 ∧ G A r c≤(n:ℤ)-2*cnt c 2-2 ∧
  2*cnt c 2+1≤repeatCount A r c ∧ allDense A<2*repeatCount A r c ∧
  ((Forward A r c ∧ OutsideReserve A c≤repeatCount A r c-2*cnt c 2+2*cnt r 0-3)
   ∨ (Backward A r c ∧ cnt r 0=0))

public theorem forward_charge (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (ha : Residues A) (hr : ∀ i,0≤r i ∧ r i≤2) (hc : ∀ j,c j=0 ∨ c j=2) :
    G A r c+MyersonSupportReserveCut.E A r c+OutsideReserve A c≤score A r c+cnt r 2 := by
  have hh := row_weak_charge A r c ha hr hc
  have hp : (∑ j,cpay A c j)=OutsideReserve A c := by
    unfold OutsideReserve
    apply sum_congr rfl
    intro j _
    rcases hc j with e|e <;> simp [cpay,I,e]
  unfold score
  rw [hp]
  omega

public theorem weak_of_oriented (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (ha : Residues A) (hm : Margins A 1)
    (hr : ∀ i,0≤r i ∧ r i≤2) (hc : ∀ j,c j=0 ∨ c j=2)
    (he : cnt r 0≤1) (hneg : Forward A r c ∨ Backward A r c) :
    WeakA A r c := by
  classical
  let f := cnt c 2
  let e := cnt r 0
  let h := repeatCount A r c
  let g := G A r c
  let K := OutsideReserve A c
  have hq : cnt c 1=0 := by
    unfold cnt
    apply sum_eq_zero
    intro j _
    rcases hc j with h|h <;> simp [I,h]
  have hc' : ∀ j,0≤c j ∧ c j≤2 := fun j=>by rcases hc j with h|h <;> omega
  have hc0 : cnt c 0+f=(n:ℤ) := by have := cnt_sum c hc'; omega
  have hf0 : 0≤f := cnt_nn c 2
  have he0 : 0≤e := cnt_nn r 0
  have hK0 : 0≤K := sum_nonneg (fun j _=>mul_nonneg (ind_bounds _).1 (k_w _ (cz_nn A j)).1)
  have hp := penalty_nonneg A r
  have hb := defect_count_bound A r c ha hc
  have hmass := total_mass_bound A r c ha
  have hE0 : 0≤MyersonSupportReserveCut.E A r c := by
    unfold MyersonSupportReserveCut.E outsideMass
    apply sum_nonneg
    intro i _
    apply mul_nonneg (ind_bounds _).1
    apply sum_nonneg
    intro j _
    apply mul_nonneg (ind_bounds _).1
    unfold base
    split <;> (try split) <;> omega
  have hf : 1≤f := by
    by_contra hh
    have hfz : f=0 := by omega
    have hrep (i : ix n) : ¬repeated (A i) c := by
      intro hh
      have hs : (∑ j,A i j)=∑ j,word c j := sum_congr rfl (fun j _=>hh j)
      rw [word_sum] at hs
      have hmi := hm.1 i
      omega
    have hh0 : h=0 := by
      unfold h repeatCount
      apply sum_eq_zero
      intro i _
      simp [I,hrep i]
    have hcz (j : ix n) : c j=0 := by
      rcases hc j with hz|ht
      · exact hz
      · exact False.elim (cnt_zero c 2 hfz j ht)
    have hM (i : ix n) : 2≤outsideMass (A i) c := by
      have hnz : ∃ j,A i j≠0 := by by_contra! h; have hh:=hm.1 i; simp [h] at hh
      have h := (line_budgetA (A i) (m:ℤ) hn (ha i) (hm.1 i) hnz).2.2.1
      simpa [outsideMass,I,hcz] using h
    have hE : 2*e≤MyersonSupportReserveCut.E A r c := by
      have hh := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>mul_le_mul_of_nonneg_left (hM i) (ind_bounds (r i=0)).1)
      rw [←sum_mul] at hh
      change e*2≤MyersonSupportReserveCut.E A r c at hh
      omega
    rcases hneg with hF|hB
    · have hh := forward_charge A r c ha hr hc
      unfold Forward at hF
      omega
    · have hh := backward_weak_charge A r c ha hr hc
      unfold Backward at hB
      omega
  have hg : g≤(n:ℤ)-2*f-2 := by
    rcases hneg with hF|hB
    · have hh := forward_charge A r c ha hr hc
      unfold Forward at hF
      omega
    · have hh := backward_weak_charge A r c ha hr hc
      unfold Backward at hB
      omega
  have hh : 2*f+1≤h := by omega
  obtain ⟨i,hi,hrep⟩ := repeatCount_pos_witness A r c (by omega : 0<h)
  have hw : (∑ j,A i j)=∑ j,word c j := sum_congr rfl (fun j _=>hrep j)
  rw [word_sum] at hw
  have hmod := hm.1 i
  have hfmod : f%3=1 := by omega
  have hdb := dense_defect_count_bound A r c ha hc hf (fun j=>by rw [hm.1 j]; omega)
  have hd := allDense_le A r
  refine ⟨hr,hc,he,hf,hfmod,hg,hh,by omega,?_⟩
  rcases hneg with hF|hB
  · left
    refine ⟨hF,?_⟩
    have hcharge := forward_charge A r c ha hr hc
    unfold Forward at hF
    omega
  · right
    refine ⟨hB,?_⟩
    have hcharge := backward_weak_charge A r c ha hr hc
    have hm0 := hmass.2.2
    unfold Backward at hB
    by_contra hne
    have he1 : cnt r 0=1 := by omega
    rw [he1,one_mul] at hm0
    have hg0 := G_nonneg A r c
    omega

theorem weak_of_cut (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hsize : 12≤(n:ℤ))
    (ha : Residues A) (hm : Margins A 1)
    (hr : ∀ i,0≤r i ∧ r i≤2) (hc : ∀ j,0≤c j ∧ c j≤2)
    (hRn : ∀ i,∃ j,A i j≠0) (hCn : ∀ j,∃ i,A i j≠0)
    (hneg : (∑ i,capRA m (A i) (r i))+(∑ j,capCA m (fun i=>A i j) (c j))+
      (∑ i,∑ j,cross (A i j) (r i) (c j)) < ∑ i,tA (A i)) :
    WeakA A r c ∨ WeakA (trans A) c r := by
  have hh := actual_negative_cut_smallA A r c m hn hsize ha hr hc hm.1 hm.2 hRn hCn hneg
  have hid := actual_cut_identityA A r c m hn ha hr hc hm.1 hm.2 hRn hCn
  rcases hh with ⟨he,hq⟩|⟨he,hq⟩
  · left
    have hcs (j : ix n) : c j=0 ∨ c j=2 := by have hh:=hc j; have :=cnt_zero c 1 hq j; omega
    exact weak_of_oriented A r c m hn ha hm hr hcs he (Or.inl (by unfold Forward; omega))
  · right
    have hrs (i : ix n) : r i=0 ∨ r i=2 := by have hh:=hr i; have :=cnt_zero r 1 hq i; omega
    have hB : Backward (trans A) c r := by
      unfold Backward
      change score A r c+cnt c 2+cnt r 2-cnt c 0-cnt r 0≤ -3
      omega
    exact weak_of_oriented (trans A) c r m hn (fun i j=>ha j i) ⟨hm.2,hm.1⟩ hc hrs he (Or.inr hB)

theorem weak_of_graph (A : ix n → ix n → ℤ) (m : ℕ)
    (r r2 c c2 : ix n → Bool) (hn : (n:ℤ)=3*(m:ℤ)) (hsize : 12≤(n:ℤ))
    (ha : Residues A) (hm : Margins A 1)
    (hRn : ∀ i,∃ j,A i j≠0) (hCn : ∀ j,∃ i,A i j≠0)
    (hneg : graphCutA A m r r2 c c2 < D A) :
    WeakA A (fun i=>rowStatus (r i) (r2 i)) (fun j=>colStatus (c j) (c2 j)) ∨
    WeakA (trans A) (fun j=>colStatus (c j) (c2 j)) (fun i=>rowStatus (r i) (r2 i)) := by
  have hh := graph_cut_normalizationA A m r r2 c c2
  exact weak_of_cut A _ _ m hn hsize ha hm
    (fun i=>rowStatus_range (r i) (r2 i)) (fun j=>colStatus_range (c j) (c2 j))
    hRn hCn (by unfold D at hneg; omega)

public theorem signed_or_directional (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hsize : 12≤(n:ℤ))
    (ha : Residues A) (hm : Margins A 1) :
    Within A (4*m) ∨ (∃ r c,WeakA A r c) ∨ (∃ r c,WeakA (trans A) r c) := by
  classical
  have hm1 : 1≤m := by omega
  have hRn (i : ix n) : ∃ j,A i j≠0 := by
    by_contra! h
    have hh := hm.1 i
    simp [h] at hh
  have hCn (j : ix n) : ∃ i,A i j≠0 := by
    by_contra! h
    have hh := hm.2 j
    simp [h] at hh
  have hg := good_of_margins A m hn ha hm.1 hm.2 hRn hCn
  rcases network_or_bad_cut A m hg with ⟨x,hx⟩|⟨S,hb⟩
  · left
    exact ⟨2*m-1,2*m+1,by omega,network_to_signed A m hm1 hg hm.1 hm.2 x hx⟩
  · right
    have hd := delta_sum A m S
    by_cases hs : source∈S
    · by_cases ht : sink∈S
      · have hh := cut_both_inside A m S ha hs ht
        have hneg : graphCutA A m (outside S 0) (outside S 1) (outside S 3) (outside S 2)<D A := by omega
        rcases weak_of_graph A m _ _ _ _ hn hsize ha hm hRn hCn hneg with h|h
        · exact Or.inl ⟨_,_,h⟩
        · exact Or.inr ⟨_,_,h⟩
      · have hh := mixed_cut_nonneg A m hg S (Or.inl ⟨hs,ht⟩)
        omega
    · by_cases ht : sink∈S
      · have hh := mixed_cut_nonneg A m hg S (Or.inr ⟨hs,ht⟩)
        omega
      · have hh := cut_both_outside A m S ha hs ht
        have hneg : graphCutA (trans A) m (inside S 3) (inside S 2) (inside S 0) (inside S 1)<D (trans A) := by omega
        rcases weak_of_graph (trans A) m _ _ _ _ hn hsize (fun i j=>ha j i) ⟨hm.2,hm.1⟩ hCn hRn hneg with h|h
        · exact Or.inr ⟨_,_,h⟩
        · exact Or.inl ⟨_,_,h⟩

end MyersonSupportAReserve
#print axioms MyersonSupportAReserve.weak_of_oriented
#print axioms MyersonSupportAReserve.signed_or_directional
