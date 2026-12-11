module
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Lean.Elab.Tactic.Omega

namespace MyersonSupportMandatorySmall
open Finset BigOperators
-- Exact local lower bound for each column. The six counts cover both
-- the deficient row set and its complement; p is the fixed two-boost
-- slot, s a special reserve. This is the relaxation in cycle35.
@[expose] public def Admitted (h r q : ℤ) (x y z xx yy zz p s : ℤ) : Prop :=
  0≤x ∧ 0≤y ∧ 0≤z ∧ 0≤xx ∧ 0≤yy ∧ 0≤zz ∧
  x+y+z=q ∧ xx+yy+zz=r-q ∧
  (h+x+xx+2*(y+yy))%3=1 ∧
  (p=0 ∨ (p=1 ∧ 1≤yy)) ∧
  (s=0 ∨ (s=1 ∧ p=0 ∧ (z+zz=2 ∨ z+zz=3)))

@[expose] public def cost (x y z zz p s : ℤ) : ℤ :=
  min 5 (x+min (2*y) ((if s=1 then 2*(z+zz)+2-6 else if z+zz=0 then 2 else 4)-2*p))

-- The affine certificate is aggregated over the actual columns; the
-- bounds on hole and slot totals and ones>=holes are global.
theorem aggregate {ι : Type*} [Fintype ι] (g x z p s : ι → ℤ)
    (d c A B C E q a b sm N : ℤ)
    (hd : 0<d) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hE : 0≤E)
    (hN : (Fintype.card ι:ℤ)=N)
    (hz : (∑ j,z j)≤2*q) (hp : (∑ j,p j)≤a+b)
    (hs : (∑ j,s j)≤sm) (hx : (∑ j,z j)≤∑ j,x j)
    (hl : ∀ j,d*g j≥c-A*z j-B*p j-C*s j+E*(x j-z j))
    (ht : d*(4*q)≤N*c-2*q*A-(a+b)*B-sm*C) :
    4*q≤∑ j,g j := by
  have hh := sum_le_sum (s:=univ) (fun j (_:j∈univ)=>hl j)
  simp_rw [sum_add_distrib,sum_sub_distrib,←mul_sum] at hh
  simp only [sum_const,card_univ,nsmul_eq_mul,hN] at hh
  have h1 := mul_le_mul_of_nonneg_left hz hA
  have h2 := mul_le_mul_of_nonneg_left hp hB
  have h3 := mul_le_mul_of_nonneg_left hs hC
  have h4 := mul_le_mul_of_nonneg_left hx hE
  rw [sum_sub_distrib,mul_sub] at hh
  have hb : d*(4*q)≤d*(∑ j,g j) := by
    linarith
  exact le_of_mul_le_mul_left hb hd

theorem local_1 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 6 6 4 x y z xx yy zz p s) :
    2*cost x y z zz p s≥4-0*z-3*p-3*s+1*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_2 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 6 6 5 x y z xx yy zz p s) :
    2*cost x y z zz p s≥5-0*z-3*p-3*s+1*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_3 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 6 9 6 x y z xx yy zz p s) :
    3*cost x y z zz p s≥6-0*z-6*p-6*s+1*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_4 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 7 5 4 x y z xx yy zz p s) :
    2*cost x y z zz p s≥4-0*z-3*p-3*s+1*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_5 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 7 5 3 x y z xx yy zz p s) :
    3*cost x y z zz p s≥6-1*z-6*p-6*s+1*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_6 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 7 8 6 x y z xx yy zz p s) :
    3*cost x y z zz p s≥6-0*z-6*p-6*s+1*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_7 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 7 8 5 x y z xx yy zz p s) :
    5*cost x y z zz p s≥10-0*z-10*p-10*s+2*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_8 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 7 8 6 x y z xx yy zz p s) (hs : s=0) :
    3*cost x y z zz p s≥6-0*z-6*p-0*s+1*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_9 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 8 4 1 x y z xx yy zz p s) :
    1*cost x y z zz p s≥1-1*z-1*p-0*s+0*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_10 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 8 7 5 x y z xx yy zz p s) :
    2*cost x y z zz p s≥4-0*z-4*p-2*s+1*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_11 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 8 10 6 x y z xx yy zz p s) :
    3*cost x y z zz p s≥6-0*z-6*p-6*s+1*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_12 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 9 3 1 x y z xx yy zz p s) :
    1*cost x y z zz p s≥1-1*z-0*p-0*s+0*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

theorem local_13 (x y z xx yy zz p s : ℤ)
    (ha : Admitted 9 9 6 x y z xx yy zz p s) :
    3*cost x y z zz p s≥6-0*z-6*p-6*s+1*(x-z) := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hsp⟩ := ha
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hsp with hsp|⟨hsp,hp0,hz0⟩ <;>
    simp only [hp,hsp] at * <;> split <;> omega

end MyersonSupportMandatorySmall
#print axioms MyersonSupportMandatorySmall.aggregate
#print axioms MyersonSupportMandatorySmall.local_1
#print axioms MyersonSupportMandatorySmall.local_2
#print axioms MyersonSupportMandatorySmall.local_3
#print axioms MyersonSupportMandatorySmall.local_4
#print axioms MyersonSupportMandatorySmall.local_5
#print axioms MyersonSupportMandatorySmall.local_6
#print axioms MyersonSupportMandatorySmall.local_7
#print axioms MyersonSupportMandatorySmall.local_8
#print axioms MyersonSupportMandatorySmall.local_9
#print axioms MyersonSupportMandatorySmall.local_10
#print axioms MyersonSupportMandatorySmall.local_11
#print axioms MyersonSupportMandatorySmall.local_12
#print axioms MyersonSupportMandatorySmall.local_13

namespace MyersonSupportMandatorySmall
open Finset BigOperators
-- All thirteen affine certificates imply the required integral cut bound.

public theorem case_1 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=11)
    (hz : (∑ j,z j)≤8) (hp : (∑ j,p j)≤1)
    (hs : (∑ j,s j)≤1) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 6 6 4 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    16≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    2 4 0 3 3 1 4 1 0 1 11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_1 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_2 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=11)
    (hz : (∑ j,z j)≤10) (hp : (∑ j,p j)≤1)
    (hs : (∑ j,s j)≤1) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 6 6 5 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    20≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    2 5 0 3 3 1 5 1 0 1 11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_2 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_3 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=14)
    (hz : (∑ j,z j)≤12) (hp : (∑ j,p j)≤1)
    (hs : (∑ j,s j)≤1) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 6 9 6 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    24≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    3 6 0 6 6 1 6 1 0 1 14
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_3 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_4 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=11)
    (hz : (∑ j,z j)≤8) (hp : (∑ j,p j)≤1)
    (hs : (∑ j,s j)≤2) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 7 5 4 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    16≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    2 4 0 3 3 1 4 0 1 2 11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_4 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_5 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=11)
    (hz : (∑ j,z j)≤6) (hp : (∑ j,p j)≤2)
    (hs : (∑ j,s j)≤2) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 7 5 3 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    12≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    3 6 1 6 6 1 3 2 0 2 11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_5 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_6 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=14)
    (hz : (∑ j,z j)≤12) (hp : (∑ j,p j)≤1)
    (hs : (∑ j,s j)≤1) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 7 8 6 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    24≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    3 6 0 6 6 1 6 0 1 1 14
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_6 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_7 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=14)
    (hz : (∑ j,z j)≤10) (hp : (∑ j,p j)≤2)
    (hs : (∑ j,s j)≤1) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 7 8 5 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    20≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    5 10 0 10 10 2 5 2 0 1 14
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_7 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_8 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=14)
    (hz : (∑ j,z j)≤12) (hp : (∑ j,p j)≤2)
    (hs : (∑ j,s j)≤0) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 7 8 6 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j))
    (hs0 : ∀ j,s j=0) :
    24≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    3 6 0 6 0 1 6 2 0 0 14
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_8 _ _ _ _ _ _ _ _ (ha j) (hs0 j)) (by decide)

public theorem case_9 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=11)
    (hz : (∑ j,z j)≤2) (hp : (∑ j,p j)≤3)
    (hs : (∑ j,s j)≤3) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 8 4 1 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    4≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    1 1 1 1 0 0 1 3 0 3 11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_9 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_10 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=14)
    (hz : (∑ j,z j)≤10) (hp : (∑ j,p j)≤2)
    (hs : (∑ j,s j)≤1) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 8 7 5 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    20≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    2 4 0 4 2 1 5 1 1 1 14
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_10 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_11 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=17)
    (hz : (∑ j,z j)≤12) (hp : (∑ j,p j)≤3)
    (hs : (∑ j,s j)≤1) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 8 10 6 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    24≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    3 6 0 6 6 1 6 3 0 1 17
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_11 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_12 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=11)
    (hz : (∑ j,z j)≤2) (hp : (∑ j,p j)≤2)
    (hs : (∑ j,s j)≤4) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 9 3 1 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    4≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    1 1 1 0 0 0 1 0 2 4 11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_12 _ _ _ _ _ _ _ _ (ha j)) (by decide)

public theorem case_13 {ι : Type*} [Fintype ι] (x y z xx yy zz p s : ι → ℤ)
    (hN : (Fintype.card ι:ℤ)=17)
    (hz : (∑ j,z j)≤12) (hp : (∑ j,p j)≤3)
    (hs : (∑ j,s j)≤1) (hx : (∑ j,z j)≤∑ j,x j)
    (ha : ∀ j,Admitted 9 9 6 (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j)) :
    24≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  exact aggregate (fun j=>cost (x j) (y j) (z j) (zz j) (p j) (s j)) x z p s
    3 6 0 6 6 1 6 2 1 1 17
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN hz hp hs hx (fun j=>local_13 _ _ _ _ _ _ _ _ (ha j)) (by decide)

end MyersonSupportMandatorySmall
#print axioms MyersonSupportMandatorySmall.case_1
#print axioms MyersonSupportMandatorySmall.case_2
#print axioms MyersonSupportMandatorySmall.case_3
#print axioms MyersonSupportMandatorySmall.case_4
#print axioms MyersonSupportMandatorySmall.case_5
#print axioms MyersonSupportMandatorySmall.case_6
#print axioms MyersonSupportMandatorySmall.case_7
#print axioms MyersonSupportMandatorySmall.case_8
#print axioms MyersonSupportMandatorySmall.case_9
#print axioms MyersonSupportMandatorySmall.case_10
#print axioms MyersonSupportMandatorySmall.case_11
#print axioms MyersonSupportMandatorySmall.case_12
#print axioms MyersonSupportMandatorySmall.case_13
