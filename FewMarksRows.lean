module
public import NineRows
namespace MyersonSupportFewMarks
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportLaminarRound MyersonSupportProjectedNetwork MyersonSupportNineRows
variable {n : ℕ}

theorem row_scalar_all (m a b z t u v : ℤ)
    (hm3 : 3≤m)
    (hn : 0≤a ∧ 0≤b ∧ 0≤z) (hs : a+b+z=3*m) (hm : (a+2*b)%3=1)
    (ht : 0≤u ∧ u≤2) (hv : v=I (u=1)) (hva : v≤a)
    (htarget : 3*t=2*a+b+4) (hu : u≤a+2*b) :
    let d := min 4 (a+2*b)
    let e := v+min (d-u) (a-v)
    2*a+b+d≤3*t ∧
    (2*a+b+d)/3+(2*a+e)/3≥3*t-(2*m+2) ∧
    2*a+b+d=3*t-3*I (a+2*b=1) := by
  let d := min 4 (a+2*b)
  let e := v+min (d-u) (a-v)
  change 2*a+b+d≤3*t ∧ (2*a+b+d)/3+(2*a+e)/3≥3*t-(2*m+2) ∧
    2*a+b+d=3*t-3*I (a+2*b=1)
  have hcases : a+2*b=1 ∨ 4≤a+2*b := by omega
  have hvb := ind_bounds (u=1)
  have hv' : 0≤v ∧ v≤1 := by omega
  rcases hcases with h1|h4
  · have hd : d=1 := by simp [d,h1]
    have hi : I (a+2*b=1)=1 := by simp [I,h1]
    have he : 0≤e := by dsimp [e]; omega
    omega
  · have hd : d=4 := min_eq_left h4
    have hi : I (a+2*b=1)=0 := by simp [I,show a+2*b≠1 by omega]
    have he : 0≤e := by dsimp [e]; omega
    have he2 : z=0 → 2≤e := by
      intro hz
      have ha2 : 2≤a := by omega
      dsimp [e]
      omega
    omega

-- Full scaled row constraints in arbitrary dimension n=3m with exact target and the
-- sole potential U deficit, namely a singleton-one line.
public theorem weights_all (A : ix n → ix n → ℤ) (R : Finset (ix n)) (j0 : ix n) (m : ℕ)
    (hnm : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m)
    (ha : Residues A) (hm : Margins A 1) :
    ∃ F : ix n → ix n → ℤ,
      (∀ i∈R,∀ j,F i j=0) ∧
      (∀ i,i∉R → ∀ j,mass (A i j)≤F i j ∧ F i j≤mass (A i j)+A i j) ∧
      (∀ i,i∉R → F i j0=3*I (A i j0≠0)) ∧
      (∀ i,i∉R → rr F i≤3*target (A i) (2*m+2) (2*m-2) ∧
        rr F i/3+rc (col A) F i false/3≥3*target (A i) (2*m+2) (2*m-2)-(2*(m:ℤ)+2) ∧
        rr F i=3*target (A i) (2*m+2) (2*m-2)-3*I ((∑ j,A i j)=1)) := by
  classical
  have hPQ : ((2*m+2:ℕ):ℤ)-((2*m-2:ℕ):ℤ)=4 := by
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    omega
  have hmodPQ : (((2*m+2:ℕ):ℤ)-((2*m-2:ℕ):ℤ))%3=1 := by omega
  have hrow (i : ix n) := choose_row (A i) j0 (ha i)
  choose B hB hC hsum hone using hrow
  let F i j := if i∈R then 0 else mass (A i j)+B i j
  refine ⟨F,fun i hi j=>by simp [F,hi],?_,?_,?_⟩
  · intro i hi j
    have hh := hB i j
    simp [F,hi]
    omega
  · intro i hi
    have hh : A i j0=0 ∨ A i j0=1 ∨ A i j0=2 := by have :=ha i j0; omega
    rcases hh with e|e|e <;> simp [F,hi,hC i,e,I,mass]
  · intro i hi
    let a := cnt (A i) 1
    let b := cnt (A i) 2
    let z := cnt (A i) 0
    let u := A i j0
    let v := I (u=1)
    let t := target (A i) (2*m+2) (2*m-2)
    have hn := cnt_sum (A i) (ha i)
    have ha0 := cnt_nn (A i) 1
    have hb0 := cnt_nn (A i) 2
    have hz0 := cnt_nn (A i) 0
    have hs := mass_counts (A i) (ha i)
    have hmod := hm.1 i
    rw [hs.2] at hmod
    have htarget := target_exact (A i) (2*m+2) (2*m-2) (ha i) ((hm.1 i).trans hmodPQ.symm)
    rw [hs.1,add_sub_assoc,hPQ] at htarget
    have hU := ha i j0
    have huv : v≤a := single_le_sum (f:=fun j=>I (A i j=1)) (fun j _=>(ind_bounds _).1) (mem_univ j0)
    have hu := single_le_sum (f:=A i) (fun j _=>(ha i j).1) (mem_univ j0)
    rw [hs.2] at hu
    have h := row_scalar_all (m:ℤ) a b z t u v (by omega) ⟨ha0,hb0,hz0⟩ (by dsimp [a,b,z]; omega)
      hmod hU rfl huv (by dsimp [a,b,t]; omega) hu
    have hrr : rr F i=2*a+b+min 4 (a+2*b) := by
      unfold rr
      simp_rw [F,hi,ite_false,sum_add_distrib,hs.1,hsum i,hs.2]
      rfl
    have hrc : rc (col A) F i false=2*a+(v+min (min 4 (a+2*b)-u) (a-v)) := by
      unfold rc
      have he (j : ix n) : (if col A i j=false then F i j else 0)=2*I (A i j=1)+(if A i j=1 then B i j else 0) := by
        have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
        have hB' := hB i j
        rcases hh with e|e|e <;> simp [col,F,hi,e,mass,I] at * <;> omega
      simp_rw [he,sum_add_distrib,←mul_sum,hone i,hs.2]
      rfl
    rw [hrr,hrc,hs.2]
    exact h

end MyersonSupportFewMarks
#print axioms MyersonSupportFewMarks.row_scalar_all
#print axioms MyersonSupportFewMarks.weights_all
