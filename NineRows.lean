module
public import NineZero
namespace MyersonSupportNineRows
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportLaminarRound MyersonSupportProjectedNetwork
variable {n : ℕ}

public theorem mass_counts (v : ix n → ℤ) (hv : ∀ j,0≤v j ∧ v j≤2) :
    (∑ j,mass (v j))=2*cnt v 1+cnt v 2 ∧ (∑ j,v j)=cnt v 1+2*cnt v 2 := by
  constructor
  · unfold cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h : v j=0 ∨ v j=1 ∨ v j=2 := by have :=hv j; omega
    rcases h with e|e|e <;> simp [e,mass,I]
  · unfold cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h : v j=0 ∨ v j=1 ∨ v j=2 := by have :=hv j; omega
    rcases h with e|e|e <;> simp [e,I]

-- Independent row boost with the C cell fully selected and the
-- remaining boosts given first to ones. No cut or rounding premise.
public theorem choose_row (v : ix n → ℤ) (j0 : ix n)
    (hv : ∀ j,0≤v j ∧ v j≤2) :
    ∃ B : ix n → ℤ, (∀ j,0≤B j ∧ B j≤v j) ∧ B j0=v j0 ∧
      (∑ j,B j)=min 4 (∑ j,v j) ∧
      (∑ j,if v j=1 then B j else 0)=
        I (v j0=1)+min (min 4 (∑ j,v j)-v j0) (cnt v 1-I (v j0=1)) := by
  classical
  let a := cnt v 1
  let t := v j0
  let s := ∑ j,v j
  let d := min 4 s-t
  let C1 (j : ix n) := I (j≠j0 ∧ v j=1)
  let C2 (j : ix n) := 2*I (j≠j0 ∧ v j=2)
  have ht := hv j0
  have hs : t≤s := single_le_sum (fun j _=>(hv j).1) (mem_univ j0)
  have hd : 0≤d := by dsimp [d]; omega
  have hC1 : (∑ j,C1 j)=a-I (v j0=1) := by
    have he (j : ix n) : C1 j=I (v j=1)-I (j=j0)*I (v j0=1) := by
      by_cases hj : j=j0
      · subst j; simp [C1,I]
      · simp [C1,I,hj]
    simp_rw [he,sum_sub_distrib,←sum_mul]
    simp [I,a,cnt]
  have hC2 : (∑ j,C2 j)=2*(cnt v 2-I (v j0=2)) := by
    have he (j : ix n) : C2 j=2*(I (v j=2)-I (j=j0)*I (v j0=2)) := by
      by_cases hj : j=j0
      · subst j; simp [C2,I]
      · simp [C2,I,hj]
    simp_rw [he,←mul_sum,sum_sub_distrib,←sum_mul]
    simp [I,cnt]
  have hC1n : 0≤∑ j,C1 j := sum_nonneg (fun j _=>(ind_bounds _).1)
  have hC2n : 0≤∑ j,C2 j := sum_nonneg (fun j _=>mul_nonneg (by norm_num) (ind_bounds _).1)
  have hmass := (mass_counts v hv).2
  have ht' : t=I (v j0=1)+2*I (v j0=2) := by
    have hh : v j0=0 ∨ v j0=1 ∨ v j0=2 := by omega
    rcases hh with e|e|e <;> simp [t,e,I]
  have htotal : d≤(∑ j,C1 j)+∑ j,C2 j := by
    rw [hC1,hC2]
    dsimp [d,s,a] at *
    omega
  let d1 := min d (∑ j,C1 j)
  let d2 := d-d1
  obtain ⟨B1,hB1,_,hs1⟩ := MyersonSupportNested.allocate_int (univ : Finset (ix n)) C1 d1
    (fun j _=>(ind_bounds _).1) (by dsimp [d1]; omega)
  obtain ⟨B2,hB2,_,hs2⟩ := MyersonSupportNested.allocate_int (univ : Finset (ix n)) C2 d2
    (fun j _=>mul_nonneg (by norm_num) (ind_bounds _).1) (by dsimp [d2,d1]; omega)
  let B j := B1 j+B2 j+I (j=j0)*t
  have hcell (j : ix n) : 0≤B j ∧ B j≤v j := by
    have h1 := hB1 j (mem_univ j)
    have h2 := hB2 j (mem_univ j)
    change 0≤B1 j ∧ B1 j≤C1 j at h1
    change 0≤B2 j ∧ B2 j≤C2 j at h2
    have hh : v j=0 ∨ v j=1 ∨ v j=2 := by have :=hv j; omega
    by_cases hj : j=j0
    · subst j
      simp [C1,C2,I] at h1 h2
      simp [B,I,t]
      omega
    · rcases hh with e|e|e <;> simp [C1,C2,I,hj,e] at h1 h2 <;> simp [B,I,hj,e] <;> omega
  have hB0 : B j0=t := by
    have h1 := hB1 j0 (mem_univ j0)
    have h2 := hB2 j0 (mem_univ j0)
    simp [C1,C2,I] at h1 h2
    simp [B,I]
    omega
  have hsum : (∑ j,B j)=min 4 s := by
    simp_rw [B,sum_add_distrib,←sum_mul]
    rw [hs1,hs2]
    simp [I,d2,d]
  have hone (j : ix n) : (if v j=1 then B j else 0)=B1 j+I (j=j0)*I (v j0=1) := by
    have h1 := hB1 j (mem_univ j)
    have h2 := hB2 j (mem_univ j)
    change 0≤B1 j ∧ B1 j≤C1 j at h1
    change 0≤B2 j ∧ B2 j≤C2 j at h2
    by_cases hj : j=j0
    · subst j
      simp [C1,C2,I] at h1 h2
      rw [hB0]
      by_cases hv1 : v j0=1 <;> simp [I,hv1,t] <;> omega
    · by_cases hv1 : v j=1 <;> simp [C1,C2,I,hj,hv1] at h1 h2 <;>
        simp [B,I,hj,hv1] <;> omega
  refine ⟨B,hcell,hB0,hsum,?_⟩
  simp_rw [hone,sum_add_distrib,←sum_mul]
  rw [hs1]
  simp [I,d1,hC1,d,a,s,t]
  omega

theorem row_scalar (a b z t u v : ℤ)
    (hn : 0≤a ∧ 0≤b ∧ 0≤z) (hs : a+b+z=9) (hm : (a+2*b)%3=1)
    (ht : 0≤u ∧ u≤2) (hv : v=I (u=1)) (hva : v≤a)
    (htarget : 3*t=2*a+b+4) (hu : u≤a+2*b) :
    let d := min 4 (a+2*b)
    let e := v+min (d-u) (a-v)
    2*a+b+d≤3*t ∧
    (2*a+b+d)/3+(2*a+e)/3≥3*t-8 ∧
    2*a+b+d=3*t-3*I (a+2*b=1) := by
  let d := min 4 (a+2*b)
  let e := v+min (d-u) (a-v)
  change 2*a+b+d≤3*t ∧ (2*a+b+d)/3+(2*a+e)/3≥3*t-8 ∧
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

-- Full scaled row constraints for n=9 with exact target and the
-- sole potential U deficit, namely a singleton-one line.
public theorem weights (A : ix 9 → ix 9 → ℤ) (R : Finset (ix 9)) (j0 : ix 9)
    (ha : Residues A) (hm : Margins A 1) :
    ∃ F : ix 9 → ix 9 → ℤ,
      (∀ i∈R,∀ j,F i j=0) ∧
      (∀ i,i∉R → ∀ j,mass (A i j)≤F i j ∧ F i j≤mass (A i j)+A i j) ∧
      (∀ i,i∉R → F i j0=3*I (A i j0≠0)) ∧
      (∀ i,i∉R → rr F i≤3*target (A i) 8 4 ∧
        rr F i/3+rc (col A) F i false/3≥3*target (A i) 8 4-8 ∧
        rr F i=3*target (A i) 8 4-3*I ((∑ j,A i j)=1)) := by
  classical
  have hrow (i : ix 9) := choose_row (A i) j0 (ha i)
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
    let t := target (A i) 8 4
    have hn := cnt_sum (A i) (ha i)
    have ha0 := cnt_nn (A i) 1
    have hb0 := cnt_nn (A i) 2
    have hz0 := cnt_nn (A i) 0
    have hs := mass_counts (A i) (ha i)
    have hmod := hm.1 i
    rw [hs.2] at hmod
    have htarget := target_exact (A i) 8 4 (ha i) (by simpa using hm.1 i)
    rw [hs.1] at htarget
    have hU := ha i j0
    have huv : v≤a := single_le_sum (f:=fun j=>I (A i j=1)) (fun j _=>(ind_bounds _).1) (mem_univ j0)
    have hu := single_le_sum (f:=A i) (fun j _=>(ha i j).1) (mem_univ j0)
    rw [hs.2] at hu
    have h := row_scalar a b z t u v ⟨ha0,hb0,hz0⟩ (by dsimp [a,b,z]; omega)
      hmod hU rfl huv (by dsimp [a,b,t]; omega) hu
    have hrr : rr F i=2*a+b+min 4 (a+2*b) := by
      unfold rr
      simp_rw [F,hi,ite_false,sum_add_distrib,hs.1,hsum i,hs.2]
      rfl
    have hrc : rc (col A) F i false=2*a+(v+min (min 4 (a+2*b)-u) (a-v)) := by
      unfold rc
      have he (j : ix 9) : (if col A i j=false then F i j else 0)=2*I (A i j=1)+(if A i j=1 then B i j else 0) := by
        have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
        have hB' := hB i j
        rcases hh with e|e|e <;> simp [col,F,hi,e,mass,I] at * <;> omega
      simp_rw [he,sum_add_distrib,←mul_sum,hone i,hs.2]
      rfl
    rw [hrr,hrc,hs.2]
    exact h

end MyersonSupportNineRows
#print axioms MyersonSupportNineRows.choose_row
#print axioms MyersonSupportNineRows.row_scalar
#print axioms MyersonSupportNineRows.weights
