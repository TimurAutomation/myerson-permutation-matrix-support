module
public import SmallFrontier

namespace MyersonSupportSmallDirectional
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportModOne MyersonSupportAReserve
variable {n : ℕ}

-- Small Forward frontier: the only omitted row accounts for the complete
-- remaining budget; all unmarked columns contain at most one zero.
public theorem tight_forward_resource (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (ha : Residues A) (hw : WeakA A r c) (hF : Forward A r c)
    (hf : cnt c 2=1) (hh : repeatCount A r c≤4) :
    cnt r 0=1 ∧ MyersonSupportReserveCut.E A r c≤repeatCount A r c-3 ∧
      ∀ j,c j=0 → cz A j≤1 := by
  classical
  have hr := hw.1
  have hc := hw.2.1
  have he := hw.2.2.1
  have he0 := cnt_nn r 0
  have hq : cnt c 1=0 := by
    unfold cnt
    apply sum_eq_zero
    intro j _
    rcases hc j with e|e <;> simp [I,e]
  have hc' : ∀ j,0≤c j ∧ c j≤2 := fun j=>by rcases hc j with e|e <;> omega
  have hc0 : cnt c 0+cnt c 2=(n:ℤ) := by have := cnt_sum c hc'; omega
  have hK0 : 0≤OutsideReserve A c := sum_nonneg (fun j _=>mul_nonneg (ind_bounds _).1 (k_w _ (cz_nn A j)).1)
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
  have hb := defect_count_bound A r c ha hc
  have hcharge := forward_charge A r c ha hr hc
  unfold Forward at hF
  have hbudget : MyersonSupportReserveCut.E A r c+OutsideReserve A c≤repeatCount A r c+2*cnt r 0-5 := by omega
  have he1 : cnt r 0=1 := by omega
  refine ⟨he1,by omega,?_⟩
  intro j hj
  have hjle : I (c j=0)*(3*k (cz A j))≤OutsideReserve A c :=
    single_le_sum (f:=fun j=>I (c j=0)*(3*k (cz A j))) (fun j _=>mul_nonneg (ind_bounds _).1 (k_w _ (cz_nn A j)).1) (mem_univ j)
  simp [I,hj] at hjle
  have hk := (k_w _ (cz_nn A j)).2.1
  omega

end MyersonSupportSmallDirectional
#print axioms MyersonSupportSmallDirectional.tight_forward_resource
