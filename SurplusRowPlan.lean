module
public import SurplusRecovery
namespace MyersonSupportSurplusRowPlan
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly
variable {n : ℕ}

-- All count-level quantities are exact for the actual row.
-- F: ones in C; T: twos in C; a,b: outside ones/twos.
@[expose] public def trimCap (F T a b : ℤ) := min (max 0 (F-4)) (2*a+b+T)
@[expose] public def repair (F T a b : ℤ) := max 0 (F-4-2*a-b-T)/3
@[expose] public def denseOne (F a : ℤ) := min (4-F) a
@[expose] public def denseTwo (F a : ℤ) := 4-F-denseOne F a
@[expose] public def charge (F T b z : ℤ) := F+min (b+w z) (2*T+1)

public theorem repair_exact (F T a b z f N : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b ∧ 0≤z)
    (hf : F+T≤f) (ho : a+b≤N)
    (hcount : F+T+a+b+z=f+N) (hnmod : (f+N)%3=0)
    (hm : (F+2*T+a+2*b)%3=1) :
    0≤trimCap F T a b ∧ trimCap F T a b≤2*a+b+T ∧
    0≤repair F T a b ∧
    trimCap F T a b+3*repair F T a b=max 0 (F-4) ∧
    (0<repair F T a b → F≥7 ∧ f≥7 ∧ a+b≤f-7 ∧ trimCap F T a b=2*a+b+T) := by
  have hm' : (F-4-2*a-b-T)%3=0 := by omega
  unfold trimCap repair
  omega

public theorem surplus_admission (F T a b z f h N : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b ∧ 0≤z)
    (hf : F+T≤f) (ho : a+b≤N) (hcount : F+T+a+b+z=f+N)
    (hh : N≥f+3) (hm : (F+2*T+a+2*b)%3=1)
    (hnmod : (f+N)%3=0) (hV : F>4+2*a+b+T)
    (hbudget : charge F T b z-1≤h-2*f-3) :
    0<repair F T a b ∧ 7≤f ∧ 2*f+10≤h ∧ z>0 ∧ a+b≤f-7 := by
  have hx := repair_exact F T a b z f N hn hf ho hcount hnmod hm
  have hv : 0<repair F T a b := by
    have hm' : (F-4-2*a-b-T)%3=0 := by omega
    unfold repair
    omega
  have hz : 0<z := by have := hx.2.2.2.2 hv; omega
  have hw := (k_w z hn.2.2.2.2).2.2.2.2 hz
  have hc : F≤charge F T b z-1 := by unfold charge; omega
  have he := hx.2.2.2.2 hv
  omega

-- Sparse rows need no C-two preboost. Dense rows use exactly four
-- units; the only positive residual two demand is two units at one
-- outside cell, with at most two forbidden outside columns.
public theorem dense_plan (F T a b f N : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b)
    (hf : F+T=f) (hf7 : 7≤f) (ho : a+b=N) (hN : 5≤N)
    (hm : (F+2*T+a+2*b)%3=1) (hnmod : (f+N)%3=0)
    (hF : F≤4) :
    0≤denseOne F a ∧ denseOne F a≤a ∧
    2≤F+denseOne F a ∧ F+denseOne F a≤4 ∧
    (denseTwo F a=0 ∨ denseTwo F a=2) ∧
    (denseTwo F a=2 → a≤2 ∧ 3≤b ∧ 2≤charge F T b 0-1) := by
  have hm1 : (F+a)%3=2 := by omega
  have hw : w 0=0 := by decide
  unfold denseTwo denseOne charge
  rw [hw]
  omega

public theorem row_budget (a b z F P t v total one d l : ℤ)
    (hn : 0≤a ∧ 0≤b ∧ 0≤z ∧ 0≤F ∧ F≤a)
    (ha : a%3=(z-1)%3) (ht : 3*t=2*a+b+4)
    (hp : 3*(P-t)=b+2*z+2)
    (hv : 0≤v)
    (hrow : total+d=3*(t+v))
    (hcase :
      (F≤4 ∧ z>0 ∧ v=0 ∧ total=2*a+b+F ∧ one=2*a+F ∧ d=4-F ∧ l=(if z≤3 then d else 0)) ∨
      (F≤4 ∧ z=0 ∧ v=0 ∧ total=3*t ∧ d=0 ∧ l=0 ∧ one≥2*a+2) ∨
      (F>4 ∧ v=0 ∧ total=3*t ∧ d=0 ∧ l=0 ∧ total-one≤b) ∨
      (F>4 ∧ 0<v ∧ total=3*F ∧ one=3*F ∧ d=0 ∧ l=0 ∧ F≤P)) :
    (total+l)/3+one/3≥3*t+3*v-P := by
  rcases hcase with ⟨hF,hz,hv0,hT,hO,hd,hl⟩|⟨hF,hz,hv0,hT,hd,hl,hO⟩|⟨hF,hv0,hT,hd,hl,ho⟩|⟨hF,hv1,hT,hO,hd,hl,hFp⟩
  · by_cases hz3:z≤3
    · simp [hz3] at hl
      omega
    · simp [hz3] at hl
      by_cases hz4:z=4
      · have ham : a%3=0 := by omega
        omega
      · omega
  · omega
  · omega
  · omega

public theorem line_counts (v : ix n → ℤ) (m : ℕ) (hn : (n:ℤ)=3*(m:ℤ)) (hm2 : 2≤m)
    (ha : ∀ j,0≤v j ∧ v j≤2) (hm : (∑ j,v j)%3=1) :
    let a := cnt v 1
    let b := cnt v 2
    let z := cnt v 0
    let t := target v (2*m+2) (2*m-2)
    0≤a ∧ 0≤b ∧ 0≤z ∧ a+b+z=n ∧ b%3=(z+1)%3 ∧ a%3=(z-1)%3 ∧
      3*t=2*a+b+4 ∧ 3*((2*(m:ℤ)+2)-t)=b+2*z+2 := by
  dsimp
  have hcnt := cnt_sum v ha
  have hmass : (∑ j,mass (v j))=2*cnt v 1+cnt v 2 := by
    unfold cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h : v j=0 ∨ v j=1 ∨ v j=2 := by have :=ha j; omega
    rcases h with e|e|e <;> norm_num [mass,I,e]
  have hsum : (∑ j,v j)=cnt v 1+2*cnt v 2 := by
    unfold cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h : v j=0 ∨ v j=1 ∨ v j=2 := by have :=ha j; omega
    rcases h with e|e|e <;> norm_num [I,e]
  have hd : ((2*m+2:ℕ):ℤ)-((2*m-2:ℕ):ℤ)=4 := by
    rw [Nat.cast_sub (by omega : 2≤2*m)]; push_cast; ring
  have ht := target_exact v (2*m+2) (2*m-2) ha (by rw [hd]; exact hm)
  rw [hmass,add_sub_assoc,hd] at ht
  exact ⟨cnt_nn _ _,cnt_nn _ _,cnt_nn _ _,by omega,by omega,by omega,by omega,by omega⟩


end MyersonSupportSurplusRowPlan
#print axioms MyersonSupportSurplusRowPlan.repair_exact
#print axioms MyersonSupportSurplusRowPlan.surplus_admission
#print axioms MyersonSupportSurplusRowPlan.dense_plan
#print axioms MyersonSupportSurplusRowPlan.row_budget
