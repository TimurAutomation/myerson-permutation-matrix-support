module
public import BackwardSingletonActual
public import NoSurplusPlan
namespace MyersonSupportBackwardRowPlan
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan
variable {n : ℕ}

-- One local positive preparation contract for BOTH remaining classes.
-- All variables refer to the actual row, not to an arbitrary feasible profile.
public structure Plan (F T a b z f N e x y t d l L : ℤ) : Prop where
  caps : 0≤x ∧ x≤MyersonSupportNoSurplusPlan.ccap T e ∧ 0≤y ∧ y≤a ∧ 0≤t ∧ t≤2*b ∧ 0≤l ∧ l≤d ∧ 0≤L ∧ L≤2*a+b+T
  balance : F+x+y+t+d-L=4
  trim : L=max 0 (F-4) ∧ (F>4 → x=0 ∧ y=0 ∧ t=0 ∧ d=0)
  trimCharge : L≤e
  twoSlot : t>0 → d=0 ∧ t≤2 ∧ a≤2 ∧ N-1≤a+b ∧ t≤e+I (f=1)
  activeOne : d>0 → y≤1
  free : 0<y → e=0 → z=2 ∧ y=1 ∧ b=0 ∧ N-a-b≤1
  dense : z=0 → d=0 ∧ 2≤F+y
  onehole : z=1 → F+T>0 → d=0
  gate : 2≤z → z≤3 → d>0 → l=d ∨ 1≤F+y
  mandatory : l>0 → f=1 ∧ F=0 ∧ T=0 ∧ z≤3 ∧ y=0 ∧ l=d
  mandatoryExact : f=1 → F+T=0 → z≤3 → l=d
  activeC : f≥4 → d>0 → F+T<f
  residual : F+T+a+b≠1 → d≤a+2*b-y
  smallC : f=1 → x=2*T ∧ L=0 ∧ F+2*T≤e ∧ (t>0 → F+T=1)

set_option maxHeartbeats 800000 in
public theorem one_column (F T a b z N e : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b ∧ 0≤z)
    (hc : F+T≤1) (ho : a+b≤N)
    (hcount : F+T+a+b+z=1+N) (hnmod : (1+N)%3=0)
    (hmargin : (F+2*T+a+2*b)%3=1)
    (hN : 5≤N) (he : e=charge F T b z-1)
    (he0 : 0≤e) (heDense : z=0 → 1≤e) :
    ∃ x y t d l L,Plan F T a b z 1 N e x y t d l L := by
  have hw := k_w z hn.2.2.2.2
  have heq : e=F+min (b+w z) (2*T+1)-1 := he
  have heF : F+2*T≤e := by
    by_cases hz:z=0
    · have h0 : w z=0 := by rw [hz]; decide
      rw [h0] at heq
      have hb : (T+b)%3=1 := by omega
      omega
    · have hw1 := hw.2.2.2.2 (by omega)
      by_cases hz1:z=1
      · have h0 : w z=2 := by rw [hz1]; decide
        rw [h0] at heq
        have hb : (T+b)%3=2 := by omega
        omega
      · by_cases hz2:z=2
        · have h0 : w z=1 := by rw [hz2]; decide
          rw [h0] at heq
          have hb : (T+b)%3=0 := by omega
          omega
        · have hw2 : 2≤w z := by
            by_cases hz3:z=3
            · rw [hz3]; decide
            · omega
          by_cases hz4:z=4
          · have hb : (T+b)%3=2 := by omega
            omega
          · by_cases hz3:z=3
            · have hw3 : w z=3 := by rw [hz3]; decide
              omega
            · omega
  let x := 2*T
  let y := if F+T>0 ∧ z≤1 then min (4-F-x) a else if T=1 ∧ (z=2 ∨ z=3) then 1 else 0
  let t := if F+T>0 ∧ z≤1 then 4-F-x-y else 0
  let d := 4-F-x-y-t
  let l := if F+T=0 ∧ z≤3 then d else 0
  have hcase : (F=0 ∧ T=0) ∨ (F=1 ∧ T=0) ∨ (F=0 ∧ T=1) := by omega
  have hcap : x≤MyersonSupportNoSurplusPlan.ccap T e := by
    by_cases ht:T=0
    · simp [x,ht,MyersonSupportNoSurplusPlan.ccap]
    · have he2 : 2≤e := by omega
      rw [MyersonSupportNoSurplusPlan.ccap_ge T e he2]
  have hfullcap : F+T+a+b≠1 → 4≤F+2*T+a+2*b := by omega
  refine ⟨x,y,t,d,l,0,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · have hc' : 0≤x := by dsimp [x]; omega
    refine ⟨hc',hcap,?_,?_,?_,?_,?_,?_,by omega,by omega⟩ <;>
      dsimp [y,t,d,l,x] <;> split <;> (try split) <;> omega
  · dsimp [d]; omega
  · dsimp [x,y,t,d]; omega
  · exact he0
  · intro ht
    dsimp [t,y,x] at ht
    split at ht
    · rename_i h
      have hz : z=0 ∨ z=1 := by omega
      have ha : (F+a)%3=(z-1)%3 := by omega
      have ht' : t=4-F-2*T-min (4-F-2*T) a := by simp [t,y,x,h]
      have hd' : d=0 := by simp [d,ht',y,x,h] <;> omega
      simp only [I,if_true]
      refine ⟨hd',?_,?_,?_,?_⟩ <;> omega
    · omega
  · intro hd
    by_cases h:F+T>0 ∧ z≤1
    · simp [d,t,y,h] at hd
    · simp [y,h]; split <;> omega
  · intro hy he
    have hc0 : F+T=0 := by omega
    simp [y,show ¬(F+T>0 ∧ z≤1) by omega,show T≠1 by omega] at hy
  · intro hz
    have hc0 : F+T>0 := by omega
    have h : F+T>0 ∧ z≤1 := ⟨hc0,by omega⟩
    have ha : (F+a)%3=2 := by omega
    simp [d,t,y,x,h]
    omega
  · intro hz h
    simp [d,t,y,show F+T>0 ∧ z≤1 from ⟨h,by omega⟩]
  · intro hz hz3 hd
    by_cases h:F+T=0
    · left; simp [l,h,hz3]
    · right
      have h' : ¬(F+T>0 ∧ z≤1) := by omega
      simp [y,h',show z=2 ∨ z=3 by omega]
      omega
  · intro hl
    have h : F+T=0 ∧ z≤3 := by unfold l at hl; split at hl <;> omega
    have h' : ¬(F+T>0 ∧ z≤1) := by omega
    simp [l,h,y,h',show T≠1 by omega]
    omega
  · intro _ h h3
    simp [l,h,h3]
  · omega
  · intro hn'
    have hfull := hfullcap hn'
    by_cases h:F+T>0 ∧ z≤1
    · have hd : d=0 := by simp [d,t,y,x,h]
      rw [hd]; simp [y,x,h]; omega
    · simp [d,t,y,x,h] <;> omega
  · intro _
    refine ⟨rfl,rfl,heF,?_⟩
    intro ht
    by_cases h : F+T>0 ∧ z≤1
    · omega
    · simp [t,h] at ht

-- A common arithmetic row-floor condition, including both mandatory
-- and optional rows. Trims and two-capacity cannot be ignored.
public theorem row_floor (F T a b z f N e x y t d l L P v : ℤ)
    (hp : Plan F T a b z f N e x y t d l L)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b ∧ 0≤z)
    (hmod : (F+a)%3=(z-1)%3)
    (ht : 3*v=2*(F+a)+T+b+4)
    (hP : 3*(P-v)=T+b+2*z+2)
    (one : ℤ) (hone : one≥2*(F+a)+F+y-L)
    (honeTrim : F>4 → one≥3*v-(T+b))
    (honehole0 : z=1 → F+T=0 → l=d) :
    let total := 3*v-d
    (total+l)/3+one/3≥3*v-P := by
  dsimp
  have hc := hp.caps
  have hbal := hp.balance
  obtain ⟨hL,htrim⟩ := hp.trim
  by_cases hF:F>4
  · have hz := htrim hF
    have hh := honeTrim hF
    omega
  · have hL0 : L=0 := by omega
    by_cases hz:z=0
    · have hh := hp.dense hz
      omega
    · by_cases h1:z=1
      · by_cases hFT:0<F+T
        · have hd := hp.onehole h1 hFT
          omega
        · have hft : F=0 ∧ T=0 := by omega
          have hl := honehole0 h1 (by omega)
          omega
      · by_cases hz3:z≤3
        · by_cases hd:d=0
          · omega
          · have hg := hp.gate (by omega) hz3 (by omega)
            omega
        · omega

end MyersonSupportBackwardRowPlan
#print axioms MyersonSupportBackwardRowPlan.one_column
#print axioms MyersonSupportBackwardRowPlan.row_floor
