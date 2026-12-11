module
public import SurplusRowPlan
namespace MyersonSupportNoSurplusPlan
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusRowPlan
variable {n : ℕ}

-- Extra C-two boost capacity, per-cell cost at most the actual excess.
@[expose] public def ccap (T e : ℤ) := if e=0 then 0 else if e=1 then T else 2*T

-- A row plan, with all C-one boosts already included in F.
-- x C-two boost; y fixed O-one boost; t fixed O-two boost; d residual.
-- d=0 for dense, C-full and one-hole rows; no mandatory arcs.
public structure Plan (F T a b z f N e x y t d : ℤ) : Prop where
  caps : 0≤x ∧ x≤ccap T e ∧ 0≤y ∧ y≤a ∧ 0≤t ∧ t≤2*b ∧ 0≤d
  balance : F+x+y+t+d=4
  inactive : z≤1 ∨ F+T=f → d=0
  dense : z=0 → 2≤F+y
  ones : 0<d → (z=2 ∨ z=3) → 1≤F+y
  twos : t>0 → d=0 ∧ t≤2 ∧ a≤2 ∧ t≤e ∧ a+b=N
  residual : F+T+a+b≠1 → d≤a+2*b-y
  free : 0<y → e=0 → z=2 ∧ y=1 ∧ b=0 ∧ N-a-b≤1
  activeOne : 0<d → y≤1

public theorem full_zero_charge (b z : ℤ) (hb : 0≤b) (hz : 0<z) (hm : b%3=z%3) :
    3≤b+w z := by
  have hw := k_w z (by omega)
  by_contra! h
  have hz4 : z≤4 := by omega
  have hzcase : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  rcases hzcase with he|he|he|he <;> subst z <;> norm_num [w,k] at h hm <;> omega

public theorem ccap_nn (T e : ℤ) (hT : 0≤T) : 0≤ccap T e := by
  unfold ccap
  split <;> (try split) <;> omega
public theorem ccap_ge (T e : ℤ) (he : 2≤e) : ccap T e=2*T := by
  simp [ccap,show e≠0 by omega,show e≠1 by omega]

theorem dense_branch (F T a b f N e : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b) (hf4 : 4≤f) (hN : f+3≤N)
    (hF : F≤4) (hct : F+T=f) (ho : a+b=N) (hm : (F+a)%3=2)
    (he : e=F+min b (2*T+1)-1) (he1 : 1≤e) :
    ∃ x y t d,Plan F T a b 0 f N e x y t d := by
  have hc := ccap_nn T e hn.2.1
  by_cases h : 4≤F+a
  · exact ⟨0,4-F,0,0,⟨⟨by omega,hc,by omega,by omega,by omega,by omega,by omega⟩,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩⟩
  · have hs : F+a=2 := by omega
    have he2 : 2≤e := by omega
    exact ⟨0,a,2,0,⟨⟨by omega,hc,by omega,by omega,by omega,by omega,by omega⟩,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩⟩

theorem full_branch (F T a b z f N e : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b) (hf : F+T=f) (hf4 : 4≤f)
    (hF : F≤4) (hz : 0<z) (he : F≤e) (he2 : F=0 → 2≤e) :
    ∃ x y t d,Plan F T a b z f N e x y t d := by
  have hc : 4-F≤ccap T e := by
    by_cases h : 2≤e
    · rw [ccap_ge T e h]
      omega
    · have h1 : e=1 := by
        by_contra! hne
        have hF0 : F=0 := by omega
        have hbad := he2 hF0
        omega
      simp [ccap,h1]
      omega
  exact ⟨4-F,0,0,0,⟨⟨by omega,hc,by omega,by omega,by omega,by omega,by omega⟩,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩⟩

theorem onehole_branch (F T a b f N e : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b) (hf : F+T=f-1) (hf4 : 4≤f)
    (hN : f+3≤N) (ho : a+b=N) (hF : F≤4)
    (he : e=F+min (b+2) (2*T+1)-1) :
    ∃ x y t d,Plan F T a b 1 f N e x y t d := by
  have hc := ccap_nn T e hn.2.1
  by_cases h : 4-F≤ccap T e
  · exact ⟨4-F,0,0,0,⟨⟨by omega,h,by omega,by omega,by omega,by omega,by omega⟩,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩⟩
  · let x := ccap T e
    have hx : 0≤x ∧ x<4-F := by omega
    by_cases ha : 4-F-x≤a
    · have he1 : 1≤e := by omega
      exact ⟨x,4-F-x,0,0,⟨⟨hx.1,by rfl,by omega,ha,by omega,by omega,by omega⟩,
        by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩⟩
    · have hb : 4≤b := by omega
      have hT0 : T=0 := by
        by_contra! hT'
        have he2 : 2≤e := by omega
        have hx2 : x=2*T := ccap_ge T e he2
        omega
      have he3 : e=F := by omega
      have hx0 : x=0 := by simp [x,ccap,hT0]
      have hF3 : F=3 := by omega
      exact ⟨0,0,1,0,⟨⟨by omega,hc,by omega,by omega,by omega,by omega,by omega⟩,
        by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩⟩

theorem active_capacity (F T a b z N e W : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b)
    (hz : 2≤z) (hN : 7≤N) (hO : N-z≤a+b)
    (hfull : 4≤F+a+2*T+2*b)
    (he : e=F+min (b+W) (2*T+1)-1)
    (heF : F≤e) (hW : 1≤W ∧ z≤2*W) :
    max 0 (4-F-a-2*b)≤ccap T e := by
  by_cases hT : T=0
  · have h := ccap_nn T e hn.2.1
    omega
  · by_cases he2 : 2≤e
    · rw [ccap_ge T e he2]
      omega
    · have hbW : b+W≤2 := by omega
      have hz4 : z≤4 := by omega
      by_cases he1 : e=1
      · simp [ccap,he1]
        omega
      · have he0 : e=0 := by omega
        simp [ccap,he0]
        omega

theorem active_branch (F T a b z f N e : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b)
    (hz : 2≤z) (hf : F+T<f) (hF : F≤4) (heF : F≤e)
    (hmod : (F+a)%3=(z-1)%3)
    (hcapacity : F+T+a+b≠1 → max 0 (4-F-a-2*b)≤ccap T e)
    (hfree : e=0 → F=0 → z≤3 → z=2 ∧ b=0 ∧ N-a-b≤1) :
    ∃ x y t d,Plan F T a b z f N e x y t d := by
  let y : ℤ := if F=0 ∧ z≤3 then 1 else 0
  let x := min (max 0 (4-F-a-2*b)) (ccap T e)
  let d := 4-F-x-y
  have hy : 0≤y ∧ y≤a ∧ y≤1 ∧ (z≤3 → 1≤F+y) := by
    unfold y
    split <;> omega
  have hc := ccap_nn T e hn.2.1
  have hx : 0≤x ∧ x≤ccap T e ∧ x≤4-F-y := by
    have hf' : F+y≤4 := by unfold y; split <;> omega
    dsimp [x]
    omega
  have hd : F+T+a+b≠1 → d≤a+2*b-y := by
    intro h
    have he := hcapacity h
    dsimp [d,x]
    omega
  refine ⟨x,y,0,d,⟨⟨hx.1,hx.2.1,hy.1,hy.2.1,by omega,by omega,by dsimp [d]; omega⟩,
    by dsimp [d]; omega,by omega,by omega,?_,by omega,hd,?_,by omega⟩⟩
  · intro _ h
    exact hy.2.2.2 (by omega)
  · intro hypos he0
    have he : F=0 ∧ z≤3 := by unfold y at hypos; split at hypos <;> omega
    have hh := hfree he0 he.1 he.2
    omega

public theorem row_plan (F T a b z f N e : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b ∧ 0≤z)
    (hf : F+T≤f) (ho : a+b≤N)
    (hcount : F+T+a+b+z=f+N) (hnmod : (f+N)%3=0)
    (hfmod : f%3=1) (hf4 : 4≤f) (hN : f+3≤N)
    (hm : (F+2*T+a+2*b)%3=1)
    (he : e=charge F T b z-1) (he0 : 0≤e)
    (heDense : z=0 → 1≤e) (hF : F≤4) :
    ∃ x y t d,Plan F T a b z f N e x y t d := by
  have hnn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b := ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1⟩
  have hw := k_w z hn.2.2.2.2
  have hcharge : e=F+min (b+w z) (2*T+1)-1 := he
  have hmodones : (F+a)%3=(z-1)%3 := by omega
  have hw1 : w z=1 → z=2 := by
    intro he
    have hz : z=0 ∨ z=1 ∨ z=2 := by omega
    rcases hz with h|h|h
    · rw [h] at he; norm_num [w,k] at he
    · rw [h] at he; norm_num [w,k] at he
    · exact h
  by_cases hz0:z=0
  · subst z
    have hw0 : w 0=0 := by decide
    rw [hw0,add_zero] at hcharge
    exact dense_branch F T a b f N e hnn hf4 hN hF (by omega) (by omega) (by omega) hcharge (heDense rfl)
  · have hz : 0<z := by omega
    have hW := hw.2.2.2.2 hz
    have hFe : F≤e := by omega
    by_cases hfull:F+T=f
    · apply full_branch F T a b z f N e hnn hfull hf4 hF hz hFe
      intro hF0
      have heq : b%3=z%3 := by omega
      have hlarge := full_zero_charge b z hn.2.2.2.1 hz heq
      omega
    · by_cases hz1:z=1
      · subst z
        have hw2 : w 1=2 := by decide
        rw [hw2] at hcharge
        exact onehole_branch F T a b f N e hnn (by omega) hf4 hN (by omega) hF hcharge
      · apply active_branch F T a b z f N e hnn (by omega) (by omega) hF hFe hmodones
        · intro hns
          have hfullcap : 4≤F+a+2*T+2*b := by omega
          exact active_capacity F T a b z N e (w z) hnn (by omega) (by omega) (by omega) hfullcap hcharge hFe ⟨hW,hw.2.2.2.1⟩
        · intro he0 hF0 hz3
          have hTpos : 0<T := by
            by_contra! hT0
            omega
          have hw' : w z=1 := by omega
          have hz' := hw1 hw'
          omega

end MyersonSupportNoSurplusPlan
#print axioms MyersonSupportNoSurplusPlan.row_plan
