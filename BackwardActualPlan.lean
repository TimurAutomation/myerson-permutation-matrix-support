module
public import BackwardRowPlan
namespace MyersonSupportBackwardRowPlan
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportAReserve
variable {n : ℕ}

-- Non-surplus row plan for f>=4. High F is handled by exact
-- trimming, low F by the accepted C/O allocation.
public theorem many_columns (F T a b z f N e : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b ∧ 0≤z)
    (hc : F+T≤f) (ho : a+b≤N)
    (hcount : F+T+a+b+z=f+N) (hnmod : (f+N)%3=0)
    (hfmod : f%3=1) (hf4 : 4≤f) (hN : f+3≤N)
    (hm : (F+2*T+a+2*b)%3=1)
    (he : e=charge F T b z-1) (he0 : 0≤e)
    (heDense : z=0 → 1≤e) (hNS : F≤4+2*a+b+T) :
    ∃ x y t d l L,Plan F T a b z f N e x y t d l L := by
  have hw := k_w z hn.2.2.2.2
  have heq : e=F+min (b+w z) (2*T+1)-1 := he
  by_cases hF:F≤4
  · obtain ⟨x,y,t,d,p⟩ := MyersonSupportNoSurplusPlan.row_plan F T a b z f N e hn hc ho hcount hnmod hfmod hf4 hN hm he he0 heDense hF
    obtain ⟨hp,hbal,hinact,hdense,hones,htwo,hres,hfree,hact⟩ := p
    refine ⟨x,y,t,d,0,0,⟨?_,by omega,?_,he0,?_,hact,hfree,?_,?_,?_,by omega,by omega,?_,hres,by omega⟩⟩
    · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,by omega,hp.2.2.2.2.2.2,by omega,by omega⟩
    · exact ⟨by omega,by omega⟩
    · intro ht
      have hh := htwo ht
      rw [show I (f=1)=0 by simp [I,show f≠1 by omega]]
      omega
    · intro hz
      exact ⟨hinact (Or.inl (by omega)),hdense hz⟩
    · intro hz _
      exact hinact (Or.inl (by omega))
    · intro hz hz3 hd
      exact Or.inr (hones hd (by omega))
    · intro _ hd
      by_contra! h
      have he := hinact (Or.inr (by omega))
      omega
  · have hL : 0≤F-4 ∧ F-4≤2*a+b+T := by omega
    have hc' := MyersonSupportNoSurplusPlan.ccap_nn T e hn.2.1
    have hL' : F-4≤e := by omega
    refine ⟨0,0,0,0,0,F-4,⟨?_,by omega,?_,hL',by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩⟩
    · exact ⟨by omega,hc',by omega,by omega,by omega,by omega,by omega,by omega,hL⟩
    · exact ⟨by omega,by omega⟩

-- The actual matrix, its backward cut, and its actual row counts
-- supply every premise of a local plan. No arbitrary supplied profile.
public theorem actual_plans (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c)
    (hs : MyersonSupportGlobalFrontier.NoSurplus A r c) :
    let M := (univ : Finset (ix n))\MyersonSupportNested.ordRows A r c
    let f : ℤ := (Cset c).card
    let N : ℤ := (Oset c).card
    ∃ x y t d l L : ix n→ℤ,
      (∀ i∈M,Plan (F A c i) (T A c i) (a A c i) (b A c i) (rz A i) f N (excess A c i)
         (x i) (y i) (t i) (d i) (l i) (L i)) ∧
      (∀ i∉M,x i=0 ∧ y i=0 ∧ t i=0 ∧ d i=0 ∧ l i=0 ∧ L i=0) := by
  classical
  dsimp
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ : Finset (ix n))\R
  let f : ℤ := (Cset c).card
  let N : ℤ := (Oset c).card
  have hc := hw.2.1
  have hf := hw.2.2.2.1
  have hfm := hw.2.2.2.2.1
  have hC : f=cnt c 2 := cardC c
  have hO : N=(n:ℤ)-f := by rw [show N=(Oset c).card by rfl,cardO c hc,←hC]
  obtain ⟨hEx,hS0,hSb,hh,_⟩ := MyersonSupportSurplusAdmission.actual_resource A r c m hn ha hm hw hb
  change (∀ i∈M,0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i)) at hEx
  change 2*f+3≤(R.card:ℤ) at hh
  have hRn : (R.card:ℤ)≤(n:ℤ) := by exact_mod_cast (show R.card≤n from by simpa using card_le_univ R)
  have hN : f+3≤N := by omega
  have hex (i : ix n) : ∃ x y t d l L : ℤ,
      (i∈M → Plan (F A c i) (T A c i) (a A c i) (b A c i) (rz A i) f N (excess A c i) x y t d l L) ∧
      (i∉M → x=0 ∧ y=0 ∧ t=0 ∧ d=0 ∧ l=0 ∧ L=0) := by
    by_cases hi:i∈M
    · obtain ⟨hF,hT,ha',hb',hz,hfc,hoc,h1,h2,hct,hsumr⟩ := row_counts A c i ha hc
      have hcts : F A c i+T A c i+a A c i+b A c i+rz A i=f+N := by omega
      have hmod : (F A c i+2*T A c i+a A c i+2*b A c i)%3=1 := by rw [hsumr]; exact hm.1 i
      have hch : excess A c i=charge (F A c i) (T A c i) (b A c i) (rz A i)-1 := by
        unfold excess
        rw [defect_eq A c i ha hc]
      have hNS : F A c i≤4+2*a A c i+b A c i+T A c i := by
        have hno := hs i (mem_sdiff.mp hi).2
        unfold hasSurplus at hno
        omega
      have hN0 : (f+N)%3=0 := by omega
      have hfc' : F A c i+T A c i≤f := hfc
      have hoc' : a A c i+b A c i≤N := hoc
      have hnn : 0≤F A c i ∧ 0≤T A c i ∧ 0≤a A c i ∧ 0≤b A c i ∧ 0≤rz A i := ⟨hF,hT,ha',hb',hz⟩
      have hExi := hEx i hi
      have hplan : ∃ x y t d l L,Plan (F A c i) (T A c i) (a A c i) (b A c i) (rz A i) f N (excess A c i) x y t d l L := by
        by_cases h1:f=1
        · rw [h1] at hfc' hcts hN0 hN ⊢
          have hN5 : 5≤N := by omega
          exact one_column _ _ _ _ _ _ _ hnn hfc' hoc' hcts hN0 hmod hN5 hch hExi.1 hExi.2
        · exact many_columns _ _ _ _ _ _ _ _ hnn hfc' hoc' hcts hN0 (by omega) (by omega) hN hmod hch hExi.1 hExi.2 hNS
      obtain ⟨x,y,t,d,l,L,hp⟩ := hplan
      exact ⟨x,y,t,d,l,L,fun _=>hp,fun hn=>False.elim (hn hi)⟩
    · exact ⟨0,0,0,0,0,0,fun h=>False.elim (hi h),by simp⟩
  choose x y t d l L hp using hex
  exact ⟨x,y,t,d,l,L,fun i hi=>(hp i).1 hi,fun i hi=>(hp i).2 hi⟩

end MyersonSupportBackwardRowPlan
#print axioms MyersonSupportBackwardRowPlan.many_columns
#print axioms MyersonSupportBackwardRowPlan.actual_plans
