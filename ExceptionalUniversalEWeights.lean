module
public import Mathlib.Tactic.ClearExcept
public import ExceptionalUniversalExtra
public import SurplusWeights
public import NineRows
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportSurplusWeights
variable {n : ℕ}

@[expose] public def singleton (A : ix n → ix n → ℤ) (i : ix n) : ℤ := I ((∑ j,A i j)=1)
@[expose] public def cOne (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i j : ix n) := I (j∈Cset c ∧ A i j=1)
@[expose] public def ecap (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i j : ix n) := A i j-cOne A c i j

public theorem cone_sum (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n) :
    (∑ j,cOne A c i j)=F A c i := by
  unfold cOne F
  rw [show (fun j=>I (j∈Cset c ∧ A i j=1))=(fun j=>if j∈Cset c then I (A i j=1) else 0) by
    funext j; by_cases h:j∈Cset c <;> simp [I,h]]
  rw [←sum_filter]
  simp

theorem boost_identity (F s : ℤ) (hF : 0≤F) (hFs : F≤s) (hs : s=1 ∨ 4≤s) :
    F+max 0 (min 4 s-F)=4-3*I (s=1)+max 0 (F-4) := by
  rcases hs with h|h
  · simp [I,h]
    omega
  · rw [show I (s=1)=0 by simp [I,show s≠1 by omega]]
    omega

set_option maxHeartbeats 0 in
public theorem exception_weights (A : ix n → ix n → ℤ) (c : ix n → ℤ) (e : ix n) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m) (ha : Residues A) (hm : Margins A 1)
    (hc : ∀ j,c j=0 ∨ c j=2) (hz : 0<rz A e) (hfP : ((Cset c).card:ℤ)≤2*(m:ℤ)+2) :
    ∃ (L B G : ix n→ℤ),
      (∀ j,0≤L j ∧ L j≤tc A c e j ∧ 0≤B j ∧ B j≤ecap A c e j) ∧
      (∑ j,L j)+3*Vrow A c e=max 0 (F A c e-4) ∧
      (∀ j,G j=mass (A e j)+cOne A c e j+B j-L j) ∧
      (∀ j,0≤G j ∧ G j≤3 ∧ (A e j=0 → G j=0) ∧ (j∈Cset c → A e j=1 → G j=3)) ∧
      (∑ j,G j)=3*(target (A e) (2*m+2) (2*m-2)+Vrow A c e-singleton A e) ∧
      (∑ j,two (A e j) (G j))≤3*((2*(m:ℤ)+2)-target (A e) (2*m+2) (2*m-2)-2*singleton A e-Vrow A c e) := by
  classical
  obtain ⟨hF,hT,ha',hb,hz0,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c e ha hc
  have hC := cardC c
  have hO := cardO c hc
  have hmod := hm.1 e
  have hmod' : (F A c e+2*T A c e+a A c e+2*b A c e)%3=1 := by rw [hs]; exact hmod
  have hr := repair_exact (F A c e) (T A c e) (a A c e) (b A c e) (rz A e)
    ((Cset c).card:ℤ) ((Oset c).card:ℤ) ⟨hF,hT,ha',hb,hz0⟩ hfc hoc (by clear * - hct hC hO; omega) (by clear * - hC hO hn; omega) hmod'
  let dL := trimCap (F A c e) (T A c e) (a A c e) (b A c e)
  let dB := max 0 (min 4 (∑ j,A e j)-F A c e)
  have hLcap : ∀ j,0≤tc A c e j := by
    intro j
    have hh := ha e j
    unfold tc
    split
    · unfold mass; split <;> (clear * - hh; omega)
    · exact (ind_bounds _).1
  have hBcap : ∀ j,0≤ecap A c e j := by
    intro j
    have hh := ha e j
    unfold ecap cOne I
    split
    · rename_i h
      rw [h.2]
      decide
    · simpa only [sub_zero] using hh.1
  have htcap := tc_sum A c e ha hc
  have hBsum : (∑ j,ecap A c e j)=(∑ j,A e j)-F A c e := by
    unfold ecap
    rw [sum_sub_distrib,cone_sum]
  have hBbd : 0≤dB ∧ dB≤∑ j,ecap A c e j := by
    rw [hBsum]
    dsimp [dB]
    clear * - hs hF hT ha' hb
    omega
  obtain ⟨L,hL,_,hsL⟩ := MyersonSupportNested.allocate_int (univ : Finset (ix n)) (tc A c e) dL (fun j _=>hLcap j) (by dsimp [dL]; exact ⟨hr.1,by rw [htcap]; exact hr.2.1⟩)
  obtain ⟨B,hB,_,hsB⟩ := MyersonSupportNested.allocate_int (univ : Finset (ix n)) (ecap A c e) dB (fun j _=>hBcap j) hBbd
  have hL' (j : ix n) := hL j (mem_univ j)
  have hB' (j : ix n) := hB j (mem_univ j)
  have hLzero (h : F A c e≤4) (j : ix n) : L j=0 := by
    apply zero_weight L (fun k=>(hL' k).1) _ j
    rw [hsL]
    dsimp [dL,trimCap]
    clear * - h hT ha' hb
    omega
  have hBzero (h : 4<F A c e) (j : ix n) : B j=0 := by
    apply zero_weight B (fun k=>(hB' k).1) _ j
    rw [hsB]
    dsimp [dB]
    clear * - h
    omega
  let G j := mass (A e j)+cOne A c e j+B j-L j
  have hG (j : ix n) : 0≤G j ∧ G j≤3 ∧ (A e j=0 → G j=0) ∧ (j∈Cset c → A e j=1 → G j=3) := by
    have hl := hL' j
    have hb' := hB' j
    have hh : A e j=0 ∨ A e j=1 ∨ A e j=2 := by have hh:=ha e j; clear * - hh; omega
    have hc' := hc j
    rcases hh with ev|ev|ev <;> rcases hc' with st|st <;>
      simp [G,ev,st,mass,cOne,ecap,tc,Cset,Oset,I] at hl hb' ⊢ <;> (clear * - hl hb'; omega)
  have hline := line_counts (A e) m hn (by clear * - hm3; omega) (ha e) (hm.1 e)
  dsimp at hline
  let t := target (A e) (2*m+2) (2*m-2)
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*t=_ ∧ 3*(2*(m:ℤ)+2-t)=_ at hline
  have hmass : (∑ j,mass (A e j))=2*cnt (A e) 1+cnt (A e) 2 := (MyersonSupportNineRows.mass_counts (A e) (ha e)).1
  have hsumG : (∑ j,G j)=2*cnt (A e) 1+cnt (A e) 2+F A c e+dB-dL := by
    simp [G,sum_add_distrib,sum_sub_distrib,hmass,cone_sum,hsB,hsL]
  have hrepair : dL+3*Vrow A c e=max 0 (F A c e-4) := hr.2.2.2.1
  have hU : 0≤singleton A e ∧ singleton A e≤1 := ind_bounds _
  have hspos : 1≤∑ j,A e j := by
    have hn0 := sum_nonneg (s:=(univ : Finset (ix n))) (fun j _=>(ha e j).1)
    clear * - hn0 hmod
    omega
  have hsmall : (∑ j,A e j)=1 ∨ 4≤∑ j,A e j := by clear * - hspos hmod; omega
  have hFsum : F A c e≤∑ j,A e j := by clear * - hs hT ha' hb; omega
  have hbident : F A c e+dB=4-3*singleton A e+max 0 (F A c e-4) := by
    exact boost_identity _ _ hF hFsum hsmall
  have hrow : (∑ j,G j)=3*(t+Vrow A c e-singleton A e) := by clear * - hline hsumG hrepair hbident; omega
  have htwo_le : (∑ j,two (A e j) (G j))≤cnt (A e) 2+dB := by
    have hh (j : ix n) : two (A e j) (G j)≤I (A e j=2)+B j := by
      have hl := hL' j
      have hb' := hB' j
      by_cases hj:A e j=2
      · simp [G,two,hj,mass,cOne,I]
        clear * - hl
        omega
      · simp [two,hj,I]
        exact hb'.1
    have hp := sum_le_sum (s:=univ) (fun j _=>hh j)
    rw [sum_add_distrib,hsB] at hp
    exact hp
  refine ⟨L,B,G,fun j=>⟨(hL' j).1,(hL' j).2,(hB' j).1,(hB' j).2⟩,by rw [hsL]; exact hrepair,
    fun j=>rfl,hG,hrow,?_⟩
  change (∑ j,two (A e j) (G j))≤3*(2*(m:ℤ)+2-t-2*singleton A e-Vrow A c e)
  by_cases hv:Vrow A c e=0
  · rcases hsmall with h|h
    · have hb0 : cnt (A e) 2=0 := by clear * - h hs h1 h2 hF hT ha' hb; omega
      have hone : ∀ j,A e j≠2 := cnt_zero (A e) 2 hb0
      have htwo0 : (∑ j,two (A e j) (G j))=0 := sum_eq_zero (fun j _=>by simp [two,hone j])
      have hu : singleton A e=1 := by simp [singleton,I,h]
      have hcnt1 : cnt (A e) 1=1 := by clear * - h hs h1 h2 hb0; omega
      clear * - htwo0 hu hv hline hm3 hb0 hcnt1
      omega
    · have hu : singleton A e=0 := by simp [singleton,I,show (∑ j,A e j)≠1 by clear * - h; omega]
      have hd : dB≤4 := by dsimp [dB]; clear * - hF; omega
      have hz' : rz A e=cnt (A e) 0 := rfl
      clear * - htwo_le hu hv hline hz hz' hd
      omega
  · have hV : 0<Vrow A c e := by have :=hr.2.2.1; change 0≤Vrow A c e at this; clear * - this hv; omega
    have hv' : 0<repair (F A c e) (T A c e) (a A c e) (b A c e) := hV
    have hfull := (hr.2.2.2.2 hv').2.2.2
    have hF4 := (hr.2.2.2.2 hv').1
    have hLf : ∀ j,L j=tc A c e j := by
      intro j
      apply full_weight L (tc A c e) (fun j=>(hL' j).2) _ j
      rw [hsL,htcap]
      exact hfull
    have hGtwo (j : ix n) : two (A e j) (G j)=0 := by
      by_cases hj:A e j=2
      · rcases hc j with st|st <;> simp [G,two,hj,st,cOne,I,tc,Cset,Oset,mass,hLf j,hBzero (by clear * - hF4; omega : 4<F A c e) j]
      · simp [two,hj]
    have hTzero : (∑ j,two (A e j) (G j))=0 := sum_eq_zero (fun j _=>hGtwo j)
    have hGident (j : ix n) : G j=3*cOne A c e j := by
      have hh : A e j=0 ∨ A e j=1 ∨ A e j=2 := by have :=ha e j; omega
      rcases hh with he|he|he <;> rcases hc j with st|st <;>
        simp [G,he,st,cOne,I,tc,Cset,Oset,mass,hLf j,hBzero (by omega : 4<F A c e) j]
    have hsumG' : (∑ j,G j)=3*F A c e := by simp_rw [hGident,←mul_sum,cone_sum]
    have hu : singleton A e=0 := by simp [singleton,I,show (∑ j,A e j)≠1 by omega]
    omega

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.exception_weights
