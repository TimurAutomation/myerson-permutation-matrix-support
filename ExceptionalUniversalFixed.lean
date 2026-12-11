module
public import Mathlib.Tactic.ClearExcept
public import ExceptionalUniversalSlots
public import SurplusFixedRows
namespace MyersonSupportExceptionalUniversalFixed
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportLaminarRound MyersonSupportProjectedNetwork MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportSurplusSlots MyersonSupportSurplusWeights
variable {n : ℕ}

-- All fixed cells are actual integer weights. No existential
-- row target or local rounding feasibility is assumed.
public theorem choose_weights (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n))
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2) (hm : Margins A 1)
    (hnmod : (n:ℤ)%3=0) :
    ∃ L B : ix n → ix n → ℤ,
      (∀ i j,0≤L i j ∧ L i j≤tc A c i j) ∧ (∀ i,(∑ j,L i j)=tr A c M i) ∧
      (∀ i j,0≤B i j ∧ B i j≤oc A c i j) ∧ (∀ i,(∑ j,B i j)=od A c M i) := by
  classical
  have hex (i : ix n) : ∃ L B : ix n→ℤ,
      (∀ j,0≤L j ∧ L j≤tc A c i j) ∧ (∑ j,L j)=tr A c M i ∧
      (∀ j,0≤B j ∧ B j≤oc A c i j) ∧ (∑ j,B j)=od A c M i := by
    obtain ⟨hF,hT,ha',hb,hz,hfc,hoc,h1,h2,hct,hsumr⟩ := row_counts A c i ha hc
    have ht : 0≤tr A c M i ∧ tr A c M i≤∑ j,tc A c i j := by
      rw [tc_sum A c i ha hc]
      unfold tr trimCap
      split <;> omega
    have htc (j : ix n) : 0≤tc A c i j := by
      have hh := ha i j
      unfold tc
      split
      · unfold mass; split <;> omega
      · exact (ind_bounds _).1
    have hod : 0≤od A c M i ∧ od A c M i≤∑ j,oc A c i j := by
      rw [oc_sum]
      unfold od denseOne
      split
      · rename_i h
        have := h.2.2
        omega
      · omega
    obtain ⟨L,hL,_,hsL⟩ := MyersonSupportNested.allocate_int (univ : Finset (ix n)) (tc A c i) (tr A c M i) (fun j _=>htc j) ht
    obtain ⟨B,hB,_,hsB⟩ := MyersonSupportNested.allocate_int (univ : Finset (ix n)) (oc A c i) (od A c M i) (fun j _=>(ind_bounds _).1) hod
    exact ⟨L,B,fun j=>hL j (mem_univ j),hsL,fun j=>hB j (mem_univ j),hsB⟩
  choose L B hL hsL hB hsB using hex
  exact ⟨L,B,hL,hsL,hB,hsB⟩


set_option maxHeartbeats 0 in
public theorem fixed_rows (A L B : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (φ : ix n→ix n)
    (m : ℕ) (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 3≤m)
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2) (hm : Margins A 1)
    (hf : 1≤((Cset c).card:ℤ)) (ho : 5≤((Oset c).card:ℤ))
    (hfP : ((Cset c).card:ℤ)≤2*(m:ℤ)+2)
    (hEx : ∀ i∈M,0≤excess A c i)
    (hφ : ∀ i∈D2 A c M,φ i∈Oset c ∧ A i (φ i)=2)
    (hL : ∀ i j,0≤L i j ∧ L i j≤tc A c i j) (hsL : ∀ i,(∑ j,L i j)=tr A c M i)
    (hB : ∀ i j,0≤B i j ∧ B i j≤oc A c i j) (hsB : ∀ i,(∑ j,B i j)=od A c M i) :
    let G := fixed A L B c M φ
    let P : ℕ := 2*m+2
    let Q : ℕ := 2*m-2
    (∀ i j,0≤G i j ∧ G i j≤3 ∧ (A i j=0 → G i j=0)) ∧
    (∀ i∉M,vr A c M i=0 ∧ d A c M i=0 ∧ ∀ j,G i j=0) ∧
    (∀ i j,i∈active A c M → j∈Oset c → G i j=mass (A i j)) ∧
    (∀ i,0≤l A c M i ∧ l A c M i≤d A c M i ∧ d A c M i≤4) ∧
    (∀ i∈M,rr G i+d A c M i=3*(target (A i) P Q+vr A c M i) ∧
      (rr G i+l A c M i)/3+rc (col A) G i false/3≥3*target (A i) P Q+3*vr A c M i-(P:ℤ)) := by
  classical
  dsimp
  let G := fixed A L B c M φ
  let P : ℕ := 2*m+2
  let Q : ℕ := 2*m-2
  have hP : (P:ℤ)=2*(m:ℤ)+2 := by simp [P]
  have hdb (i : ix n) : db A c M i=0 ∨ db A c M i=2 := by
    by_cases hi:i∈M ∧ rz A i=0 ∧ F A c i≤4
    · obtain ⟨hF,hT,ha',hb,hz,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c i ha hc
      have hsum : (F A c i+2*T A c i+a A c i+2*b A c i)%3=1 := by rw [hs]; exact hm.1 i
      have hC := cardC c
      have hO := cardO c hc
      have hh := MyersonSupportExceptionalUniversal.dense_two_all (F A c i) (T A c i) (a A c i) (b A c i)
        ((Cset c).card:ℤ) ((Oset c).card:ℤ) ⟨hF,hT,ha',hb⟩ (by omega) (by omega) ho hsum (by omega) hi.2.2
      simpa [db,hi] using hh.2.2.2.2.1
    · simp [db,hi]
  have htbs (i : ix n) := tb_sum A c M φ i (hdb i)
  have htbn (i j : ix n) : 0≤tb A c M φ i j ∧ tb A c M φ i j≤2 := by unfold tb; have :=ind_bounds (i∈D2 A c M ∧ φ i=j); omega
  have htbsupp (i j : ix n) (h : tb A c M φ i j≠0) : i∈M ∧ rz A i=0 ∧ F A c i≤4 ∧ j∈Oset c ∧ A i j=2 := by
    have hh : i∈D2 A c M ∧ φ i=j := by by_contra hn; simp [tb,I,hn] at h
    obtain ⟨hi,hj⟩ := hh
    have hm := (mem_filter.mp hi).1
    have hd := (mem_filter.mp hi).2
    have he : rz A i=0 ∧ F A c i≤4 := by by_contra hn; simp [db,hm,hn] at hd
    have hφ' := hφ i hi
    rw [hj] at hφ'
    exact ⟨hm,he.1,he.2,hφ'.1,hφ'.2⟩
  have hL0 (i j : ix n) (h : tr A c M i=0) : L i j=0 := zero_weight (L i) (fun j=>(hL i j).1) ((hsL i).trans h) j
  have hB0 (i j : ix n) (h : od A c M i=0) : B i j=0 := zero_weight (B i) (fun j=>(hB i j).1) ((hsB i).trans h) j
  have htr0 (i : ix n) (h : F A c i≤4) : tr A c M i=0 := by
    have ht := tc_sum A c i ha hc
    have hh := sum_nonneg (s:=univ) (fun j _=>show 0≤tc A c i j by
      have hh := ha i j
      unfold tc
      split
      · unfold mass; split <;> omega
      · exact (ind_bounds _).1)
    unfold tr trimCap
    split <;> omega
  have hG0 (i : ix n) (hi : i∉M) (j : ix n) : G i j=0 := by
    have hL' := hL0 i j (by simp [tr,hi])
    have hB' := hB0 i j (by simp [od,hi])
    have htb' : tb A c M φ i j=0 := by by_contra hn; exact hi (htbsupp i j hn).1
    simp [G,fixed,hi,hL',hB',htb']
  have hGcell (i j : ix n) : 0≤G i j ∧ G i j≤3 ∧ (A i j=0 → G i j=0) := by
    by_cases hi:i∈M
    · have hL' := hL i j
      have hB' := hB i j
      have htb' := htbn i j
      have htc := ha i j
      have hcj := hc j
      have htb0 : A i j≠2 → tb A c M φ i j=0 := fun he=>by by_contra hn; exact he (htbsupp i j hn).2.2.2.2
      have htbC : c j=2 → tb A c M φ i j=0 := fun he=>by by_contra hn; have hh:=(htbsupp i j hn).2.2.2.1; simp [Oset,he] at hh
      have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
      rcases hh with e|e|e
      · have ht0 := htb0 (by simp [e])
        rcases hcj with h|h <;>
          simp [G,fixed,hi,e,h,tc,oc,Oset,Cset,mass,I,ht0] at hL' hB' ⊢ <;>
          (clear * - hL' hB'; omega)
      · have ht0 := htb0 (by simp [e])
        rcases hcj with h|h <;>
          simp [G,fixed,hi,e,h,tc,oc,Oset,Cset,mass,I,ht0] at hL' hB' ⊢ <;>
          (clear * - hL' hB'; omega)
      · rcases hcj with h|h
        · simp [G,fixed,hi,e,h,tc,oc,Oset,Cset,mass,I] at hL' hB' ⊢
          clear * - hL' hB' htb'
          omega
        · have ht0 := htbC h
          simp [G,fixed,hi,e,h,tc,oc,Oset,Cset,mass,I,ht0] at hL' hB' ⊢
          clear * - hL' hB'
          omega
    · rw [hG0 i hi j]
      simp
  have hd0 (i : ix n) (hi : i∉M) : d A c M i=0 := by simp [d,active,hi]
  have hact (i j : ix n) (hi : i∈active A c M) (hj : j∈Oset c) : G i j=mass (A i j) := by
    obtain ⟨hiM,hz,hF⟩ := mem_filter.mp hi
    have hL' := hL0 i j (htr0 i (by omega))
    have hB' := hB0 i j (by simp [od,hiM,show rz A i≠0 by omega])
    have htb' : tb A c M φ i j=0 := by by_contra hn; have := (htbsupp i j hn).2.1; omega
    have hjC : j∉Cset c := by rw [complement c hc] at hj; exact (mem_sdiff.mp hj).2
    simp [G,fixed,hiM,hjC,hL',hB',htb',I]
  have hdl (i : ix n) : 0≤l A c M i ∧ l A c M i≤d A c M i ∧ d A c M i≤4 := by
    have hF : 0≤F A c i := (row_counts A c i ha hc).1
    have hd : 0≤d A c M i ∧ d A c M i≤4 := by
      unfold d
      split
      · rename_i h
        have := (mem_filter.mp h).2.2
        omega
      · omega
    unfold l
    split <;> omega
  refine ⟨hGcell,fun i hi=>⟨by simp [vr,hi],hd0 i hi,hG0 i hi⟩,hact,hdl,?_⟩
  intro i hi
  obtain ⟨hF,hT,ha',hb,hz,hfc,hoc,h1,h2,hct,hsumr⟩ := row_counts A c i ha hc
  have hC := cardC c
  have hO := cardO c hc
  have hsum : (F A c i+2*T A c i+a A c i+2*b A c i)%3=1 := by rw [hsumr]; exact hm.1 i
  have hN : (((Cset c).card:ℤ)+((Oset c).card:ℤ))%3=0 := by omega
  have hr := repair_exact (F A c i) (T A c i) (a A c i) (b A c i) (rz A i)
    ((Cset c).card:ℤ) ((Oset c).card:ℤ) ⟨hF,hT,ha',hb,hz⟩ hfc hoc (by omega) hN hsum
  have hr' := hr.2.2.2.1
  have hvr : vr A c M i=repair (F A c i) (T A c i) (a A c i) (b A c i) := by simp [vr,hi]
  have htr : tr A c M i=trimCap (F A c i) (T A c i) (a A c i) (b A c i) := by simp [tr,hi]
  have hline := MyersonSupportSurplusRowPlan.line_counts (A i) m hn (by clear * - hm4; omega) (ha i) (hm.1 i)
  dsimp at hline
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*target (A i) P Q=_ ∧ 3*((P:ℤ)-target (A i) P Q)=_ at hline
  have hmass : (∑ j,mass (A i j))=2*cnt (A i) 1+cnt (A i) 2 := by
    unfold cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases hh with e|e|e <;> simp [mass,I,e]
  have hc1 : (∑ j,I (j∈Cset c ∧ A i j=1))=F A c i := by
    unfold F
    rw [show (fun j=>I (j∈Cset c ∧ A i j=1))=(fun j=>if j∈Cset c then I (A i j=1) else 0) by funext j; by_cases h:j∈Cset c <;> simp [I,h]]
    rw [←sum_filter]
    simp
  have htotal : rr G i=2*cnt (A i) 1+cnt (A i) 2+F A c i+od A c M i+db A c M i-tr A c M i := by
    simp [G,fixed,hi,rr,sum_sub_distrib,sum_add_distrib,hmass,hc1,hsB,htbs,hsL]
  have hBsup (j : ix n) : A i j=2 → B i j=0 := by
    intro he
    have hh := hB i j
    simp [oc,he,I] at hh
    omega
  have htwos : rc (col A) G i true≤cnt (A i) 2+db A c M i := by
    unfold rc
    have hp (j : ix n) : (if col A i j=true then G i j else 0)≤I (A i j=2)+tb A c M φ i j := by
      have ht := htbn i j
      have hl := hL i j
      by_cases hj:A i j=2
      · have hb := hBsup j hj
        simp [G,fixed,hi,hj,mass,I,hb,col]
        omega
      · simp [col,hj,I]
        omega
    have hs := sum_le_sum (s:=univ) (fun j _=>hp j)
    rw [sum_add_distrib,htbs] at hs
    exact hs
  have hone (htrim : tr A c M i=0) : rc (col A) G i false=2*cnt (A i) 1+F A c i+od A c M i := by
    have hp (j : ix n) : (if col A i j=false then G i j else 0)=2*I (A i j=1)+I (j∈Cset c ∧ A i j=1)+B i j := by
      have hl := hL0 i j htrim
      have hb := hB i j
      have ht : A i j≠2 → tb A c M φ i j=0 := fun he=>by by_contra hn; exact he (htbsupp i j hn).2.2.2.2
      have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
      rcases hh with e|e|e
      · have ht' := ht (by omega)
        simp [oc,e,I] at hb
        have hb0 : B i j=0 := by omega
        simp [G,fixed,hi,e,hl,hb0,ht',col,I,mass]
      · have ht' := ht (by omega)
        simp [G,fixed,hi,e,hl,ht',col,I,mass]
      · simp [col,e,I,hBsup j e]
    unfold rc
    simp_rw [hp,sum_add_distrib,←mul_sum,hc1,hsB]
    rfl
  have hz' : rz A i=cnt (A i) 0 := rfl
  let t := target (A i) P Q
  let v := vr A c M i
  have hR : rr G i+d A c M i=3*(t+v) := by
    by_cases hF4:F A c i≤4
    · have hv0 : v=0 := by change vr A c M i=0; rw [hvr]; unfold repair; clear * - hF4 hT ha' hb; omega
      have htr0' := htr0 i hF4
      by_cases hz0:rz A i=0
      · have he := MyersonSupportExceptionalUniversal.dense_two_all (F A c i) (T A c i) (a A c i) (b A c i)
          ((Cset c).card:ℤ) ((Oset c).card:ℤ) ⟨hF,hT,ha',hb⟩ (by omega) (by omega) ho hsum hN hF4
        have hod : od A c M i=denseOne (F A c i) (a A c i) := by simp [od,hi,hz0,hF4]
        have hdb' : db A c M i=denseTwo (F A c i) (a A c i) := by simp [db,hi,hz0,hF4]
        have hd : d A c M i=0 := by simp [d,active,hi,hz0]
        unfold denseTwo at hdb'
        change rr G i+d A c M i=3*(t+v)
        clear * - htotal hline htr0' hv0 hod hdb' hd
        omega
      · have hod : od A c M i=0 := by simp [od,hi,hz0]
        have hdb' : db A c M i=0 := by simp [db,hi,hz0]
        have hd : d A c M i=4-F A c i := by
          by_cases hFlt:F A c i<4 <;> simp [d,active,hi,show 0<rz A i by omega,hFlt] <;> omega
        change rr G i+d A c M i=3*(target (A i) P Q+v)
        clear * - htotal hline htr0' hv0 hod hdb' hd
        omega
    · have hod : od A c M i=0 := by simp [od,hi,hF4]
      have hdb' : db A c M i=0 := by simp [db,hi,hF4]
      have hd : d A c M i=0 := by simp [d,active,hi,show ¬F A c i<4 by omega]
      change rr G i+d A c M i=3*(t+v)
      clear * - htotal hline htr hvr hr' hF4 hod hdb' hd
      omega
  refine ⟨hR,?_⟩
  apply row_budget (cnt (A i) 1) (cnt (A i) 2) (rz A i) (F A c i) (P:ℤ) t v (rr G i) (rc (col A) G i false) (d A c M i) (l A c M i)
    ⟨cnt_nn _ _,cnt_nn _ _,hz,hF,by omega⟩ (by rw [hz']; exact hline.2.2.2.2.2.1)
    hline.2.2.2.2.2.2.1 (by rw [hz']; exact hline.2.2.2.2.2.2.2) (by change 0≤vr A c M i; rw [hvr]; exact hr.2.2.1) hR
  by_cases hF4:F A c i≤4
  · have hv0 : v=0 := by change vr A c M i=0; rw [hvr]; unfold repair; clear * - hF4 hT ha' hb; omega
    have htr0' := htr0 i hF4
    have hones := hone htr0'
    by_cases hz0:rz A i=0
    · have he := MyersonSupportExceptionalUniversal.dense_two_all (F A c i) (T A c i) (a A c i) (b A c i)
        ((Cset c).card:ℤ) ((Oset c).card:ℤ) ⟨hF,hT,ha',hb⟩ (by omega) (by omega) ho hsum hN hF4
      have hod : od A c M i=denseOne (F A c i) (a A c i) := by simp [od,hi,hz0,hF4]
      have hd : d A c M i=0 := by simp [d,active,hi,hz0]
      have hl : l A c M i=0 := by simp [l,hd]
      have htot : rr G i=3*t := by clear * - hR hv0 hd; omega
      have hone2 : rc (col A) G i false≥2*cnt (A i) 1+2 := by
        have he' := he.2.2.1
        clear * - hones hod he'
        omega
      exact Or.inr (Or.inl ⟨hF4,hz0,hv0,htot,hd,hl,hone2⟩)
    · have hod : od A c M i=0 := by simp [od,hi,hz0]
      have hdb' : db A c M i=0 := by simp [db,hi,hz0]
      have hd : d A c M i=4-F A c i := by
        by_cases hFlt:F A c i<4 <;> simp [d,active,hi,show 0<rz A i by omega,hFlt] <;> omega
      have hl : l A c M i=if rz A i≤3 then d A c M i else 0 := by
        by_cases hFlt:F A c i<4 <;> by_cases hz3:rz A i≤3 <;> simp [l,mand,active,hi,show 0<rz A i by omega,hFlt,hz3,hd] <;> omega
      have hzpos : 0<rz A i := by clear * - hz hz0; omega
      have ht' : rr G i=2*cnt (A i) 1+cnt (A i) 2+F A c i := by clear * - htotal hod hdb' htr0'; omega
      have ho' : rc (col A) G i false=2*cnt (A i) 1+F A c i := by clear * - hones hod; omega
      exact Or.inl ⟨hF4,hzpos,hv0,ht',ho',hd,hl⟩
  · have hod : od A c M i=0 := by simp [od,hi,hF4]
    have hdb' : db A c M i=0 := by simp [db,hi,hF4]
    have hd : d A c M i=0 := by simp [d,active,hi,show ¬F A c i<4 by omega]
    have hl : l A c M i=0 := by simp [l,hd]
    by_cases hv0:v=0
    · have he := MyersonSupportRoundedCertificate.row_split A G i
      rw [←rc_true] at he
      have htot : rr G i=3*t := by clear * - hR hv0 hd; omega
      have ht' : rr G i-rc (col A) G i false≤cnt (A i) 2 := by clear * - he htwos hdb'; omega
      exact Or.inr (Or.inr (Or.inl ⟨by clear * - hF4; omega,hv0,htot,hd,hl,ht'⟩))
    · have hv1 : 0<v := by change vr A c M i≠0 at hv0; change 0<vr A c M i; rw [hvr] at hv0 ⊢; have :=hr.2.2.1; omega
      have hfull := (hr.2.2.2.2 (by rw [←hvr]; exact hv1)).2.2.2
      have hfull' : ∀ j,L i j=tc A c i j := by
        intro j
        apply full_weight (L i) (tc A c i) (fun j=>(hL i j).2) ?_ j
        rw [hsL,htr,hfull,tc_sum A c i ha hc]
      have hp (j : ix n) : G i j=3*I (j∈Cset c ∧ A i j=1) := by
        have hB' := hB0 i j hod
        have htb' := zero_weight (tb A c M φ i) (fun j=>(htbn i j).1) ((htbs i).trans hdb') j
        have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
        rcases hh with e|e|e <;> rcases hc j with h|h <;> simp [G,fixed,hi,hfull' j,hB',htb',tc,Cset,Oset,e,h,mass,I]
      have htot : rr G i=3*F A c i := by simp [rr,hp,←mul_sum,hc1]
      have hones : rc (col A) G i false=3*F A c i := by
        unfold rc
        have he (j : ix n) : (if col A i j=false then G i j else 0)=3*I (j∈Cset c ∧ A i j=1) := by
          rw [hp]
          by_cases h:A i j=2 <;> simp [col,h,I] <;> omega
        simp_rw [he,←mul_sum,hc1]
      have hFp : F A c i≤(P:ℤ) := by clear * - hfc hT hfP hP; omega
      exact Or.inr (Or.inr (Or.inr ⟨by clear * - hF4; omega,hv1,htot,hones,hd,hl,hFp⟩))

end MyersonSupportExceptionalUniversalFixed
#print axioms MyersonSupportExceptionalUniversalFixed.fixed_rows

#print axioms MyersonSupportExceptionalUniversalFixed.choose_weights
