module
public import Mathlib.Tactic.ClearExcept
public import ExceptionalExchangePlan
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan
variable {n : ℕ}

public theorem allocate_color (v : ix n → ℤ) (S : Finset (ix n)) (k color t : ℤ)
    (hk : 0≤k) (ht : 0≤t ∧ t≤k*(∑ j∈S,I (v j=color))) :
    ∃ B : ix n→ℤ, (∀ j,0≤B j ∧ B j≤k*I (j∈S ∧ v j=color)) ∧ (∑ j,B j)=t := by
  classical
  obtain ⟨B,hB,hout,hS⟩ := MyersonSupportNested.allocate_int S (fun j=>k*I (v j=color)) t
    (fun j _=>mul_nonneg hk (ind_bounds _).1) (by rw [←mul_sum]; exact ht)
  refine ⟨B,?_,?_⟩
  · intro j
    by_cases hj:j∈S
    · simpa [hj] using hB j hj
    · simp [hout j hj,I,hj]
  · rw [←sum_subset (subset_univ S) (fun j _ hj=>hout j hj)]
    exact hS

-- A complete actual ordinary-row construction in the exchange branch.
-- The two selected rows move one unit of O-two weight out of j*;
-- the transfer changes neither degree nor color total.
set_option maxHeartbeats 800000 in
public theorem exchange_row (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i jstar : ix n)
    (m : ℕ) (u : ℤ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m) (ha : Residues A) (hm : Margins A 1)
    (hc : ∀ j,c j=0 ∨ c j=2) (hf : 1≤((Cset c).card:ℤ))
    (hfmod : ((Cset c).card:ℤ)%3=1)
    (hfull : F A c i+T A c i=((Cset c).card:ℤ))
    (hrare : F A c i+rz A i≤1) (hneq : ¬repeated (A i) c)
    (hjstar : jstar∈Oset c)
    (hu : u=0 ∨ u=1) (hu2 : u=1 → A i jstar=2)
    (hbad : b A c i=1 → A i jstar≠2) :
    ∃ W H : ix n→ℤ,
      (∀ j,0≤W j ∧ W j≤3 ∧ (A i j=0 → W j=0) ∧ (j∈Cset c → A i j=1 → W j=3)) ∧
      (∑ j,W j)=3*target (A i) (2*m+2) (2*m-2) ∧
      (∑ j,two (A i j) (W j))≤3*((2*(m:ℤ)+2)-target (A i) (2*m+2) (2*m-2)) ∧
      (∀ j, -u*I (j=jstar)≤W j-mass (A i j) ∧ W j-mass (A i j)≤2) ∧
      (∀ j,0≤H j ∧ (j=jstar → H j=0)) ∧
      (∑ j,H j)≤2*(F A c i+rz A i)+u ∧
      (∀ j∈Oset c,(if A i j=2 then W j-mass (A i j) else 0)=H j-u*I (j=jstar)) := by
  classical
  let f : ℤ := (Cset c).card
  let F' := F A c i
  let T' := T A c i
  let a' := a A c i
  let b' := b A c i
  let z := rz A i
  let x := cx f F' z
  let y := oy f F' z a'
  let t := ot f F' z a'
  obtain ⟨hF,hT,ha',hb,hz,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c i ha hc
  obtain ⟨hl1,hl2,hl0,hlSum,hlb,hla,hlt,hltwo⟩ := line_counts (A i) m hn (by omega) (ha i) (hm.1 i)
  have hzm : cnt (A i) 0=z := rfl
  have hmod1 : (F'+a')%3=(z-1)%3 := by rw [show F'+a'=cnt (A i) 1 from h1,←hzm]; exact hla
  have hmod2 : (T'+b')%3=(z+1)%3 := by rw [show T'+b'=cnt (A i) 2 from h2,←hzm]; exact hlb
  have hbne : F'=0 → z=0 → b'≠0 := by
    intro hF0 hz0 hb0
    have hd : defect (A i) c=0 := by
      rw [defect_eq A c i ha hc]
      change MyersonSupportSurplusRowPlan.charge F' T' b' z=0
      simp [MyersonSupportSurplusRowPlan.charge,hF0,hb0,hz0,w,k]
      change 0≤2*T'+1
      clear * - hT
      omega
    exact hneq ((defect_zero_iff (A i) c (ha i) hc).mp hd)
  have hp := exchange_scalar f F' T' a' b' z hf hfmod ⟨hF,hT,ha',hb,hz⟩ hfull hrare hmod1 hmod2 hbne
  change 0≤x ∧ x≤2*T' ∧ 0≤y ∧ y≤a' ∧ 0≤t ∧ t≤2*(F'+z) ∧ x+t≤2*z+2 ∧
    (b'=1 ∨ 3≤b') ∧ (b'=1 → 1≤F'+z) at hp
  obtain ⟨hx0,hx,hy0,hy,ht0,ht,htwo,hbclass,hbclass'⟩ := hp
  have hsum : F'+x+y+t=4 := by dsimp [t,ot,x,y,oy]; ring
  have hu0 : 0≤u ∧ u≤1 := by clear * - hu; omega
  have hcap : t+u≤2*(b'-I (A i jstar=2)) := by
    have hi := ind_bounds (A i jstar=2)
    rcases hbclass with h|h
    · have hnot := hbad h
      have hu' : u=0 := by rcases hu with hu|hu; exact hu; exact False.elim (hnot (hu2 hu))
      rw [show I (A i jstar=2)=0 by simp [I,hnot]]
      clear * - hrare ht h hu'
      change F'+z≤1 at hrare
      omega
    · clear * - hrare ht hu0 hi h
      change F'+z≤1 at hrare
      omega
  obtain ⟨C,hC,hCs⟩ := allocate_color (A i) (Cset c) 2 2 x (by decide)
    (by change 0≤x ∧ x≤2*T'; exact ⟨hx0,hx⟩)
  obtain ⟨B,hB,hBs⟩ := allocate_color (A i) (Oset c) 1 1 y (by decide)
    (by change 0≤y ∧ y≤1*a'; clear * - hy0 hy; omega)
  have hbs : (∑ j∈(Oset c).erase jstar,I (A i j=2))=b'-I (A i jstar=2) := by
    have hh := sum_erase_add (Oset c) (fun j=>I (A i j=2)) hjstar
    change _+_=b' at hh
    clear * - hh
    omega
  obtain ⟨H,hH,hHs⟩ := allocate_color (A i) ((Oset c).erase jstar) 2 2 (t+u) (by decide)
    (by rw [hbs]; clear * - ht0 hu0 hcap; omega)
  let W j := mass (A i j)+cOne A c i j+C j+B j+H j-u*I (j=jstar)
  have hnon (j : ix n) : 0≤C j ∧ 0≤B j ∧ 0≤H j := ⟨(hC j).1,(hB j).1,(hH j).1⟩
  have h0 (j : ix n) (hj : A i j=0) : C j=0 ∧ B j=0 ∧ H j=0 := by
    have hC' := hC j
    have hB' := hB j
    have hH' := hH j
    simp [I,hj] at hC' hB' hH'
    clear * - hC' hB' hH'
    omega
  have hUzero (j : ix n) (hj : A i j≠2) : u*I (j=jstar)=0 := by
    by_cases h:j=jstar
    · subst j
      have hu' : u=0 := by rcases hu with hu|hu; exact hu; exact False.elim (hj (hu2 hu))
      simp [hu']
    · simp [I,h]
  have hH0 (j : ix n) (hj:j=jstar) : H j=0 := by
    subst j
    have hh := hH jstar
    simp [I] at hh
    clear * - hh
    omega
  have hcor (j : ix n) :
      -u*I (j=jstar)≤W j-mass (A i j) ∧ W j-mass (A i j)≤2 ∧
      0≤W j ∧ W j≤3 ∧ (A i j=0 → W j=0) ∧ (j∈Cset c → A i j=1 → W j=3) := by
    have hCc := hC j
    have hBc := hB j
    have hHc := hH j
    have hAj := ha i j
    have hcases : A i j=0 ∨ A i j=1 ∨ A i j=2 := by clear * - hAj; omega
    have hjc := hc j
    have hstarc := (mem_filter.mp hjstar).2
    have hU := mul_nonneg hu0.1 (ind_bounds (j=jstar)).1
    have hU' : u*I (j=jstar)≤1 := by by_cases h:j=jstar <;> simp [I,h,hu0.2]
    rcases hcases with hA|hA|hA
    · have hU0 := hUzero j (by omega)
      have hU'0 : (if j=jstar then u else 0)=0 := by simpa [I] using hU0
      rcases hjc with h|h <;> simp [Cset,Oset,cOne,I,h,hA,mass,W,hU'0] at hCc hBc hHc ⊢ <;> (clear * - hCc hBc hHc hU'0 hu0; omega)
    · have hU0 := hUzero j (by omega)
      have hU'0 : (if j=jstar then u else 0)=0 := by simpa [I] using hU0
      rcases hjc with h|h <;> simp [Cset,Oset,cOne,I,h,hA,mass,W,hU'0] at hCc hBc hHc ⊢ <;> (clear * - hCc hBc hHc hU'0 hu0; omega)
    · rcases hjc with h|h
      · by_cases he:j=jstar
        · have hh := hH0 j he
          subst j
          simp [Cset,Oset,cOne,I,h,hA,mass,W,hh] at hCc hBc ⊢
          clear * - hCc hBc hu0
          omega
        · simp [Cset,Oset,cOne,I,h,hA,mass,W,he] at hCc hBc hHc ⊢
          clear * - hCc hBc hHc hu0
          omega
      · have he:j≠jstar := by intro he; subst j; clear * - h hstarc; omega
        simp [Cset,Oset,cOne,I,h,hA,mass,W,he] at hCc hBc hHc ⊢
        clear * - hCc hBc hHc hu0
        omega
  have hdegree : (∑ j,W j)=3*target (A i) (2*m+2) (2*m-2) := by
    unfold W
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,
      (MyersonSupportNineRows.mass_counts (A i) (ha i)).1,cone_sum,hCs,hBs,hHs]
    have hI : (∑ j,I (j=jstar))=1 := by simp [I]
    rw [hI,mul_one]
    have htarg := hlt
    change F'+x+y+t=4 at hsum
    clear * - htarg hsum
    omega
  have htwo' : (∑ j,two (A i j) (W j))≤3*((2*(m:ℤ)+2)-target (A i) (2*m+2) (2*m-2)) := by
    have he (j : ix n) : two (A i j) (W j)=I (A i j=2)+C j+H j-u*I (j=jstar) := by
      have hCc := hC j
      have hBc := hB j
      have hHc := hH j
      have hA := ha i j
      have hcases : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
      rcases hcases with h|h|h
      · have hU0 := hUzero j (by omega)
        simp [I,h] at hCc hHc
        rw [hU0]
        simp [two,h,I]
        clear * - hCc hHc
        omega
      · have hU0 := hUzero j (by omega)
        simp [I,h] at hCc hHc
        rw [hU0]
        simp [two,h,I]
        clear * - hCc hHc
        omega
      · simp [I,h] at hBc
        simp [two,h,I,W,cOne,mass]
        clear * - hBc
        omega
    simp_rw [he,sum_sub_distrib,sum_add_distrib,←mul_sum,hCs,hHs]
    have hI : (∑ j,I (j=jstar))=1 := by simp [I]
    rw [hI,mul_one]
    have htarg := hltwo
    change 3*(2*(m:ℤ)+2-target (A i) (2*m+2) (2*m-2))=cnt (A i) 2+2*z+2 at htarg
    change x+t≤2*z+2 at htwo
    change cnt (A i) 2+x+(t+u)-u≤_
    clear * - htarg htwo
    omega
  refine ⟨W,H,fun j=>⟨(hcor j).2.2.1,(hcor j).2.2.2.1,(hcor j).2.2.2.2.1,(hcor j).2.2.2.2.2⟩,
    hdegree,htwo',fun j=>⟨(hcor j).1,(hcor j).2.1⟩,fun j=>⟨(hH j).1,hH0 j⟩,?_,?_⟩
  · rw [hHs]
    clear * - ht
    omega
  · intro j hj
    have hCc := hC j
    have hBc := hB j
    have hHc := hH j
    have hj0 := (mem_filter.mp hj).2
    by_cases hA:A i j=2
    · simp [Cset,I,hj0] at hCc
      simp [I,hA] at hBc
      simp [W,hA,cOne,Cset,hj0,I,mass]
      clear * - hCc hBc
      omega
    · have hU0 := hUzero j hA
      simp [I,hA] at hHc
      simp [hA,hU0]
      clear * - hHc
      omega

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.exchange_row
