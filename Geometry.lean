module
public import LowerBase22

namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge
variable {n : ℕ}

@[expose] public def inColor (a c : ix n → ℤ) (k : ℤ) : ℤ := ∑ j,I (c j=2 ∧ a j=k)
@[expose] public def outColor (a c : ix n → ℤ) (k : ℤ) : ℤ := ∑ j,I (c j≠2 ∧ a j=k)

public theorem inColor_nn (a c : ix n → ℤ) (k : ℤ) : 0 ≤ inColor a c k :=
  sum_nonneg (fun j _=>(ind_bounds _).1)
public theorem outColor_nn (a c : ix n → ℤ) (k : ℤ) : 0 ≤ outColor a c k :=
  sum_nonneg (fun j _=>(ind_bounds _).1)

public theorem split_color (a c : ix n → ℤ) (k : ℤ) :
    inColor a c k+outColor a c k=cnt a k := by
  unfold inColor outColor cnt
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : c j=2 <;> by_cases e : a j=k <;> simp [I,h,e]

public theorem inColor_total (a c : ix n → ℤ) (ha : ∀ j,0 ≤ a j ∧ a j ≤ 2) :
    inColor a c 0+inColor a c 1+inColor a c 2=cnt c 2 := by
  unfold inColor cnt
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h := ha j
  have e : a j=0 ∨ a j=1 ∨ a j=2 := by omega
  rcases e with e|e|e <;> by_cases d : c j=2 <;> norm_num [I,e,d]

public theorem outColor_total (a c : ix n → ℤ) (ha : ∀ j,0 ≤ a j ∧ a j ≤ 2) :
    outColor a c 0+outColor a c 1+outColor a c 2=(n:ℤ)-cnt c 2 := by
  unfold outColor cnt
  rw [←sum_add_distrib,←sum_add_distrib]
  calc
    _ = ∑ j, (1-I (c j=2)) := by
      apply sum_congr rfl
      intro j _
      have h := ha j
      have e : a j=0 ∨ a j=1 ∨ a j=2 := by omega
      rcases e with e|e|e <;> by_cases d : c j=2 <;> norm_num [I,e,d]
    _ = _ := by rw [sum_sub_distrib]; simp

theorem residue_diff (a c : ix n → ℤ) (ha : ∀ j,0 ≤ a j ∧ a j ≤ 2) :
    (∑ j,a j)-((n:ℤ)+cnt c 2)=outColor a c 2-inColor a c 1-2*inColor a c 0-outColor a c 0 := by
  rw [←word_sum c,←sum_sub_distrib]
  unfold inColor outColor
  rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have h := ha j
  have e : a j=0 ∨ a j=1 ∨ a j=2 := by omega
  rcases e with e|e|e <;> by_cases d : c j=2 <;> norm_num [I,e,d,word]

public theorem defect_counts (a c : ix n → ℤ) (ha : ∀ j,0 ≤ a j ∧ a j ≤ 2)
    (hc : ∀ j,c j=0 ∨ c j=2) :
    defect a c=min (inColor a c 1+outColor a c 2+w (zcount a))
      (inColor a c 1+2*inColor a c 2+1) := by
  have h1 : (∑ j,raw (a j) 1 (c j))=inColor a c 1+outColor a c 2 := by
    unfold inColor outColor
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h := ha j
    have e : a j=0 ∨ a j=1 ∨ a j=2 := by omega
    rcases e with e|e|e <;> rcases hc j with d|d <;> norm_num [I,raw,e,d]
  have h2 : (∑ j,raw (a j) 2 (c j))=inColor a c 1+2*inColor a c 2 := by
    unfold inColor
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h := ha j
    have e : a j=0 ∨ a j=1 ∨ a j=2 := by omega
    rcases e with e|e|e <;> rcases hc j with d|d <;> norm_num [I,raw,e,d]
  unfold defect
  rw [h1,h2]

public theorem first_arm_lower (a c : ix n → ℤ) (ha : ∀ j,0 ≤ a j ∧ a j ≤ 2) :
    (n:ℤ)-cnt c 2-outColor a c 1-2 ≤ inColor a c 1+outColor a c 2+w (zcount a) := by
  have h := outColor_total a c ha
  have hz := split_color a c 0
  change inColor a c 0+outColor a c 0=zcount a at hz
  have h0 := inColor_nn a c 0
  have h1 := inColor_nn a c 1
  have h2 := outColor_nn a c 0
  have hw : zcount a-2 ≤ w (zcount a) := by
    unfold w k
    split <;> omega
  omega

@[expose] public def Near (a c : ix n → ℤ) : Prop :=
  inColor a c 0=1 ∧ outColor a c 0=1 ∧ inColor a c 1=0 ∧ outColor a c 2=0

-- Actual weak charge one on a non-T row is exactly the two-hole case;
-- the extra second-arm hypothesis is essential (A can have cheap cyclic T rows).
public theorem near_of_defect_one (a c : ix n → ℤ) (ha : ∀ j,0 ≤ a j ∧ a j ≤ 2)
    (hc : ∀ j,c j=0 ∨ c j=2)
    (hm : (∑ j,a j)%3=((n:ℤ)+cnt c 2)%3)
    (hsecond : 2 ≤ inColor a c 1+2*inColor a c 2+1)
    (hg : defect a c=1) : Near a c := by
  rw [defect_counts a c ha hc] at hg
  have h0 := inColor_nn a c 0
  have h1 := inColor_nn a c 1
  have h2 := outColor_nn a c 0
  have h3 := outColor_nn a c 2
  have hz := split_color a c 0
  change inColor a c 0+outColor a c 0=zcount a at hz
  have hsum := residue_diff a c ha
  have hw := (k_w _ (show 0 ≤ zcount a by omega)).2.2.1
  have hp := (k_w _ (show 0 ≤ zcount a by omega)).2.2.2.2
  have hfirst : inColor a c 1+outColor a c 2+w (zcount a)=1 := by omega
  by_cases e : zcount a=0
  · have hw0 : w (zcount a)=0 := by rw [e]; decide
    omega
  have hw1 : w (zcount a)=1 := by have := hp (by omega); omega
  have hz2 : zcount a=2 := by
    unfold w k at hw1
    split at hw1 <;> omega
  unfold Near
  omega

theorem near_defect (a c : ix n → ℤ) (ha : ∀ j,0 ≤ a j ∧ a j ≤ 2)
    (hc : ∀ j,c j=0 ∨ c j=2) (hn : Near a c) (hf : 4 ≤ cnt c 2) :
    defect a c=1 := by
  obtain ⟨h0,h1,h2,h3⟩ := hn
  have hz := split_color a c 0
  change inColor a c 0+outColor a c 0=zcount a at hz
  have hin := inColor_total a c ha
  have hz2 : zcount a=2 := by omega
  rw [defect_counts a c ha hc,hz2,show w 2=1 by decide]
  omega

public theorem near_counts (a c : ix n → ℤ) (ha : ∀ j,0 ≤ a j ∧ a j ≤ 2) (hn : Near a c) :
    cnt a 1=(n:ℤ)-cnt c 2-1 ∧ cnt a 2=cnt c 2-1 ∧ zcount a=2 ∧
    outColor a c 1=(n:ℤ)-cnt c 2-1 := by
  obtain ⟨h0,h1,h2,h3⟩ := hn
  have hin := inColor_total a c ha
  have hout := outColor_total a c ha
  have hone := split_color a c 1
  have htwo := split_color a c 2
  have hz := split_color a c 0
  change inColor a c 0+outColor a c 0=zcount a at hz
  omega

-- A support J extracted directly from the secondary repeated-column witness.
noncomputable def secCols (A : ix n → ix n → ℤ) (u v : ix n → ℤ) : Finset (ix n) :=
  by classical exact univ.filter (fun j=>u j≠0 ∧ repeated (Tr (opp A) j) v)
theorem secCols_card (A : ix n → ix n → ℤ) (u v : ix n → ℤ) :
    ((secCols A u v).card:ℤ)=repeatCount (Tr (opp A)) u v := by
  classical
  rw [←MyersonSupportZeroBoost.sum_indicator (secCols A u v)]
  unfold repeatCount
  apply sum_congr rfl
  intro j _
  simp [secCols]

theorem secCols_val (A : ix n → ix n → ℤ) (u v : ix n → ℤ)
    (ha : Residues A) (i j : ix n) (hj : j∈secCols A u v) :
    A i j=if v i=2 then 1 else 2 := by
  classical
  have h : u j≠0 ∧ repeated (Tr (opp A) j) v := by simpa [secCols] using hj
  have hh := h.2 i
  change (-A i j)%3=word v i at hh
  have hA := ha i j
  by_cases e : v i=2 <;> simp [word,e] at hh ⊢ <;> omega

public theorem secCols_le_primary (A : ix n → ix n → ℤ) (c u v : ix n → ℤ)
    (hJ : ∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2) :
    repeatCount (Tr (opp A)) u v ≤ cnt c 2 := by
  classical
  unfold repeatCount cnt
  apply sum_le_sum
  intro j _
  by_cases e : u j≠0 ∧ repeated (Tr (opp A) j) v
  · simp [I,e,hJ j e]
  · simpa [I,e] using (ind_bounds (c j=2)).1

public theorem secCols_inColor (A : ix n → ix n → ℤ) (c u v : ix n → ℤ)
    (ha : Residues A) (hJ : ∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2)
    (i : ix n) :
    (v i=2 → repeatCount (Tr (opp A)) u v ≤ inColor (A i) c 1) ∧
    (v i≠2 → repeatCount (Tr (opp A)) u v ≤ inColor (A i) c 2) := by
  classical
  rw [←secCols_card A u v,←MyersonSupportZeroBoost.sum_indicator (secCols A u v)]
  constructor <;> intro h
  · unfold inColor
    apply sum_le_sum
    intro j _
    by_cases e : j∈secCols A u v
    · have he : u j≠0 ∧ repeated (Tr (opp A) j) v := by simpa [secCols] using e
      have hv := secCols_val A u v ha i j e
      simp [I,e,hJ j he,h] at hv ⊢
      simp [I,hJ j he,hv]
    · simpa [I,e] using (ind_bounds (c j=2 ∧ A i j=1)).1
  · unfold inColor
    apply sum_le_sum
    intro j _
    by_cases e : j∈secCols A u v
    · have he : u j≠0 ∧ repeated (Tr (opp A) j) v := by simpa [secCols] using e
      have hv := secCols_val A u v ha i j e
      simp [h] at hv
      simp [I,e,hJ j he,hv]
    · simpa [I,e] using (ind_bounds (c j=2 ∧ A i j=2)).1

public theorem T_zero_count (A : ix n → ix n → ℤ) (c v : ix n → ℤ) (i : ix n) (hi : v i=2) :
    (n:ℤ)-cnt c 2-hitCount A c v ≤ outColor (A i) c 0 := by
  classical
  have hh : (∑ j,(I (c j=2)+I (c j≠2 ∧ A i j=0)+I (c j≠2 ∧ ∃ k,v k=2 ∧ A k j≠0))) ≥ (n:ℤ) := by
    calc
      _  ≥  ∑ _j : ix n,(1:ℤ) := by
        apply sum_le_sum
        intro j _
        by_cases e : c j=2
        · simp [I,e]
        · by_cases e' : A i j=0
          · simpa [I,e,e'] using (ind_bounds (∃ k,v k=2 ∧ A k j≠0)).1
          · have hhit : ∃ k,v k=2 ∧ A k j≠0 := ⟨i,hi,e'⟩
            simp [I,e,e',hhit]
      _ = _ := by simp
  rw [sum_add_distrib,sum_add_distrib] at hh
  change cnt c 2+outColor (A i) c 0+hitCount A c v ≥ (n:ℤ) at hh
  omega

-- Marked rows are the complement of the exact, nonexceptional repeated set.
@[expose] public def Marked (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (i : ix n) : Prop :=
  ¬(r i≠0 ∧ repeated (A i) c)
@[expose] public noncomputable def lowCount (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : ℤ :=
  by classical exact ∑ i,I (Marked A r c i ∧ cnt (A i) 1 ≤ 2)
@[expose] public noncomputable def nearCount (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : ℤ :=
  by classical exact ∑ i,I (Marked A r c i ∧ Near (A i) c)
@[expose] public def Bad (A : ix n → ix n → ℤ) (r c v : ix n → ℤ) (i : ix n) : Prop :=
  Marked A r c i ∧ v i≠2 ∧ outColor (A i) c 1 ≤ inColor (A i) c 1-2
@[expose] public noncomputable def badCount (A : ix n → ix n → ℤ) (r c v : ix n → ℤ) : ℤ :=
  by classical exact ∑ i,I (Bad A r c v i)

public theorem marked_count (A : ix n → ix n → ℤ) (r c : ix n → ℤ) :
    (by classical exact (∑ i,I (Marked A r c i))=(n:ℤ)-repeatCount A r c) := by
  classical
  unfold repeatCount Marked
  rw [←show (∑ _i : ix n,(1:ℤ))=(n:ℤ) by simp,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : r i≠0 ∧ repeated (A i) c <;> simp [I,h]

-- Both actual cuts enter this theorem. It proves the expensive low-one
-- count and both corrected LOW near-row resource bounds from the matrix,
-- not from assumed scalar inequalities.
public theorem canonical_resource_bounds (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hm6 : 6 ≤ m)
    (ha : Residues A) (hm : Margins A 0)
    (r c u v : ix n → ℤ)
    (h1 : WeakCert A r c) (h2 : WeakCert (Tr (opp A)) u v)
    (hJ : ∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2)
    (hR : ∀ i, r i≠0 ∧ repeated (A i) c → v i≠2)
    (hf4 : 4 ≤ cnt c 2)
    (hhit : hitCount A c v ≤ repeatCount (Tr (opp A)) u v-3*cnt v 2+1)
    (hr4 : 4 ≤ (n:ℤ)-repeatCount A r c) :
    let h := repeatCount A r c
    let f := cnt c 2
    let j := repeatCount (Tr (opp A)) u v
    let s := cnt v 2
    let rr := (n:ℤ)-h
    let q := lowCount A r c
    let r0 := rr-nearCount A r c
    let b := badCount A r c v
    2*j*(q-1) ≤ h-3*f ∧ 6*q ≤ h-3*f+6 ∧
      (h<(2*(m:ℤ)+3) → 3*f-1 ≤ h-r0 ∧ s+3*b+8 ≤ h-r0) := by
  classical
  dsimp
  let h := repeatCount A r c
  let f := cnt c 2
  let j := repeatCount (Tr (opp A)) u v
  let s := cnt v 2
  let rr := (n:ℤ)-h
  let q := lowCount A r c
  let nu := nearCount A r c
  let b := badCount A r c v
  have hc := h1.2.1
  have he := h1.2.2.1
  have hfmod : f%3=1 := h1.2.2.2.2.1
  have hg : G A r c ≤ (n:ℤ)-3*f-1 := h1.2.2.2.2.2.1
  have hh : 3*f ≤ h := h1.2.2.2.2.2.2.1
  have hs : 1 ≤ s := h2.2.2.2.1
  have hj : 3*s ≤ j := h2.2.2.2.2.2.2.1
  have hjf : j ≤ f := secCols_le_primary A c u v hJ
  have hhit' : hitCount A c v ≤ j-3*s+1 := hhit
  have hff : 4 ≤ f := hf4
  have hrr : 4 ≤ rr := hr4
  have hnrr : h+rr=(n:ℤ) := by dsimp [rr]; ring
  have hn4 : (n:ℤ)-f-4 ≥ 2*j+1 := by
    by_cases e : rr=4
    · have hh' : 3*f+1 ≤ h := by omega
      omega
    · omega
  have hmarkedT (i : ix n) (hi : v i=2) : Marked A r c i := by
    intro e
    exact hR i e hi
  have hTcharge (i : ix n) (hi : v i=2) : j+1 ≤ defect (A i) c := by
    have hinColor : j ≤ inColor (A i) c 1 := (secCols_inColor A c u v ha hJ i).1 hi
    have hzero := T_zero_count A c v i hi
    have hz := split_color (A i) c 0
    change inColor (A i) c 0+outColor (A i) c 0=zcount (A i) at hz
    have hn0 := inColor_nn (A i) c 0
    have htw := inColor_nn (A i) c 2
    have hout := outColor_nn (A i) c 2
    have hzero' : 0<zcount (A i) := by omega
    have hw := (k_w _ hzero'.le).2.2.2.2 hzero'
    rw [defect_counts (A i) c (ha i) hc]
    omega
  have hNonTsecond (i : ix n) (hi : v i≠2) :
      2*j+1 ≤ inColor (A i) c 1+2*inColor (A i) c 2+1 := by
    have hinColor : j ≤ inColor (A i) c 2 := (secCols_inColor A c u v ha hJ i).2 hi
    have hnn := inColor_nn (A i) c 1
    omega
  have hLowNonT (i : ix n) (hi : cnt (A i) 1 ≤ 2) : v i≠2 := by
    intro e
    have hinColor : j ≤ inColor (A i) c 1 := (secCols_inColor A c u v ha hJ i).1 e
    have hsplit := split_color (A i) c 1
    have hnn := outColor_nn (A i) c 1
    omega
  have hLow (i : ix n) (hi : cnt (A i) 1 ≤ 2) : 2*j+1 ≤ defect (A i) c := by
    have hsplit := split_color (A i) c 1
    have hn0 := inColor_nn (A i) c 1
    have hfirst := first_arm_lower (A i) c (ha i)
    have hsecond := hNonTsecond i (hLowNonT i hi)
    rw [defect_counts (A i) c (ha i) hc]
    change min _ _ ≥ 2*j+1
    omega
  have hNonrep (i : ix n) (hi : r i≠0) (hmk : Marked A r c i) :
      1 ≤ defect (A i) c := by
    have hn := defect_nonneg (A i) c
    have hne : defect (A i) c≠0 := by
      intro e
      exact hmk ⟨hi,(defect_zero_iff (A i) c (ha i) hc).1 e⟩
    omega
  have hweight (i : ix n) :
      I (Marked A r c i)+2*j*I (Marked A r c i ∧ cnt (A i) 1 ≤ 2) ≤ 
        I (r i≠0)*defect (A i) c+(2*j+1)*I (r i=0) := by
    by_cases e : r i=0
    · by_cases d : cnt (A i) 1 ≤ 2 <;> simp [I,Marked,e,d] <;> omega
    · by_cases d : Marked A r c i
      · by_cases l : cnt (A i) 1 ≤ 2
        · have hl := hLow i l
          simpa [I,e,d,l,add_comm] using hl
        · have hl := hNonrep i e d
          simpa [I,e,d,l] using hl
      · simpa [I,e,d] using defect_nonneg (A i) c
  have hw := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hweight i)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,marked_count] at hw
  change rr+2*j*q ≤ G A r c+(2*j+1)*cnt r 0 at hw
  have he' : (2*j+1)*cnt r 0 ≤ 2*j+1 := by
    have := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*j+1 by omega)
    simpa using this
  have hq : 2*j*(q-1) ≤ h-3*f := by linarith
  have hq6 : 6*q ≤ h-3*f+6 := by
    by_cases e : q ≤ 1
    · omega
    · have hh' := mul_nonneg (show 0 ≤ 2*j-6 by omega) (show 0 ≤ q-1 by omega)
      nlinarith
  refine ⟨hq,hq6,?_⟩
  intro hlo
  have hrf : f<rr := by omega
  have hBad (i : ix n) (hi : Bad A r c v i) : 2*j+1 ≤ defect (A i) c := by
    have hf' := inColor_total (A i) c (ha i)
    have hn0 := inColor_nn (A i) c 0
    have hn2 := inColor_nn (A i) c 2
    have hfirst := first_arm_lower (A i) c (ha i)
    have hsecond := hNonTsecond i hi.2.1
    have hout := hi.2.2
    rw [defect_counts (A i) c (ha i) hc]
    omega
  have hNearNonT (i : ix n) (hi : Near (A i) c) : v i≠2 := by
    intro e
    have hinColor : j ≤ inColor (A i) c 1 := (secCols_inColor A c u v ha hJ i).1 e
    have hn := hi.2.2.1
    omega
  have hNearNotBad (i : ix n) (hi : Near (A i) c) : ¬Bad A r c v i := by
    intro e
    have hn := outColor_nn (A i) c 1
    have hz := hi.2.2.1
    have hd := e.2.2
    omega
  have hNotNear (i : ix n) (hi : r i≠0) (hmk : Marked A r c i)
      (hT : v i≠2) (hN : ¬Near (A i) c) : 2 ≤ defect (A i) c := by
    have h1 := hNonrep i hi hmk
    by_contra e
    have hg1 : defect (A i) c=1 := by omega
    have hmod := hm.1 i
    have hmod' : (∑ j,A i j)%3=((n:ℤ)+cnt c 2)%3 := by omega
    have hsec := hNonTsecond i hT
    exact hN (near_of_defect_one (A i) c (ha i) hc hmod' (by omega) hg1)
  have hweight2 (i : ix n) :
      2*I (Marked A r c i)-I (Marked A r c i ∧ Near (A i) c)+(j-1)*I (v i=2)
       ≤  I (r i≠0)*defect (A i) c+(j+1)*I (r i=0) := by
    by_cases e : r i=0
    · by_cases t : v i=2
      · have hn : ¬Near (A i) c := fun hn=>hNearNonT i hn t
        simp [I,Marked,e,t,hn]
        omega
      · by_cases d : Near (A i) c <;> simp [I,Marked,e,t,d] <;> omega
    · by_cases d : Marked A r c i
      · by_cases t : v i=2
        · have hn : ¬Near (A i) c := fun hn=>hNearNonT i hn t
          have hT := hTcharge i t
          simp [I,e,d,t,hn]
          omega
        · by_cases nn : Near (A i) c
          · simpa [I,e,d,t,nn] using hNonrep i e d
          · simpa [I,e,d,t,nn] using hNotNear i e d t nn
      · have t : v i≠2 := fun t=>d (hmarkedT i t)
        simpa [I,e,d,t] using defect_nonneg (A i) c
  have hw2 := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hweight2 i)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,marked_count] at hw2
  change 2*rr-nu+(j-1)*s ≤ G A r c+(j+1)*cnt r 0 at hw2
  have he2 : (j+1)*cnt r 0 ≤ j+1 := by
    have := mul_le_mul_of_nonneg_left he (show 0 ≤ j+1 by omega)
    simpa using this
  have hgap : 3*f+(j-1)*s-j ≤ h-(rr-nu) := by linarith
  have hweight3 (i : ix n) :
      2*I (Marked A r c i)-I (Marked A r c i ∧ Near (A i) c)+(j-1)*I (v i=2)
      +(2*j-1)*I (Bad A r c v i)
       ≤  I (r i≠0)*defect (A i) c+(2*j+1)*I (r i=0) := by
    by_cases e : Bad A r c v i
    · have d := e.1
      have t := e.2.1
      have nn : ¬Near (A i) c := fun h=>hNearNotBad i h e
      by_cases he : r i=0
      · simp [I,e,d,t,nn,he]
        omega
      · have hh := hBad i e
        simp [I,e,d,t,nn,he]
        omega
    · have h := hweight2 i
      have he : (j+1)*I (r i=0) ≤ (2*j+1)*I (r i=0) := by
        apply mul_le_mul_of_nonneg_right (by omega)
        exact (ind_bounds _).1
      calc
        _ = 2*I (Marked A r c i)-I (Marked A r c i ∧ Near (A i) c)+(j-1)*I (v i=2) := by simp [I,e]
        _ ≤ I (r i≠0)*defect (A i) c+(j+1)*I (r i=0) := h
        _ ≤ _ := by linarith
  have hw3 := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hweight3 i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,marked_count] at hw3
  change 2*rr-nu+(j-1)*s+(2*j-1)*b ≤ G A r c+(2*j+1)*cnt r 0 at hw3
  have hb : 0 ≤ b := sum_nonneg (fun i _=>(ind_bounds _).1)
  have hgapB : 0<b → 3*f+(j-1)*s+(2*j-1)*b-2*j ≤ h-(rr-nu) := by
    intro _
    linarith
  exact MyersonSupportLowerReserve.near_gap_bounds f j s b (h-(rr-nu)) hff hs hj hjf hb hgap hgapB

end MyersonSupportNested
#print axioms MyersonSupportNested.near_of_defect_one
#print axioms MyersonSupportNested.canonical_resource_bounds
