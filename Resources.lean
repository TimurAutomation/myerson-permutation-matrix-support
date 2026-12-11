module
public import Marked

namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportBlockFactor
variable {n : ℕ}

@[expose] public def markCnt (A : ix n → ix n → ℤ) (R : Finset (ix n)) (j : ix n) (k : ℤ) : ℤ :=
  ∑ i,I (i∉R ∧ A i j=k)

public theorem markCnt_nn (A : ix n → ix n → ℤ) (R : Finset (ix n)) (j : ix n) (k : ℤ) :
    0 ≤ markCnt A R j k := sum_nonneg (fun i _=>(ind_bounds _).1)

public theorem markCnt_total (A : ix n → ix n → ℤ) (R : Finset (ix n)) (j : ix n) (ha : Residues A) :
    markCnt A R j 0+markCnt A R j 1+markCnt A R j 2=(n:ℤ)-(R.card:ℤ) := by
  unfold markCnt
  rw [←sum_add_distrib,←sum_add_distrib,←MyersonSupportZeroBoost.sum_indicator R,
      ←show (∑ _i : ix n,(1:ℤ))=(n:ℤ) by simp,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := ha i j
  have e : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
  rcases e with e|e|e <;> by_cases d : i∈R <;> norm_num [I,e,d]

public theorem col_count (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (hrep : ∀ i∈R,∀ j,A i j=word c j) (j : ix n) (k : ℤ) :
    cnt (fun i=>A i j) k=markCnt A R j k+I (word c j=k)*(R.card:ℤ) := by
  unfold cnt markCnt
  rw [←MyersonSupportZeroBoost.sum_indicator R,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : i∈R
  · simp [I,e,hrep i e j]
  · simp [I,e]

public theorem column_target_out (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (hrep : ∀ i∈R,∀ j,A i j=word c j) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (ha : Residues A) (hm : Margins A 0)
    (j : ix n) (hj : c j≠2) :
    3*target (fun i=>A i j) (2*m+3) (2*m)=2*(R.card:ℤ)+2*markCnt A R j 1+markCnt A R j 2+3 ∧
    3*(((2*m+3:ℕ):ℤ)-target (fun i=>A i j) (2*m+3) (2*m))=
      markCnt A R j 2+2*markCnt A R j 0+2 := by
  have ht := MyersonSupportZeroBoost.positive_line (fun i=>A i j) m hn (fun i=>ha i j) (hm.2 j)
  have h1 := col_count A R c hrep j 1
  have h2 := col_count A R c hrep j 2
  have h0 := col_count A R c hrep j 0
  simp [word,hj,I] at h0 h1 h2
  have hmass : (∑ i,base (A i j))=2*cnt (fun i=>A i j) 1+cnt (fun i=>A i j) 2 := by
    unfold cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have h := ha i j
    have e : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
    rcases e with e|e|e <;> norm_num [base,I,e]
  rw [hmass,h1,h2] at ht
  have hsum := markCnt_total A R j ha
  push_cast at ht ⊢
  omega

noncomputable def zeroCols (A : ix n → ix n → ℤ) (c v : ix n → ℤ) : Finset (ix n) :=
  by classical exact univ.filter (fun j=>c j≠2 ∧ ∀ i,v i=2 → A i j=0)

theorem zeroCols_card (A : ix n → ix n → ℤ) (c v : ix n → ℤ) :
    ((zeroCols A c v).card:ℤ)=(n:ℤ)-cnt c 2-hitCount A c v := by
  classical
  rw [←MyersonSupportZeroBoost.sum_indicator (zeroCols A c v)]
  unfold cnt hitCount
  rw [←show (∑ _j : ix n,(1:ℤ))=(n:ℤ) by simp,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : c j=2
  · simp [I,zeroCols,e]
  · by_cases h : ∃ i,v i=2 ∧ A i j≠0
    · obtain ⟨i,hi,hn⟩ := h
      have hbad : ¬(∀ k,v k=2 → A k j=0) := fun h=>hn (h i hi)
      simp [I,zeroCols,e,hbad,show ∃ k,v k=2 ∧ A k j≠0 from ⟨i,hi,hn⟩]
    · have hgood : ∀ k,v k=2 → A k j=0 := by
        intro k hk
        by_contra hn
        exact h ⟨k,hk,hn⟩
      simp [I,zeroCols,e,h,hgood]

noncomputable def shortRows (A : ix n → ix n → ℤ) (R : Finset (ix n)) : Finset (ix n) :=
  by classical exact (lowRows A R).filter (fun i=>¬Long A R i)

theorem shortRows_spec (A : ix n → ix n → ℤ) (R : Finset (ix n)) (i : ix n) :
    i∈shortRows A R ↔ i∉R ∧ cnt (A i) 1 ≤ 2 ∧ cnt (A i) 2<3*((lowRows A R).card:ℤ) := by
  classical
  constructor
  · intro h
    have hmem := Finset.mem_filter.mp h
    have hL : i∉R ∧ cnt (A i) 1≤2 := by simpa [lowRows] using hmem.1
    have hb : ¬(3*((lowRows A R).card:ℤ) ≤ cnt (A i) 2) := fun e=>hmem.2 ⟨hmem.1,e⟩
    exact ⟨hL.1,hL.2,by omega⟩
  · rintro ⟨hi,ha,hb⟩
    have hL : i∈lowRows A R := by simp [lowRows,hi,ha]
    have hN : ¬Long A R i := fun e=>by have hh := e.2; omega
    exact Finset.mem_filter.mpr ⟨hL,hN⟩

theorem shortRows_card_le (A : ix n → ix n → ℤ) (R : Finset (ix n)) :
    (shortRows A R).card ≤ (lowRows A R).card := by
  classical
  exact card_le_card (filter_subset _ _)

theorem shortRows_near_bound (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (ha : Residues A) (hh : 3*cnt c 2 ≤ repeatCount A r c)
    (hf : 4 ≤ cnt c 2) (hle : repeatCount A r c ≤ (n:ℤ)) :
    ((shortRows A (ordRows A r c)).card:ℤ) ≤
      (n:ℤ)-repeatCount A r c-nearCount A r c := by
  classical
  let R := ordRows A r c
  have hpt (i : ix n) : I (i∈shortRows A R)+I (Marked A r c i ∧ Near (A i) c) ≤ I (Marked A r c i) := by
    by_cases e : i∈shortRows A R
    · have hh' := (shortRows_spec A R i).1 e
      have hmk : Marked A r c i := fun h=>hh'.1 ((ordRows_mem A r c i).2 h)
      have hN : ¬Near (A i) c := by
        intro hn
        have hn' := near_counts (A i) c (ha i) hn
        omega
      simp [I,e,hmk,hN]
    · by_cases hmk : Marked A r c i <;> by_cases hN : Near (A i) c <;> simp [I,e,hmk,hN]
  have hp := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hpt i)
  rw [sum_add_distrib,MyersonSupportZeroBoost.sum_indicator,marked_count] at hp
  change ((shortRows A R).card:ℤ)+nearCount A r c ≤ (n:ℤ)-repeatCount A r c at hp
  change ((shortRows A R).card:ℤ) ≤ (n:ℤ)-repeatCount A r c-nearCount A r c
  omega

-- Finite integer capacities realize every intermediate total.
public theorem allocate_int {α : Type*} [DecidableEq α] (S : Finset α) (cap : α → ℤ) (T : ℤ)
    (hcap : ∀ i∈S,0 ≤ cap i) (hT : 0 ≤ T ∧ T ≤ ∑ i∈S,cap i) :
    ∃ w : α → ℤ, (∀ i∈S,0 ≤ w i ∧ w i ≤ cap i) ∧
      (∀ i,i∉S → w i=0) ∧ (∑ i∈S,w i)=T := by
  classical
  induction S using Finset.induction_on generalizing T with
  | empty =>
      have ht : T=0 := by
        have h0 : 0≤T ∧ T≤0 := by simpa using hT
        omega
      exact ⟨fun _=>0,by simp,by simp,by simp [ht]⟩
  | @insert a S ha ih =>
      have hcapA := hcap a (mem_insert_self a S)
      have hcapS : ∀ i∈S,0 ≤ cap i := fun i hi=>hcap i (mem_insert_of_mem hi)
      let v := min T (cap a)
      have hv : 0 ≤ v ∧ v ≤ T ∧ v ≤ cap a := by dsimp [v]; omega
      have hsum := hT.2
      rw [sum_insert ha] at hsum
      have hT' : 0 ≤ T-v ∧ T-v ≤ ∑ i∈S,cap i := by
        have hn : 0 ≤ ∑ i∈S,cap i := sum_nonneg hcapS
        dsimp [v]
        omega
      obtain ⟨w,hw,hzero,hsumw⟩ := ih (T-v) hcapS hT'
      let W i := if i=a then v else w i
      refine ⟨W,?_,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with e|e
        · subst i
          simp [W,hv.1,hv.2.2]
        · have hn : i≠a := fun h=>ha (h ▸ e)
          simpa [W,hn] using hw i e
      · intro i hi
        have hn : i≠a := fun h=>hi (h ▸ mem_insert_self a S)
        have hs : i∉S := fun h=>hi (mem_insert_of_mem h)
        simp [W,hn,hzero i hs]
      · rw [sum_insert ha]
        have hsum' : (∑ i∈S,W i)=(∑ i∈S,w i) := by
          apply sum_congr rfl
          intro i hi
          have hn : i≠a := fun h=>ha (h ▸ hi)
          simp [W,hn]
        rw [hsum',hsumw]
        simp [W]

-- Allocate all U, then V on distinct surviving positive columns.  A column
-- of D can disappear only by consuming at least one unit of U.
theorem allocate_repairs (cap : ix n → ℤ) (D : Finset (ix n)) (U V : ℤ)
    (hc : ∀ j,0 ≤ cap j) (hD : ∀ j∈D,1 ≤ cap j)
    (hU : 0 ≤ U ∧ U ≤ ∑ j,cap j/2)
    (hV : 0 ≤ V ∧ V ≤ (D.card:ℤ)-U) :
    ∃ u v : ix n → ℤ, (∀ j,0 ≤ u j ∧ 0 ≤ v j ∧ v j ≤ 1 ∧ 2*u j+v j ≤ cap j) ∧
      (∑ j,u j)=U ∧ (∑ j,v j)=V := by
  classical
  obtain ⟨u,hu,hu0,husum⟩ := allocate_int (univ : Finset (ix n)) (fun j=>cap j/2) U
    (fun j _=>by have := hc j; omega) hU
  have hu' (j : ix n) : 0 ≤ u j ∧ 2*u j ≤ cap j := by
    have h := hu j (mem_univ j)
    omega
  let E := D.filter (fun j=>1 ≤ cap j-2*u j)
  have hcount (j : ix n) : I (j∈D) ≤ I (j∈E)+u j := by
    by_cases hj : j∈D
    · by_cases he : 1 ≤ cap j-2*u j
      · simp [I,E,hj,he,(hu' j).1]
      · have hp := hD j hj
        have h0 := hu' j
        simp [I,E,hj,he]
        omega
    · have h0 := (hu' j).1
      simp [I,E,hj,h0]
  have hsum := sum_le_sum (s:=univ) (fun j (_:j∈univ)=>hcount j)
  rw [sum_add_distrib,MyersonSupportZeroBoost.sum_indicator,MyersonSupportZeroBoost.sum_indicator,husum] at hsum
  have hcard : V.toNat ≤ E.card := by omega
  obtain ⟨S,hSE,hS⟩ := exists_subset_card_eq hcard
  let v (j : ix n) := I (j∈S)
  refine ⟨u,v,?_,husum,?_⟩
  · intro j
    have h0 := hu' j
    by_cases h : j∈S
    · have he : 1 ≤ cap j-2*u j := (mem_filter.mp (hSE h)).2
      simp [v,I,h,h0.1]
      omega
    · simp [v,I,h,h0.1,h0.2]
  · rw [show (∑ j,v j)=(S.card:ℤ) from MyersonSupportZeroBoost.sum_indicator S,hS]
    omega

@[expose] public def residualCap (A : ix n → ix n → ℤ) (c : ix n → ℤ) (m : ℕ)
    (X : ix n → ix n → ℤ) (j : ix n) : ℤ :=
  if c j=2 then 0 else ((2*m+3:ℕ):ℤ)-target (fun i=>A i j) (2*m+3) (2*m)-colLoad X j

public structure ColumnRepairs (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (m : ℕ) (M : MarkedProfiles A R c m) where
  uc : ix n → ℤ
  vc : ix n → ℤ
  caps : ∀ j,0 ≤ uc j ∧ 0 ≤ vc j ∧ vc j ≤ 1 ∧
    2*uc j+vc j ≤ residualCap A c m M.X j
  zeroC : ∀ j,c j=2 → uc j=0 ∧ vc j=0
  sumU : (∑ j,uc j)=∑ i,M.ur i
  sumV : (∑ j,vc j)=∑ i,M.vr i

-- All resource inequalities are derived here from the actual canonical
-- matrix and actual rounded/trimmed marked bits, not a capacity oracle.
public theorem canonical_repairs (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hm6 : 6 ≤ m)
    (ha : Residues A) (hm : Margins A 0)
    (r c u v : ix n → ℤ)
    (h1 : WeakCert A r c) (h2 : WeakCert (Tr (opp A)) u v)
    (hJ : ∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2)
    (hR : ∀ i, r i≠0 ∧ repeated (A i) c → v i≠2)
    (hf4 : 4 ≤ cnt c 2)
    (hF : (∑ i,∑ j,I (c j=2 ∧ A i j=1)) ≤ (n:ℤ)-2*cnt c 2-1)
    (hhit : hitCount A c v ≤ repeatCount (Tr (opp A)) u v-3*cnt v 2+1)
    (M : MarkedProfiles A (ordRows A r c) c m) :
    Nonempty (ColumnRepairs A (ordRows A r c) c m M) := by
  classical
  let R := ordRows A r c
  let h : ℤ := R.card
  let f := cnt c 2
  let j := repeatCount (Tr (opp A)) u v
  let s := cnt v 2
  let rr := (n:ℤ)-h
  let N := (n:ℤ)-f
  let q : ℤ := (lowRows A R).card
  let Q := shortRows A R
  let p : ℤ := Q.card
  let D := zeroCols A c v
  let d : ℤ := D.card
  let cap := residualCap A c m M.X
  let U := ∑ i,M.ur i
  let V := ∑ i,M.vr i
  let Z := ∑ k,if c k≠2 then markCnt A R k 0 else 0
  have hH : h=repeatCount A r c := ordRows_card A r c
  have h3 : 3*f ≤ h := by rw [hH]; exact h1.2.2.2.2.2.2.1
  have hjf : j ≤ f := secCols_le_primary A c u v hJ
  have hs : 1 ≤ s := h2.2.2.2.1
  have hsmod : s%3=1 := h2.2.2.2.2.1
  have hj : 3*s ≤ j := h2.2.2.2.2.2.2.1
  have hf : 4 ≤ f := hf4
  have hrep (i : ix n) (hi : i∈R) (k : ix n) : A i k=word c k :=
    ((ordRows_mem A r c i).1 hi).2 k
  have hth := canonical_thresholds A m hn hm6 ha hm r c u v h1 h2 hJ hR hf4 hhit
  dsimp at hth
  rw [←hH] at hth
  change f ≤ (m:ℤ) ∧ 1 ≤ rr ∧ 2*q+5 ≤ 2*(m:ℤ)+3 ∧
    0 ≤ N-3*q-7 ∧ 0 ≤ 3*N-2*j-9*q-13 ∧
    (h<2*(m:ℤ)+3 → 6*q ≤ h-3*f+6 ∧ 3*f-1 ≤ h-(rr-nearCount A r c) ∧
      s+3*badCount A r c v+8 ≤ h-(rr-nearCount A r c)) at hth
  have hD : d=(n:ℤ)-f-hitCount A c v := zeroCols_card A c v
  have hDlow : N-j+3*s-1 ≤ d := by dsimp [N]; omega
  have hqT : q+s ≤ rr := by
    have hp := lowRows_T_bound A r c u v ha h2 hJ hR
    rw [←hH] at hp
    exact hp
  have hpq : p ≤ q := by
    dsimp [p,Q,q]
    exact_mod_cast shortRows_card_le A R
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hU0 (i : ix n) : 0 ≤ M.ur i := by
    by_cases e : i∈R
    · rw [(M.ordinaryZero i e).2.1]
    · exact (M.rowQuotas i e).2.2.1
  have hV0 (i : ix n) : 0 ≤ M.vr i := by
    by_cases e : i∈R
    · rw [(M.ordinaryZero i e).2.2]
    · exact (M.rowQuotas i e).2.2.2.2.1
  have hUsum : 0 ≤ U ∧ U ≤ p := by
    refine ⟨sum_nonneg (fun i _=>hU0 i),?_⟩
    rw [show p=(∑ i,I (i∈Q)) from (MyersonSupportZeroBoost.sum_indicator Q).symm]
    apply sum_le_sum
    intro i _
    by_cases e : 0<M.ur i
    · have he := M.positiveShort i e
      have hmem : i∈Q := Finset.mem_filter.mpr he
      have hR' : i∉R := by
        intro hi
        have hh := (M.ordinaryZero i hi).2.1
        omega
      have hle := (M.rowQuotas i hR').2.2.2.1
      simp [I,hmem,hle]
    · have hh := hU0 i
      have hi := (ind_bounds (i∈Q)).1
      omega
  have hVsum : 0 ≤ V ∧ 3*V ≤ (n:ℤ)-2*f-1 := by
    refine ⟨sum_nonneg (fun i _=>hV0 i),?_⟩
    have hrow (i : ix n) : 3*M.vr i ≤ inColor (A i) c 1 := by
      by_cases e : i∈R
      · rw [(M.ordinaryZero i e).2.2]
        simp [inColor_nn]
      · exact (M.rowQuotas i e).2.2.2.2.2.1
    have hsum := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hrow i)
    rw [←mul_sum] at hsum
    change 3*V≤∑ i,∑ k,I (c k=2 ∧ A i k=1) at hsum
    omega
  have hDslots : V ≤ d-U := by
    by_cases hi : 2*(m:ℤ)+3 ≤ h
    · dsimp [rr,N] at *
      omega
    · have hgap := (hth.2.2.2.2.2 (by omega)).2.1
      have hp' : p ≤ rr-nearCount A r c := by
        dsimp [p,Q,rr]
        rw [hH]
        exact shortRows_near_bound A r c ha h1.2.2.2.2.2.2.1 hf4 (repeatCount_le_size A r c)
      have hn0 : 0 ≤ nearCount A r c := sum_nonneg (fun i _=>(ind_bounds _).1)
      dsimp [rr,N] at *
      omega
  have hcap3 (k : ix n) (hk : c k≠2) :
      3*cap k=markCnt A R k 2+2*markCnt A R k 0+2-3*colLoad M.X k := by
    have h := (column_target_out A R c hrep m hn ha hm k hk).2
    simp only [cap,residualCap,hk,if_false]
    omega
  have hYle (k : ix n) : colLoad M.X k ≤ colLoad M.X0 k :=
    sum_le_sum (fun i _=>(M.trimBits i k).2)
  have hcap0 (k : ix n) : 0 ≤ cap k := by
    by_cases hk : c k=2
    · simp [cap,residualCap,hk]
    · have h := hcap3 k hk
      have hb := (M.roundedCol k).2
      have hz := markCnt_nn A R k 0
      have he := hYle k
      change 3*colLoad M.X0 k ≤ markCnt A R k 2+3 at hb
      omega
  have hDzero (k : ix n) (hk : k∈D) : s ≤ markCnt A R k 0 := by
    have hmem : c k≠2 ∧ ∀ i,v i=2 → A i k=0 := by simpa [D,zeroCols] using hk
    unfold s cnt markCnt
    apply sum_le_sum
    intro i _
    by_cases e : v i=2
    · have hi : i∉R := fun hi=>hR i ((ordRows_mem A r c i).1 hi) e
      simp [I,e,hi,hmem.2 i e]
    · simpa [I,e] using (ind_bounds (i∉R ∧ A i k=0)).1
  have hDcap (k : ix n) (hk : k∈D) : 1 ≤ cap k ∧ (4≤s → 3≤cap k) := by
    have hmem : c k≠2 ∧ ∀ i,v i=2 → A i k=0 := by simpa [D,zeroCols] using hk
    have h := hcap3 k hmem.1
    have hb := (M.roundedCol k).2
    change 3*colLoad M.X0 k ≤ markCnt A R k 2+3 at hb
    have he := hYle k
    have hZ := hDzero k hk
    omega
  have hhalf : U ≤ ∑ k,cap k/2 := by
    by_cases hlarge : 4 ≤ s
    · have hsum : d ≤ ∑ k,cap k/2 := by
        rw [show d=(∑ k,I (k∈D)) from (MyersonSupportZeroBoost.sum_indicator D).symm]
        apply sum_le_sum
        intro k _
        by_cases e : k∈D
        · have h := (hDcap k e).2 hlarge
          simp [I,e]
          omega
        · have h := hcap0 k
          simp [I,e]
          omega
      dsimp [N,rr] at *
      omega
    · have hs1 : s=1 := by omega
      by_cases hpz : p=0
      · have h0 : 0 ≤ ∑ k,cap k/2 := sum_nonneg (fun k _=>by have := hcap0 k; omega)
        omega
      · have hZeq : Z=∑ i,outColor (A i) c 0 := by
          unfold Z markCnt
          have hswap : (∑ k,if c k≠2 then ∑ i,I (i∉R ∧ A i k=0) else 0)=
              ∑ k,∑ i,I (c k≠2 ∧ i∉R ∧ A i k=0) := by
            apply sum_congr rfl
            intro k _
            by_cases e : c k≠2 <;> simp [I,e]
          rw [hswap,sum_comm]
          apply sum_congr rfl
          intro i _
          by_cases hi : i∈R
          · unfold outColor
            apply sum_congr rfl
            intro k _
            rw [hrep i hi k]
            by_cases e : c k=2 <;> simp [I,hi,word,e]
          · unfold outColor
            apply sum_congr rfl
            intro k _
            simp [hi]
        have hZrow (i : ix n) :
            d*I (v i=2)+(N-3*q-4)*I (i∈Q) ≤ outColor (A i) c 0 := by
          by_cases e : v i=2
          · have h := T_zero_count A c v i e
            have hno : i∉Q := by
              intro he
              have hh := (shortRows_spec A R i).1 he
              have hinside := (secCols_inColor A c u v ha hJ i).1 e
              have hsplit := split_color (A i) c 1
              have hnn := outColor_nn (A i) c 1
              omega
            simpa [I,e,hno] using (show d ≤ outColor (A i) c 0 by omega)
          · by_cases he : i∈Q
            · have hh := (shortRows_spec A R i).1 he
              have hout := outColor_total (A i) c (ha i)
              have h1 := split_color (A i) c 1
              have h2 := split_color (A i) c 2
              have hnn1 := inColor_nn (A i) c 1
              have hnn2 := inColor_nn (A i) c 2
              simp [I,e,he]
              dsimp [N,q] at *
              omega
            · simpa [I,e,he] using outColor_nn (A i) c 0
        have hZsum := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hZrow i)
        rw [sum_add_distrib,←mul_sum,←mul_sum,MyersonSupportZeroBoost.sum_indicator,←hZeq] at hZsum
        change d*s+(N-3*q-4)*p ≤ Z at hZsum
        let B := ∑ k,if c k≠2 then markCnt A R k 2 else 0
        have hcapSum : 3*(∑ k,cap k) ≥ B+2*Z+2*N-3*(∑ k,if c k≠2 then colLoad M.X0 k else 0) := by
          have hp (k : ix n) :
              (if c k≠2 then markCnt A R k 2 else 0)+
              2*(if c k≠2 then markCnt A R k 0 else 0)+2*I (c k≠2)-
              3*(if c k≠2 then colLoad M.X0 k else 0) ≤ 3*cap k := by
            by_cases e : c k=2
            · simp [I,e,cap,residualCap]
            · have h := hcap3 k e
              have hy := hYle k
              simp [I,e]
              omega
          have hh := sum_le_sum (s:=univ) (fun k (_:k∈univ)=>hp k)
          rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum] at hh
          have hNsum : (∑ k,I (c k≠2))=N := by
            unfold N f cnt
            rw [←show (∑ _k : ix n,(1:ℤ))=(n:ℤ) by simp,←sum_sub_distrib]
            apply sum_congr rfl
            intro k _
            by_cases e : c k=2 <;> simp [I,e]
          rw [hNsum] at hh
          exact hh
        have hblock := (M.roundedBlock false).2
        simp only [blockLoad,decide_eq_false_iff_not] at hblock
        change 3*(∑ k,if c k≠2 then colLoad M.X0 k else 0) ≤ B+3*q+2 at hblock
        have hcapN : 3*(∑ k,cap k) ≥ 2*Z+2*N-3*q-2 := by omega
        have hhalfSum : 6*(∑ k,cap k/2) ≥ 3*(∑ k,cap k)-3*N := by
          have hp (k : ix n) : 3*cap k-3*I (c k≠2) ≤ 6*(cap k/2) := by
            by_cases e : c k=2
            · simp [I,cap,residualCap,e]
            · simp [I,e]
              omega
          have hh := sum_le_sum (s:=univ) (fun k (_:k∈univ)=>hp k)
          rw [sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum] at hh
          have hNsum : (∑ k,I (c k≠2))=N := by
            unfold N f cnt
            rw [←show (∑ _k : ix n,(1:ℤ))=(n:ℤ) by simp,←sum_sub_distrib]
            apply sum_congr rfl
            intro k _
            by_cases e : c k=2 <;> simp [I,e]
          rwa [hNsum] at hh
        have hn7 := hth.2.2.2.1
        have hn13 := hth.2.2.2.2.1
        have hprod := mul_nonneg (show 0 ≤ p-1 by omega) hn7
        have hsum : 2*Z-N-3*q-2 ≥ 6*p := by rw [hs1] at hZsum; nlinarith
        omega
  obtain ⟨uc,vc,hcaps,huc,hvc⟩ := allocate_repairs cap D U V hcap0
    (fun k hk=>(hDcap k hk).1) ⟨hUsum.1,hhalf⟩ ⟨hVsum.1,hDslots⟩
  refine ⟨⟨uc,vc,hcaps,?_,huc,hvc⟩⟩
  intro k hk
  have hh := hcaps k
  simp [cap,residualCap,hk] at hh
  omega

end MyersonSupportNested
#print axioms MyersonSupportNested.allocate_repairs
#print axioms MyersonSupportNested.canonical_repairs
