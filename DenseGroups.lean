module
public import ANegativeCuts
namespace MyersonSupportDenseGroups
open Finset BigOperators MyersonSupportReserveCut MyersonSupportIntervalFactor MyersonSupportANegativeCuts
variable {n : ℕ}

@[expose] public def Dense (W : ix n → ix n → ℤ) (M : Finset (ix n)) (j : ix n) : Prop :=
  ∀ i∈M,W i j=1 ∨ W i j=2
@[expose] public noncomputable def negCols (W : ix n → ix n → ℤ) (M O : Finset (ix n))
    (eta : ix n → ℤ) (r r2 c c2 : ix n → Bool) : Finset (ix n) :=
  by classical exact univ.filter (fun j=>colCharge W M O eta r r2 c c2 j<0)
@[expose] public noncomputable def posCols (W : ix n → ix n → ℤ) (M O : Finset (ix n))
    (eta : ix n → ℤ) (r r2 c c2 : ix n → Bool) : Finset (ix n) :=
  by classical exact univ.filter (fun j=>0<colCharge W M O eta r r2 c c2 j)
@[expose] public def active (M : Finset (ix n)) (r : ix n → Bool) := M.filter (fun i=>r i=true)

-- Exact opposite-axis group, including the zero-charge exclusion.
-- The latter is the congruence argument absent from a mere capacity bound.
public theorem dense_group (W : ix n → ix n → ℤ) (M O : Finset (ix n))
    (rho sigma eta : ix n → ℤ) (r r2 c c2 : ix n → Bool)
    (ha : ∀ i j,0≤W i j ∧ W i j≤2)
    (hmask : ∀ i j,i∉M ∨ j∉O → W i j=0)
    (heta : ∀ j,if j∈O then 1≤eta j else eta j=0)
    (hrho : ∀ i∈M,2≤rho i)
    (hr : ∀ i,0≤rowCharge rho sigma r r2 i)
    (hmod : ∀ j∈O,Dense W M j → (∑ i∈M,I (W i j=2))%3=1)
    (hn : Normalized r r2 c c2)
    (hbad : upperSlack W (fun i j=>3*I (W i j≠0))
      (fun i=>Rmass W i-rho i) (fun i=>Rtwo W i+sigma i)
      (fun j=>Ctwo W j+(if j∈O then 2*markedZeros W M j-1 else 0))
      (fun j=>Cmass W j+eta j) r r2 c c2<0) :
    let B := negCols W M O eta r r2 c c2
    let P := posCols W M O eta r r2 c c2
    let S := active M r
    B⊆O ∧ P⊆O ∧ Disjoint B P ∧
    0<(S.card:ℤ) ∧ (P.card:ℤ)+2*(S.card:ℤ)<(B.card:ℤ) ∧
    (∀ j∈B,∀ i∈M,W i j=if i∈S then 2 else 1) ∧
    (∀ j∈O,Dense W M j → j∈B ∨ j∈P) := by
  classical
  dsimp
  let B := negCols W M O eta r r2 c c2
  let P := posCols W M O eta r r2 c c2
  let S := active M r
  let cc := colCharge W M O eta r r2 c c2
  have hB (j : ix n) : j∈B ↔ cc j<0 := by simp [B,negCols,cc]
  have hP (j : ix n) : j∈P ↔ 0<cc j := by simp [P,posCols,cc]
  have hS (i : ix n) : i∈S ↔ i∈M ∧ r i=true := by simp [S,active]
  have he (j : ix n) : 0≤eta j := by have hh := heta j; split at hh <;> omega
  have hzero (i j : ix n) (hz : W i j=0) : cost W r r2 c c2 i j=0 := by simp [cost,one,tw,I,hz]
  have hcc0 (j : ix n) (hj : j∉O) : cc j=0 := by
    have hh := heta j
    simp [hj] at hh
    simp [cc,colCharge,hj,hh,hzero _ j (hmask _ j (Or.inr hj))]
  have hBO : B⊆O := by
    intro j hj
    exact (negative_column W M O eta r r2 c c2 j ha (he j) hn ((hB j).1 hj)).1
  have hPO : P⊆O := by
    intro j hj
    by_contra hno
    have := (hP j).1 hj
    rw [hcc0 j hno] at this
    omega
  have hdis : Disjoint B P := by
    rw [disjoint_left]
    intro j hj hj'
    have h1 := (hB j).1 hj
    have h2 := (hP j).1 hj'
    omega
  obtain ⟨j0,hj0,hc0,hc20,hneg0,hword0⟩ :=
    upper_obstruction W M O rho sigma eta r r2 c c2 ha he hr hn hbad
  have hflags (i : ix n) (hi : i∈M) : r2 i=r i := (hword0 i hi).2
  have hw (j : ix n) (hj : j∈B) (i : ix n) (hi : i∈M) : W i j=if i∈S then 2 else 1 := by
    have hh := (negative_column W M O eta r r2 c c2 j ha (he j) hn ((hB j).1 hj)).2.2.2.2 i hi
    simp [hS,hi,hh.1]
  have hword (i : ix n) (hi : i∈M) : W i j0=if i∈S then 2 else 1 := by
    have hh := hword0 i hi
    simp [hS,hi,hh.1]
  have hSmod : (S.card:ℤ)%3=1 := by
    have hd : Dense W M j0 := by
      intro i hi
      rw [hword i hi]
      split <;> simp
    have hm := hmod j0 hj0 hd
    have hsum : (∑ i∈M,I (W i j0=2))=(S.card:ℤ) := by
      have hh (i : ix n) (hi : i∈M) : I (W i j0=2)=I (i∈S) := by
        rw [hword i hi]
        by_cases h : i∈S <;> simp [I,h]
      calc
        _ = ∑ i∈M,I (i∈S) := sum_congr rfl hh
        _ = _ := by
          unfold I
          rw [←sum_filter]
          have he : M.filter (fun i=>i∈S)=S := by
            ext i
            simp only [mem_filter]
            exact ⟨And.right,fun hi=>⟨((hS i).1 hi).1,hi⟩⟩
          rw [he]
          simp
    simpa [hsum] using hm
  have htpos : 0<(S.card:ℤ) := by omega
  have hrbound (i : ix n) : 2*I (i∈S)≤rowCharge rho sigma r r2 i := by
    by_cases hi : i∈S
    · have h := (hS i).1 hi
      have hf := hflags i h.1
      have hp := hrho i h.1
      simp [I,hi,rowCharge,h.2,hf,hp]
    · simpa [I,hi] using hr i
  have hsumr := sum_le_sum (s:=univ) (fun i _=>hrbound i)
  rw [←mul_sum,MyersonSupportZeroBoost.sum_indicator] at hsumr
  have hmul := negative_multiplicity W M O rho sigma eta r r2 c c2 ha he hn hbad
  have hsumB : (∑ j,I (cc j<0))=(B.card:ℤ) := by
    rw [←MyersonSupportZeroBoost.sum_indicator B]
    apply sum_congr rfl
    intro j _
    simp [hB]
  have hsumP : (∑ j,I (0<cc j))=(P.card:ℤ) := by
    rw [←MyersonSupportZeroBoost.sum_indicator P]
    apply sum_congr rfl
    intro j _
    simp [hP]
  change (∑ i,rowCharge rho sigma r r2 i)+(∑ j,I (0<cc j))<∑ j,I (cc j<0) at hmul
  rw [hsumB,hsumP] at hmul
  have hmult : (P.card:ℤ)+2*(S.card:ℤ)<(B.card:ℤ) := by omega
  refine ⟨hBO,hPO,hdis,htpos,hmult,hw,?_⟩
  intro j hj hd
  by_contra! hno
  have hnB : ¬ cc j<0 := fun h=>hno.1 ((hB j).2 h)
  have hnP : ¬ 0<cc j := fun h=>hno.2 ((hP j).2 h)
  have hcc : cc j=0 := by omega
  have hcost0 : 0≤∑ i,cost W r r2 c c2 i j := sum_nonneg (fun i _=>cost_nn W r r2 c c2 i j)
  have hη := heta j
  simp [hj] at hη
  have hz : markedZeros W M j=0 := by
    unfold markedZeros
    apply sum_eq_zero
    intro i hi
    rcases hd i hi with e|e <;> simp [I,e]
  have hc : c j=false := by
    cases e : c j <;> simp [cc,colCharge,e,hj,hz] at hcc ⊢
    omega
  have hc2 : c2 j=true := by
    cases e : c2 j <;> simp [cc,colCharge,hc,e,hj,hz] at hcc ⊢
    obtain ⟨i,hi⟩ : ∃ i,i∈S := by
      by_contra! he
      have hS0 : S=∅ := by ext i; simp [he i]
      simp [hS0] at htpos
    have hsi := (hS i).1 hi
    have hf := hflags i hsi.1
    have hki : cost W r r2 c c2 i j≤∑ i,cost W r r2 c c2 i j :=
      single_le_sum (fun k _=>cost_nn W r r2 c c2 k j) (mem_univ i)
    have hk0 : (∑ i,cost W r r2 c c2 i j)=0 := by
      simpa [cc,colCharge,hc,e,hj,hz] using hcc
    rw [hk0] at hki
    rcases hd i hsi.1 with h|h <;> simp [cost,one,tw,I,h,hsi.2,hf,hc,e] at hki
  let a := ∑ i,I (i∈S ∧ W i j=1)
  let b := ∑ i,I (i∈M ∧ i∉S ∧ W i j=2)
  have hab0 : 0≤a ∧ 0≤b := ⟨sum_nonneg (fun i _=>(ind_bounds _).1),sum_nonneg (fun i _=>(ind_bounds _).1)⟩
  have hcost : (∑ i,cost W r r2 c c2 i j)=a+b := by
    unfold a b
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈M
    · have hflags' := hflags i hi
      rcases hd i hi with h|h <;> cases e : r i <;>
        simp [cost,one,tw,I,h,hc,hc2,hflags',hS,hi,e]
    · have h := hmask i j (Or.inl hi)
      simp [cost,one,tw,I,h,hc,hc2,hS,hi]
  have hab : a+b=1 := by
    simp [cc,colCharge,hc,hc2,hj,hz] at hcc
    omega
  have htw : (∑ i∈M,I (W i j=2))=(S.card:ℤ)-a+b := by
    have hsum : (∑ i∈M,I (W i j=2))=∑ i,I (W i j=2) := by
      apply sum_subset (subset_univ M)
      intro i _ hi
      simp [I,hmask i j (Or.inl hi)]
    rw [hsum,←MyersonSupportZeroBoost.sum_indicator S]
    unfold a b
    rw [←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈M
    · rcases hd i hi with h|h <;> by_cases hs : i∈S <;> simp [I,h,hi,hs]
    · have h := hmask i j (Or.inl hi)
      simp [I,h,hi,hS]
  have hmo := hmod j hj hd
  rw [htw] at hmo
  omega

end MyersonSupportDenseGroups
#print axioms MyersonSupportDenseGroups.dense_group
