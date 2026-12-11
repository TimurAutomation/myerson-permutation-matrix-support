module
public import AReserve

namespace MyersonSupportIntervalFactor
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportConcreteReserve MyersonSupportFixedFactor
variable {n : ℕ}

-- One common graph for positive boosts, negative trims and marked selections.
-- Cell capacities are arbitrary integers; row totals are exact, column totals
-- and both two-color degrees have arbitrary integer intervals.
@[expose] public def lo (d rl cl dl : ix n → ℤ) : E n → ℤ
  | .inl (a,i) => if a=0 then d i else if a=1 then rl i else if a=2 then cl i else dl i
  | .inr (.inl _) => 0
  | .inr (.inr _) => ∑ i,d i
@[expose] public def hi (C : ix n → ix n → ℤ) (d rh ch dh : ix n → ℤ) : E n → ℤ
  | .inl (a,i) => if a=0 then d i else if a=1 then rh i else if a=2 then ch i else dh i
  | .inr (.inl (i,j)) => C i j
  | .inr (.inr _) => ∑ i,d i

@[expose] public def Factor (A C X : ix n → ix n → ℤ) (d rl rh cl ch dl dh : ix n → ℤ) : Prop :=
  (∀ i j,0≤X i j ∧ X i j≤C i j) ∧
  (∀ i,(∑ j,X i j)=d i ∧ rl i≤(∑ j,two (A i j) (X i j)) ∧ (∑ j,two (A i j) (X i j))≤rh i) ∧
  (∀ j,dl j≤(∑ i,X i j) ∧ (∑ i,X i j)≤dh j ∧
    cl j≤(∑ i,two (A i j) (X i j)) ∧ (∑ i,two (A i j) (X i j))≤ch j)

@[expose] public def Net (A C : ix n → ix n → ℤ) (d rl rh cl ch dl dh : ix n → ℤ) (x : E n → ℤ) : Prop :=
  (∀ e,lo d rl cl dl e≤x e ∧ x e≤hi C d rh ch dh e) ∧
  ∀ v,balance (src A) (dst A) x v=0

public theorem factor_net_iff (A C : ix n → ix n → ℤ) (d rl rh cl ch dl dh : ix n → ℤ) :
    (∃ X,Factor A C X d rl rh cl ch dl dh) ↔
    (∃ x,Net A C d rl rh cl ch dl dh x) := by
  classical
  constructor
  · rintro ⟨X,hX⟩
    refine ⟨scaledWitness A X,?_,scaledWitness_balance A X⟩
    intro e
    rcases e with ⟨a,i⟩|(⟨i,j⟩|u)
    · have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases ha with h|h|h|h <;> subst a
      · norm_num [lo,hi,scaledWitness,(hX.2.1 i).1]
      · simpa [lo,hi,scaledWitness] using (hX.2.1 i).2
      · exact by simpa [lo,hi,scaledWitness] using (hX.2.2 i).2.2
      · exact by simpa [lo,hi,scaledWitness] using ⟨(hX.2.2 i).1,(hX.2.2 i).2.1⟩
    · exact by simpa [lo,hi,scaledWitness] using hX.1 i j
    · have he : (∑ i,∑ j,X i j)=∑ i,d i := sum_congr rfl (fun i _=>(hX.2.1 i).1)
      simp [lo,hi,scaledWitness,he]
  · rintro ⟨x,hx,hb⟩
    let X (i j : ix n) := x (cell i j)
    refine ⟨X,fun i j=>hx (cell i j),?_,?_⟩
    · intro i
      have h0 := hb (node 0 i)
      have h1 := hb (node 1 i)
      rw [row0_balance] at h0
      rw [row1_balance] at h1
      have he : (∑ j,(if A i j=2 then 0 else X i j))+(∑ j,two (A i j) (X i j))=∑ j,X i j := by
        rw [←sum_add_distrib]
        apply sum_congr rfl
        intro j _
        by_cases h : A i j=2 <;> simp [two,h]
      change x (edge 1 i)+(∑ j,if A i j=2 then 0 else X i j)-x (edge 0 i)=0 at h0
      change (∑ j,two (A i j) (X i j))-x (edge 1 i)=0 at h1
      have h0b := hx (edge 0 i)
      have h1b := hx (edge 1 i)
      change d i≤x (edge 0 i) ∧ x (edge 0 i)≤d i at h0b
      change rl i≤x (edge 1 i) ∧ x (edge 1 i)≤rh i at h1b
      omega
    · intro j
      have h0 := hb (node 3 j)
      have h1 := hb (node 2 j)
      rw [col3_balance] at h0
      rw [col2_balance] at h1
      have he : (∑ i,(if A i j=2 then 0 else X i j))+(∑ i,two (A i j) (X i j))=∑ i,X i j := by
        rw [←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases h : A i j=2 <;> simp [two,h]
      change x (edge 3 j)-x (edge 2 j)-(∑ i,if A i j=2 then 0 else X i j)=0 at h0
      change x (edge 2 j)-(∑ i,two (A i j) (X i j))=0 at h1
      have h0b := hx (edge 3 j)
      have h1b := hx (edge 2 j)
      change dl j≤x (edge 3 j) ∧ x (edge 3 j)≤dh j at h0b
      change cl j≤x (edge 2 j) ∧ x (edge 2 j)≤ch j at h1b
      omega

public theorem factor_iff_cuts (A C : ix n → ix n → ℤ) (d rl rh cl ch dl dh : ix n → ℤ)
    (hcap : ∀ e,0≤lo d rl cl dl e ∧ lo d rl cl dl e≤hi C d rh ch dh e) :
    (∃ X,Factor A C X d rl rh cl ch dl dh) ↔
    ∀ S : Finset (V n),outCut (src A) (dst A) (lo d rl cl dl) S≤
      inCut (src A) (dst A) (hi C d rh ch dh) S := by
  rw [factor_net_iff]
  let L (e : E n) := (lo d rl cl dl e).toNat
  let H (e : E n) := (hi C d rh ch dh e).toNat
  have hL (e : E n) : (L e:ℤ)=lo d rl cl dl e := Int.toNat_of_nonneg (hcap e).1
  have hH (e : E n) : (H e:ℤ)=hi C d rh ch dh e := Int.toNat_of_nonneg ((hcap e).1.trans (hcap e).2)
  have hLH (e : E n) : L e≤H e := by have := hL e; have := hH e; have := hcap e; omega
  have h := bounded_flow_iff_cuts (src A) (dst A) L H (fun _=>0) hLH (by simp)
  simpa only [Net,hL,hH,sum_const_zero,neg_zero,zero_add] using h

-- Rational feasible factors with all intervals fixed integral need only
-- one common denominator, even when both colors have lower bounds.
theorem round_scaled (A C F : ix n → ix n → ℤ) (d rl rh cl ch dl dh : ix n → ℤ)
    (s : ℤ) (hs : 0<s)
    (hcap : ∀ e,0≤lo d rl cl dl e)
    (hF : Factor A (fun i j=>s*C i j) F (fun i=>s*d i) (fun i=>s*rl i)
       (fun i=>s*rh i) (fun i=>s*cl i) (fun i=>s*ch i) (fun i=>s*dl i) (fun i=>s*dh i)) :
    ∃ X,Factor A C X d rl rh cl ch dl dh := by
  obtain ⟨x,hx,hb⟩ := (factor_net_iff A (fun i j=>s*C i j) (fun i=>s*d i) (fun i=>s*rl i)
       (fun i=>s*rh i) (fun i=>s*cl i) (fun i=>s*ch i) (fun i=>s*dl i) (fun i=>s*dh i)).mp ⟨F,hF⟩
  have hscale (e : E n) :
      s*lo d rl cl dl e≤x e ∧ x e≤s*hi C d rh ch dh e := by
    have hh := hx e
    rcases e with ⟨a,i⟩|(⟨i,j⟩|u)
    · have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases ha with h|h|h|h <;> subst a <;> simpa [lo,hi] using hh
    · simpa [lo,hi] using hh
    · simpa [lo,hi,mul_sum] using hh
  obtain ⟨y,hy,hyb⟩ := scaled_circulation (src A) (dst A) (lo d rl cl dl) (hi C d rh ch dh) x s hs hcap hscale hb
  exact (factor_net_iff A C d rl rh cl ch dl dh).mpr ⟨y,hy,hyb⟩

end MyersonSupportIntervalFactor
#print axioms MyersonSupportIntervalFactor.factor_net_iff
#print axioms MyersonSupportIntervalFactor.factor_iff_cuts
#print axioms MyersonSupportIntervalFactor.round_scaled
