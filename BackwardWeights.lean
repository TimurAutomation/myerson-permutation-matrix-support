module
public import BackwardSlotsActual
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots
variable {n : ℕ}

@[expose] public def twoRows (M : Finset (ix n)) (t : ix n→ℤ) := M.filter (fun i=>0<t i)
@[expose] public def freeRows (A : ix n→ix n→ℤ) (M : Finset (ix n)) (c y : ix n→ℤ) :=
  M.filter (fun i=>0<y i ∧ excess A c i=0)
@[expose] public def cellCap (A : ix n→ix n→ℤ) (c : ix n→ℤ) (i : ix n) := min 2 (max 0 (excess A c i))

theorem ccap_eq (T e : ℤ) (he : 0≤e) :
    MyersonSupportNoSurplusPlan.ccap T e=min 2 (max 0 e)*T := by
  by_cases h0:e=0
  · simp [MyersonSupportNoSurplusPlan.ccap,h0]
  · by_cases h1:e=1
    · simp [MyersonSupportNoSurplusPlan.ccap,h1]
    · have h2 : 2≤e := by omega
      rw [MyersonSupportNoSurplusPlan.ccap_ge T e h2,max_eq_right he,min_eq_left h2]

public structure Weights (A : ix n→ix n→ℤ) (M K : Finset (ix n)) (c x y t L : ix n→ℤ)
    (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n) : Prop where
  cTwo : ∀ i j,0≤U i j ∧ U i j≤cellCap A c i*I (j∈Cset c ∧ A i j=2)
  cSum : ∀ i,(∑ j,U i j)=x i
  oOne : ∀ i j,0≤V i j ∧ V i j≤I (j∈Oset c ∧ A i j=1)
  oSum : ∀ i,(∑ j,V i j)=y i
  freeCol : ∀ j,(∑ i∈freeRows A M c y,V i j)≤1
  oTwo : ∀ i j,W i j=slotWeight (twoRows M t) φ t i j
  twoSum : ∀ i,(∑ j,W i j)=t i
  slot : ∀ i∈twoRows M t,φ i∈Oset c\K ∧ A i (φ i)=2
  injective : Set.InjOn φ (↑(twoRows M t) : Set (ix n))
  preferred : ∀ i∈twoRows M t,cz A (φ i)=0 →
    (((Oset c).filter (fun j=>cz A j>0)\(twoRows M t).image φ).card:ℤ)≤3+(K.card:ℤ)
  trimCap : ∀ i j,0≤Z i j ∧ Z i j≤MyersonSupportSurplusWeights.tc A c i j
  trimSum : ∀ i,(∑ j,Z i j)=L i

-- Place all fixed weights simultaneously. No cut or feasible
-- residual graph is assumed. The free and two placements are exact.
set_option maxHeartbeats 0 in
public theorem choose_weights (A : ix n→ix n→ℤ) (M K : Finset (ix n)) (c x y t d l L : ix n→ℤ)
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2)
    (hp : ∀ i∈M,Plan (F A c i) (T A c i) (a A c i) (b A c i) (rz A i)
       ((Cset c).card:ℤ) ((Oset c).card:ℤ) (excess A c i) (x i) (y i) (t i) (d i) (l i) (L i))
    (hzero : ∀ i∉M,x i=0 ∧ y i=0 ∧ t i=0 ∧ d i=0 ∧ l i=0 ∧ L i=0)
    (hex : ∀ i∈M,0≤excess A c i)
    (hN : (M.card:ℤ)+4≤((Oset c).card:ℤ))
    (hK : K.card≤1) (hKO : K⊆Oset c) (default : ix n) :
    ∃ U V W Z : ix n→ix n→ℤ, ∃ φ, Weights A M K c x y t L U V W Z φ := by
  classical
  let D := twoRows M t
  let E := freeRows A M c y
  let O := Oset c
  let C := Cset c
  change (M.card:ℤ)+4≤(O.card:ℤ) at hN
  have hDM : D⊆M := filter_subset _ _
  have hEM : E⊆M := filter_subset _ _
  have htpos (i : ix n) (hi:i∈D) := (mem_filter.mp hi).2
  have hfree (i : ix n) (hi:i∈E) : rz A i=2 ∧ y i=1 ∧ b A c i=0 ∧ (O.card:ℤ)-a A c i-b A c i≤1 := by
    have hh := (mem_filter.mp hi).2
    exact (hp i (hEM hi)).free hh.1 hh.2
  have hforbid (i : ix n) (hi:i∈D) : ((O.filter (fun j=>A i j≠2)).card:ℤ)≤3 := by
    have he := (hp i (hDM hi)).twoSlot (htpos i hi)
    have he' : (O.card:ℤ)-1≤a A c i+b A c i := he.2.2.2.1
    have hpt (j : ix n) : I (A i j≠2)+I (A i j=2)=1 := by by_cases hj:A i j=2 <;> simp [I,hj]
    have hs := sum_congr (s₁:=O) rfl (fun j _=>hpt j)
    rw [sum_add_distrib,MyersonSupportSurplusSlots.count_filter] at hs
    change ((O.filter (fun j=>A i j≠2)).card:ℤ)+b A c i=∑ j∈O,(1:ℤ) at hs
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    clear * - hs he he'
    omega
  obtain ⟨φ,hφ,hinj,hpref⟩ := MyersonSupportBackwardSlots.slots A M O D K 3 (by decide)
    (by omega) hDM hK hKO hforbid default
  obtain ⟨ψ,hψ,hψinj⟩ := MyersonSupportBackwardSlots.free_slots A M O E hEM (by omega)
    (fun i hi=>by have hh:=hfree i hi; change _≤a A c i; omega) default
  let W := slotWeight D φ t
  have htzero (i : ix n) (hi:i∉D) : t i=0 := by
    by_cases hm:i∈M
    · have hn := (hp i hm).caps.2.2.2.2.1
      have hno : ¬0<t i := fun h=>hi (mem_filter.mpr ⟨hm,h⟩)
      omega
    · exact (hzero i hm).2.2.1
  have hWs (i : ix n) : (∑ j,W i j)=t i := by
    rw [show (∑ j,W i j)=if i∈D then t i else 0 from slot_sum D φ t i]
    split
    · rfl
    · exact (htzero i ‹i∉D›).symm
  have hUex (i : ix n) : ∃ U : ix n→ℤ,
      (∀ j,0≤U j ∧ U j≤cellCap A c i*I (j∈C ∧ A i j=2)) ∧ (∑ j,U j)=x i := by
    have hcap : 0≤cellCap A c i := by unfold cellCap; omega
    by_cases hi:i∈M
    · have h := (hp i hi).caps
      have hx : 0≤x i ∧ x i≤cellCap A c i*(∑ j∈C,I (A i j=2)) := by
        change 0≤x i ∧ x i≤cellCap A c i*T A c i
        rw [show cellCap A c i*T A c i=MyersonSupportNoSurplusPlan.ccap (T A c i) (excess A c i) from (ccap_eq _ _ (hex i hi)).symm]
        exact ⟨h.1,h.2.1⟩
      exact MyersonSupportExceptionalUniversal.allocate_color (A i) C (cellCap A c i) 2 (x i) hcap hx
    · exact ⟨fun _=>0,fun j=>⟨by simp,mul_nonneg hcap (ind_bounds _).1⟩,by simp [(hzero i hi).1]⟩
  choose U hU hUs using hUex
  have hVex (i : ix n) : ∃ V : ix n→ℤ,
      (∀ j,0≤V j ∧ V j≤I (j∈O ∧ A i j=1)) ∧ (∑ j,V j)=y i ∧
        (i∈E → ∀ j,V j=I (j=ψ i)) := by
    by_cases hi:i∈E
    · have hh := hψ i hi
      have hy := (hfree i hi).2.1
      refine ⟨fun j=>I (j=ψ i),?_,?_,by simp⟩
      · intro j
        by_cases hj:j=ψ i
        · subst j
          simp [I,hh.1,hh.2]
        · simpa [I,hj] using (ind_bounds (j∈O ∧ A i j=1)).1
      · simp [I,hy]
    · by_cases hm:i∈M
      · have hy := (hp i hm).caps
        obtain ⟨V,hV,hVs⟩ := MyersonSupportExceptionalUniversal.allocate_color (A i) O 1 1 (y i) (by decide)
          (by change 0≤y i ∧ y i≤1*a A c i; omega)
        exact ⟨V,fun j=>by simpa using hV j,hVs,fun h=>False.elim (hi h)⟩
      · exact ⟨fun _=>0,fun j=>⟨by simp,(ind_bounds _).1⟩,by simp [(hzero i hm).2.1],fun h=>False.elim (hi h)⟩
  choose V hV hVs hVfree using hVex
  have hVcol (j : ix n) : (∑ i∈E,V i j)≤1 := by
    have hsum : (∑ i∈E,V i j)=∑ i,slotWeight E ψ (fun _=>1) i j := by
      symm
      calc
        _ = ∑ i∈E,slotWeight E ψ (fun _=>1) i j := by
          symm
          apply sum_subset (subset_univ E)
          intro i _ hi
          simp [slotWeight,hi]
        _ = _ := by
          apply sum_congr rfl
          intro i hi
          rw [hVfree i hi j]
          by_cases hj:j=ψ i <;> simp [slotWeight,I,hi,hj,eq_comm]
    rw [hsum]
    rcases slot_col E ψ (fun _=>1) hψinj j with h|⟨i,hi,hij,h⟩
    · omega
    · omega
  have hZex (i : ix n) : ∃ Z : ix n→ℤ,
      (∀ j,0≤Z j ∧ Z j≤MyersonSupportSurplusWeights.tc A c i j) ∧ (∑ j,Z j)=L i := by
    have htc (j : ix n) : 0≤MyersonSupportSurplusWeights.tc A c i j := by
      have hh := ha i j
      unfold MyersonSupportSurplusWeights.tc
      split
      · unfold mass; split <;> omega
      · exact (ind_bounds _).1
    have hL : 0≤L i ∧ L i≤∑ j,MyersonSupportSurplusWeights.tc A c i j := by
      by_cases hi:i∈M
      · rw [MyersonSupportSurplusWeights.tc_sum A c i ha hc]
        exact (hp i hi).caps.2.2.2.2.2.2.2.2
      · rw [(hzero i hi).2.2.2.2.2]
        exact ⟨by simp,sum_nonneg (fun j _=>htc j)⟩
    obtain ⟨Z,hZ,_,hZs⟩ := MyersonSupportNested.allocate_int (univ:Finset (ix n)) (MyersonSupportSurplusWeights.tc A c i) (L i) (fun j _=>htc j) hL
    exact ⟨Z,fun j=>hZ j (mem_univ j),hZs⟩
  choose Z hZ hZs using hZex
  exact ⟨U,V,W,Z,φ,⟨hU,hUs,hV,hVs,hVcol,fun _ _=>rfl,hWs,hφ,hinj,hpref,hZ,hZs⟩⟩

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.choose_weights
