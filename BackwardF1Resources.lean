module
public import BackwardF4Actual
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry MyersonSupportGlobalFrontier
variable {n : ℕ}

-- All one-column counts are derived from the actual row plans.
set_option maxHeartbeats 0 in
public theorem f1_resources (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf1 : cnt c 2=1)
    (hz:¬ZeroC A r c) (j0 : ix n) (hC:Cset c={j0})
    (K : Finset (ix n)) (x y t d l L : ix n→ℤ) (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (J Q : Finset (ix n)) (u b0 H : ix n→ℤ) (extra:Bool)
    (D : ActualCut A (MyersonSupportNested.ordRows A r c) (univ\MyersonSupportNested.ordRows A r c) K c x y t d l L U V W Z φ J Q u b0 H extra) :
    let R := MyersonSupportNested.ordRows A r c
    let M := (univ:Finset (ix n))\R
    let O := Oset c
    let h : ℤ := R.card
    let aC := count A M j0 1
    let bC := count A M j0 2
    let zC := count A M j0 0
    let D0 := M.filter (fun i=>rz A i=0)
    let G := fixed A M c U V W Z
    let C0 := ∑ j,reserveC A G M c h j
    let R0 := ∑ j,(u j+reserveC A G M c h j)
    6≤h ∧ 0<aC+bC ∧ aC+2*bC≤h-5 ∧
    (2*h+aC+2*bC)%3=1 ∧ aC+bC+zC=(M.card:ℤ) ∧
    (D0.card:ℤ)≤aC+bC ∧
    C0=min ((h+4-aC-2*bC)/3) ((aC+2*zC-2)/3) ∧
    0≤C0 ∧ R0=C0+∑ j∈O,u j ∧
    (∀ i∈M,F A c i=I (A i j0=1) ∧ MyersonSupportSurplusAdmission.T A c i=I (A i j0=2) ∧ x i=2*I (A i j0=2) ∧ L i=0) ∧
    (∀ i∈Q,0<d i ∧ d i+y i=4-A i j0) ∧
    (∀ i∈Q,0<l i→A i j0=0 ∧ rz A i≤3) ∧
    (∀ j,0≤slotLoss W j ∧ slotLoss W j≤2) ∧
    (∀ j∈K,slotLoss W j=0) ∧
    (∑ j∈O,slotLoss W j)≤2*(aC+bC) ∧
    (∑ j∈O,slotLoss W j)≤2*((M.card:ℤ)-(Q.card:ℤ)) ∧
    ((O.filter (fun j=>0<slotLoss W j)).card:ℤ)≤aC+bC ∧
    ((O.filter (fun j=>0<slotLoss W j)).card:ℤ)≤(M.card:ℤ)-(Q.card:ℤ) := by
  classical
  dsimp
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  let O := Oset c
  let h : ℤ := R.card
  let aC := count A M j0 1
  let bC := count A M j0 2
  let zC := count A M j0 0
  let D0 := M.filter (fun i=>rz A i=0)
  let G := fixed A M c U V W Z
  let C0 := ∑ j,reserveC A G M c h j
  let R0 := ∑ j,(u j+reserveC A G M c h j)
  let S := ∑ i∈M,excess A c i
  have hc := hw.2.1
  have hcard : ((Cset c).card:ℤ)=1 := by rw [cardC c,hf1]
  have hCcard : (Cset c).card=1 := by omega
  have hjC : j0∈Cset c := by rw [hC]; simp
  have hjO : j0∉O := by have he := (mem_filter.mp hjC).2; simp [O,Oset,he]
  have hrep (i : ix n) (hi:i∈R) : A i=word c := by funext j; exact ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
  have hheight : 6≤h := actual_height A r c m hn ha hm hw hb hz
  obtain ⟨hex,hSn,hSb,hh,_⟩ := MyersonSupportSurplusAdmission.actual_resource A r c m hn ha hm hw hb
  change (∀ i∈M,0≤excess A c i ∧ (rz A i=0→1≤excess A c i)) at hex
  change S≤h-2*((Cset c).card:ℤ)-3 at hSb
  have hrow (i : ix n) (hi:i∈M) : F A c i=I (A i j0=1) ∧ MyersonSupportSurplusAdmission.T A c i=I (A i j0=2) ∧ x i=2*I (A i j0=2) ∧ L i=0 := by
    have hf := (D.plans i hi).smallC hcard
    have hF : F A c i=I (A i j0=1) := by simp only [F,hC,sum_singleton]
    have hT : MyersonSupportSurplusAdmission.T A c i=I (A i j0=2) := by simp only [MyersonSupportSurplusAdmission.T,hC,sum_singleton]
    exact ⟨hF,hT,by rw [←hT]; exact hf.1,hf.2.1⟩
  have hFT : (∑ i∈M,F A c i)=aC ∧ (∑ i∈M,MyersonSupportSurplusAdmission.T A c i)=bC := by
    exact ⟨sum_congr rfl (fun i hi=>(hrow i hi).1),sum_congr rfl (fun i hi=>(hrow i hi).2.1)⟩
  have hab : aC+2*bC≤S := by
    have hs := sum_le_sum (s:=M) (fun i hi=>((D.plans i hi).smallC hcard).2.2.1)
    rw [sum_add_distrib,←mul_sum,hFT.1,hFT.2] at hs
    exact hs
  have haC : 0≤aC := count_nn A M j0 1
  have hbC : 0≤bC := count_nn A M j0 2
  have hpos : 0<aC+bC := by
    by_contra! hno
    apply hz
    intro i hi j hj
    have hiM : i∈M := mem_sdiff.mpr ⟨mem_univ i,hi⟩
    have hj0 : j=j0 := by
      have hj' : j∈Cset c := by simp [Cset,hj]
      simpa [hC] using hj'
    subst j
    have h1 := single_le_sum (s:=M) (f:=fun i=>I (A i j0=1)) (fun k _=>(ind_bounds _).1) hiM
    have h2 := single_le_sum (s:=M) (f:=fun i=>I (A i j0=2)) (fun k _=>(ind_bounds _).1) hiM
    change I (A i j0=1)≤aC at h1
    change I (A i j0=2)≤bC at h2
    have he := ha i j0
    by_cases h:A i j0=1
    · simp [I,h] at h1; omega
    · by_cases h':A i j0=2
      · simp [I,h'] at h2; omega
      · omega
  have hj2 := (mem_filter.mp hjC).2
  have hcol := MyersonSupportSurplusColumns.column_counts A c R M j0 rfl hrep
  simp only [hj2,ne_eq,not_true_eq_false,I,ite_false,ite_true,mul_zero,mul_one,add_zero] at hcol
  change cnt (fun i=>A i j0) 1=aC ∧ cnt (fun i=>A i j0) 2=bC+h ∧ zC=cz A j0 at hcol
  have hline := line_counts (fun i=>A i j0) m hn (by omega) (fun i=>ha i j0) (hm.2 j0)
  have hcmod : (2*h+aC+2*bC)%3=1 := by
    have hs : (∑ i,A i j0)=cnt (fun i=>A i j0) 1+2*cnt (fun i=>A i j0) 2 := by
      unfold cnt
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have he := ha i j0
      have hh : A i j0=0 ∨ A i j0=1 ∨ A i j0=2 := by omega
      rcases hh with e|e|e <;> simp [e,I]
    rw [hcol.1,hcol.2.1] at hs
    have hm' := hm.2 j0
    omega
  have hsum : aC+bC+zC=(M.card:ℤ) := by have he := count_sum A M j0 ha; omega
  have hD (i : ix n) (hi:i∈D0) : 1≤I (A i j0=1)+I (A i j0=2) := by
    have hz' := (mem_filter.mp hi).2
    have hcounts := row_counts A c i ha hc
    have he := (D.plans i (mem_filter.mp hi).1).dense hz'
    have hrow' := hrow i (mem_filter.mp hi).1
    have hcc : F A c i+MyersonSupportSurplusAdmission.T A c i>0 := by
      have hch : excess A c i=MyersonSupportSurplusRowPlan.charge (F A c i) (MyersonSupportSurplusAdmission.T A c i) (b A c i) (rz A i)-1 := by unfold excess; rw [defect_eq A c i ha hc]
      have hEx := (hex i (mem_filter.mp hi).1).2 hz'
      unfold MyersonSupportSurplusRowPlan.charge at hch
      omega
    omega
  have hDcard : (D0.card:ℤ)≤aC+bC := by
    have hs := sum_le_sum (s:=D0) (fun i hi=>hD i hi)
    have ht := sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : D0⊆M) (f:=fun i=>I (A i j0=1)+I (A i j0=2)) (fun i _ _=>by have h1:=ind_bounds (A i j0=1); have h2:=ind_bounds (A i j0=2); omega)
    rw [sum_add_distrib, sum_add_distrib] at ht
    rw [sum_add_distrib] at hs
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    change (∑ i∈D0,I (A i j0=1))+(∑ i∈D0,I (A i j0=2))≤aC+bC at ht
    omega
  have hdelta : delta A G M j0=aC+2*bC := by
    unfold delta
    have he (i : ix n) (hi:i∈M) : G i j0-mass (A i j0)=I (A i j0=1)+2*I (A i j0=2) := by
      have hrow' := hrow i hi
      have hV := D.weights.oOne i j0
      have hV0 : V i j0=0 := by simp [I,show j0∉Oset c from hjO] at hV; omega
      have hW0 : W i j0=0 := by
        rw [D.weights.oTwo]
        unfold slotWeight
        split
        · rename_i h
          exfalso
          exact hjO (h.2 ▸ (mem_sdiff.mp (D.weights.slot i h.1).1).1)
        · rfl
      have hZ0 : Z i j0=0 := MyersonSupportSurplusWeights.zero_weight (Z i) (fun j=>(D.weights.trimCap i j).1) (by rw [D.weights.trimSum,hrow'.2.2.2]) j0
      have hUs : (∑ j,U i j)=U i j0 := by
        apply sum_eq_single j0
        · intro j _ hj
          have hnc : j∉Cset c := by simp [hC,hj]
          have he := D.weights.cTwo i j
          simp [I,hnc] at he
          omega
        · simp
      have hU0 : U i j0=2*I (A i j0=2) := by rw [←hUs,D.weights.cSum,hrow'.2.2.1]
      simp [G,fixed,hi,MyersonSupportExceptionalUniversal.cOne,hjC,hU0,hV0,hW0,hZ0]
      <;> omega
    rw [sum_congr rfl he,sum_add_distrib,←mul_sum]
    rfl
  have hC0 : C0=min ((h+4-aC-2*bC)/3) ((aC+2*zC-2)/3) := by
    unfold C0
    rw [sum_eq_single j0]
    · simp [reserveC,hjC,hdelta,←hcol.2.2,show MyersonSupportSurplusColumns.ac A M j0=aC from rfl]
      <;> ring_nf
    · intro j _ hj
      simp [reserveC,hC,hj]
    · simp
  obtain ⟨hδ,hδC,hLoss,hKzero,_,hlossSum,hlossCut⟩ := correction_budget A M K c x y t d l L U V W Z φ ha hc D.plans hex D.weights
  have hCnn : 0≤C0 := sum_nonneg (fun j _=>reserveC_nn A G M R c m ha hm hn (by omega) rfl hrep S (by omega) hδC j)
  have hR0 : R0=C0+∑ j∈O,u j := by
    unfold R0 C0
    rw [sum_add_distrib,add_comm]
    congr 1
    symm
    apply sum_subset (subset_univ O)
    intro j _ hj
    exact (D.reserves.outside j hj).1
  have hQm : Q⊆M := D.activeSub.trans (filter_subset _ _)
  have hQactive (i : ix n) (hi:i∈Q) : 0<d i ∧ d i+y i=4-A i j0 := by
    have hdi := (mem_filter.mp (D.activeSub hi)).2
    have hp := D.plans i (hQm hi)
    have he := hrow i (hQm hi)
    have ht := hp.caps.2.2.2.2.1
    have ht0 : t i=0 := by by_contra h; have h' := hp.twoSlot (by omega); omega
    have hbal := hp.balance
    have ha' := ha i j0
    have hac : A i j0=0 ∨ A i j0=1 ∨ A i j0=2 := by omega
    refine ⟨hdi,?_⟩
    rcases hac with e|e|e <;> simp [I,e] at he <;> omega
  have hQmand (i : ix n) (hi:i∈Q) (hl:0<l i) : A i j0=0 ∧ rz A i≤3 := by
    have hp := (D.plans i (hQm hi)).mandatory hl
    have he := hrow i (hQm hi)
    have ha' := ha i j0
    by_cases h:A i j0=1
    · simp [I,h] at he; omega
    · by_cases h':A i j0=2
      · simp [I,h'] at he; omega
      · omega
  have hloss : (∑ j∈O,slotLoss W j)≤2*(aC+bC) := by
    have he := hlossSum hCcard
    rw [sum_add_distrib,hFT.1,hFT.2] at he
    exact he
  have hB := blocked_cut A M K Q c x y t d l L U V W Z φ D.plans D.weights D.activeSub
  have hB' : (((O.filter (fun j=>0<slotLoss W j)).card:ℤ))≤(M.card:ℤ)-(Q.card:ℤ) := by
    have he := card_le_card hQm
    change (O.filter (fun j=>0<slotLoss W j)).card≤M.card-Q.card at hB
    omega
  have hB2 : (((O.filter (fun j=>0<slotLoss W j)).card:ℤ))≤aC+bC := by
    let E := M.filter (fun i=>A i j0≠0)
    have hE : (twoRows M t)⊆E := by
      intro i hi
      have hm := (mem_filter.mp hi).1
      have ht := (mem_filter.mp hi).2
      have hh := ((D.plans i hm).smallC hcard).2.2.2 ht
      have he := hrow i hm
      refine mem_filter.mpr ⟨hm,?_⟩
      intro h; simp [I,h] at he; omega
    have hBsub : (O.filter (fun j=>0<slotLoss W j))⊆(twoRows M t).image φ := by
      intro j hj
      exact (slot_image A M K c x y t L U V W Z φ D.weights j).1.mp (mem_filter.mp hj).2
    have hcard := (card_le_card hBsub).trans ((card_image_le).trans (card_le_card hE))
    have hEcard : (E.card:ℤ)=aC+bC := by
      rw [←MyersonSupportZeroCUpper.indicator_card_subset M E (filter_subset _ _)]
      change (∑ i∈M,I (i∈E))=aC+bC
      have he (i : ix n) (hi:i∈M) : I (i∈E)=I (A i j0=1)+I (A i j0=2) := by
        have h := ha i j0
        have hc' : A i j0=0 ∨ A i j0=1 ∨ A i j0=2 := by omega
        rcases hc' with e|e|e <;> simp [I,E,hi,e]
      rw [sum_congr rfl he,sum_add_distrib]
      rfl
    have he : (((O.filter (fun j=>0<slotLoss W j)).card:ℤ))≤(E.card:ℤ) := by exact_mod_cast hcard
    omega
  change 0≤S at hSn
  have hbudget : aC+2*bC≤h-5 := by omega
  exact ⟨hheight,hpos,hbudget,hcmod,hsum,hDcard,hC0,hCnn,hR0,hrow,hQactive,hQmand,hLoss,hKzero,hloss,hlossCut Q hQm (fun i hi=>(hQactive i hi).1),hB2,hB'⟩

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f1_resources
