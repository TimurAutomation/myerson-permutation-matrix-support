module
public import BackwardWeights
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportProjectedNetwork MyersonSupportLaminarRound
variable {n : ℕ}

@[expose] public def fixed (A : ix n→ix n→ℤ) (M : Finset (ix n)) (c : ix n→ℤ) (U V W Z : ix n→ix n→ℤ) (i j : ix n) :=
  if i∈M then mass (A i j)+MyersonSupportExceptionalUniversal.cOne A c i j+U i j+V i j+W i j-Z i j else 0
@[expose] public def remaining (A V : ix n→ix n→ℤ) (M : Finset (ix n)) (c d : ix n→ℤ) (i j : ix n) :=
  if i∈M ∧ 0<d i ∧ j∈Oset c then A i j-V i j else 0

public theorem scalar_cell (a c U V W Z : ℤ) (act : Bool)
    (ha : 0≤a ∧ a≤2) (hc : c=0 ∨ c=2)
    (hU : 0≤U ∧ U≤2*I (c=2 ∧ a=2))
    (hV : 0≤V ∧ V≤I (c=0 ∧ a=1))
    (hW : 0≤W ∧ W≤2*I (c=0 ∧ a=2))
    (hZ : 0≤Z ∧ Z≤(if c=0 then mass a else I (a=2)))
    (htrim : Z>0 → U=0 ∧ V=0 ∧ W=0)
    (hact : act=true → W=0 ∧ Z=0) :
    let G := mass a+I (c=2 ∧ a=1)+U+V+W-Z
    let B := if act=true ∧ c=0 then a-V else 0
    0≤G ∧ 0≤B ∧ G+B≤3 ∧ (a=0 → G=0 ∧ B=0) ∧
    (c=2 → a=1 → G=3) ∧
    (if a=2 then G else 0)=I (a=2)+U+W-(if a=2 then Z else 0) ∧
    (if a=2 then 0 else G)=2*I (a=1)+I (c=2 ∧ a=1)+V-(if a=2 then 0 else Z) := by
  dsimp
  have hcase : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases hcase with e|e|e <;> rcases hc with h|h <;> cases act <;>
    simp [e,h,I,mass] at * <;> omega

public theorem all_fixed_rows (A : ix n→ix n→ℤ) (M K : Finset (ix n)) (c x y t d l L : ix n→ℤ)
    (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n) (m : ℕ)
    (ha : Residues A) (hm : Margins A 1) (hc : ∀ j,c j=0 ∨ c j=2)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm2 : 2≤m) (hfmin : 1≤((Cset c).card:ℤ))
    (hp : ∀ i∈M,Plan (F A c i) (T A c i) (a A c i) (b A c i) (rz A i)
       ((Cset c).card:ℤ) ((Oset c).card:ℤ) (excess A c i) (x i) (y i) (t i) (d i) (l i) (L i))
    (hzero : ∀ i∉M,x i=0 ∧ y i=0 ∧ t i=0 ∧ d i=0 ∧ l i=0 ∧ L i=0)
    (hw : Weights A M K c x y t L U V W Z φ) :
    let G := fixed A M c U V W Z
    let B := remaining A V M c d
    (∀ i j,0≤G i j ∧ 0≤B i j ∧ G i j+B i j≤3 ∧ (A i j=0 → G i j=0 ∧ B i j=0)) ∧
    (∀ i∈M,rr G i+d i=3*target (A i) (2*m+2) (2*m-2) ∧
      (rr G i+l i)/3+rc (col A) G i false/3≥3*target (A i) (2*m+2) (2*m-2)-(2*(m:ℤ)+2)) ∧
    (∀ i∈M,∀ j∈Cset c,A i j=1 → G i j=3) ∧
    (∀ i∈M, ∀ j, -Z i j≤G i j-mass (A i j)) ∧
    (∀ i∈M, (∑ j∈Cset c,(G i j-mass (A i j)))≥0) := by
  classical
  dsimp
  let G := fixed A M c U V W Z
  let B := remaining A V M c d
  have hW (i j : ix n) : 0≤W i j ∧ W i j≤2*I (c j=0 ∧ A i j=2) := by
    rw [hw.oTwo]
    unfold slotWeight
    split
    · rename_i h
      have hrow := (hp i (mem_filter.mp h.1).1).twoSlot (mem_filter.mp h.1).2
      have hpos := (mem_filter.mp h.1).2
      have hslot := hw.slot i h.1
      rw [h.2] at hslot
      have hj := (mem_filter.mp (mem_sdiff.mp hslot.1).1).2
      rw [show I (c j=0 ∧ A i j=2)=1 by simp [I,hj,hslot.2]]
      omega
    · have h := ind_bounds (c j=0 ∧ A i j=2)
      omega
  have hUnn (i j : ix n) : 0≤U i j := (hw.cTwo i j).1
  have hVnn (i j : ix n) : 0≤V i j := (hw.oOne i j).1
  have hZnn (i j : ix n) : 0≤Z i j := (hw.trimCap i j).1
  have hUzero (i j : ix n) (h:x i=0) : U i j=0 :=
    MyersonSupportSurplusWeights.zero_weight (U i) (hUnn i) (by rw [hw.cSum,h]) j
  have hVzero (i j : ix n) (h:y i=0) : V i j=0 :=
    MyersonSupportSurplusWeights.zero_weight (V i) (hVnn i) (by rw [hw.oSum,h]) j
  have hWzero (i j : ix n) (h:t i=0) : W i j=0 :=
    MyersonSupportSurplusWeights.zero_weight (W i) (fun j=>(hW i j).1) (by rw [hw.twoSum,h]) j
  have hZzero (i j : ix n) (h:L i=0) : Z i j=0 :=
    MyersonSupportSurplusWeights.zero_weight (Z i) (hZnn i) (by rw [hw.trimSum,h]) j
  have htrim (i : ix n) (hi:i∈M) (h:0<L i) : x i=0 ∧ y i=0 ∧ t i=0 ∧ d i=0 := by
    have hh := (hp i hi).trim
    exact hh.2 (by omega)
  have hact (i : ix n) (hi:i∈M) (h:0<d i) : t i=0 ∧ L i=0 := by
    have hh := hp i hi
    have ht := hh.caps.2.2.2.2.1
    have hL := hh.caps.2.2.2.2.2.2.2.2.1
    by_cases ht0:t i=0
    · exact ⟨ht0,by by_contra hn; have he := htrim i hi (by omega); omega⟩
    · have he := hh.twoSlot (by omega)
      omega
  have hcell (i j : ix n) (hi:i∈M) :
      0≤G i j ∧ 0≤B i j ∧ G i j+B i j≤3 ∧ (A i j=0 → G i j=0 ∧ B i j=0) ∧
      (c j=2 → A i j=1 → G i j=3) ∧
      (if A i j=2 then G i j else 0)=I (A i j=2)+U i j+W i j-(if A i j=2 then Z i j else 0) ∧
      (if A i j=2 then 0 else G i j)=2*I (A i j=1)+MyersonSupportExceptionalUniversal.cOne A c i j+V i j-(if A i j=2 then 0 else Z i j) := by
    have hU := hw.cTwo i j
    have hV := hw.oOne i j
    have hZ := hw.trimCap i j
    have hU' : 0≤U i j ∧ U i j≤2*I (c j=2 ∧ A i j=2) := by
      refine ⟨hU.1,?_⟩
      by_cases hj:c j=2 ∧ A i j=2
      · simp [Cset,hj.1,hj.2,I] at hU ⊢
        have hcap : cellCap A c i≤2 := min_le_left _ _
        omega
      · have he : ¬(j∈Cset c ∧ A i j=2) := by simpa [Cset] using hj
        simp [I,he] at hU
        simp [I,hj,hU.2.antisymm hU.1]
    have hV' : 0≤V i j ∧ V i j≤I (c j=0 ∧ A i j=1) := by simpa [Oset] using hV
    have hZ' : 0≤Z i j ∧ Z i j≤(if c j=0 then mass (A i j) else I (A i j=2)) := by simpa [MyersonSupportSurplusWeights.tc,Oset] using hZ
    have ht : Z i j>0 → U i j=0 ∧ V i j=0 ∧ W i j=0 := by
      intro hz
      have hL : 0<L i := by
        have he := single_le_sum (f:=Z i) (fun j _=>hZnn i j) (mem_univ j)
        rw [hw.trimSum] at he
        omega
      have h := htrim i hi hL
      exact ⟨hUzero i j h.1,hVzero i j h.2.1,hWzero i j h.2.2.1⟩
    have hact' : decide (0<d i)=true → W i j=0 ∧ Z i j=0 := by
      intro he
      have h := hact i hi (of_decide_eq_true he)
      exact ⟨hWzero i j h.1,hZzero i j h.2⟩
    have hs := scalar_cell (A i j) (c j) (U i j) (V i j) (W i j) (Z i j) (decide (0<d i)) (ha i j) (hc j) hU' hV' (hW i j) hZ' ht hact'
    simpa [G,B,fixed,remaining,hi,MyersonSupportExceptionalUniversal.cOne,Cset,Oset] using hs
  have hrows (i : ix n) (hi:i∈M) :
      rr G i+d i=3*target (A i) (2*m+2) (2*m-2) ∧
      (rr G i+l i)/3+rc (col A) G i false/3≥3*target (A i) (2*m+2) (2*m-2)-(2*(m:ℤ)+2) := by
    have hh := hp i hi
    obtain ⟨hF,hT,ha',hb,hz,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c i ha hc
    obtain ⟨_,_,_,_,_,hmod,ht,hP⟩ := line_counts (A i) m hn hm2 (ha i) (hm.1 i)
    have hGsum : rr G i+d i=3*target (A i) (2*m+2) (2*m-2) := by
      unfold rr
      simp only [G,fixed,hi,ite_true,sum_sub_distrib,sum_add_distrib,hw.cSum,hw.oSum,hw.twoSum,hw.trimSum,MyersonSupportExceptionalUniversal.cone_sum,(MyersonSupportNineRows.mass_counts (A i) (ha i)).1]
      have hbal := hh.balance
      omega
    have hones : rc (col A) G i false=2*cnt (A i) 1+F A c i+y i-(∑ j,if A i j=2 then 0 else Z i j) := by
      unfold rc
      have he (j : ix n) : (if col A i j=false then G i j else 0)=(if A i j=2 then 0 else G i j) := by
        by_cases h:A i j=2 <;> simp [col,h]
      simp_rw [he,fun j=> (hcell i j hi).2.2.2.2.2.2,sum_sub_distrib,sum_add_distrib,←mul_sum,hw.oSum,MyersonSupportExceptionalUniversal.cone_sum]
      rfl
    have htrimSum : (∑ j,if A i j=2 then 0 else Z i j)≤L i := by
      rw [←hw.trimSum]
      apply sum_le_sum
      intro j _
      split <;> simp [hZnn i j]
    have honesTrim : F A c i>4 → rc (col A) G i false≥3*target (A i) (2*m+2) (2*m-2)-(T A c i+b A c i) := by
      intro hF4
      have htrim := hh.trim.2 hF4
      have htwo : (∑ j,two (A i j) (G i j))=cnt (A i) 2+x i+t i-(∑ j,if A i j=2 then Z i j else 0) := by
        simp_rw [two,fun j=>(hcell i j hi).2.2.2.2.2.1,sum_sub_distrib,sum_add_distrib,hw.cSum,hw.twoSum]
        rfl
      have hnn : 0≤∑ j,if A i j=2 then Z i j else 0 := sum_nonneg (fun j _=>by split <;> simp [hZnn i j])
      have hsplit := MyersonSupportRoundedCertificate.row_split A G i
      omega
    have hcountO := cardO c hc
    have hcountC := cardC c
    have h1z : rz A i=1 → F A c i+T A c i=0 → l i=d i := by
      intro hz1 hFT
      have hf1 : ((Cset c).card:ℤ)=1 := by
        omega
      exact hh.mandatoryExact hf1 hFT (by omega)
    have he := row_floor _ _ _ _ _ _ _ _ _ _ _ _ _ _ (2*(m:ℤ)+2) (target (A i) (2*m+2) (2*m-2)) hh ⟨hF,hT,ha',hb,hz⟩ (by omega) (by omega) (by omega)
      (rc (col A) G i false) (by omega) honesTrim h1z
    change (3*target (A i) (2*m+2) (2*m-2)-d i+l i)/3+rc (col A) G i false/3≥_ at he
    exact ⟨hGsum,by omega⟩
  refine ⟨?_,hrows,?_,?_,?_⟩
  · intro i j
    by_cases hi:i∈M
    · exact ⟨(hcell i j hi).1,(hcell i j hi).2.1,(hcell i j hi).2.2.1,(hcell i j hi).2.2.2.1⟩
    · simp [G,B,fixed,remaining,hi]
  · intro i hi j hj h
    exact (hcell i j hi).2.2.2.2.1 (mem_filter.mp hj).2 h
  · intro i hi j
    have h1 := ind_bounds (j∈Cset c ∧ A i j=1)
    have h2 := hUnn i j
    have h3 := hVnn i j
    have h4 := (hW i j).1
    simp [G,fixed,hi,MyersonSupportExceptionalUniversal.cOne]
    omega
  · intro i hi
    have hsum : (∑ j∈Cset c,(G i j-mass (A i j)))=
        F A c i+(∑ j∈Cset c,U i j)-(∑ j∈Cset c,Z i j) := by
      have he (j : ix n) (hj:j∈Cset c) : G i j-mass (A i j)=I (A i j=1)+U i j-Z i j := by
        have hstatus := (mem_filter.mp hj).2
        have hv := hw.oOne i j
        have hw' := hW i j
        simp [Oset,I,hstatus] at hv hw'
        have hv0 : V i j=0 := by omega
        have hw0 : W i j=0 := by omega
        simp [G,fixed,hi,MyersonSupportExceptionalUniversal.cOne,hj,hv0,hw0] <;> omega
      rw [sum_congr rfl he,sum_sub_distrib,sum_add_distrib]
      rfl
    change (∑ j∈Cset c,(G i j-mass (A i j)))≥0
    rw [hsum]
    have hZle := sum_le_sum_of_subset_of_nonneg (subset_univ (Cset c)) (fun j _ _=>hZnn i j)
    rw [hw.trimSum] at hZle
    have hUn := sum_nonneg (s:=Cset c) (fun j _=>hUnn i j)
    have hF := (row_counts A c i ha hc).1
    have ht := (hp i hi).trim.1
    omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.scalar_cell
#print axioms MyersonSupportBackwardWeights.all_fixed_rows
