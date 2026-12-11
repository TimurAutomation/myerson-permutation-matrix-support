module
public import SurplusSlots
namespace MyersonSupportSurplusWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportSurplusSlots
variable {n : ℕ}

@[expose] public def tc (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i j : ix n) : ℤ :=
  if j∈Oset c then mass (A i j) else I (A i j=2)
@[expose] public def oc (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i j : ix n) : ℤ :=
  I (j∈Oset c ∧ A i j=1)
@[expose] public def od (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (i : ix n) : ℤ :=
  if i∈M ∧ rz A i=0 ∧ F A c i≤4 then denseOne (F A c i) (a A c i) else 0
@[expose] public def tb (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (φ : ix n→ix n) (i j : ix n) : ℤ :=
  2*I (i∈D2 A c M ∧ φ i=j)
@[expose] public def active (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) :=
  M.filter (fun i=>rz A i>0 ∧ F A c i<4)
@[expose] public def mand (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) :=
  (active A c M).filter (fun i=>rz A i≤3)
@[expose] public def d (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (i : ix n) : ℤ :=
  if i∈active A c M then 4-F A c i else 0
@[expose] public def l (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (i : ix n) : ℤ :=
  if i∈mand A c M then d A c M i else 0
@[expose] public def fixed (A L B : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (φ : ix n→ix n) (i j : ix n) : ℤ :=
  (if i∈M then mass (A i j)+I (j∈Cset c ∧ A i j=1) else 0)+B i j+tb A c M φ i j-L i j

public theorem tc_sum (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n)
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2) :
    (∑ j,tc A c i j)=2*a A c i+b A c i+T A c i := by
  have he (j : ix n) : tc A c i j=2*I (j∈Oset c ∧ A i j=1)+I (j∈Oset c ∧ A i j=2)+I (j∈Cset c ∧ A i j=2) := by
    have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases hh with e|e|e <;> rcases hc j with h|h <;> simp [tc,Cset,Oset,e,h,mass,I]
  have hsum (S : Finset (ix n)) (k : ℤ) :
      (∑ j,I (j∈S ∧ A i j=k))=∑ j∈S,I (A i j=k) := by
    rw [show (fun j=>I (j∈S ∧ A i j=k))=(fun j=>if j∈S then I (A i j=k) else 0) by funext j; by_cases h:j∈S <;> simp [I,h]]
    rw [←sum_filter]
    simp
  simp_rw [he,sum_add_distrib,←mul_sum,hsum]
  rfl

public theorem oc_sum (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n) :
    (∑ j,oc A c i j)=a A c i := by
  unfold oc a
  rw [show (fun j=>I (j∈Oset c ∧ A i j=1))=(fun j=>if j∈Oset c then I (A i j=1) else 0) by funext j; by_cases h:j∈Oset c <;> simp [I,h]]
  rw [←sum_filter]
  simp

public theorem choose_weights (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n))
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2) (hm : Margins A 1)
    (hnmod : (n:ℤ)%3=0) (hf : 7≤((Cset c).card:ℤ)) (ho : 5≤((Oset c).card:ℤ)) :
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

public theorem zero_weight (L : ix n→ℤ) (hn : ∀ j,0≤L j) (hs : (∑ j,L j)=0) (j : ix n) : L j=0 := by
  have hh := single_le_sum (fun j _=>hn j) (mem_univ j)
  have he := hn j
  omega

public theorem full_weight (L C : ix n→ℤ) (hn : ∀ j,L j≤C j) (hs : (∑ j,L j)=∑ j,C j) (j : ix n) : L j=C j := by
  have hnn (j : ix n) : 0≤C j-L j := by have :=hn j; omega
  have hsum : (∑ j,(C j-L j))=0 := by rw [sum_sub_distrib,hs,sub_self]
  have he := zero_weight (fun j=>C j-L j) hnn hsum j
  omega

public theorem tb_sum (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (φ : ix n→ix n) (i : ix n)
    (hdb : db A c M i=0 ∨ db A c M i=2) :
    (∑ j,tb A c M φ i j)=db A c M i := by
  by_cases hi:i∈D2 A c M
  · have hd := (mem_filter.mp hi).2
    have he (j : ix n) : tb A c M φ i j=2*I (j=φ i) := by by_cases h:j=φ i <;> simp [tb,I,hi,h,eq_comm]
    simp_rw [he,←mul_sum]
    simp [I,hd]
  · have hd : db A c M i=0 := by
      rcases hdb with e|e
      · exact e
      · have hm : i∈M := by by_contra hn; simp [db,hn] at e
        exact False.elim (hi (mem_filter.mpr ⟨hm,e⟩))
    simp [tb,hi,I,hd]

end MyersonSupportSurplusWeights
#print axioms MyersonSupportSurplusWeights.choose_weights
#print axioms MyersonSupportSurplusWeights.tb_sum
