module
public import Mathlib.Tactic.ClearExcept
public import ExceptionalUniversalFixed
public import ExceptionalUniversalEWeights
public import UniversalPositiveRecovery
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportSurplusWeights MyersonSupportSurplusSlots MyersonSupportLaminarRound MyersonSupportProjectedNetwork
variable {n : ℕ}

-- All arithmetic on the C column follows from the actual margins and
-- repeated word, not a separately assumed reserve condition.
public theorem C_credit (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m) (j : ix n) (hj : j∈Cset c) :
    2≤MyersonSupportSurplusColumns.ac A (univ\R) j+2*cz A j := by
  classical
  have hc := (mem_filter.mp hj).2
  have hcnt := MyersonSupportSurplusColumns.column_counts A c R (univ\R) j rfl (fun i hi=>funext (P.rep i hi))
  have hone := hcnt.1
  simp [hc,I] at hone
  have hline := line_counts (fun i=>A i j) m P.nsize (by have :=P.mmin; omega) (fun i=>P.residues i j) (P.margins.2 j)
  dsimp at hline
  have hz : cnt (fun i=>A i j) 0=cz A j := rfl
  have ha := sum_nonneg (s:=univ\R) (fun i _=>(ind_bounds (A i j=1)).1)
  change 0≤MyersonSupportSurplusColumns.ac A (univ\R) j at ha
  have hz0 := cz_nn A j
  clear * - hone hline hz ha hz0
  omega

public theorem ordinary_cone_charge (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m) (i j : ix n) (hi : i∈marks R e) :
    cOne A c i j≤excess A c i := by
  have he := P.charges i hi
  by_cases hj:j∈Cset c ∧ A i j=1
  · have hF : 1≤F A c i := by
      have hh := single_le_sum (f:=fun k=>I (A i k=1)) (fun k _=>(ind_bounds _).1) hj.1
      simpa [F,I,hj.2] using hh
    by_cases hz:rz A i=0
    · simpa [cOne,I,hj] using he.2 hz
    · obtain ⟨hF0,hT,ha,hb,hz0,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c i P.residues P.status
      have hw := (k_w (rz A i) hz0).2.2.2.2 (by omega)
      unfold excess
      rw [defect_eq A c i P.residues P.status]
      simp [cOne,I,hj,charge]
      clear * - hF hT hb hw
      omega
  · simpa [cOne,I,hj] using he.1

public theorem repair_trim_budget (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m) (hh4 : 4≤(R.card:ℤ)) :
    (∑ i∈(univ\R : Finset (ix n)),max 0 (F A c i-4))≤(R.card:ℤ)-4 := by
  classical
  let X := marks R e
  have heM : e∈(univ\R : Finset (ix n)) := by simp [P.exception]
  have hsum := sum_erase_add (univ\R : Finset (ix n)) (fun i=>max 0 (F A c i-4)) heM
  change (∑ i∈X,max 0 (F A c i-4))+max 0 (F A c e-4)=_ at hsum
  obtain ⟨hS,hE,hB,_,_,_,_⟩ := basic A R c e m P
  have hbud := P.budget
  by_cases hf:((Cset c).card:ℤ)≤4
  · have hz : ∀ i,max 0 (F A c i-4)=0 := by
      intro i
      obtain ⟨hF,hT,ha,hb,hz,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c i P.residues P.status
      omega
    simp [hz]
    omega
  · have hp (i : ix n) (hi : i∈X) : max 0 (F A c i-4)≤excess A c i := by
      obtain ⟨hF,hT,ha,hb,hz,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c i P.residues P.status
      have hw := (k_w (rz A i) hz).2.2.1
      have hex := (P.charges i hi).1
      unfold excess at hex ⊢
      rw [defect_eq A c i P.residues P.status] at hex ⊢
      unfold charge at hex ⊢
      clear * - hex hw hT hb hF
      omega
    have hs := sum_le_sum (s:=X) hp
    change _≤exsum A R c e at hs
    obtain ⟨hF,hT,ha,hb,hz,hfc,hoc,h1,h2,hct,hs'⟩ := row_counts A c e P.residues P.status
    have he := P.fmin
    clear * - hsum hS hE hB hbud hs hF hT hfc he hf
    omega

-- Ordinary fixed rows + the common integral boost supply.  This is
-- the actual matrix witness, with the omitted row kept separate.
set_option maxHeartbeats 0 in
public theorem ordinary_complete (A L B Y : ix n → ix n → ℤ) (c : ix n → ℤ)
    (X S : Finset (ix n)) (φ : ix n→ix n) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m) (ha : Residues A) (hm : Margins A 1)
    (hc : ∀ j,c j=0 ∨ c j=2) (hf : 1≤((Cset c).card:ℤ)) (ho : 5≤((Oset c).card:ℤ))
    (hfP : ((Cset c).card:ℤ)≤2*(m:ℤ)+2) (hEx : ∀ i∈X,0≤excess A c i)
    (hφ : ∀ i∈D2 A c X,φ i∈Oset c ∧ A i (φ i)=2)
    (hL : ∀ i j,0≤L i j ∧ L i j≤tc A c i j) (hsL : ∀ i,(∑ j,L i j)=tr A c X i)
    (hB : ∀ i j,0≤B i j ∧ B i j≤oc A c i j) (hsB : ∀ i,(∑ j,B i j)=od A c X i)
    (hSO : S⊆Oset c)
    (hY : ∀ i j,0≤Y i j ∧ Y i j≤MyersonSupportSurplusNetwork.cell A (active A c X) S i j)
    (hsY : ∀ i,(∑ j,Y i j)=d A c X i) :
    let G i j := fixed A L B c X φ i j+Y i j
    (∀ i j,0≤G i j ∧ G i j≤3 ∧ (A i j=0 → G i j=0)) ∧
    (∀ i∉X,∀ j,G i j=0) ∧
    (∀ i∈X,(∑ j,G i j)=3*(target (A i) (2*m+2) (2*m-2)+Vrow A c i) ∧
      (∑ j,two (A i j) (G i j))≤3*(2*(m:ℤ)+2-target (A i) (2*m+2) (2*m-2)-Vrow A c i)) := by
  classical
  dsimp
  let G0 := fixed A L B c X φ
  let G i j := G0 i j+Y i j
  obtain ⟨hcell,hzero,hactive,hd,hrows⟩ := MyersonSupportExceptionalUniversalFixed.fixed_rows A L B c X φ m hn hm3 ha hc hm hf ho hfP hEx hφ hL hsL hB hsB
  have hY0 (i j : ix n) (h : i∉active A c X ∨ j∉S) : Y i j=0 := by
    have hy := hY i j
    rcases h with hi|hj
    · simp [MyersonSupportSurplusNetwork.cell,hi] at hy
      clear * - hy
      omega
    · simp [MyersonSupportSurplusNetwork.cell,hj] at hy
      clear * - hy
      omega
  have hG (i j : ix n) : 0≤G i j ∧ G i j≤3 ∧ (A i j=0 → G i j=0) := by
    by_cases h : i∈active A c X ∧ j∈S
    · have hbase := hactive i j h.1 (hSO h.2)
      change G0 i j=mass (A i j) at hbase
      have hy := hY i j
      simp [MyersonSupportSurplusNetwork.cell,h.1,h.2] at hy
      have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
      rcases hh with e|e|e <;> simp [G,hbase,e,mass] at hy ⊢ <;> (clear * - hy; omega)
    · have hy := hY0 i j (by tauto)
      simpa [G,hy,G0] using hcell i j
  have hGzero (i : ix n) (hi : i∉X) (j : ix n) : G i j=0 := by
    have ha' : i∉active A c X := fun h=>hi (mem_filter.mp h).1
    simp [G,G0,(hzero i hi).2.2 j,hY0 i j (Or.inl ha')]
  refine ⟨hG,hGzero,?_⟩
  intro i hi
  have hrow := hrows i hi
  have hv : vr A c X i=Vrow A c i := by simp [vr,hi,Vrow]
  have htot : (∑ j,G i j)=3*(target (A i) (2*m+2) (2*m-2)+Vrow A c i) := by
    unfold G
    rw [sum_add_distrib,hsY,hv.symm]
    exact hrow.1
  have hOne : rc (col A) G0 i false≤rc (col A) G i false := by
    unfold rc
    apply sum_le_sum
    intro j _
    have hy := (hY i j).1
    dsimp [G]
    split <;> omega
  have hd' := hd i
  have hr0 := hrow.2
  have hrow0 : rr G0 i+d A c X i=3*(target (A i) (2*m+2) (2*m-2)+Vrow A c i) := by rw [←hv]; exact hrow.1
  have hPcast : ((2*m+2:ℕ):ℤ)=2*(m:ℤ)+2 := by push_cast; ring
  change (rr G0 i+l A c X i)/3+rc (col A) G0 i false/3≥_ at hr0
  have hsplit := MyersonSupportRoundedCertificate.row_split A G i
  change rc (col A) G i false=(∑ j,G i j)-(∑ j,two (A i j) (G i j)) at hsplit
  refine ⟨htot,?_⟩
  change (∑ j,two (A i j) (G i j))≤3*(2*(m:ℤ)+2-target (A i) (2*m+2) (2*m-2)-Vrow A c i)
  rw [hv,hPcast] at hr0
  clear * - htot hOne hd' hr0 hrow0 hsplit
  omega

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.C_credit
#print axioms MyersonSupportExceptionalUniversal.repair_trim_budget
#print axioms MyersonSupportExceptionalUniversal.ordinary_complete
