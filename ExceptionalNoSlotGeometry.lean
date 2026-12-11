module
public import Mathlib.Tactic.ClearExcept
public import ExceptionalUniversalActual
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportZeroCGeometry
variable {n : ℕ}

theorem singleton_support (v : ix n → ℤ) (hv : ∀ j,0≤v j ∧ v j≤2)
    (hs : (∑ j,v j)=1) : ∃ j0,∀ j,v j=I (j=j0) := by
  classical
  have hn : ∃ j,v j≠0 := by
    by_contra! h
    simp [h] at hs
  obtain ⟨j0,hj0⟩ := hn
  have h1 := single_le_sum (f:=v) (fun j _=>(hv j).1) (mem_univ j0)
  have he : v j0=1 := by have :=hv j0; omega
  have hz : (∑ j∈(univ.erase j0 : Finset (ix n)),v j)=0 := by
    have h := sum_erase_add univ v (mem_univ j0)
    omega
  refine ⟨j0,fun j=>?_⟩
  by_cases hj:j=j0
  · subst j; simp [he,I]
  · have hh := single_le_sum (f:=v) (s:=univ.erase j0) (fun j _=>(hv j).1) (show j∈univ.erase j0 by simp [hj])
    simp [I,hj]
    have :=hv j
    omega

-- There cannot be just two marked rows in an actual exceptional witness.
public theorem at_least_three (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m) : (R.card:ℤ)≤(n:ℤ)-3 := by
  classical
  by_contra! hr
  have hR := P.rmin
  have hR2 : (R.card:ℤ)=(n:ℤ)-2 := by omega
  let M := (univ : Finset (ix n))\R
  let X := marks R e
  have hM : (M.card:ℤ)=(n:ℤ)-(R.card:ℤ) := by
    unfold M
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
  have heM : e∈M := by simp [M,P.exception]
  have hX : X.card=1 := by
    change (M.erase e).card=1
    rw [card_erase_of_mem heM]
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hX
  have hs (v : ix n→ℤ) : (∑ k∈M,v k)=v i+v e := by
    have h := sum_erase_add M v heM
    change (∑ k∈X,v k)+v e=_ at h
    rw [hi,sum_singleton] at h
    exact h.symm
  have hzero (j : ix n) (hj : j∈good A c e) : A i j=0 := by
    have ho := (mem_filter.mp hj).1
    have hc := (mem_filter.mp ho).2
    have hz := (mem_filter.mp hj).2
    have hsum : (∑ k∈R,A k j)=(R.card:ℤ) := by
      calc
        _ = ∑ k∈R,(1:ℤ) := sum_congr rfl (fun k hk=>by simp [P.rep k hk j,word,hc])
        _ = _ := by simp
    have ht : (∑ k∈R,A k j)+(∑ k∈M,A k j)=∑ k,A k j := sum_add_sum_compl _ _
    rw [hsum,hs,hz] at ht
    have hm := P.margins.2 j
    have hn := P.nsize
    have ha := P.residues i j
    omega
  obtain ⟨_,hg,_,hh⟩ := good_geometry A R X ∅ c e m P (by rfl)
    (by
      obtain ⟨_,_,_,_,hv,_,_⟩ := basic A R c e m P
      have hsum := sum_nonneg (s:=marks R e) (fun k _=>hv k)
      have hd : 0≤((dense A R e).card:ℤ) := by positivity
      have he := hv e
      simp
      omega)
  simp only [sdiff_empty] at hg hh
  have ht : (∑ j∈good A c e,count A X j 0)=(good A c e).card := by
    calc
      _ = ∑ j∈good A c e,(1:ℤ) := sum_congr rfl (fun j hj=>by rw [show X={i} from hi]; unfold count; rw [sum_singleton]; simp [I,hzero j hj])
      _ = _ := by simp
  omega

-- In the absence of a reserve, the entire marked block has at most
-- ONE ordinary defect (a C-one or a hole). The exceptional singleton
-- is the only source of C credit on all other C columns.
set_option maxHeartbeats 0 in
public theorem no_slot_geometry (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m)
    (hs : (∑ j,A e j)=1)
    (hC : ∀ j∈Cset c,MyersonSupportSurplusColumns.ac A (univ\R) j+2*cz A j<5)
    (hO : ∀ j∈Oset c,cz A j≤1) :
    ∃ j0, (∀ j,A e j=I (j=j0)) ∧
      (∑ i∈marks R e,(F A c i+rz A i))≤1 ∧
      (∀ j∈Oset c,cz A j=0 → (∑ i∈marks R e,(F A c i+rz A i))=0) ∧
      (∀ j∈Oset c,j≠j0 → cz A j=1 ∧ 2≤count A (marks R e) j 2) ∧
      (∀ i∈marks R e,F A c i+T A c i=((Cset c).card:ℤ)) ∧
      2*((marks R e).card:ℤ)≤(R.card:ℤ)-2 := by
  classical
  obtain ⟨j0,hj0⟩ := singleton_support (A e) (P.residues e) hs
  let X := marks R e
  let M := (univ : Finset (ix n))\R
  let C := Cset c
  let O := Oset c
  let Z j := count A X j 0
  let U j := count A X j 1
  let B j := count A X j 2
  have heM : e∈M := by simp [M,P.exception]
  have hsplit (v : ix n→ℤ) : (∑ i∈X,v i)+v e=∑ i∈M,v i := sum_erase_add M v heM
  have hrep : ∀ i∈R,A i=word c := fun i hi=>funext (P.rep i hi)
  have hcnt (j : ix n) := MyersonSupportSurplusColumns.column_counts A c R M j rfl hrep
  have hzero (j : ix n) : Z j+I (A e j=0)=cz A j := by
    have h := hsplit (fun i=>I (A i j=0))
    exact h.trans (hcnt j).2.2
  have hone (j : ix n) : U j+I (A e j=1)=MyersonSupportSurplusColumns.ac A M j := hsplit _
  have htwo (j : ix n) : B j+I (A e j=2)=MyersonSupportSurplusColumns.bc A M j := hsplit _
  have hZ (j : ix n) : 0≤Z j := count_nn A X j 0
  have hU (j : ix n) : 0≤U j := count_nn A X j 1
  have hB (j : ix n) : 0≤B j := count_nn A X j 2
  have hn := P.nsize
  have hm3 := P.mmin
  have hf := P.fmin
  have hc' (j : ix n) (hj:j∈C) :
      U j=I (j=j0) ∧ Z j=0 := by
    have h2 := (mem_filter.mp hj).2
    have hline := line_counts (fun i=>A i j) m hn (by omega) (fun i=>P.residues i j) (P.margins.2 j)
    have hcnt1 := (hcnt j).1
    simp [h2,I] at hcnt1
    have hz : cnt (fun i=>A i j) 0=cz A j := rfl
    have hb := hC j hj
    have he := hone j
    have hZ0 := hzero j
    have hn0 := hZ j
    have hu0 := hU j
    have hcred := C_credit A R c e m P j hj
    have hm : (MyersonSupportSurplusColumns.ac A M j+2*cz A j)%3=2 := by
      change MyersonSupportSurplusColumns.ac A M j+2*cz A j<5 at hb
      clear * - hline hcnt1 hz
      omega
    change MyersonSupportSurplusColumns.ac A M j+2*cz A j<5 at hb
    change 2≤MyersonSupportSurplusColumns.ac A M j+2*cz A j at hcred
    have hcred2 : MyersonSupportSurplusColumns.ac A M j+2*cz A j=2 := by omega
    by_cases h:j=j0
    · have hval : A e j=1 := by rw [hj0]; simp [I,h]
      rw [show I (A e j=1)=1 by simp [I,hval]] at he
      rw [show I (A e j=0)=0 by simp [I,hval]] at hZ0
      rw [show I (j=j0)=1 by simp [I,h]]
      clear * - he hZ0 hn0 hu0 hcred2
      omega
    · have hval : A e j=0 := by rw [hj0]; simp [I,h]
      rw [show I (A e j=1)=0 by simp [I,hval]] at he
      rw [show I (A e j=0)=1 by simp [I,hval]] at hZ0
      rw [show I (j=j0)=0 by simp [I,h]]
      clear * - he hZ0 hn0 hu0 hcred2
      omega
  have ho' (j : ix n) (hj:j∈O) : Z j≤I (j=j0) := by
    have hz := hzero j
    have hn0 := hZ j
    have hb := hO j hj
    by_cases h:j=j0
    · have hval : A e j=1 := by rw [hj0]; simp [I,h]
      rw [show I (A e j=0)=0 by simp [I,hval]] at hz
      rw [show I (j=j0)=1 by simp [I,h]]
      clear * - hz hb
      omega
    · have hval : A e j=0 := by rw [hj0]; simp [I,h]
      rw [show I (A e j=0)=1 by simp [I,hval]] at hz
      rw [show I (j=j0)=0 by simp [I,h]]
      clear * - hz hb
      omega
  have hOgood (j : ix n) (hj:j∈O) (hne:j≠j0) : cz A j=1 ∧ 2≤B j := by
    have hz := hzero j
    have hb := hO j hj
    have hz0 := hZ j
    have hB0 := hB j
    have hz' : cz A j=1 := by
      have he0 : A e j=0 := by rw [hj0]; simp [I,hne]
      rw [show I (A e j=0)=1 by simp [I,he0]] at hz
      clear * - hz hb hz0
      omega
    have hc0 := (mem_filter.mp hj).2
    have hline := line_counts (fun i=>A i j) m hn (by omega) (fun i=>P.residues i j) (P.margins.2 j)
    have hcnt2 := (hcnt j).2.1
    simp [hc0,I] at hcnt2
    have he := htwo j
    simp [hj0 j,I,hne] at he
    have hcz : cnt (fun i=>A i j) 0=cz A j := rfl
    refine ⟨hz',?_⟩
    clear * - hline hcnt2 he hz' hcz hB0
    omega
  have hFsum : (∑ i∈X,F A c i)=I (j0∈C) := by
    unfold F
    rw [sum_comm]
    change (∑ j∈C,U j)=_
    calc
      _ = ∑ j∈C,I (j=j0) := sum_congr rfl (fun j hj=>(hc' j hj).1)
      _ = _ := by simp [I]
  have hzsum : (∑ i∈X,rz A i)=∑ j,Z j := by
    unfold rz
    rw [sum_comm]
    rfl
  have hzC : (∑ j∈C,Z j)=0 := sum_eq_zero (fun j hj=>(hc' j hj).2)
  have hzO : (∑ j∈O,Z j)≤I (j0∈O) := by
    have h := sum_le_sum (s:=O) ho'
    simpa [I] using h
  have hCO : O=univ\C := complement c P.status
  have hzpart : (∑ j∈C,Z j)+(∑ j∈O,Z j)=∑ j,Z j := by rw [hCO]; exact sum_add_sum_compl _ _
  have hrare : (∑ i∈X,(F A c i+rz A i))≤1 := by
    rw [sum_add_distrib,hFsum,hzsum,←hzpart,hzC,zero_add]
    by_cases h:j0∈C
    · have hnot : j0∉O := by simp [hCO,h]
      simp [I,h,hnot] at hzO ⊢
      omega
    · have hyes : j0∈O := by simp [hCO,h]
      simp [I,h,hyes] at hzO ⊢
      omega
  have hrare0 (j : ix n) (hj:j∈O) (hz:cz A j=0) :
      (∑ i∈X,(F A c i+rz A i))=0 := by
    have he : j=j0 := by by_contra hn; have :=(hOgood j hj hn).1; omega
    subst j
    have hc0 : j0∉C := by intro hc; simpa [hCO,hc] using hj
    have hzj := hzero j0
    simp [hj0 j0,I,hz] at hzj
    have hzO0 : (∑ j∈O,Z j)=0 := by
      apply sum_eq_zero
      intro j hj
      by_cases he:j=j0
      · subst j; omega
      · have hb := ho' j hj
        have hnn := hZ j
        simp [I,he] at hb
        omega
    rw [sum_add_distrib,hFsum,hzsum,←hzpart,hzC,hzO0]
    simp [I,hc0]
  have hCfull (i : ix n) (hi:i∈X) : F A c i+T A c i=(C.card:ℤ) := by
    have he (j : ix n) (hj:j∈C) : A i j≠0 := by
      intro hz
      have h := single_le_sum (f:=fun k=>I (A k j=0)) (fun k _=>(ind_bounds _).1) hi
      have hz0 := (hc' j hj).2
      change I (A i j=0)≤Z j at h
      simp [I,hz] at h
      omega
    unfold F T
    rw [←sum_add_distrib]
    calc
      _ = ∑ j∈C,(1:ℤ) := sum_congr rfl (fun j hj=>by
        have ha := P.residues i j
        have he' := he j hj
        have hh : A i j=1 ∨ A i j=2 := by omega
        rcases hh with h|h <;> simp [I,h])
      _ = _ := by simp
  have hrowrare (i : ix n) (hi:i∈X) : F A c i+rz A i≤1 := by
    have h := single_le_sum (f:=fun k=>F A c k+rz A k) (fun k _=>by
      have h := (row_counts A c k P.residues P.status).1
      have hz := rz_nn A k
      omega) hi
    omega
  have hcharge (i : ix n) (hi:i∈X) : 2-(F A c i+rz A i)≤excess A c i := by
    obtain ⟨hF,hT,ha,hb,hz,hfc,hoc,h1,h2,hct,hs'⟩ := row_counts A c i P.residues P.status
    have hfull := hCfull i hi
    have hr := hrowrare i hi
    have hline := line_counts (A i) m hn (by omega) (P.residues i) (P.margins.1 i)
    have hzm : rz A i=cnt (A i) 0 := rfl
    have hfmod := P.fmod
    change F A c i+T A c i=((Cset c).card:ℤ) at hfull
    have hdef := defect_eq A c i P.residues P.status
    by_cases h0:F A c i+rz A i=0
    · have hF0 : F A c i=0 := by omega
      have hz0 : rz A i=0 := by omega
      have hbne : b A c i≠0 := by
        intro hb0
        have hd : defect (A i) c=0 := by rw [hdef]; simp [MyersonSupportSurplusRowPlan.charge,hF0,hb0,hz0,w,k]; omega
        exact P.distinct i hi ((defect_zero_iff (A i) c (P.residues i) P.status).mp hd)
      have hb3 : 3≤b A c i := by
        clear * - hline h2 hzm hz0 hF0 hfull hfmod hb hbne
        omega
      unfold excess
      rw [hdef]
      simp [MyersonSupportSurplusRowPlan.charge,hF0,hz0,w,k]
      omega
    · by_cases hz0:rz A i=0
      · have he := (P.charges i hi).2 hz0
        omega
      · have hz1 : rz A i=1 := by omega
        have hF0 : F A c i=0 := by omega
        have hb1 : 1≤b A c i := by
          clear * - hline h2 hzm hz1 hF0 hfull hfmod hb
          omega
        unfold excess
        rw [hdef]
        simp [MyersonSupportSurplusRowPlan.charge,hF0,hz1,w,k]
        omega
  have hsum := sum_le_sum (s:=X) hcharge
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hsum
  change _≤exsum A R c e at hsum
  have hbud := P.budget
  obtain ⟨_,he0,hb0,_,_,_,_⟩ := basic A R c e m P
  refine ⟨j0,hj0,hrare,hrare0,hOgood,hCfull,?_⟩
  change (2:ℤ)*((X.card:ℤ))≤(R.card:ℤ)-2
  clear * - hsum hrare hbud he0 hb0 hf
  omega

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.at_least_three
#print axioms MyersonSupportExceptionalUniversal.no_slot_geometry
