module
public import Mathlib.Tactic.ClearExcept
public import ExceptionalExchangeRows
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportUniversalPositiveRecovery
variable {n : ℕ}

-- All actual no-slot inputs, with the original permutation conclusion.
set_option maxHeartbeats 0 in
theorem actual_no_slot (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m) (hh4 : 4≤(R.card:ℤ))
    (hs : (∑ j,A e j)=1)
    (hC : ∀ j∈Cset c,MyersonSupportSurplusColumns.ac A (univ\R) j+2*cz A j<5)
    (hO : ∀ j∈Oset c,cz A j≤1) :
    Within A (4*m) := by
  classical
  obtain ⟨j0,hej0,hrare,hrare0,hgood,hfull,hXbound⟩ := no_slot_geometry A R c e m P hs hC hO
  let X := marks R e
  let M := (univ : Finset (ix n))\R
  let C := Cset c
  let O := Oset c
  let h : ℤ := R.card
  have heM : e∈M := by simp [M,P.exception]
  have hXm (i : ix n) : i∈X ↔ i∉R ∧ i≠e := by simp [X,marks,and_comm]
  have heX : e∉X := by simp [X,marks]
  have hsplit (v : ix n→ℤ) : (∑ i∈X,v i)+v e=∑ i∈M,v i := sum_erase_add M v heM
  have hnn (i : ix n) : 0≤F A c i+rz A i :=
    add_nonneg (row_counts A c i P.residues P.status).1 (rz_nn A i)
  have hrareRow (i : ix n) (hi:i∈X) : F A c i+rz A i≤1 := by
    have hh := single_le_sum (f:=fun i=>F A c i+rz A i) (fun i _=>hnn i) hi
    change (∑ i∈X,(F A c i+rz A i))≤1 at hrare
    omega
  have hclass (i : ix n) (hi:i∈X) (hb1:b A c i=1) : 1≤F A c i+rz A i := by
    obtain ⟨hF,hT,ha,hb,hz,hfc,hoc,h1,h2,hct,hs'⟩ := row_counts A c i P.residues P.status
    have hline := line_counts (A i) m P.nsize (by have :=P.mmin; omega) (P.residues i) (P.margins.1 i)
    have hmod := P.fmod
    have hf := hfull i hi
    have hzc : cnt (A i) 0=rz A i := rfl
    clear * - hF hz h2 hline hmod hf hb1 hzc
    omega
  obtain ⟨jstar,hjs,hjne,havoid,U,hUc,hU,hU2⟩ := exchange_slots A R c e m P j0 hrare
    (fun j hj hn=>⟨by have :=(hgood j hj hn).1; omega,(hgood j hj hn).2⟩) hclass
  let u (i : ix n) := I (i∈U)
  have hu (i : ix n) : u i=0 ∨ u i=1 := by have :=ind_bounds (i∈U); change 0≤u i ∧ u i≤1 at this; omega
  have hu2 (i : ix n) (hi:u i=1) : A i jstar=2 := by
    have hmem : i∈U := by by_contra hn; simp [u,I,hn] at hi
    exact hU2 i hmem
  have husum : (∑ i∈X,u i)=2 := by
    unfold u
    rw [MyersonSupportSurplusSlots.count_filter]
    have he : X.filter (fun i=>i∈U)=U := by ext i; simp only [mem_filter]; exact ⟨fun h=>h.2,fun hi=>⟨hU hi,hi⟩⟩
    rw [he,hUc]
    norm_num
  have hrows (i : ix n) : ∃ W H : ix n→ℤ,i∈X →
      (∀ j,0≤W j ∧ W j≤3 ∧ (A i j=0 → W j=0) ∧ (j∈Cset c → A i j=1 → W j=3)) ∧
      (∑ j,W j)=3*target (A i) (2*m+2) (2*m-2) ∧
      (∑ j,two (A i j) (W j))≤3*((2*(m:ℤ)+2)-target (A i) (2*m+2) (2*m-2)) ∧
      (∀ j, -u i*I (j=jstar)≤W j-mass (A i j) ∧ W j-mass (A i j)≤2) ∧
      (∀ j,0≤H j ∧ (j=jstar → H j=0)) ∧
      (∑ j,H j)≤2*(F A c i+rz A i)+u i ∧
      (∀ j∈Oset c,(if A i j=2 then W j-mass (A i j) else 0)=H j-u i*I (j=jstar)) := by
    by_cases hi:i∈X
    · obtain ⟨W,H,hW⟩ := exchange_row A c i jstar m (u i) P.nsize P.mmin P.residues P.margins P.status P.fmin P.fmod (hfull i hi) (hrareRow i hi) (P.distinct i hi) hjs (hu i) (hu2 i) (havoid i hi)
      exact ⟨W,H,fun _=>hW⟩
    · exact ⟨fun _=>0,fun _=>0,fun h=>False.elim (hi h)⟩
  choose W H hW using hrows
  let G i j := if i=e then 3*I (j=j0) else if i∈X then W i j else 0
  let ur i := I (i=e)
  let uc j := I (j=jstar)
  have hE (j : ix n) : G e j-mass (A e j)=I (j=j0) := by
    rw [hej0 j]
    by_cases hj:j=j0 <;> simp [G,I,hj,mass]
  have hE2 (j : ix n) : A e j≠2 := by rw [hej0]; have :=ind_bounds (j=j0); omega
  have hG (i j : ix n) (hi:i∈X) : G i j=W i j := by simp [G,hi,(hXm i).mp hi |>.2]
  have hdelta (j : ix n) : delta A G M j=(∑ i∈X,(W i j-mass (A i j)))+I (j=j0) := by
    unfold delta
    rw [←hsplit (fun i=>G i j-mass (A i j)),hE]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [hG i j hi]
  have hdelta_bounds (j : ix n) : -2*I (j=jstar)≤delta A G M j ∧ delta A G M j≤2*(X.card:ℤ)+1 := by
    rw [hdelta]
    have hl := sum_le_sum (s:=X) (f:=fun i=>-u i*I (j=jstar))
      (g:=fun i=>W i j-mass (A i j)) (fun i hi=>((hW i hi).2.2.2.1 j).1)
    have hh := sum_le_sum (s:=X) (f:=fun i=>W i j-mass (A i j))
      (g:=fun _=>(2:ℤ)) (fun i hi=>((hW i hi).2.2.2.1 j).2)
    rw [←sum_mul,sum_neg_distrib,husum] at hl
    simp only [sum_const,nsmul_eq_mul] at hh
    have he := ind_bounds (j=j0)
    omega
  have hHsum (j : ix n) : (∑ i∈X,H i j)≤2*(∑ i∈X,(F A c i+rz A i))+2 := by
    have ht (i : ix n) (hi:i∈X) : H i j≤2*(F A c i+rz A i)+u i := by
      have hh := single_le_sum (f:=H i) (fun k _=>((hW i hi).2.2.2.2.1 k).1) (mem_univ j)
      exact hh.trans (hW i hi).2.2.2.2.2.1
    have hh := sum_le_sum (s:=X) ht
    rw [sum_add_distrib,←mul_sum,husum] at hh
    exact hh
  have hdelta2 (j : ix n) (hj:j∈O) : deltaTwo A G M j=(∑ i∈X,H i j)-2*I (j=jstar) := by
    unfold deltaTwo
    rw [←hsplit (fun i=>if A i j=2 then G i j-mass (A i j) else 0)]
    rw [show (if A e j=2 then G e j-mass (A e j) else 0)=0 by simp [hE2 j],add_zero]
    have ht : (∑ i∈X,if A i j=2 then G i j-mass (A i j) else 0)=
        ∑ i∈X,(H i j-u i*I (j=jstar)) := by
      apply sum_congr rfl
      intro i hi
      rw [hG i j hi]
      exact (hW i hi).2.2.2.2.2.2 j hj
    rw [ht,sum_sub_distrib,←sum_mul,husum]
  have htwoCol (j : ix n) (hj:j∈O) : deltaTwo A G M j+6*uc j≤2*cz A j+2 := by
    rw [hdelta2 j hj]
    by_cases hs':j=jstar
    · subst j
      have hzero : (∑ i∈X,H i jstar)=0 := sum_eq_zero (fun i hi=>((hW i hi).2.2.2.2.1 jstar).2 rfl)
      have hz := (hgood jstar hjs hjne).1
      simp [uc,I,hzero]
      omega
    · have hsum := hHsum j
      have hz := cz_nn A j
      simp [uc,I,hs']
      by_cases hz0:cz A j=0
      · have hr0 := hrare0 j hj hz0
        change (∑ i∈X,(F A c i+rz A i))=0 at hr0
        omega
      · change (∑ i∈X,(F A c i+rz A i))≤1 at hrare
        omega
  have hrep : ∀ i∈R,A i=word c := fun i hi=>funext (P.rep i hi)
  have heLine := line_counts (A e) m P.nsize (by have :=P.mmin; omega) (P.residues e) (P.margins.1 e)
  have heMass := (MyersonSupportNineRows.mass_counts (A e) (P.residues e)).2
  have he1 : cnt (A e) 1=1 := by
    have h1 := cnt_nn (A e) 1
    have h2 := cnt_nn (A e) 2
    omega
  have he2 : cnt (A e) 2=0 := by omega
  have heT : target (A e) (2*m+2) (2*m-2)=2 := by omega
  apply recover A G R c m ur uc (fun _=>0) (fun _=>0) P.residues P.margins P.status P.nsize P.mmin P.hmin hrep
  · intro i
    exact ⟨(ind_bounds _).1,(ind_bounds _).1,by simp,by simp⟩
  · simp [ur,uc,I]
  · simp
  · intro i hi
    have hne:i≠e := fun h=>P.exception (h ▸ hi)
    have hx:i∉X := fun hx=>((hXm i).mp hx).1 hi
    exact ⟨by simp [ur,I,hne],by simp,fun j=>by simp [G,hne,hx]⟩
  · intro i j
    by_cases hi:i=e
    · subst i
      rw [hej0 j]
      by_cases hj:j=j0 <;> simp [G,I,hj]
    · by_cases hx:i∈X
      · have hw := (hW i hx).1 j
        simpa [G,hi,hx] using (show 0≤W i j ∧ W i j≤3 ∧ (A i j=0 → W i j=0) from ⟨hw.1,hw.2.1,hw.2.2.1⟩)
      · simp [G,hi,hx]
  · intro i hi
    by_cases he:i=e
    · subst i
      have hzero : (∑ j,two (A e j) (G e j))=0 := by simp [two,hE2]
      rw [hzero,heT]
      have hm3 := P.mmin
      have hd : (∑ j,G e j)=3 := by simp [G,I]
      rw [hd]
      simp [ur,I]
      omega
    · have hx : i∈X := (hXm i).mpr ⟨hi,he⟩
      have hrow := (hW i hx).2.1
      have htwo := (hW i hx).2.2.1
      simp [G,he,hx,ur,I]
      exact ⟨hrow,htwo⟩
  · intro j hj
    have hne:j≠jstar := by intro he; subst j; have ha:=(mem_filter.mp hjs).2; have hb:=(mem_filter.mp hj).2; omega
    have hbound := hdelta_bounds j
    simp [I,hne] at hbound
    have hcred := C_credit A R c e m P j hj
    refine ⟨by simp,?_,?_,?_,?_⟩
    · intro i hi hone
      by_cases he:i=e
      · subst i
        have hje:j=j0 := by by_contra hn; simp [hej0 j,I,hn] at hone
        simp [G,I,hje]
      · have hx := (hXm i).mpr ⟨hi,he⟩
        rw [hG i j hx]
        exact ((hW i hx).1 j).2.2.2 hj hone
    · change delta A G M j+3*uc j≤h+4
      simp [uc,I,hne]
      change 2*(X.card:ℤ)≤h-2 at hXbound
      omega
    · change -delta A G M j-3*uc j≤2*h-4
      simp [uc,I,hne]
      omega
    · simpa [uc,I,hne] using hcred
  · intro j hj
    have hd := hdelta_bounds j
    have hu := ind_bounds (j=jstar)
    have hUbound : uc j≤1 := hu.2
    have hlow : -2*uc j≤delta A G M j := hd.1
    change 2*(X.card:ℤ)≤h-2 at hXbound
    refine ⟨?_,?_,?_⟩
    · change delta A G M j+3*uc j-3*0≤2*h+4
      omega
    · change -delta A G M j-3*uc j+3*0≤h-4
      have huc : 0≤uc j := hu.1
      omega
    · simpa using htwoCol j hj
  · apply sum_nonneg
    intro j hj
    have hne:j≠jstar := by intro he; subst j; have ha:=(mem_filter.mp hjs).2; have hb:=(mem_filter.mp hj).2; omega
    have hd := (hdelta_bounds j).1
    simpa [I,hne] using hd

-- All actual exceptional data, hence the full universal Forward residue.
public theorem actual_all (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m) (hh4 : 4≤(R.card:ℤ)) :
    Within A (4*m) := by
  rcases actual_or_noslot A R c e m P hh4 with h|⟨hs,hC,hO⟩
  · exact h
  · exact actual_no_slot A R c e m P hh4 hs hC hO

end MyersonSupportExceptionalUniversal

namespace MyersonSupportFewMarks
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportGlobalFrontier MyersonSupportSmallDirectional MyersonSupportModOne

theorem exceptional_after_three : ExceptionalAfterThree := by
  intro m hm A r c ha hM hw hF he hh hz hR
  have hn : ((3*m:ℕ):ℤ)=3*(m:ℤ) := by push_cast; ring
  obtain ⟨e,P⟩ := MyersonSupportExceptionalUniversal.actual_data A r c m hn (by omega) ha hM hw hF he (by omega)
  have hc := MyersonSupportNested.ordRows_card A r c
  have hf := hw.2.2.2.1
  have hfmod := hw.2.2.2.2.1
  have hmin := hw.2.2.2.2.2.2.1
  have h4 : 4≤repeatCount A r c := by
    by_cases hf1:cnt c 2=1
    · exact (hR hf1).1
    · omega
  exact MyersonSupportExceptionalUniversal.actual_all A (MyersonSupportNested.ordRows A r c) c e m P (by omega)

public theorem global_sharp_iff_backward_actual :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔ BackwardRestFew := by
  rw [global_sharp_iff_two_actual]
  exact ⟨And.right,fun h=>⟨exceptional_after_three,h⟩⟩

end MyersonSupportFewMarks
#print axioms MyersonSupportExceptionalUniversal.actual_no_slot
#print axioms MyersonSupportExceptionalUniversal.actual_all
#print axioms MyersonSupportFewMarks.exceptional_after_three
#print axioms MyersonSupportFewMarks.global_sharp_iff_backward_actual
