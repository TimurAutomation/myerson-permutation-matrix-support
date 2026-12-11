module
public import BackwardF4Data
public import NoSurplusNegativeC
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry
variable {n : ℕ}

-- All these corrections are attached to the original matrix and to
-- the very same failed positive subset, not to an independently chosen cut.
public theorem f4_negative_choices (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf4 : 4≤cnt c 2)
    (Q : Finset (ix n))
    (hQ : ∀ i∈Q,i∉MyersonSupportNested.ordRows A r c)
    (hholes : ∀ i∈Q,∃ j∈Cset c,A i j=0)
    (hq : ((MyersonSupportNested.ordRows A r c).card:ℤ)-((Cset c).card:ℤ)<(Q.card:ℤ))
    (hd : 2*(((MyersonSupportNested.ordRows A r c).card:ℤ)-((Cset c).card:ℤ))-2<(badDense A (Cset c) Q).card) :
    let R := MyersonSupportNested.ordRows A r c
    let M := (univ:Finset (ix n))\R
    let C := Cset c
    let h := (R.card:ℤ)
    let f := (C.card:ℤ)
    let S := ∑ i∈M,excess A c i
    let Z := M.filter (fun i=>rz A i=0 ∧ b A c i=0)
    ∃ (U : Finset (ix n)) (uc : ix n→ℤ) (pos neg : ix n→ix n),
      U⊆Q ∧ (U.card:ℤ)=(h-2*f+2)/3 ∧
      (∀ i∈U,6≤b A c i) ∧
      (∀ j,0≤uc j ∧ (if j∈C then uc j≤min ((h-2)/3) ((2*cz A j+1)/3) else uc j=0)) ∧
      (∑ j,uc j)=(U.card:ℤ) ∧ Disjoint U Z ∧ 2*(Z.card:ℤ)≤S ∧
      (∀ i∈Z,pos i∈C ∧ A i (pos i)=1 ∧ (Z.card:ℤ)≤h-2-3*uc (pos i) ∧ neg i∈C ∧ A i (neg i)=2) := by
  classical
  dsimp
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  let C := Cset c
  let O := Oset c
  let h := (R.card:ℤ)
  let f := (C.card:ℤ)
  let S := ∑ i∈M,excess A c i
  let Z := M.filter (fun i=>rz A i=0 ∧ b A c i=0)
  have hc := hw.2.1
  have hf : 4≤f := by rw [show f=cnt c 2 from cardC c]; exact hf4
  have hfm : f%3=1 := by rw [show f=cnt c 2 from cardC c]; exact hw.2.2.2.2.1
  have hO : (O.card:ℤ)=(n:ℤ)-f := by rw [show O=Oset c from rfl,cardO c hc,←cardC c]
  have hOeq : O=outsideCols C := complement c hc
  obtain ⟨hex,hSn,hSb,hh,_⟩ := MyersonSupportSurplusAdmission.actual_resource A r c m hn ha hm hw hb
  change (∀ i∈M,0≤excess A c i ∧ (rz A i=0→1≤excess A c i)) at hex
  change S≤h-2*f-3 at hSb
  change 2*f+3≤h at hh
  obtain ⟨U,uc,hU,hUK,hUb,huc,hsuc⟩ := MyersonSupportNoSurplusRepair.negative_admission A R C Q ha hf hh hQ hholes hq hd
  change (U.card:ℤ)=(h-2*f+2)/3 at hUK
  have hUb' (i : ix n) (hi:i∈U) : 6≤b A c i := by
    have he := hUb i hi
    rw [←hOeq] at he
    exact he
  have hUZ : Disjoint U Z := by
    refine disjoint_left.mpr ?_
    intro i hi hz
    have he := hUb' i hi
    have hz' := (mem_filter.mp hz).2.2
    omega
  have hZdata (i : ix n) (hi:i∈Z) : 3≤F A c i ∧ 1≤MyersonSupportSurplusAdmission.T A c i ∧ 2≤excess A c i := by
    have hiM := (mem_filter.mp hi).1
    have hz := (mem_filter.mp hi).2.1
    have hb0 := (mem_filter.mp hi).2.2
    obtain ⟨hF,hT,ha',hb',hz',hfc,hoc,h1,h2,hct,hsumr⟩ := row_counts A c i ha hc
    change F A c i+MyersonSupportSurplusAdmission.T A c i≤f at hfc
    change a A c i+b A c i≤(O.card:ℤ) at hoc
    have hm' := hm.1 i
    rw [←hsumr] at hm'
    have hcharge : excess A c i=F A c i-1 := by
      unfold excess
      rw [defect_eq A c i ha hc]
      simp [MyersonSupportSurplusRowPlan.charge,hb0,hz,w,k]
      omega
    have he := (hex i hiM).1
    omega
  have hZsum : 2*(Z.card:ℤ)≤S := by
    have h1 := sum_le_sum (s:=Z) (fun i hi=>(hZdata i hi).2.2)
    simp only [sum_const,nsmul_eq_mul] at h1
    have h2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : Z⊆M) (fun i hi _=>(hex i hi).1)
    change (∑ i∈Z,excess A c i)≤S at h2
    omega
  have hK : 3*(U.card:ℤ)≤h-2 := by omega
  have huc' : (∑ j,uc j)=(U.card:ℤ) := hsuc.trans hUK.symm
  obtain ⟨pos,neg,hpos⟩ := MyersonSupportNoSurplusNegativeC.choose_safe A C Z uc h (U.card:ℤ)
    (fun j=>(huc j).1) huc' hK (by omega)
    (fun i hi=>(hZdata i hi).1) (fun i hi=>(hZdata i hi).2.1)
  exact ⟨U,uc,pos,neg,hU,hUK,hUb',huc,huc',hUZ,hZsum,hpos⟩

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f4_negative_choices
