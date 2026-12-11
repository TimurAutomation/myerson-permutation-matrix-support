module
public import NineLate
public import NoSurplusPlan
namespace MyersonSupportNineBackward
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission
variable {n : ℕ}

public theorem singleton_charge (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i j0 : ix n)
    (ha : Residues A) (hm : Margins A 1) (hc : ∀ j,c j=0 ∨ c j=2)
    (hC : Cset c={j0}) (hn : (n:ℤ)%3=0) (hnot : ¬repeated (A i) c) :
    A i j0≤excess A c i := by
  classical
  have hF : F A c i=I (A i j0=1) := by unfold F; rw [hC]; simp
  have hT : T A c i=I (A i j0=2) := by unfold T; rw [hC]; simp
  obtain ⟨hFn,hTn,han,hbn,hzn,hfc,hoc,hones,htwos,hcount,hsum⟩ := row_counts A c i ha hc
  have hmod := hm.1 i
  rw [←hsum] at hmod
  have hw := k_w (rz A i) hzn
  have hv : A i j0=0 ∨ A i j0=1 ∨ A i j0=2 := by have :=ha i j0; omega
  unfold excess
  rw [defect_eq A c i ha hc]
  unfold MyersonSupportSurplusRowPlan.charge
  have hne : defect (A i) c≠0 := fun h=>hnot ((defect_zero_iff (A i) c (ha i) hc).mp h)
  have hnon := defect_nonneg (A i) c
  rw [defect_eq A c i ha hc] at hne hnon
  unfold MyersonSupportSurplusRowPlan.charge at hne hnon
  rcases hv with e|e|e
  · rw [e]; omega
  · simp [e,I] at hF hT
    have hh : 1≤b A c i+w (rz A i) := by
      by_cases hz : 0<rz A i
      · have :=hw.2.2.2.2 hz; omega
      · have hz0 : rz A i=0 := by omega
        have hbb : 1≤b A c i := by omega
        omega
    rw [e,hF,hT]
    omega
  · simp [e,I] at hF hT
    have hbm : (b A c i)%3=(rz A i)%3 := by omega
    have hh : 3≤b A c i+w (rz A i) := by
      by_cases hz : 0<rz A i
      · have hf := MyersonSupportNoSurplusPlan.full_zero_charge (b A c i) (rz A i) hbn hz hbm
        exact hf
      · have hz0 : rz A i=0 := by omega
        have hw0 : w (rz A i)=0 := by rw [hz0]; decide
        rw [hF,hT,hw0] at hne
        omega
    rw [e,hF,hT]
    omega

public theorem actual_nine_backward (A : ix 9 → ix 9 → ℤ) (r c : ix 9 → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hw : WeakA A r c) (hb : Backward A r c)
    (hf : cnt c 2=1) (hmin : 5≤repeatCount A r c) (hmax : repeatCount A r c≤7) :
    Within A 12 := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ : Finset (ix 9))\R
  let C := Cset c
  have hc := hw.2.1
  have hC : C.card=1 := by have he := cardC c; change (C.card:ℤ)=cnt c 2 at he; omega
  obtain ⟨j0,hj0⟩ := card_eq_one.mp hC
  have hCmem (j : ix 9) : c j=2 ↔ j=j0 := by
    have he : j∈C ↔ j=j0 := by rw [hj0]; simp
    simpa [C,Cset] using he
  have hR : (R.card:ℤ)=repeatCount A r c := MyersonSupportNested.ordRows_card A r c
  have hcases : R.card=5 ∨ R.card=6 ∨ R.card=7 := by omega
  obtain ⟨hEx,hS0,hSb,hh,hresources⟩ := MyersonSupportSurplusAdmission.actual_resource A r c 3 (by decide) ha hm hw hb
  change (∀ i∈M,0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i)) at hEx
  change (∑ i∈M,excess A c i)≤(R.card:ℤ)-2*(C.card:ℤ)-3 at hSb
  rw [hC] at hSb
  norm_num at hSb
  have hno := (MyersonSupportBackwardAdmission.resource A r c ha hw hb).1
  have hnrep (i : ix 9) (hi : i∈M) : ¬repeated (A i) c := by
    intro he
    have hr : r i≠0 := cnt_zero r 0 hno i
    exact (mem_sdiff.mp hi).2 ((MyersonSupportNested.ordRows_mem A r c i).mpr ⟨hr,he⟩)
  have hsum : (∑ i∈M,A i j0)≤(R.card:ℤ)-5 := by
    have he := sum_le_sum (s:=M) (fun i hi=>singleton_charge A c i j0 ha hm hc hj0 (by decide) (hnrep i hi))
    omega
  have hsum0 : 0≤∑ i∈M,A i j0 := sum_nonneg (fun i _=>(ha i j0).1)
  have hrep (i : ix 9) (hi : i∈R) (j : ix 9) : A i j=if j=j0 then 2 else 1 := by
    rw [((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j]
    simp [word,hCmem]
  have hsumR : (∑ i,A i j0)=2*(R.card:ℤ)+∑ i∈M,A i j0 := by
    have he := sum_add_sum_compl R (fun i=>A i j0)
    change (∑ i∈R,A i j0)+(∑ i∈M,A i j0)=∑ i,A i j0 at he
    have hs : (∑ i∈R,A i j0)=2*(R.card:ℤ) := by
      calc
        _ = ∑ _i∈R,(2:ℤ) := sum_congr rfl (fun i hi=>by simp [hrep i hi])
        _ = _ := by simp [nsmul_eq_mul,mul_comm]
    rw [hs] at he
    exact he.symm
  have hmod := hm.2 j0
  rw [hsumR] at hmod
  rcases hcases with h5|h6|h7
  · apply MyersonSupportNineZero.actual_zeroC_nine A R C ha hm h5 hC
    · intro i hi j
      rw [hrep i hi j,hj0]
      simp
    · intro i hi j hj
      have hj' : j=j0 := by simpa [hj0] using hj
      subst j
      have hi' : i∈M := by simp [M,hi]
      have h := single_le_sum (f:=fun i=>A i j0) (fun i _=>(ha i j0).1) hi'
      have hn := ha i j0
      omega
  · exact MyersonSupportNineLate.late_nine A R j0 ha hm (Or.inl h6) hrep (by change (∑ i∈M,A i j0)=_; omega)
  · exact MyersonSupportNineLate.late_nine A R j0 ha hm (Or.inr h7) hrep (by change (∑ i∈M,A i j0)=_; omega)

end MyersonSupportNineBackward
#print axioms MyersonSupportNineBackward.singleton_charge
#print axioms MyersonSupportNineBackward.actual_nine_backward
