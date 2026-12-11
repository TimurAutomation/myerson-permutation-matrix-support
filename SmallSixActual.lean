module
public import SmallTightForward
namespace MyersonSupportSmallDirectional
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportModOne MyersonSupportAReserve MyersonSupportUniformCompletion MyersonSupportLiftBridge
variable {n : ℕ}

theorem unique_zero_in_col (A : ix n → ix n → ℤ) (i k j : ix n)
    (hi : A i j=0) (hk : A k j=0) (hz : cz A j≤1) : i=k := by
  classical
  by_contra hne
  have hmem : k∈(univ : Finset (ix n)).erase i := by simp [Ne.symm hne]
  have h := single_le_sum (f:=fun a=>I (A a j=0))
      (s:=(univ : Finset (ix n)).erase i) (fun a _=>(ind_bounds _).1) hmem
  have he := sum_erase_add (univ : Finset (ix n)) (fun a=>I (A a j=0)) (mem_univ i)
  unfold cz at hz
  rw [show I (A k j=0)=1 by simp [I,hk]] at h
  rw [show I (A i j=0)=1 by simp [I,hi]] at he
  omega

-- Full original six-by-six matrix theorem, not a scalar or assumed lift.
public theorem actual_six_forward (A : ix 6 → ix 6 → ℤ) (r c : ix 6 → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hw : WeakA A r c) (hF : Forward A r c)
    (hf : cnt c 2=1) (hh : repeatCount A r c≤4) : Within A 8 := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let Z := (univ : Finset (ix 6)).filter (fun i=>r i=0)
  let C := MyersonSupportSurplusAdmission.Cset c
  let O := MyersonSupportSurplusAdmission.Oset c
  have hr := hw.1
  have hc := hw.2.1
  obtain ⟨he,hE,hcz⟩ := tight_forward_resource A r c ha hw hF hf hh
  have hR : (R.card:ℤ)=repeatCount A r c := MyersonSupportNested.ordRows_card A r c
  have hZ : (Z.card:ℤ)=cnt r 0 := by
    rw [←MyersonSupportZeroBoost.sum_indicator Z]
    unfold cnt
    apply sum_congr rfl
    intro i _
    simp [Z]
  have hZ1 : Z.card=1 := by omega
  obtain ⟨i0,hi0⟩ := card_eq_one.mp hZ1
  have hi (i : ix 6) : r i=0 ↔ i=i0 := by
    have h : i∈Z ↔ i=i0 := by rw [hi0]; simp
    simpa [Z] using h
  have hiR : i0∉R := by
    intro h
    exact ((MyersonSupportNested.ordRows_mem A r c i0).mp h).1 ((hi i0).2 rfl)
  let W := (univ\R).erase i0
  have hiM : i0∈(univ\R : Finset (ix 6)) := by simp [hiR]
  have hW : (W.card:ℤ)=6-(R.card:ℤ)-1 := by
    dsimp [W]
    rw [card_erase_of_mem hiM,card_sdiff,inter_univ,card_univ,Fintype.card_fin]
    have hRc : R.card≤6 := by simpa using card_le_univ R
    omega
  have hWi (i : ix 6) : i∈W ↔ i∉R ∧ i≠i0 := by simp [W,and_comm]
  have hsplit (v : ix 6 → ℤ) : (∑ i,v i)=(∑ i∈R,v i)+v i0+∑ i∈W,v i := by
    have h1 := sum_add_sum_compl R v
    have h2 := sum_erase_add (univ\R : Finset (ix 6)) v hiM
    change (∑ i∈W,v i)+v i0=(∑ i∈univ\R,v i) at h2
    change (∑ i∈R,v i)+(∑ i∈univ\R,v i)=∑ i,v i at h1
    rw [←h2] at h1
    omega
  have hrep (i : ix 6) (hi : i∈R) (j : ix 6) : A i j=word c j :=
    ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
  have hC : (C.card:ℤ)=1 := (MyersonSupportSurplusAdmission.cardC c).trans hf
  have hO : (O.card:ℤ)=5 := by rw [MyersonSupportSurplusAdmission.cardO c hc,hf]; norm_num
  have hC1 : C.card=1 := by omega
  obtain ⟨j0,hj0⟩ := card_eq_one.mp hC1
  have hj (j : ix 6) : c j=2 ↔ j=j0 := by
    have h : j∈C ↔ j=j0 := by rw [hj0]; simp
    simpa [C,MyersonSupportSurplusAdmission.Cset] using h
  have hjo (j : ix 6) : c j=0 ↔ j≠j0 := by
    have h := hc j
    have h' := hj j
    constructor
    · intro h0 hEq
      have := h'.2 hEq
      omega
    · intro hne
      rcases h with h|h
      · exact h
      · exact False.elim (hne (h'.1 h))
  have hO' : O=univ.erase j0 := by
    ext j
    simp [O,MyersonSupportSurplusAdmission.Oset,hjo]
  have hmassE : MyersonSupportReserveCut.E A r c=outsideMass (A i0) c := by
    unfold MyersonSupportReserveCut.E
    rw [sum_eq_single i0]
    · simp [I,(hi i0).2 rfl]
    · intro i _ hne
      have h : r i≠0 := fun h=>hne ((hi i).1 h)
      simp [I,h]
    · simp
  rw [hmassE] at hE
  have hE0 : 0≤outsideMass (A i0) c := by
    unfold outsideMass
    apply sum_nonneg
    intro j _
    apply mul_nonneg (ind_bounds _).1
    unfold base
    split <;> (try split) <;> omega
  have hmass (j : ix 6) (hj : c j=0) :
      I (A i0 j≠0)≤I (c j=0)*base (A i0 j) := by
    have hv := ha i0 j
    have hv' : A i0 j=0 ∨ A i0 j=1 ∨ A i0 j=2 := by omega
    rcases hv' with h|h|h <;> simp [h,hj,I,base]
  have hhmin := hw.2.2.2.2.2.2.1
  have hRcases : R.card=3 ∨ R.card=4 := by omega
  rcases hRcases with h3|h4
  · have hW2 : W.card=2 := by omega
    have hEzero : ∀ j,c j=0 → A i0 j=0 := by
      intro j hj
      have hle : I (c j=0)*base (A i0 j)≤outsideMass (A i0) c :=
        single_le_sum (fun j _=>mul_nonneg (ind_bounds _).1 (by unfold base; split <;> (try split) <;> omega)) (mem_univ j)
      have h := hmass j hj
      by_contra hn
      rw [show I (A i0 j≠0)=1 by simp [I,hn]] at h
      omega
    have hWnz (i : ix 6) (hi : i∈W) (j : ix 6) (hj : c j=0) : A i j≠0 := by
      intro hz
      have h := unique_zero_in_col A i i0 j hz (hEzero j hj) (hcz j hj)
      exact ((hWi i).1 hi).2 h
    have hWtwo (i : ix 6) (hi : i∈W) (j : ix 6) (hj : c j=0) : A i j=2 := by
      have hs := hm.2 j
      rw [hsplit (fun i=>A i j),hEzero j hj] at hs
      have hRsum : (∑ i∈R,A i j)=3 := by
        have h : (∑ i∈R,A i j)=∑ _i∈R,(1:ℤ) := sum_congr rfl (fun i hi=>by simp [hrep i hi,word,hj])
        rw [h,sum_const,h3]
        norm_num
      rw [hRsum] at hs
      have hl : (2:ℤ)≤∑ i∈W,A i j := by
        have h := sum_le_sum (s:=W) (f:=fun _=>(1:ℤ)) (g:=fun i=>A i j) (fun i hi=>by have :=ha i j; have :=hWnz i hi j hj; omega)
        simpa [hW2] using h
      have hu : (∑ i∈W,A i j)≤4 := by
        have h := sum_le_sum (s:=W) (f:=fun i=>A i j) (g:=fun _=>(2:ℤ)) (fun i _=>(ha i j).2)
        simpa [hW2] using h
      have hsum : (∑ i∈W,A i j)=4 := by omega
      have hle : (∑ k∈W.erase i,A k j)≤2 := by
        have h := sum_le_sum (s:=W.erase i) (f:=fun k=>A k j) (g:=fun _=>(2:ℤ)) (fun k _=>(ha k j).2)
        simpa [card_erase_of_mem hi,hW2] using h
      have h := sum_erase_add W (fun k=>A k j) hi
      have := ha i j
      omega
    have hcolsplit (v : ix 6 → ℤ) : (∑ j,v j)=v j0+∑ j∈O,v j := by
      have h := sum_erase_add (univ : Finset (ix 6)) v (mem_univ j0)
      rw [←hO'] at h
      omega
    have hEone : A i0 j0=1 := by
      have hs := hm.1 i0
      rw [hcolsplit (A i0)] at hs
      have hz : (∑ j∈O,A i0 j)=0 := sum_eq_zero (fun j hj=>hEzero j (by simpa [O,MyersonSupportSurplusAdmission.Oset] using hj))
      rw [hz] at hs
      have :=ha i0 j0
      omega
    have hWzero (i : ix 6) (hi : i∈W) : A i j0=0 := by
      have hs := hm.1 i
      rw [hcolsplit (A i)] at hs
      have hz : (∑ j∈O,A i j)=10 := by
        have h : (∑ j∈O,A i j)=∑ _j∈O,(2:ℤ) := sum_congr rfl (fun j hj=>hWtwo i hi j (by simpa [O,MyersonSupportSurplusAdmission.Oset] using hj))
        rw [h,sum_const,nsmul_eq_mul]
        omega
      rw [hz] at hs
      have :=ha i j0
      omega
    let B (i j : ix 6) : ℤ := if i=i0 then 5*I (j=j0) else if i∈W then 3*I (j≠j0) else 0
    let d (j : ix 6) : ℤ := if j=j0 then 5 else 14
    let ur (i : ix 6) := I (i=i0)
    let uc (j : ix 6) := I (j=j0)
    have hword (j : ix 6) : word c j=1 ∨ word c j=2 := by unfold word; split <;> omega
    have hUr : (∑ i,ur i)=∑ j,uc j := by simp [ur,uc,I]
    have htrE : target (A i0) 6 2=2 := by
      have ht := target_exact (A i0) 6 2 (ha i0) (by simpa using hm.1 i0)
      rw [hcolsplit (fun j=>mass (A i0 j)),hEone] at ht
      have h0 : (∑ j∈O,mass (A i0 j))=0 := sum_eq_zero (fun j hj=>by simp [hEzero j (by simpa [O,MyersonSupportSurplusAdmission.Oset] using hj),mass])
      rw [h0] at ht
      norm_num [mass] at ht
      omega
    have htrW (i : ix 6) (hi : i∈W) : target (A i) 6 2=3 := by
      have ht := target_exact (A i) 6 2 (ha i) (by simpa using hm.1 i)
      rw [hcolsplit (fun j=>mass (A i j)),hWzero i hi] at ht
      have h : (∑ j∈O,mass (A i j))=5 := by
        have he : (∑ j∈O,mass (A i j))=∑ _j∈O,(1:ℤ) := sum_congr rfl (fun j hj=>by simp [hWtwo i hi j (by simpa [O,MyersonSupportSurplusAdmission.Oset] using hj),mass])
        rw [he,sum_const,nsmul_eq_mul]
        omega
      rw [h] at ht
      norm_num [mass] at ht
      omega
    have htrR : target (word c) 6 2=5 := by
      unfold target
      rw [hcolsplit (fun j=>mass (word c j))]
      have h : (∑ j∈O,mass (word c j))=10 := by
        have he : (∑ j∈O,mass (word c j))=∑ _j∈O,(2:ℤ) := sum_congr rfl (fun j hj=>by
          have hh : c j=0 := by simpa [O,MyersonSupportSurplusAdmission.Oset] using hj
          simp [word,hh,mass])
        rw [he,sum_const,nsmul_eq_mul]
        omega
      rw [h]
      norm_num [word,(hj j0).2 rfl,mass]
    have htcol (j : ix 6) : target (fun i=>A i j) 6 2=if j=j0 then 3 else 4 := by
      have ht := target_exact (fun i=>A i j) 6 2 (fun i=>ha i j) (by simpa using hm.2 j)
      rw [hsplit (fun i=>mass (A i j))] at ht
      by_cases hj' : j=j0
      · subst j
        have hRsum : (∑ i∈R,mass (A i j0))=3 := by
          have he : (∑ i∈R,mass (A i j0))=∑ _i∈R,(1:ℤ) := sum_congr rfl (fun i hi=>by simp [hrep i hi,word,(hj j0).2 rfl,mass])
          rw [he,sum_const,h3]; norm_num
        have hWsum : (∑ i∈W,mass (A i j0))=0 := sum_eq_zero (fun i hi=>by simp [hWzero i hi,mass])
        rw [hRsum,hWsum,hEone] at ht
        norm_num [mass] at ht
        simp
        omega
      · have ho := (hjo j).2 hj'
        have hRsum : (∑ i∈R,mass (A i j))=6 := by
          have he : (∑ i∈R,mass (A i j))=∑ _i∈R,(2:ℤ) := sum_congr rfl (fun i hi=>by simp [hrep i hi,word,ho,mass])
          rw [he,sum_const,h3]; norm_num
        have hWsum : (∑ i∈W,mass (A i j))=2 := by
          have he : (∑ i∈W,mass (A i j))=∑ _i∈W,(1:ℤ) := sum_congr rfl (fun i hi=>by simp [hWtwo i hi j ho,mass])
          rw [he,sum_const,hW2]; norm_num
        rw [hRsum,hWsum,hEzero j ho] at ht
        norm_num [mass] at ht
        simp [hj']
        omega
    have hBrep (i : ix 6) (hi : i∈R) (j : ix 6) : B i j=0 := by
      have hi' : i≠i0 := fun e=>hiR (e ▸ hi)
      have hiW : i∉W := fun h=>((hWi i).1 h).1 hi
      simp [B,hi',hiW]
    have hBW (i : ix 6) (hi : i∈W) (j : ix 6) : B i j=3*I (j≠j0) := by simp [B,((hWi i).1 hi).2,hi]
    have hBE (j : ix 6) : B i0 j=5*I (j=j0) := by simp [B]
    have hWrow (i : ix 6) (hi : i∈W) : (∑ j,B i j)=15 := by
      rw [hcolsplit (B i),hBW i hi j0]
      have h : (∑ j∈O,B i j)=∑ _j∈O,(3:ℤ) := sum_congr rfl (fun j hj=>by
        have hne : j≠j0 := by rw [hO'] at hj; simpa using hj
        simp [hBW i hi j,I,hne])
      rw [h,sum_const,nsmul_eq_mul]
      simp [I]
      omega
    have hWt (i : ix 6) (hi : i∈W) : (∑ j,two (A i j) (B i j))=15 := by
      have h : (∑ j,two (A i j) (B i j))=∑ j,B i j := sum_congr rfl (fun j _=>by
        by_cases h : j=j0
        · subst j; simp [two,hWzero i hi,hBW i hi,I]
        · simp [two,h,hBW i hi,I,hWtwo i hi j ((hjo j).2 h)])
      rw [h,hWrow i hi]
    refine ⟨6,2,by decide,?_⟩
    apply complete_scaled A B R (word c) 6 2 5 (by decide) ur uc (fun _=>0) (fun _=>0) d ha hm (by decide) (by omega) hword (fun i hi=>funext (hrep i hi))
    · intro i
      exact ⟨(ind_bounds _).1,(ind_bounds _).1,by omega,by omega⟩
    · exact hUr
    · simp
    · intro i hi
      have hne : i≠i0 := fun h=>hiR (h ▸ hi)
      exact ⟨by simp [ur,I,hne],rfl,hBrep i hi⟩
    · intro i j
      by_cases hi : i∈R
      · simp [hBrep i hi]
      · by_cases he : i=i0
        · subst i
          by_cases hj' : j=j0
          · simp [hBE,I,hj',hEone]
          · simp [hBE,I,hj']
        · have hiW := (hWi i).2 ⟨hi,he⟩
          by_cases hj' : j=j0
          · simp [hBW i hiW,I,hj']
          · simp [hBW i hiW,I,hj',hWtwo i hiW j ((hjo j).2 hj')]
    · intro i hi
      by_cases he : i=i0
      · subst i
        have hsum : (∑ j,B i0 j)=5 := by simp [hBE,I]
        have htwo : (∑ j,two (A i0 j) (B i0 j))=0 := sum_eq_zero (fun j _=>by by_cases hj' : j=j0 <;> simp [two,hBE,I,hj',hEone])
        rw [hsum,htwo,htrE]
        norm_num [ur,I]
      · have hiW := (hWi i).2 ⟨hi,he⟩
        rw [hWrow i hiW,hWt i hiW,htrW i hiW]
        norm_num [ur,I,he]
    · intro j
      by_cases hj' : j=j0 <;> simp [d,hj',h3]
    · intro j
      have hsum : (∑ i,B i j)=B i0 j+∑ i∈W,B i j := by
        rw [hsplit (fun i=>B i j),sum_eq_zero (fun i hi=>hBrep i hi j),zero_add]
      have htsum : (∑ i,two (A i j) (B i j))=two (A i0 j) (B i0 j)+∑ i∈W,two (A i j) (B i j) := by
        rw [hsplit (fun i=>two (A i j) (B i j)),sum_eq_zero (fun i hi=>by simp [two,hBrep i hi j]),zero_add]
      rw [hsum,htsum,htcol]
      by_cases hj' : j=j0
      · subst j
        have hw0 : (∑ i∈W,B i j0)=0 := sum_eq_zero (fun i hi=>by simp [hBW i hi,I])
        have ht0 : (∑ i∈W,two (A i j0) (B i j0))=0 := sum_eq_zero (fun i hi=>by simp [two,hWzero i hi])
        rw [hw0,ht0,hBE,hEone]
        norm_num [d,uc,I,two,word,(hj j0).2 rfl]
      · have ho := (hjo j).2 hj'
        have hw6 : (∑ i∈W,B i j)=6 := by
          have hh : (∑ i∈W,B i j)=∑ _i∈W,(3:ℤ) := sum_congr rfl (fun i hi=>by simp [hBW i hi,I,hj'])
          rw [hh,sum_const,hW2]; norm_num
        have ht6 : (∑ i∈W,two (A i j) (B i j))=6 := by
          have hh : (∑ i∈W,two (A i j) (B i j))=∑ i∈W,B i j := sum_congr rfl (fun i hi=>by simp [two,hWtwo i hi j ho])
          rw [hh,hw6]
        rw [hw6,ht6,hBE,hEzero j ho]
        norm_num [d,uc,I,two,word,ho,hj']
    · rw [htrR,hcolsplit (fun j=>two (word c j) (d j))]
      have hz : (∑ j∈O,two (word c j) (d j))=0 := sum_eq_zero (fun j hj=>by
        have h : c j=0 := by simpa [O,MyersonSupportSurplusAdmission.Oset] using hj
        simp [two,word,h])
      rw [hz]
      norm_num [d,two,word,(hj j0).2 rfl,h3]
  · have hW1 : W.card=1 := by omega
    obtain ⟨i1,hi1⟩ := card_eq_one.mp hW1
    have hi1W : i1∈W := by simp [hi1]
    have hne := ((hWi i1).1 hi1W).2
    have hEnz (j : ix 6) (hj : c j=0) : A i0 j≠0 := by
      intro hz
      have hs := hm.2 j
      rw [hsplit (fun i=>A i j),hz,hi1,sum_singleton] at hs
      have hRsum : (∑ i∈R,A i j)=4 := by
        have h : (∑ i∈R,A i j)=∑ _i∈R,(1:ℤ) := sum_congr rfl (fun i hi=>by simp [hrep i hi,word,hj])
        rw [h,sum_const,h4]; norm_num
      rw [hRsum] at hs
      have hv := ha i1 j
      have hz' : A i1 j=0 := by omega
      exact hne (unique_zero_in_col A i1 i0 j hz' hz (hcz j hj))
    have hle : (5:ℤ)≤outsideMass (A i0) c := by
      unfold outsideMass
      have h := sum_le_sum (s:=univ) (f:=fun j=>I (c j=0)) (g:=fun j=>I (c j=0)*base (A i0 j)) (fun j _=>by
        by_cases hj : c j=0
        · have hh:=hmass j hj
          rw [show I (A i0 j≠0)=1 by simp [I,hEnz j hj]] at hh
          rw [show I (c j=0)=1 by simp [I,hj]]
          simpa [I,hj] using hh
        · simp [I,hj])
      have hsum : (∑ j,I (c j=0))=5 := by
        rw [←hO,←MyersonSupportZeroBoost.sum_indicator O]
        apply sum_congr rfl
        intro j _
        simp [O,MyersonSupportSurplusAdmission.Oset]
      rwa [hsum] at h
    omega

end MyersonSupportSmallDirectional
#print axioms MyersonSupportSmallDirectional.actual_six_forward
