module
public import BackwardNegativeCActual
public import ZeroCAll
public import NoSurplusUpper
public import NoSurplusLower
public import NoSurplusLowerGroups
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportConcreteReserve MyersonSupportIntervalFactor MyersonSupportUniformCompletion MyersonSupportACutCompletion MyersonSupportANegativeCuts MyersonSupportDenseGroups MyersonSupportZeroCGeometry MyersonSupportNoSurplusGeometry
variable {n : ℕ}

-- Recover the original signed permutation representation, using BOTH
-- negative cuts of the actual matrix on the SAME failed positive cut.
set_option maxHeartbeats 0 in
public theorem f4_large_cut (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf4 : 4≤cnt c 2)
    (K0 : Finset (ix n)) (x y t d l L : ix n→ℤ) (U0 V0 W0 Z0 : ix n→ix n→ℤ) (φ : ix n→ix n)
    (J T0 : Finset (ix n)) (u b0 H : ix n→ℤ)
    (D : ActualCut A (MyersonSupportNested.ordRows A r c) (univ\MyersonSupportNested.ordRows A r c) K0 c x y t d l L U0 V0 W0 Z0 φ J T0 u b0 H true)
    (hq2 : 2≤(T0.card:ℤ)) : Within A (4*m) := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ : Finset (ix n))\R
  let C := Cset c
  let O := outsideCols C
  let X := MyersonSupportBackwardWeights.active M d
  let h : ℤ := R.card
  let f : ℤ := C.card
  let S := ∑ i∈M,excess A c i
  let G := fixed A M c U0 V0 W0 Z0
  let R0 := ∑ j,(u j+reserveC A G M c h j)
  let loss := slotLoss W0
  have hc := hw.2.1
  have hf : 4≤f := by rw [show f=cnt c 2 from cardC c]; exact hf4
  have hOeq : Oset c=O := complement c hc
  obtain ⟨hData,hTX,hne,hbad⟩ := f4_data A r c m hn hm4 ha hm hw hb hf4 K0 x y t d l L U0 V0 W0 Z0 φ J T0 u b0 H D
  change MyersonSupportNoSurplusGeometry.Data A R C X J u b0 H loss S R0 at hData
  change T0⊆X at hTX
  change (∑ j∈O,MyersonSupportSurplusNetwork.g A X O b0 H T0 j)+3*R0<4*(T0.card:ℤ) at hbad
  obtain ⟨hq7,hqbig,hdense⟩ := failure_geometry A R C X J T0 u b0 H loss S R0 hData hTX hq2 hbad
  have hQ (i : ix n) (hi:i∈T0) : i∉R := hData.marked i (hTX hi)
  have hholes (i : ix n) (hi:i∈T0) : ∃ j∈C,A i j=0 := hData.Czero i (hTX hi)
  obtain ⟨U,uc,pos,neg,hUT,hUK,hUb,huc,hsuc,hUZ,hZsum,hpos⟩ :=
    f4_negative_choices A r c m hn ha hm hw hb hf4 T0 hQ hholes hqbig hdense
  let Z := M.filter (fun i=>rz A i=0 ∧ MyersonSupportSurplusAdmission.b A c i=0)
  let D0 := M.filter (fun i=>rz A i=0)
  let Fneg := negC A M C Z pos neg
  change 2*(Z.card:ℤ)≤S at hZsum
  change (∀ j,0≤uc j ∧ (if j∈C then uc j≤min ((h-2)/3) ((2*cz A j+1)/3) else uc j=0)) at huc
  let K : ℤ := U.card
  let W := MyersonSupportACutCompletion.outside A R C
  let v (j : ix n) : ℤ := if j∈C then 2 else 1
  let P : ℕ := 2*m-1
  let Q : ℕ := 2*m+1
  let ur (i : ix n) := I (i∈U)
  have hP : (P:ℤ)=2*(m:ℤ)-1 := by dsimp [P]; omega
  have hPQ : (P:ℤ)-(Q:ℤ)= -2 := by rw [hP]; simp [Q]; ring
  have hmod : ((P:ℤ)-(Q:ℤ))%3=1 := by omega
  have hh : 2*f+3≤h := hData.hmin
  have hR : 0<R.card := by omega
  have hrep (i : ix n) (hi:i∈R) (j : ix n) : A i j=if j∈C then 2 else 1 := by
    have he := ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
    by_cases hj:j∈C
    · have h2 := (mem_filter.mp hj).2
      simpa [word,hj,h2] using he
    · have h2 : c j≠2 := by simpa [C,Cset] using hj
      simpa [word,hj,h2] using he
  let rho (i : ix n) : ℤ := if i∈M then 2+3*ur i else 0
  let sig (i : ix n) : ℤ := if i∈M then 2*rz A i-1-6*ur i+I (i∈Z) else 0
  let eta (j : ix n) : ℤ := if j∈O then 2*h-2 else 0
  let zeta (j : ix n) : ℤ := if j∈O then 2*markedZeros W M j-1 else 0
  have hmem (i : ix n) : i∈M ↔ i∉R := by simp [M]
  have hmemO (j : ix n) : j∈O ↔ j∉C := by simp [O,outsideCols]
  have hUmark (i : ix n) (hi : i∈U) : i∈M := (hmem i).mpr (hQ i (hUT hi))
  have hW (i j : ix n) (hi : i∈M) (hj : j∈O) : W i j=A i j := by simp [W,MyersonSupportACutCompletion.outside,(hmem i).mp hi,(hmemO j).mp hj]
  have hmask (i j : ix n) (he : i∉M ∨ j∉O) : W i j=0 := by
    rcases he with hi|hj
    · have hir : i∈R := by simpa [M] using hi
      simp [W,MyersonSupportACutCompletion.outside,hir]
    · have hjc : j∈C := by simpa [O,outsideCols] using hj
      simp [W,MyersonSupportACutCompletion.outside,hjc]
  have haW (i j : ix n) : 0≤W i j ∧ W i j≤2 := by unfold W MyersonSupportACutCompletion.outside; split <;> simp [ha i j]
  have hUsub : U⊆M := fun i hi=>hUmark i hi
  have hUsparse (i : ix n) (hi:i∈U) : 1≤rz A i := by
    obtain ⟨j,hj,hz⟩ := hholes i (hUT hi)
    have he := single_le_sum (f:=fun k=>I (A i k=0)) (fun k _=>(ind_bounds _).1) (mem_univ j)
    change I (A i j=0)≤rz A i at he
    simpa [I,hz] using he
  have hZsub : Z⊆M := filter_subset _ _
  have hD0sub : D0⊆M := filter_subset _ _
  have hUZ0 : Disjoint U D0 := by
    refine disjoint_left.mpr ?_
    intro i hi hd
    have he := hUsparse i hi
    have hz := (mem_filter.mp hd).2
    omega
  obtain ⟨hEx,_,hSb,_,_⟩ := MyersonSupportSurplusAdmission.actual_resource A r c m hn ha hm hw hb
  change (∀ i∈M,0≤excess A c i ∧ (rz A i=0→1≤excess A c i)) at hEx
  change S≤h-2*f-3 at hSb
  have hD0bound : (D0.card:ℤ)≤S := by
    have hs := sum_le_sum (s:=D0) (f:=fun _=>(1:ℤ)) (g:=excess A c) (fun i hi=>(hEx i (hD0sub hi)).2 (mem_filter.mp hi).2)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    exact hs.trans (sum_le_sum_of_subset_of_nonneg hD0sub (fun i hi _=>(hEx i hi).1))
  have hK : 3*K≤h-2 := by change K=(h-2*f+2)/3 at hUK; omega
  have huv : (∑ i,ur i)=∑ j,uc j := by rw [hsuc]; simp [ur,MyersonSupportZeroBoost.sum_indicator,K]
  have hu0 (i : ix n) : 0≤ur i ∧ ur i≤1 := ind_bounds _
  have huc0 (j : ix n) : 0≤uc j := (huc j).1
  have hucO (j : ix n) (hj : j∈O) : uc j=0 := by simpa [(hmemO j).mp hj] using (huc j).2
  obtain ⟨hFneg,hFsum,hFtwo⟩ := negC_local A M C Z pos neg ha hZsub
    (fun i hi=>⟨(hpos i hi).1,(hpos i hi).2.1,(hpos i hi).2.2.2.1,(hpos i hi).2.2.2.2⟩)
  obtain ⟨hCcap,hblock⟩ := negC_columns A R C Z pos neg uc m hn hm4 ha hm hf hh (fun i hi=>funext (hrep i hi)) hZsub (by omega) hpos huc
    (hsuc.trans hUK)
  have hrowmass (i : ix n) (hi : i∈M) : (∑ j,mass (A i j))=Rmass W i+∑ j,Fneg i j := by
    have he : Rmass W i=∑ j∈O,mass (A i j) := by
      unfold Rmass
      have hh' (j : ix n) : 2*one W i j+tw W i j=if j∈O then mass (A i j) else 0 := by
        by_cases hj:j∈O
        · unfold one tw
          rw [hW i j hi hj]
          have hc : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
          rcases hc with e|e|e <;> simp [e,one,tw,I,mass,hj]
        · simp [one,tw,I,hmask i j (Or.inr hj),hj]
      simp_rw [hh']
      rw [←sum_filter]
      simp
    rw [he,hFsum i hi]
    have hs := sum_add_sum_compl C (fun j=>mass (A i j))
    change (∑ j∈C,mass (A i j))+(∑ j∈O,mass (A i j))=_ at hs
    omega
  have hrowtwo (i : ix n) (hi : i∈M) : cnt (A i) 2=Rtwo W i+(∑ j,two (A i j) (Fneg i j))+I (i∈Z) := by
    have he : Rtwo W i=∑ j∈O,I (A i j=2) := by
      unfold Rtwo tw
      have hh' (j : ix n) : I (W i j=2)=if j∈O then I (A i j=2) else 0 := by
        by_cases hj:j∈O
        · simp [hW i j hi hj,hj]
        · simp [hmask i j (Or.inr hj),hj,I]
      simp_rw [hh']
      rw [←sum_filter]
      simp
    rw [he,hFtwo i hi]
    have hs := sum_add_sum_compl C (fun j=>I (A i j=2))
    change (∑ j∈C,I (A i j=2))+(∑ j∈O,I (A i j=2))=cnt (A i) 2 at hs
    omega
  have hcolmass (j : ix n) (hj : j∈O) : (∑ i,mass (A i j))=Cmass W j+2*h := by
    have he (i : ix n) : mass (A i j)=2*one W i j+tw W i j+2*I (i∈R) := by
      by_cases hi : i∈R
      · simp [W,MyersonSupportACutCompletion.outside,hi,hrep i hi j,(hmemO j).mp hj,one,tw,mass,I]
      · have hc : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have hh:=ha i j; omega
        rcases hc with e|e|e <;> simp [W,MyersonSupportACutCompletion.outside,hi,(hmemO j).mp hj,one,tw,mass,I,e]
    simp_rw [he,sum_add_distrib,←mul_sum,MyersonSupportZeroBoost.sum_indicator]
    unfold Cmass
    rw [sum_add_distrib,←mul_sum]
  have hcoltwo (j : ix n) (hj : j∈O) : Ctwo W j=cnt (fun i=>A i j) 2 := by
    unfold Ctwo cnt
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈R <;> simp [W,MyersonSupportACutCompletion.outside,hi,(hmemO j).mp hj,hrep,tw,I]
  have hcolzero (j : ix n) (hj : j∈O) : markedZeros W M j=cz A j := by
    unfold markedZeros cz
    calc
      (∑ i∈M,I (W i j=0)) = ∑ i∈M,I (A i j=0) := sum_congr rfl (fun i hi=>by rw [hW i j hi hj])
      _ = ∑ i,I (A i j=0) := by
        apply sum_subset (subset_univ M)
        intro i _ hi
        have hir : i∈R := by simpa [M] using hi
        simp [I,hrep i hir j,(hmemO j).mp hj]
  have hsupport (i : ix n) (hi:i∈M) : 13≤∑ j∈O,I (W i j≠0) := by
    let B := badDense A C T0
    have hBO : B⊆O := filter_subset _ _
    have hpt (j : ix n) (hj:j∈B) : I (W i j≠0)=1 := by
      have hz := (mem_filter.mp hj).2.1
      have hno : A i j≠0 := by
        intro he
        have hs:=single_le_sum (f:=fun k=>I (A k j=0)) (fun k _=>(ind_bounds _).1) (mem_univ i)
        change I (A i j=0)≤cz A j at hs
        simp [I,he,hz] at hs
      simp [I,hW i j hi (hBO hj),hno]
    have hs : (∑ j∈B,I (W i j≠0))=(B.card:ℤ) := by rw [sum_congr rfl hpt]; simp
    have he := sum_le_sum_of_subset_of_nonneg hBO (fun j _ _=>(ind_bounds (W i j≠0)).1)
    change 2*(h-f)-2<(B.card:ℤ) at hdense
    omega
  have hUtwo (i : ix n) (hi:i∈U) : 6≤∑ j∈O,I (W i j=2) := by
    have he := hUb i hi
    change 6≤∑ j∈Oset c,I (A i j=2) at he
    rw [hOeq] at he
    have hh' : (∑ j∈O,I (W i j=2))=∑ j∈O,I (A i j=2) := sum_congr rfl (fun j hj=>by rw [hW i j (hUmark i hi) hj])
    rw [hh']; exact he
  have hsig (i : ix n) : -5*I (i∈U)-I (i∈D0)≤sig i := by
    by_cases hi:i∈M
    · by_cases hu:i∈U
      · have hz := hUsparse i hu
        have hI := ind_bounds (i∈Z)
        simp [sig,hi,ur,I,hu]
        split <;> split <;> omega
      · have hz := rz_nn A i
        by_cases h0:rz A i=0
        · have hd:i∈D0 := mem_filter.mpr ⟨hi,h0⟩
          simp [sig,hi,ur,I,hu,hd,h0]
          split <;> omega
        · simp [sig,hi,ur,I,hu]
          split <;> split <;> omega
    · have hu:i∉U := fun h=>hi (hUsub h)
      have hd:i∉D0 := fun h=>hi (hD0sub h)
      simp [sig,hi,I,hu,hd]
  have hzeroTwo (i : ix n) (hi:i∈D0) : 0≤sig i+∑ j∈O,I (W i j=2) := by
    have hiM := hD0sub hi
    have hz := (mem_filter.mp hi).2
    have hu:i∉U := fun h=>disjoint_left.mp hUZ0 h hi
    have he : (∑ j∈O,I (W i j=2))=MyersonSupportSurplusAdmission.b A c i := by
      unfold MyersonSupportSurplusAdmission.b
      rw [hOeq]
      exact sum_congr rfl (fun j hj=>by rw [hW i j hiM hj])
    rw [he]
    by_cases h0:MyersonSupportSurplusAdmission.b A c i=0
    · have hZmem:i∈Z := mem_filter.mpr ⟨hiM,hz,h0⟩
      simp [sig,hiM,ur,I,hu,hZmem,hz,h0]
    · have hb := (row_counts A c i ha hc).2.2.2.1
      simp [sig,hiM,ur,I,hu,hz]
      split <;> omega
  have hrmass (i : ix n) (hi : i∈M) : rho i≤Rmass W i := by
    have hp := hsupport i hi
    have hh' : (∑ j∈O,I (W i j≠0))≤Rmass W i := by
      unfold Rmass
      have he (j : ix n) : I (W i j≠0)≤2*one W i j+tw W i j := by
        have hv := haW i j
        have hh : W i j=0 ∨ W i j=1 ∨ W i j=2 := by omega
        rcases hh with e|e|e <;> simp [one,tw,I,e]
      exact (sum_le_sum (s:=O) (fun j _=>he j)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>by have h1:=ind_bounds (W i j=1); have h2:=ind_bounds (W i j=2); unfold one tw; omega))
    have hu := hu0 i
    simp [rho,hi]
    omega
  have hrowD (i : ix n) : MyersonSupportACutCompletion.demand A Fneg R P Q ur (fun _=>0) i=Rmass W i-rho i := by
    by_cases hi : i∈M
    · have ht:=target_exact (A i) P Q (ha i) ((hm.1 i).trans hmod.symm)
      rw [hrowmass i hi,add_sub_assoc,hPQ] at ht
      simp [MyersonSupportACutCompletion.demand,deg,(hmem i).mp hi,rho,hi]
      omega
    · have hir : i∈R := by simpa [M] using hi
      simp [MyersonSupportACutCompletion.demand,hir,rho,hi,Rmass,one,tw,I,hmask i _ (Or.inl hi)]
  have hrowB (i : ix n) : rowCap A Fneg R P Q ur (fun _=>0) i=Rtwo W i+sig i := by
    by_cases hi : i∈M
    · have ht:=target_exact (A i) P Q (ha i) ((hm.1 i).trans hmod.symm)
      have hc := MyersonSupportNineRows.mass_counts (A i) (ha i)
      have hcs := cnt_sum (A i) (ha i)
      rw [hc.1,add_sub_assoc,hPQ] at ht
      have htw := hrowtwo i hi
      simp [rowCap,cap,(hmem i).mp hi,sig,hi]
      change _=Rtwo W i+ (2*cnt (A i) 0-1-6*ur i+I (i∈Z))
      omega
    · have hir : i∈R := by simpa [M] using hi
      simp [rowCap,hir,sig,hi,Rtwo,tw,I,hmask i _ (Or.inl hi)]
  have hcolD (j : ix n) : colDemand A C P Q uc (fun _=>0) j=Cmass W j+eta j := by
    by_cases hj : j∈O
    · have ht:=target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)
      rw [hcolmass j hj,add_sub_assoc,hPQ] at ht
      simp [colDemand,deg,(hmemO j).mp hj,eta,hj,hucO j hj]
      omega
    · have hjc : j∈C := by simpa [O,outsideCols] using hj
      simp [colDemand,hjc,eta,hj,Cmass,one,tw,I,hmask _ j (Or.inr hj)]
  have hcolB (j : ix n) : colCap A C P Q uc (fun _=>0) j=Ctwo W j+zeta j := by
    by_cases hj : j∈O
    · have ht:=target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)
      have hc:=MyersonSupportNineRows.mass_counts (fun i=>A i j) (fun i=>ha i j)
      have hcs:=cnt_sum (fun i=>A i j) (fun i=>ha i j)
      rw [hc.1,add_sub_assoc,hPQ] at ht
      rw [hcoltwo j hj]
      simp [colCap,cap,(hmemO j).mp hj,zeta,hj,hucO j hj,hcolzero j hj]
      change _ = cnt (fun i=>A i j) 2+(2*cnt (fun i=>A i j) 0-1)
      omega
    · have hjc : j∈C := by simpa [O,outsideCols] using hj
      simp [colCap,hjc,zeta,hj,Ctwo,tw,I,hmask _ j (Or.inr hj)]
  have hcolL (j : ix n) : colLower A R C P Q uc (fun _=>0) j=max 0 (Cmass W j-(if j∈O then h+2 else 0)) := by
    unfold colLower
    rw [hcolD]
    by_cases hj : j∈O
    · simp [eta,hj]; congr 1 <;> dsimp [h] <;> ring
    · simp [eta,hj,Cmass,one,tw,I,hmask _ j (Or.inr hj)]
  have hDense (j : ix n) (hj : j∈O) : Dense W M j ↔ cz A j=0 := by
    rw [←hcolzero j hj]
    constructor
    · intro hd
      unfold markedZeros
      apply sum_eq_zero
      intro i hi
      rcases hd i hi with e|e <;> simp [I,e]
    · intro hz i hi
      have he := single_le_sum (f:=fun i=>I (W i j=0)) (fun i _=>(ind_bounds _).1) hi
      change I (W i j=0)≤markedZeros W M j at he
      have hnz : W i j≠0 := by intro hh; simp [hh,I,hz] at he
      have ha:=haW i j
      omega
  have hDenseMod (j : ix n) (hj : j∈O) (hd : Dense W M j) :
      (∑ i∈M,I (W i j=2))%3=1 := by
    have h2 := hcoltwo j hj
    have hc := MyersonSupportNineRows.mass_counts (fun i=>A i j) (fun i=>ha i j)
    have hs := cnt_sum (fun i=>A i j) (fun i=>ha i j)
    have hz : cnt (fun i=>A i j) 0=0 := (hDense j hj).mp hd
    have ht:=hm.2 j
    rw [hc.2] at ht
    have he : (∑ i∈M,I (W i j=2))=Ctwo W j := by
      unfold Ctwo tw
      apply sum_subset (subset_univ M)
      intro i _ hi
      simp [I,hmask i j (Or.inl hi)]
    rw [he,h2]
    omega
  have hdnn (i : ix n) : 0≤MyersonSupportACutCompletion.demand A Fneg R P Q ur (fun _=>0) i := by
    rw [hrowD]
    by_cases hi:i∈M
    · have := hrmass i hi; omega
    · simp [Rmass,rho,hi,one,tw,I,hmask i _ (Or.inl hi)]
  have hbnn (i : ix n) : 0≤rowCap A Fneg R P Q ur (fun _=>0) i := by
    rw [hrowB]
    have hsig' := hsig i
    have ht:0≤Rtwo W i := sum_nonneg (fun j _=>(ind_bounds _).1)
    by_cases hu:i∈U
    · have hs := hUtwo i hu
      have hle : (∑ j∈O,I (W i j=2))≤Rtwo W i := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>(ind_bounds _).1)
      have hno : i∉D0 := fun h=>disjoint_left.mp hUZ0 hu h
      simp [I,hu,hno] at hsig'
      omega
    · by_cases hd:i∈D0
      · have he := hzeroTwo i hd
        have hle : (∑ j∈O,I (W i j=2))≤Rtwo W i := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>(ind_bounds _).1)
        omega
      · simp [I,hu,hd] at hsig'
        omega
  have hcnn (j : ix n) : 0≤colCap A C P Q uc (fun _=>0) j := by
    rw [hcolB]
    have ht:0≤Ctwo W j := sum_nonneg (fun i _=>(ind_bounds _).1)
    by_cases hj:j∈O
    · simp only [zeta,hj,ite_true]
      have hz:=cz_nn A j
      rw [hcolzero j hj]
      by_cases h0:cz A j=0
      · have hmod:=hDenseMod j hj ((hDense j hj).mpr h0)
        have he : (∑ i∈M,I (W i j=2))=Ctwo W j := by
          unfold Ctwo tw
          apply sum_subset (subset_univ M)
          intro i _ hi
          simp [I,hmask i j (Or.inl hi)]
        rw [he] at hmod
        omega
      · omega
    · simp [zeta,hj,ht]
  have hDnn (j : ix n) : 0≤colDemand A C P Q uc (fun _=>0) j := by
    rw [hcolD]
    have ht : 0≤Cmass W j := by
      unfold Cmass
      apply sum_nonneg
      intro i _
      have h1:=ind_bounds (W i j=1); have h2:=ind_bounds (W i j=2)
      unfold one tw
      omega
    unfold eta
    split <;> omega
  refine ⟨P,Q,by dsimp [P,Q]; omega,?_⟩
  apply signed_of_normalized_cuts A Fneg R C v P Q ur uc (fun _=>0) (fun _=>0) ha hm hmod hR (fun j=>rfl) (fun i hi=>funext (hrep i hi))
    (fun i=>⟨(hu0 i).1,huc0 i,le_rfl,le_rfl⟩) huv (by simp) ?_ ?_ hCcap hblock ?_ ?_ ?_
  · intro i hi
    have hnot : i∉U := fun hu=>(hmem i).mp (hUmark i hu) hi
    simp [ur,I,hnot]
  · intro i j
    have he := hFneg i j
    refine ⟨he.1,he.2.1,?_⟩
    intro ht
    apply he.2.2
    rcases ht with e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl (by simp [M,e]))
    · exact Or.inr (Or.inr e)
  · intro e
    rcases e with ⟨a,i⟩|⟨⟨i,j⟩|u⟩
    · have h0:=hdnn i; have h1:=hbnn i; have h2:=hcnn i; have h3:=hDnn i
      have h4 : 0≤colLower A R C P Q uc (fun _=>0) i ∧ colLower A R C P Q uc (fun _=>0) i≤colDemand A C P Q uc (fun _=>0) i := by
        unfold colLower; omega
      have he : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases he with e|e|e|e <;> simp [lo,hi,e,h0,h1,h2,h3,h4.1,h4.2]
    · have hh:=ind_bounds (W i j≠0)
      change 0≤(0:ℤ) ∧ 0≤3*I (W i j≠0)
      omega
    · simp [lo,hi,sum_nonneg (fun i _=>hdnn i)]
  · intro a a2 b b2 hnrm
    by_contra! hneg
    rw [funext hrowD,funext hrowB,funext hcolB,funext hcolD] at hneg
    have heta (j : ix n) : if j∈O then 1≤eta j else eta j=0 := by by_cases hj:j∈O <;> simp [eta,hj] <;> omega
    have hrr (i : ix n) (hi : i∈M) : 2≤rho i := by have :=hu0 i; simp [rho,hi]; omega
    have hrc (i : ix n) : 0≤rowCharge rho sig a a2 i := by
      by_cases hi:i∈M
      · have hu := hu0 i
        have hI := ind_bounds (i∈Z)
        have hz := rz_nn A i
        have hsz : i∈U → 1≤rz A i := hUsparse i
        by_cases hu':i∈U <;> cases ha' : a i <;> cases ha2:a2 i <;>
          simp [rowCharge,rho,sig,ur,I,hi,hu',ha',ha2] <;> (try have hs := hsz hu') <;> split <;> omega
      · simp [rowCharge,rho,sig,hi]
    obtain ⟨hBO,hPO,hdis,ht,hmult,hword,hother⟩ := dense_group W M O rho sig eta a a2 b b2 haW hmask heta hrr hrc hDenseMod hnrm hneg
    let B := negCols W M O eta a a2 b b2
    let PP := posCols W M O eta a a2 b b2
    let I0 := MyersonSupportDenseGroups.active M a
    apply MyersonSupportNoSurplusUpper.no_dense_obstruction A R C X J T0 B PP I0 u b0 H loss S R0 hData hTX hq2 hbad hBO hPO hdis ht hmult ?_ ?_ ?_
    · intro j hj
      have hjO := hBO hj
      refine ⟨(hDense j hjO).mp (fun i hi=>by rw [hword j hj i hi]; split <;> simp),?_⟩
      intro i hi
      have hiM : i∈M := (hmem i).mpr (hQ i hi)
      rw [←hW i j hiM hjO]
      exact hword j hj i hiM
    · intro j hj hz
      exact hother j hj ((hDense j hj).mpr hz)
    · apply group_loss A M K0 T0 B I0 c x y t d l L U0 V0 W0 Z0 φ D.plans D.weights hTX
      intro j hj i hi htwo
      have he := hword j hj i hi
      change W i j=if i∈I0 then 2 else 1 at he
      rw [hW i j hi (hBO hj),htwo] at he
      by_contra hn
      simp [hn] at he
  · intro a a2 b b2 hnrm
    apply upper_all_of_positive_normal _ _ _ _ _ _ (fun j i=>by change 0≤3*I (W i j≠0); have :=ind_bounds (W i j≠0); omega) hcnn ?_ a a2 b b2 hnrm
    intro aa aa2 bb bb2 hnorm hpos'
    by_contra! hneg
    rw [funext hcolL,funext hcolB,funext hrowB,funext hrowD] at hneg
    rw [funext hcolL] at hpos'
    obtain ⟨J0,S0,hJO,hSM,_,hs,hsmall,hsupp⟩ := MyersonSupportNoSurplusLowerGroups.lower_group W M O U D0 h sig aa aa2 bb bb2
      (by omega) haW hmask hsig hUZ0 hD0sub (by omega) hzeroTwo hUsub hK hUtwo
      (fun i hi=>by have he:=hsupport i hi; omega) (fun i hi=>by simp [sig,hi]) hnorm hpos' hneg
    apply MyersonSupportNoSurplusLower.no_lower_obstruction A R C X J T0 J0 S0 U u b0 H loss S R0 (D0.card:ℤ) hData hTX hq2 hbad hJO
      (fun i hi=>(hmem i).mp (hSM hi)) hs (by omega) hD0bound hsmall ?_ ?_
    · intro i hi
      have he : (∑ j∈O\J0,I (A i j≠0))=∑ j∈O\J0,I (W i j≠0) := by
        apply sum_congr rfl
        intro j hj
        rw [hW i j (hSM hi) (mem_sdiff.mp hj).1]
      rw [he]
      exact hsupp i hi
    · intro j hj hz
      exact D.reserves.large j (hOeq.symm ▸ hj) hz

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f4_large_cut
