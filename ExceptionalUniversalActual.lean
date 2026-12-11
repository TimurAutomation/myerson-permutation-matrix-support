module
public import Mathlib.Tactic.ClearExcept
public import ExceptionalUniversalAssembly
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportSurplusSlots MyersonSupportSurplusWeights MyersonSupportUniversalPositiveRecovery
variable {n : ℕ}

-- Recover the original matrix directly from the admitted witness.
-- K is empty for a nonsingleton and is the balanced repair column
-- for a singleton whenever a reserve slot exists.
set_option maxHeartbeats 0 in
public theorem actual_with_slot (A : ix n → ix n → ℤ) (R K : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m)
    (hh4 : 4≤(R.card:ℤ)) (hr3 : (R.card:ℤ)≤(n:ℤ)-3)
    (hK : (K.card:ℤ)=singleton A e)
    (hKC : ∀ j∈K, j∈Cset c → 5≤MyersonSupportSurplusColumns.ac A (univ\R) j+2*cz A j)
    (hKO : ∀ j∈K, j∈Oset c → 2≤cz A j) :
    Within A (4*m) := by
  classical
  let M := (univ : Finset (ix n))\R
  let X := marks R e
  let C := Cset c
  let O := Oset c
  let D := MyersonSupportExceptionalUniversal.dense A R e
  let h : ℤ := R.card
  let f : ℤ := C.card
  have heM : e∈M := by simp [M,P.exception]
  have hXM : X=M.erase e := rfl
  have hXsub : X⊆M := erase_subset _ _
  have hXm (i : ix n) : i∈X ↔ i∈M ∧ i≠e := by simp [hXM,and_comm]
  have heX : e∉X := by simp [hXM]
  have hsplit (v : ix n→ℤ) : (∑ i∈X,v i)+v e=∑ i∈M,v i := sum_erase_add M v heM
  have hC := cardC c
  have hO := cardO c P.status
  have hn := P.nsize
  have hm3 := P.mmin
  have hf := P.fmin
  have hh := P.hmin
  have hbud := P.budget
  obtain ⟨hS0,hE0,hB0,hcharge,hVnn,hV0,heSparse⟩ := basic A R c e m P
  have hK0 := ind_bounds ((∑ j,A e j)=1)
  change 0≤singleton A e ∧ singleton A e≤1 at hK0
  have hK1 : K.card≤1 := by omega
  have hN : 5≤((Oset c).card:ℤ) := by omega
  have hfP : ((Cset c).card:ℤ)≤2*(m:ℤ)+2 := by omega
  obtain ⟨V,φ,hV,hVc,hφ,hinj,hDsub⟩ := slots_all A R K c e m P hK1
  change V⊆good A c e\K at hV
  change (V.card:ℤ)=∑ i∈M,Vrow A c i at hVc
  have hD2 : D2 A c M=D2 A c X := by
    ext i
    simp only [D2,mem_filter]
    by_cases hi:i=e
    · subst i
      have hz : rz A e≠0 := by omega
      simp [db,heM,heX,hz]
    · have hix : i∈X ↔ i∈M := by simp [hXm,hi]
      simp [db,hix]
  rw [hD2] at hφ hinj hDsub
  let J := V∪((D2 A c X).image φ)∪K
  let S := good A c e\J
  have hVJ : V⊆J := fun j hj=>mem_union_left _ (mem_union_left _ hj)
  have hKJ : K⊆J := fun j hj=>mem_union_right _ hj
  have hφJ (i : ix n) (hi : i∈D2 A c X) : φ i∈J :=
    mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩))
  have hJ : (J.card:ℤ)≤(D.card:ℤ)+(∑ i∈X,Vrow A c i)+Vrow A c e+1 := by
    have hu := card_union_le (V∪((D2 A c X).image φ)) K
    have hu' := card_union_le V ((D2 A c X).image φ)
    have hi : ((D2 A c X).image φ).card≤(D2 A c X).card := card_image_le
    have hd := card_le_card hDsub
    have hs := hsplit (Vrow A c)
    change J.card≤_ at hu
    change (D2 A c X).card≤D.card at hd
    omega
  have hφO (i : ix n) (hi : i∈D2 A c X) : φ i∈O ∧ A i (φ i)=2 := by
    have ht := hφ i hi
    exact ⟨(mem_filter.mp (mem_sdiff.mp ht.1).1).1,ht.2⟩
  have hSO : S⊆O := fun j hj=>(mem_filter.mp (mem_sdiff.mp hj).1).1
  obtain ⟨L,B,hL,hsL,hB,hsB⟩ := MyersonSupportExceptionalUniversalFixed.choose_weights A c X P.residues P.status P.margins (by omega)
  obtain ⟨hcell0,hzero0,hactive,hd,hrows⟩ := MyersonSupportExceptionalUniversalFixed.fixed_rows A L B c X φ m hn hm3 P.residues P.status P.margins hf hN hfP (fun i hi=>(P.charges i hi).1) hφO hL hsL hB hsB
  have hact : active A c X⊆X := filter_subset _ _
  obtain ⟨Y,hY,hsY,hcolY⟩ := route_extra A R (active A c X) J c e m P hact hr3 hJ
    (d A c X) (fun i=>⟨(hd i).1.trans (hd i).2.1,(hd i).2.2⟩)
    (fun i hi=>by simp [d,hi])
  have hY' : ∀ i j,0≤Y i j ∧ Y i j≤MyersonSupportSurplusNetwork.cell A (active A c X) S i j := hY
  have hcolY' : ∀ j,(∑ i,Y i j)≤4*I (j∈S) := hcolY
  obtain ⟨hcG,hzeroG,hrowG⟩ := ordinary_complete A L B Y c X S φ m hn hm3 P.residues P.margins P.status hf hN hfP
    (fun i hi=>(P.charges i hi).1) hφO hL hsL hB hsB hSO hY' hsY
  let G0 i j := fixed A L B c X φ i j+Y i j
  obtain ⟨Le,Be,Ge,hLe,htrimE,hGe,hcellE,hrowE,htwoE⟩ := exception_weights A c e m hn hm3 P.residues P.margins P.status heSparse hfP
  let G i j := if i=e then Ge j else G0 i j
  let ur i := if i=e then singleton A e else 0
  let uc j := I (j∈K)
  let vr' i := if i∈M then Vrow A c i else 0
  let vc j := I (j∈V)
  have hG0 (i j : ix n) (hi : i∈X) :
      G0 i j-mass (A i j)=cOne A c i j+B i j+tb A c X φ i j+Y i j-L i j := by
    simp [G0,fixed,hi,cOne]
    ring
  have hzeroY (i j : ix n) (h : i∉active A c X ∨ j∉S) : Y i j=0 := by
    have hy := hY' i j
    rcases h with hi|hj
    · simp [MyersonSupportSurplusNetwork.cell,hi] at hy; omega
    · simp [MyersonSupportSurplusNetwork.cell,hj] at hy; omega
  have hL0 (i j : ix n) (hi : i∉X) : L i j=0 :=
    zero_weight (L i) (fun j=>(hL i j).1) (by rw [hsL]; simp [tr,hi]) j
  have hB0' (i j : ix n) (hi : i∉D) : B i j=0 := by
    have h0 : od A c X i=0 := by
      by_cases hix:i∈X
      · have hz : rz A i≠0 := fun h=>hi (mem_filter.mpr ⟨hix,h⟩)
        simp [od,hix,hz]
      · simp [od,hix]
    exact zero_weight (B i) (fun j=>(hB i j).1) ((hsB i).trans h0) j
  have hBcol (j : ix n) : (∑ i∈X,B i j)≤(D.card:ℤ) := by
    have he : (∑ i∈X,B i j)=∑ i∈D,B i j := by
      symm
      exact sum_subset (filter_subset _ _) (fun i _ hi=>hB0' i j hi)
    rw [he]
    simpa using sum_le_sum (s:=D) (fun i _=>(hB i j).2.trans (ind_bounds _).2)
  have htbnn (i j : ix n) : 0≤tb A c X φ i j := by unfold tb; have :=ind_bounds (i∈D2 A c X ∧ φ i=j); omega
  have htbsupp (i j : ix n) (hn : tb A c X φ i j≠0) : i∈D2 A c X ∧ φ i=j := by
    by_contra ht
    simp [tb,I,ht] at hn
  have htbcol (j : ix n) : (∑ i∈X,tb A c X φ i j)≤2 := by
    have he := (MyersonSupportSurplusPreData.p2_cap A c X φ hinj j).2
    unfold MyersonSupportSurplusPreData.p2 at he
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun i _ _=>htbnn i j)).trans he
  have htbzero (j : ix n) (hj : ∀ i∈D2 A c X,φ i≠j) (i : ix n) : tb A c X φ i j=0 := by
    by_contra hne
    exact hj i (htbsupp i j hne).1 (htbsupp i j hne).2
  have hYcol (j : ix n) : (∑ i∈X,Y i j)≤4*I (j∈S) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun i _ _=>(hY' i j).1)).trans (hcolY' j)
  let Lc j := (∑ i∈X,L i j)+Le j
  let pos j := (∑ i∈X,(cOne A c i j+B i j+tb A c X φ i j+Y i j))+cOne A c e j+Be j
  have hdelta (j : ix n) : delta A G M j=pos j-Lc j := by
    unfold delta
    rw [←hsplit (fun i=>G i j-mass (A i j))]
    have hOrd : (∑ i∈X,(G i j-mass (A i j)))=∑ i∈X,(cOne A c i j+B i j+tb A c X φ i j+Y i j-L i j) := by
      apply sum_congr rfl
      intro i hi
      simpa [G,(hXm i).mp hi |>.2] using hG0 i j hi
    rw [hOrd,sum_sub_distrib]
    simp [G,hGe j,pos,Lc]
    ring
  have hLc0 (j : ix n) : 0≤Lc j := add_nonneg (sum_nonneg (fun i _=>(hL i j).1)) (hLe j).1
  have hpos0 (j : ix n) : 0≤pos j := by
    have hs := sum_nonneg (s:=X) (fun i _=>show 0≤cOne A c i j+B i j+tb A c X φ i j+Y i j from
      add_nonneg (add_nonneg (add_nonneg (ind_bounds _).1 (hB i j).1) (htbnn i j)) (hY' i j).1)
    have hc := (ind_bounds (j∈C ∧ A e j=1)).1
    change 0≤cOne A c e j at hc
    exact add_nonneg (add_nonneg hs hc) (hLe j).2.2.1
  have htrimrow (i : ix n) (hi : i∈X) : (∑ j,L i j)+3*Vrow A c i=max 0 (F A c i-4) := by
    obtain ⟨hF,hT,ha,hb,hz,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c i P.residues P.status
    have hm := P.margins.1 i
    rw [←hs] at hm
    have hrep := repair_exact (F A c i) (T A c i) (a A c i) (b A c i) (rz A i)
      ((Cset c).card:ℤ) ((Oset c).card:ℤ) ⟨hF,hT,ha,hb,hz⟩ hfc hoc (by omega) (by omega) hm
    rw [hsL]
    simpa [tr,hi,Vrow] using hrep.2.2.2.1
  have htrimtotal : (∑ j,Lc j)+3*(V.card:ℤ)≤h-4 := by
    have ht := repair_trim_budget A R c e m P hh4
    have hs := hsplit (fun i=>max 0 (F A c i-4))
    have hv := hsplit (Vrow A c)
    have hsum := sum_congr (s₁:=X) rfl htrimrow
    rw [sum_add_distrib,←mul_sum] at hsum
    have hlc : (∑ j,Lc j)=(∑ i∈X,∑ j,L i j)+∑ j,Le j := by
      unfold Lc
      rw [sum_add_distrib,sum_comm]
    change (∑ i∈M,max 0 (F A c i-4))≤h-4 at ht
    omega
  have htrimj (j : ix n) : Lc j+3*vc j≤h-4 := by
    have hl := single_le_sum (f:=Lc) (fun j _=>hLc0 j) (mem_univ j)
    have hv : vc j≤(V.card:ℤ) := by
      by_cases hj:j∈V
      · have hp := card_pos.mpr ⟨j,hj⟩
        have hp' : (0:ℤ)<(V.card:ℤ) := by exact_mod_cast hp
        rw [show vc j=1 by simp [vc,I,hj]]
        exact_mod_cast hp
      · simp [vc,I,hj]
    omega
  have hVgood (j : ix n) (hj:j∈V) : j∈good A c e := (mem_sdiff.mp (hV hj)).1
  have hKdis (j : ix n) (hj:j∈K) : j∉V := fun hv=>(mem_sdiff.mp (hV hv)).2 hj
  have hV0C (j : ix n) (hj:j∈C) : vc j=0 := by
    have hnot : j∉V := by
      intro hv
      have ho := (mem_filter.mp (hVgood j hv)).1
      have hc := (mem_filter.mp hj).2
      have ho' := (mem_filter.mp ho).2
      omega
    simp [vc,I,hnot]
  have hCpos (j : ix n) (hj:j∈C) : pos j≤exsum A R c e+2 := by
    have hj2 := (mem_filter.mp hj).2
    have hb (i : ix n) : B i j=0 := by
      have he := hB i j
      simp [oc,Oset,I,hj2] at he
      omega
    have ht (i : ix n) : tb A c X φ i j=0 := htbzero j (fun i hi he=>by
      have ho := (hφO i hi).1
      rw [he] at ho
      have h := (mem_filter.mp ho).2
      omega) i
    have hy (i : ix n) : Y i j=0 := hzeroY i j (Or.inr (fun hs=>by
      have h := (mem_filter.mp (hSO hs)).2
      omega))
    have hsum := sum_le_sum (s:=X) (fun i hi=>ordinary_cone_charge A R c e m P i j hi)
    have he := (hLe j).2.2.2
    unfold ecap at he
    have ha := P.residues e j
    unfold pos
    simp only [hb,ht,hy,add_zero]
    change (∑ i∈X,cOne A c i j)≤exsum A R c e at hsum
    omega
  have hOzeroC (j : ix n) (hj:j∈O) (i : ix n) : cOne A c i j=0 := by
    have hc := (mem_filter.mp hj).2
    simp [cOne,Cset,I,hc]
  have hgoodz (j : ix n) (hj:j∈good A c e) : 1≤cz A j := by
    have hz := (mem_filter.mp hj).2
    have hs := single_le_sum (f:=fun i=>I (A i j=0)) (fun i _=>(ind_bounds _).1) (mem_univ e)
    change I (A e j=0)≤cz A j at hs
    simpa [I,hz] using hs
  have hslot0 (j : ix n) (hj:j∈V∨j∈K) (i : ix n) : tb A c X φ i j=0 := by
    apply htbzero j _ i
    intro k hk he
    have hp := (mem_sdiff.mp (hφ k hk).1).2
    rw [he] at hp
    exact hp (mem_union.mpr hj)
  have hpool0 (j : ix n) (hj:j∈J) (i : ix n) : Y i j=0 :=
    hzeroY i j (Or.inr (fun hs=>(mem_sdiff.mp hs).2 hj))
  have hnotgood (j : ix n) (hj:j∉good A c e) (i : ix n) :
      tb A c X φ i j=0 ∧ Y i j=0 := by
    constructor
    · exact htbzero j (fun k hk he=>hj (he ▸ (mem_sdiff.mp (hφ k hk).1).1)) i
    · exact hzeroY i j (Or.inr (fun hs=>hj (mem_sdiff.mp hs).1))
  have hOpos (j : ix n) (hj:j∈O) : pos j≤(D.card:ℤ)+4 := by
    have he := (hLe j).2.2.2
    unfold ecap at he
    rw [hOzeroC j hj] at he
    have hA := P.residues e j
    have hc0 := hOzeroC j hj
    have hb := hBcol j
    have ht := htbcol j
    have hy := hYcol j
    unfold pos
    simp only [hc0,zero_add,sum_add_distrib]
    by_cases hg:j∈good A c e
    · have hz := (mem_filter.mp hg).2
      by_cases hs:j∈S
      · have htb (i : ix n) : tb A c X φ i j=0 := htbzero j (fun k hk he=>(mem_sdiff.mp hs).2 (he ▸ hφJ k hk)) i
        simp only [htb,sum_const_zero,add_zero]
        simp [I,hs] at hy
        omega
      · simp [I,hs] at hy
        omega
    · have h0 := hnotgood j hg
      simp only [fun i=>(h0 i).1,fun i=>(h0 i).2,sum_const_zero,add_zero]
      omega
  have htwo_le (j : ix n) (hj:j∈O) :
      deltaTwo A G M j≤(∑ i∈X,tb A c X φ i j)+(∑ i∈X,Y i j)+ (if A e j=2 then Be j else 0) := by
    unfold deltaTwo
    rw [←hsplit (fun i=>if A i j=2 then G i j-mass (A i j) else 0)]
    have hs := sum_le_sum (s:=X) (f:=fun i=>if A i j=2 then G i j-mass (A i j) else 0)
      (g:=fun i=>tb A c X φ i j+Y i j) (fun i hi=>by
        have hne := (hXm i).mp hi |>.2
        have he := hG0 i j hi
        have hl := (hL i j).1
        have hb := hB i j
        have ht := htbnn i j
        have hy := (hY' i j).1
        by_cases h2:A i j=2
        · rw [if_pos h2,show G i j=G0 i j by simp [G,hne]]
          simp [oc,h2,I] at hb
          rw [hOzeroC j hj i] at he
          clear * - he hl hb
          omega
        · simp [h2]
          omega)
    rw [sum_add_distrib] at hs
    have he := hGe j
    have hl := (hLe j).1
    rw [hOzeroC j hj e] at he
    have hE : (if A e j=2 then G e j-mass (A e j) else 0)≤(if A e j=2 then Be j else 0) := by
      rw [show G e j=Ge j by simp [G]]
      split <;> omega
    omega
  have htwoO (j : ix n) (hj:j∈O) : deltaTwo A G M j+6*uc j+3*vc j≤2*cz A j+2 := by
    have hd := htwo_le j hj
    have htb := htbcol j
    have hy := hYcol j
    have he := (hLe j).2.2.2
    rw [ecap,hOzeroC j hj] at he
    have hA := P.residues e j
    have hz0 := cz_nn A j
    by_cases hk:j∈K
    · have hv := hKdis j hk
      have hz := hKO j hk hj
      have ht (i : ix n) := hslot0 j (Or.inr hk) i
      have hy0 (i : ix n) := hpool0 j (hKJ hk) i
      have hsing : (∑ k,A e k)=1 := by
        have hp := card_pos.mpr ⟨j,hk⟩
        by_contra hne
        have hk0 : singleton A e=0 := by simp [singleton,I,hne]
        have hz : (K.card:ℤ)=0 := hK.trans hk0
        exact (Nat.ne_of_gt hp) (by exact_mod_cast hz)
      have hsmall := single_le_sum (f:=A e) (fun k _=>(P.residues e k).1) (mem_univ j)
      have hn2 : A e j≠2 := by omega
      simp [ht,hy0,hn2] at hd
      simp [uc,vc,I,hk,hv]
      omega
    · by_cases hv:j∈V
      · have hg := hVgood j hv
        have hz := hgoodz j hg
        have hz' := (mem_filter.mp hg).2
        have ht (i : ix n) := hslot0 j (Or.inl hv) i
        have hy0 (i : ix n) := hpool0 j (hVJ hv) i
        simp [ht,hy0,hz'] at hd
        simp [uc,vc,I,hk,hv]
        omega
      · simp [uc,vc,I,hk,hv]
        by_cases hg:j∈good A c e
        · have hz := hgoodz j hg
          have hz' := (mem_filter.mp hg).2
          simp [hz'] at hd
          by_cases hs:j∈S
          · have ht (i : ix n) : tb A c X φ i j=0 := htbzero j (fun k hki eq=>(mem_sdiff.mp hs).2 (eq ▸ hφJ k hki)) i
            simp [ht] at hd
            simp [I,hs] at hy
            omega
          · simp [I,hs] at hy
            omega
        · have h0 := hnotgood j hg
          simp [fun i=>(h0 i).1,fun i=>(h0 i).2] at hd
          split at hd <;> omega
  have hrowL (i : ix n) (hi:i∈X) : (∑ j∈C,L i j)≤F A c i := by
    have hs := sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun j _ _=>(hL i j).1)
    have ht := htrimrow i hi
    have hv := hVnn i
    have hF := (row_counts A c i P.residues P.status).1
    omega
  have heL : (∑ j∈C,Le j)≤F A c e := by
    have hs := sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun j _ _=>(hLe j).1)
    have hv := hVnn e
    have hF := (row_counts A c e P.residues P.status).1
    omega
  have hblock : 0≤∑ j∈C,delta A G M j := by
    have hp (j : ix n) (hj:j∈C) : (∑ i∈X,cOne A c i j)+cOne A c e j≤pos j := by
      have hs := sum_le_sum (s:=X) (f:=fun i=>cOne A c i j)
        (g:=fun i=>cOne A c i j+B i j+tb A c X φ i j+Y i j)
        (fun i _=>by have :=(hB i j).1; have :=htbnn i j; have :=(hY' i j).1; omega)
      have he := (hLe j).2.2.1
      unfold pos
      omega
    have hsum := sum_le_sum (s:=C) hp
    rw [sum_add_distrib,sum_comm] at hsum
    have hcone (i : ix n) : (∑ j∈C,cOne A c i j)=F A c i := by
      unfold cOne F
      apply sum_congr rfl
      intro j hj
      have hj' : j∈Cset c := hj
      simp [hj']
    simp_rw [hcone] at hsum
    have hLc : (∑ j∈C,Lc j)=(∑ i∈X,∑ j∈C,L i j)+∑ j∈C,Le j := by
      unfold Lc
      rw [sum_add_distrib,sum_comm]
    have hl := sum_le_sum (s:=X) hrowL
    simp_rw [hdelta,sum_sub_distrib]
    omega
  have hrep : ∀ i∈R,A i=word c := fun i hi=>funext (P.rep i hi)
  have hu : (∑ i,ur i)=∑ j,uc j := by
    unfold ur uc
    rw [count_filter]
    simp [hK]
  have hv : (∑ i,vr' i)=∑ j,vc j := by
    unfold vr' vc
    rw [←sum_filter,count_filter]
    simpa using hVc.symm
  apply recover A G R c m ur uc vr' vc P.residues P.margins P.status hn hm3 hh hrep
  · intro i
    refine ⟨?_,(ind_bounds _).1,?_,(ind_bounds _).1⟩
    · dsimp [ur]; split <;> omega
    · dsimp [vr']; split; exact hVnn i; omega
  · exact hu
  · exact hv
  · intro i hi
    have hm' : i∉M := by simp [M,hi]
    have hx : i∉X := fun h=>hm' (hXsub h)
    have he : i≠e := fun h=>hm' (h ▸ heM)
    exact ⟨by simp [ur,he],by simp [vr',hm'],fun j=>by simpa [G,he,G0] using hzeroG i hx j⟩
  · intro i j
    by_cases he:i=e
    · subst i; simpa [G] using (show 0≤Ge j ∧ Ge j≤3 ∧ (A e j=0 → Ge j=0) from ⟨(hcellE j).1,(hcellE j).2.1,(hcellE j).2.2.1⟩)
    · simpa [G,he,G0] using hcG i j
  · intro i hi
    have him : i∈M := by simp [M,hi]
    by_cases he:i=e
    · subst i
      simpa [G,ur,vr',heM] using And.intro hrowE htwoE
    · have hx : i∈X := (hXm i).mpr ⟨him,he⟩
      simpa [G,ur,vr',he,him,G0] using hrowG i hx
  · intro j hj
    change j∈C at hj
    refine ⟨hV0C j hj,?_,?_,?_,?_⟩
    · intro i hi hone
      by_cases he:i=e
      · subst i; simpa [G] using (hcellE j).2.2.2 hj hone
      · have hm' : i∈M := by simp [M,hi]
        have hx := (hXm i).mpr ⟨hm',he⟩
        have ht := hG0 i j hx
        have htc := hL i j
        have hb := hB i j
        have hc := (mem_filter.mp hj).2
        have hy := hzeroY i j (Or.inr (fun hs=>by have h:=(mem_filter.mp (hSO hs)).2; omega))
        have htb := htbzero j (fun k hk eq=>by have h:=(hφO k hk).1; rw [eq] at h; have h':=(mem_filter.mp h).2; omega) i
        simp [tc,oc,Oset,I,hc,hone] at htc hb
        have hj' : j∈Cset c := hj
        have hcone : cOne A c i j=1 := by simp [cOne,I,hj',hone]
        rw [hcone,hy,htb,hone] at ht
        simp [mass] at ht
        rw [show G i j=G0 i j by simp [G,he]]
        omega
    · have hp := hCpos j hj
      have hl := hLc0 j
      have hu := (ind_bounds (j∈K)).2
      change uc j≤1 at hu
      rw [hdelta]
      omega
    · have hp := hpos0 j
      have ht := htrimj j
      have hu := (ind_bounds (j∈K)).1
      change 0≤uc j at hu
      have hv := (ind_bounds (j∈V)).1
      change 0≤vc j at hv
      rw [hdelta]
      omega
    · by_cases hk:j∈K
      · have hc := hKC j hk hj
        simp [uc,I,hk]; omega
      · simpa [uc,I,hk] using C_credit A R c e m P j hj
  · intro j hj
    change j∈O at hj
    have hp := hOpos j hj
    have hd := htrimj j
    have hl := hLc0 j
    have hs := hpos0 j
    have hu := ind_bounds (j∈K)
    have hv := ind_bounds (j∈V)
    change 0≤uc j ∧ uc j≤1 at hu
    change 0≤vc j ∧ vc j≤1 at hv
    have hD := hcharge
    have hvsum := sum_nonneg (s:=X) (fun i _=>hVnn i)
    change (D.card:ℤ)+3*(∑ i∈X,Vrow A c i)≤exsum A R c e at hD
    refine ⟨?_,?_,htwoO j hj⟩
    · rw [hdelta]; omega
    · rw [hdelta]; omega
  · exact hblock

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.actual_with_slot
