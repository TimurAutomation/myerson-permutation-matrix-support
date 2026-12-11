module
public import BackwardCutTransfer
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportBackwardRowPlan MyersonSupportBackwardSlots MyersonSupportProjectedNetwork MyersonSupportLaminarRound MyersonSupportBoostFlow MyersonSupportSurplusNetwork MyersonSupportGlobalFrontier MyersonSupportAReserve
variable {n : ℕ}

public theorem outside_two (A : ix n→ix n→ℤ) (M K : Finset (ix n)) (c x y t L : ix n→ℤ)
    (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (ha : Residues A) (hw : Weights A M K c x y t L U V W Z φ)
    (j : ix n) (hj : j∈Oset c) :
    cc (col A) (fixed A M c U V W Z) j true≤MyersonSupportSurplusColumns.bc A M j+slotLoss W j := by
  classical
  have hc : c j=0 := (mem_filter.mp hj).2
  have hnC : j∉Cset c := by simp [Cset,hc]
  have hW (i : ix n) : 0≤W i j := by
    -- W is an injective slot weight; it vanishes away from positive rows.
    rw [hw.oTwo]
    unfold slotWeight
    split
    · rename_i h
      exact le_of_lt (mem_filter.mp h.1).2
    · omega
  have he (i : ix n) :
      (if col A i j=true then fixed A M c U V W Z i j else 0)≤
      (if i∈M then I (A i j=2) else 0)+W i j := by
    have hu := hw.cTwo i j
    have hv := hw.oOne i j
    have hz := (hw.trimCap i j).1
    have hW' := hW i
    by_cases hi:i∈M <;> by_cases h2:A i j=2
    · simp [I,hnC,h2,hj] at hu hv
      simp [fixed,hi,col,h2,mass,MyersonSupportExceptionalUniversal.cOne,hnC,I]
      omega
    · simp [col,h2,I]
      omega
    · simp [fixed,hi,col,h2]
      omega
    · simp [fixed,hi,col,h2]
      omega
  unfold cc
  have hs := sum_le_sum (s:=univ) (fun i _=>he i)
  rw [sum_add_distrib] at hs
  have hbase : (∑ i,if i∈M then I (A i j=2) else 0)=MyersonSupportSurplusColumns.bc A M j := by
    rw [←sum_filter]
    simp [MyersonSupportSurplusColumns.bc]
  rw [hbase] at hs
  exact hs

public theorem actual_height (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hz : ¬ZeroC A r c) :
    6≤((MyersonSupportNested.ordRows A r c).card:ℤ) := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  let f : ℤ := (Cset c).card
  let S := ∑ i∈M,excess A c i
  have hc := hw.2.1
  have hC : f=cnt c 2 := cardC c
  have hf := hw.2.2.2.1
  obtain ⟨hEx,hS0,hSb,hh,_⟩ := MyersonSupportSurplusAdmission.actual_resource A r c m hn ha hm hw hb
  change (∀ i∈M,0≤excess A c i ∧ (rz A i=0→1≤excess A c i)) at hEx
  change 0≤S at hS0
  change S≤(R.card:ℤ)-2*f-3 at hSb
  change 2*f+3≤(R.card:ℤ) at hh
  change 6≤(R.card:ℤ)
  by_contra! h
  have h1 : f=1 := by omega
  have hs0 : S=0 := by omega
  have hz0 : ∀ i∈M,excess A c i=0 := by
    intro i hi
    have he := single_le_sum (s:=M) (f:=excess A c) (fun j hj=>(hEx j hj).1) hi
    change excess A c i≤S at he
    have h := (hEx i hi).1
    omega
  apply hz
  intro i hi j hj
  have hiM : i∈M := by simp [M,R,hi]
  obtain ⟨hF,hT,ha',hb',hz',hfc,hoc,h1c,h2c,hct,hsumr⟩ := row_counts A c i ha hc
  have hfc' : F A c i+MyersonSupportSurplusAdmission.T A c i≤f := hfc
  have hmod : (F A c i+2*MyersonSupportSurplusAdmission.T A c i+a A c i+MyersonSupportSurplusAdmission.b A c i*2)%3=1 := by
    have he := hm.1 i
    omega
  have hO : ((Oset c).card:ℤ)=(n:ℤ)-f := by rw [cardO c hc,←hC]
  have hn5 : 5≤((Oset c).card:ℤ) := by
    have hr : (R.card:ℤ)≤(n:ℤ) := by exact_mod_cast (show R.card≤n from by simpa using card_le_univ R)
    -- If n=6 and h=5 then the only marked row must carry the
    -- same C value as the repeats, so the charge argument still applies.
    omega
  have hch : excess A c i=charge (F A c i) (MyersonSupportSurplusAdmission.T A c i) (MyersonSupportSurplusAdmission.b A c i) (rz A i)-1 := by
    unfold excess
    rw [defect_eq A c i ha hc]
  obtain ⟨x,y,t,d,l,L,hp⟩ := one_column (F A c i) (MyersonSupportSurplusAdmission.T A c i) (a A c i) (MyersonSupportSurplusAdmission.b A c i) (rz A i) ((Oset c).card:ℤ) (excess A c i)
      ⟨hF,hT,ha',hb',hz'⟩ (by omega) hoc (by omega) (by omega) (by omega) hn5 hch (hEx i hiM).1 (hEx i hiM).2
  have he := (hp.smallC rfl).2.2.1
  have hFT : F A c i=0 ∧ MyersonSupportSurplusAdmission.T A c i=0 := by have :=hz0 i hiM; omega
  have hjC : j∈Cset c := by simp [Cset,hj]
  have hJ1 := single_le_sum (s:=Cset c) (f:=fun k=>I (A i k=1)) (fun k _=>(ind_bounds _).1) hjC
  have hJ2 := single_le_sum (s:=Cset c) (f:=fun k=>I (A i k=2)) (fun k _=>(ind_bounds _).1) hjC
  change I (A i j=1)≤F A c i at hJ1
  change I (A i j=2)≤MyersonSupportSurplusAdmission.T A c i at hJ2
  have he' := ha i j
  by_cases hA1:A i j=1
  · rw [show I (A i j=1)=1 by simp [I,hA1]] at hJ1
    omega
  · by_cases hA2:A i j=2
    · rw [show I (A i j=2)=1 by simp [I,hA2]] at hJ2
      omega
    · omega

-- Data retains the actual preallocation and the failed subset, so
-- the later negative proof cannot accidentally change witnesses.
public structure ActualCut (A : ix n→ix n→ℤ) (R M K : Finset (ix n)) (c : ix n→ℤ)
    (x y t d l L : ix n→ℤ) (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
    (J T : Finset (ix n)) (u b H : ix n→ℤ) (extra : Bool) : Prop where
  plans : ∀ i∈M,Plan (F A c i) (MyersonSupportSurplusAdmission.T A c i) (a A c i) (MyersonSupportSurplusAdmission.b A c i) (rz A i)
       ((Cset c).card:ℤ) ((Oset c).card:ℤ) (excess A c i) (x i) (y i) (t i) (d i) (l i) (L i)
  zero : ∀ i∉M,x i=0 ∧ y i=0 ∧ t i=0 ∧ d i=0 ∧ l i=0 ∧ L i=0
  weights : Weights A M K c x y t L U V W Z φ
  reserves : ReserveData A (Oset c) J (slackO A (fixed A M c U V W Z) M (R.card:ℤ)) (slotLoss W) u b H
      (∑ j,reserveC A (fixed A M c U V W Z) M c (R.card:ℤ) j) extra
  nonempty : T.Nonempty
  activeSub : T⊆active M d
  failed : (∀ i∈T,0<l i) ∧ (∑ j∈Oset c,g A (active M d) (Oset c) b H T j)<4*(T.card:ℤ) ∨
       (∑ j∈Oset c,g A (active M d) (Oset c) b H T j)+3*(∑ j,(u j+reserveC A (fixed A M c U V W Z) M c (R.card:ℤ) j))<
           ∑ i∈T,(4-F A c i-x i)

set_option maxHeartbeats 0 in
public theorem actual_or_cut (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hz : ¬ZeroC A r c) (hs : NoSurplus A r c)
    (K : Finset (ix n)) (hK : K.card≤1) (hKO : K⊆Oset c) (extra : Bool) :
    let R := MyersonSupportNested.ordRows A r c
    let M := (univ:Finset (ix n))\R
    Within A (4*m) ∨ ∃ (x y t d l L : ix n→ℤ) (U V W Z : ix n→ix n→ℤ) (φ : ix n→ix n)
      (J T : Finset (ix n)) (u b H : ix n→ℤ),ActualCut A R M K c x y t d l L U V W Z φ J T u b H extra := by
  classical
  dsimp
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  let f : ℤ := (Cset c).card
  let O := Oset c
  let S := ∑ i∈M,excess A c i
  let h : ℤ := R.card
  have hc := hw.2.1
  have hC : f=cnt c 2 := cardC c
  have hf : 1≤f := by rw [hC]; exact hw.2.2.2.1
  have hO : (O.card:ℤ)=(n:ℤ)-f := by rw [show O=Oset c from rfl,cardO c hc,←hC]
  have hM : (M.card:ℤ)=(n:ℤ)-h := by
    unfold M h
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
  have hrep (i : ix n) (hi:i∈R) : A i=word c := by
    funext j
    exact ((MyersonSupportNested.ordRows_mem A r c i).mp hi).2 j
  obtain ⟨hEx,hS0,hSb,hh,_⟩ := MyersonSupportSurplusAdmission.actual_resource A r c m hn ha hm hw hb
  change (∀ i∈M,0≤excess A c i ∧ (rz A i=0→1≤excess A c i)) at hEx
  change 0≤S at hS0
  change S≤h-2*f-3 at hSb
  change 2*f+3≤h at hh
  have hmin : 6≤h := actual_height A r c m hn ha hm hw hb hz
  have hR : 0<R.card := by omega
  obtain ⟨i0,hi0⟩ := card_pos.mp hR
  obtain ⟨x,y,t,d,l,L,hp,hzero⟩ := actual_plans A r c m hn ha hm hw hb hs
  change (∀ i∈M,Plan (F A c i) (MyersonSupportSurplusAdmission.T A c i) (a A c i) (MyersonSupportSurplusAdmission.b A c i) (rz A i) f (O.card:ℤ) (excess A c i) (x i) (y i) (t i) (d i) (l i) (L i)) at hp
  change (∀ i∉M,x i=0 ∧ y i=0 ∧ t i=0 ∧ d i=0 ∧ l i=0 ∧ L i=0) at hzero
  obtain ⟨U,V,W,Z,φ,hW⟩ := choose_weights A M K c x y t d l L ha hc hp hzero (fun i hi=>(hEx i hi).1)
    (by change (M.card:ℤ)+4≤(O.card:ℤ); omega) hK hKO i0
  let G := fixed A M c U V W Z
  let B := remaining A V M c d
  let loss := slotLoss W
  let H0 := slackO A G M h
  let C0 := ∑ j,reserveC A G M c h j
  obtain ⟨hcell,hrows,hC1,_,hblock⟩ := all_fixed_rows A M K c x y t d l L U V W Z φ m ha hm hc hn (by omega) hf hp hzero hW
  change (∀ i j,0≤G i j ∧ 0≤B i j ∧ G i j+B i j≤3 ∧ (A i j=0→G i j=0 ∧ B i j=0)) at hcell
  obtain ⟨hδ,hδC,hLoss,hKzero,_,_,_⟩ := correction_budget A M K c x y t d l L U V W Z φ ha hc hp hEx hW
  change (∀ j,-S≤delta A G M j ∧ delta A G M j≤S+1) at hδ
  change (∀ j∈Cset c,delta A G M j≤S) at hδC
  change (∀ j,0≤loss j ∧ loss j≤2) at hLoss
  have hG0 (i : ix n) (hi:i∉M) (j : ix n) : G i j=0 := by simp [G,fixed,hi]
  have hGnz (i j : ix n) (h:A i j=0) : G i j=0 := ((hcell i j).2.2.2 h).1
  have htwo (j : ix n) (hj:j∈Oset c) : cc (col A) G j true≤MyersonSupportSurplusColumns.bc A M j+loss j := outside_two A M K c x y t L U V W Z φ ha hW j hj
  let b0 j := if j∈O then 2*cz A j+2-loss j else 0
  let H1 j := if j∈O then H0 j else 0
  obtain ⟨hC0,hH0,_,_⟩ := actual_columns A G c R M m ha hm hc hn (by omega) rfl hrep hmin hf (by omega)
    S hSb hG0 hGnz hC1 hδ hδC hblock loss htwo (fun _=>0) b0 H1 (by simp)
    (fun j hj=>by simp [H1,b0,O,H0,h,hj]) (fun j hj=>by simp [H1,b0,O,hj])
  have hC0nn : 0≤C0 := by
    unfold C0
    exact sum_nonneg (fun j _=>by simpa using hC0 j)
  obtain ⟨J,u,b,H,hres⟩ := choose_reserves A O H0 loss C0 extra hC0nn hH0 (fun j=>(hLoss j).1) (fun j _=>(hLoss j).2)
  let reserve j := u j+reserveC A G M c h j
  obtain ⟨hrnn,_,hcols,hbl⟩ := actual_columns A G c R M m ha hm hc hn (by omega) rfl hrep hmin hf (by omega)
    S hSb hG0 hGnz hC1 hδ hδC hblock loss htwo u b H (fun j=>(hres.nonneg j).1)
    (fun j hj=>⟨(hres.caps j hj).2.1,(hres.caps j hj).2.2⟩) hres.outside
  have hz' (i : ix n) (hi:i∉M) : l i=0 ∧ d i=0 ∧ ∀ j,G i j=0 ∧ B i j=0 := by
    have he := hzero i hi
    exact ⟨he.2.2.2.2.1,he.2.2.2.1,fun j=>by simp [G,B,fixed,remaining,hi]⟩
  have hl (i : ix n) : 0≤l i ∧ l i≤d i := by
    by_cases hi:i∈M
    · exact ⟨(hp i hi).caps.2.2.2.2.2.2.1,(hp i hi).caps.2.2.2.2.2.2.2.1⟩
    · have he := hz' i hi
      omega
  have hb' (j : ix n) : 0≤b j ∧ 0≤H j := (hres.nonneg j).2
  have hcast : ((2*m+2:ℕ):ℤ)=2*(m:ℤ)+2 := by simp
  have hpos := positive_or_cut A G B c R M m l d b H reserve ha hm rfl (by omega) hR hrep hrnn hcell hz' hrows
    (by intro j; simpa only [hcast] using hcols j) (by simpa only [hcast] using hbl) hl hb'
  rcases hpos with hsol|hbad
  · exact Or.inl hsol
  · have hR0 : 0≤∑ j,reserve j := sum_nonneg (fun j _=>hrnn j)
    obtain ⟨T,hne,hTX,hbad'⟩ := transferred_cut A V M c x y t d l L b H (∑ j,reserve j) ha hc hp
      (fun i hi=>⟨(hz' i hi).2.1,(hz' i hi).1⟩) hW.oOne hW.oSum hb' hR0 hbad
    exact Or.inr ⟨x,y,t,d,l,L,U,V,W,Z,φ,J,T,u,b,H,⟨hp,hzero,hW,hres,hne,hTX,hbad'⟩⟩

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.outside_two
#print axioms MyersonSupportBackwardWeights.actual_height
#print axioms MyersonSupportBackwardWeights.actual_or_cut
