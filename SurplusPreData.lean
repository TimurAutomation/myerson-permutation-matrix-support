module
public import SurplusWeights
namespace MyersonSupportSurplusPreData
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusSlots MyersonSupportSurplusWeights MyersonSupportSurplusReserve
variable {n : ℕ}

@[expose] public def p2 (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (φ : ix n→ix n) (j : ix n) := ∑ i,tb A c M φ i j
@[expose] public def p (A B : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (φ : ix n→ix n) (j : ix n) := (∑ i,B i j)+p2 A c M φ j
@[expose] public def loss (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M V : Finset (ix n)) (φ : ix n→ix n) (j : ix n) := p2 A c M φ j+3*I (j∈V)
@[expose] public def H0 (A B : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (φ : ix n→ix n) (h : ℤ) (j : ix n) := 2*h+4-p A B c M φ j

public theorem p2_cap (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (φ : ix n→ix n)
    (hinj : Set.InjOn φ (↑(D2 A c M) : Set (ix n))) (j : ix n) :
    0≤p2 A c M φ j ∧ p2 A c M φ j≤2 := by
  let E := (D2 A c M).filter (fun i=>φ i=j)
  have he : p2 A c M φ j=2*(E.card:ℤ) := by
    unfold p2 tb
    rw [←mul_sum,count_filter]
    have hset : (univ.filter (fun i=>i∈D2 A c M ∧ φ i=j))=E := by
      ext i
      simp [E]
    rw [hset]
  have hc : E.card≤1 := by
    apply card_le_one.mpr
    intro i hi k hk
    have hi' := mem_filter.mp hi
    have hk' := mem_filter.mp hk
    exact hinj hi'.1 hk'.1 (hi'.2.trans hk'.2.symm)
  omega

public theorem p2_zero (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (φ : ix n→ix n)
    (j : ix n) (hn : ∀ i∈D2 A c M,φ i≠j) : p2 A c M φ j=0 := by
  unfold p2
  apply sum_eq_zero
  intro i _
  by_cases hi:i∈D2 A c M
  · simp [tb,I,hi,hn i hi]
  · simp [tb,I,hi]

public theorem predata (A B : ix n → ix n → ℤ) (c : ix n → ℤ) (M V : Finset (ix n)) (φ : ix n→ix n) (W : ix n)
    (h f r S : ℤ) (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2)
    (hf : 7≤f) (hh : 2*f+10≤h) (hr : 2≤r) (hO : ((Oset c).card:ℤ)=h+r-f)
    (hM : r=(M.card:ℤ)) (hW : W∈M) (hWs : rz A W>0 ∧ F A c W>4 ∧ a A c W+b A c W≤f-7)
    (hS : S=∑ i∈M,excess A c i) (hSb : S≤h-2*f-3)
    (hEx : ∀ i∈M,0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i))
    (hV : V⊆Oset c) (hV0 : ∀ j∈V,A W j=0)
    (hVcard : (V.card:ℤ)=∑ i∈M,vr A c M i)
    (hφ : ∀ i∈D2 A c M,φ i∈Oset c\V ∧ A i (φ i)=2)
    (hinj : Set.InjOn φ (↑(D2 A c M) : Set (ix n)))
    (hbudget : (∑ i∈M,tr A c M i)+3*(∑ i∈M,vr A c M i)+(∑ i∈M,db A c M i)≤S)
    (hdb : ∀ i,db A c M i=0 ∨ db A c M i=2)
    (htr : ∀ i,0≤tr A c M i)
    (hB : ∀ i j,0≤B i j ∧ B i j≤oc A c i j) (hsB : ∀ i,(∑ j,B i j)=od A c M i) :
    PreData A (active A c M) (mand A c M) (Oset c) W h f r S (H0 A B c M φ h) (loss A c M V φ) := by
  classical
  let O := Oset c
  let X := active A c M
  let Y := mand A c M
  let D := dense A M
  have hDsub : D⊆M := filter_subset _ _
  have hD2 : D2 A c M⊆D := by
    intro i hi
    have hm := (mem_filter.mp hi).1
    have hd := (mem_filter.mp hi).2
    have hz : rz A i=0 := by by_contra hn; simp [db,hm,hn] at hd
    exact mem_filter.mpr ⟨hm,hz⟩
  have hDcard : (D.card:ℤ)≤S := by
    have hp (i : ix n) (hi : i∈D) : 1≤excess A c i := (hEx i (mem_filter.mp hi).1).2 (mem_filter.mp hi).2
    have hs := sum_le_sum (s:=D) (fun i hi=>hp i hi)
    have hle := sum_le_sum_of_subset_of_nonneg hDsub (fun i hi _=>(hEx i hi).1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    omega
  have hXsub : X⊆M := filter_subset _ _
  have hYsub : Y⊆X := filter_subset _ _
  have hWX : W∉X := by intro hw; have he := (mem_filter.mp hw).2.2; omega
  have hXcard : (X.card:ℤ)≤r-1 := by
    have hsub : X⊆M.erase W := fun i hi=>mem_erase.mpr ⟨fun h=>hWX (h ▸ hi),hXsub hi⟩
    have he := card_le_card hsub
    rw [card_erase_of_mem hW] at he
    omega
  have hWsmall : (∑ j∈O,I (A W j≠0))≤f-7 := by
    have hp (j : ix n) : I (A W j≠0)=I (A W j=1)+I (A W j=2) := by
      have hh : A W j=0 ∨ A W j=1 ∨ A W j=2 := by have :=ha W j; omega
      rcases hh with e|e|e <;> simp [I,e]
    simp_rw [hp,sum_add_distrib]
    exact hWs.2.2
  have hBzero (i j : ix n) (hi : i∉D) : B i j=0 := by
    have h0 : od A c M i=0 := by
      by_cases hm:i∈M
      · have hz : rz A i≠0 := fun h=>hi (mem_filter.mpr ⟨hm,h⟩)
        simp [od,hm,hz]
      · simp [od,hm]
    exact zero_weight (B i) (fun j=>(hB i j).1) ((hsB i).trans h0) j
  have hpB (j : ix n) : (∑ i,B i j)≤(D.card:ℤ) := by
    have he : (∑ i,B i j)=∑ i∈D,B i j := by
      symm
      exact sum_subset (subset_univ D) (fun i _ hi=>hBzero i j hi)
    rw [he]
    have hs := sum_le_sum (s:=D) (fun i _=>(hB i j).2.trans (ind_bounds _).2)
    simpa using hs
  have htr0 := sum_nonneg (s:=M) (fun i _=>htr i)
  have hdb0 := sum_nonneg (s:=M) (fun i _=>show 0≤db A c M i by rcases hdb i with e|e <;> omega)
  have hVnonneg : 0≤(V.card:ℤ) := by positivity
  have hp2sum : (∑ j∈O,p2 A c M φ j)=∑ i∈M,db A c M i := by
    have he : (∑ j∈O,p2 A c M φ j)=∑ j,p2 A c M φ j := by
      apply sum_subset (subset_univ O)
      intro j _ hj
      apply p2_zero
      intro i hi h
      have he := (mem_sdiff.mp (hφ i hi).1).1
      rw [h] at he
      exact hj he
    rw [he]
    unfold p2
    rw [sum_comm]
    simp_rw [fun i=>tb_sum A c M φ i (hdb i)]
    symm
    apply sum_subset (subset_univ M)
    intro i _ hi
    simp [db,hi]
  have hLsum : (∑ j∈O,loss A c M V φ j)≤S := by
    unfold loss
    rw [sum_add_distrib,←mul_sum,MyersonSupportSurplusNetwork.indicator_sub O V hV,hp2sum]
    omega
  have hLnn (j : ix n) : 0≤loss A c M V φ j := by
    have h := p2_cap A c M φ hinj j
    have :=ind_bounds (j∈V)
    unfold loss
    omega
  have hLmax (j : ix n) (hj : j∈O) : loss A c M V φ j≤3 ∧ (cz A j=0 → loss A c M V φ j≤2) := by
    have h := p2_cap A c M φ hinj j
    by_cases hjV:j∈V
    · have hp : p2 A c M φ j=0 := p2_zero A c M φ j (fun i hi he=>by have hh:=(mem_sdiff.mp (hφ i hi).1).2; rw [he] at hh; exact hh hjV)
      have hz := single_le_sum (f:=fun i=>I (A i j=0)) (fun i _=>(ind_bounds _).1) (mem_univ W)
      change I (A W j=0)≤cz A j at hz
      simp [I,hV0 j hjV] at hz
      simp [loss,hp,I,hjV]
      omega
    · simp [loss,I,hjV]
      omega
  have hLcount (hy : Y.Nonempty) : ((O.filter (fun j=>0<loss A c M V φ j)).card:ℤ)≤r-2+S/3 := by
    obtain ⟨i,hi⟩ := hy
    have hiX := hYsub hi
    have hiM := hXsub hiX
    have hiW : i≠W := fun h=>hWX (h ▸ hiX)
    have hiD : i∉D := fun h=>by have h1:=(mem_filter.mp h).2; have h2:=(mem_filter.mp hiX).2.1; omega
    have hWD : W∉D := fun h=>by have h1:=(mem_filter.mp h).2; omega
    have hDle : (D.card:ℤ)≤r-2 := by
      have hsub : D⊆(M.erase W).erase i := fun k hk=>mem_erase.mpr ⟨fun e=>hiD (e ▸ hk),mem_erase.mpr ⟨fun e=>hWD (e ▸ hk),hDsub hk⟩⟩
      have he := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hiW,hiM⟩),card_erase_of_mem hW] at he
      omega
    let B := O.filter (fun j=>0<loss A c M V φ j)
    have hsub : B⊆(D2 A c M).image φ ∪ V := by
      intro j hj
      by_contra hn
      have hV' : j∉V := fun he=>hn (mem_union.mpr (Or.inr he))
      have hφ' : ∀ k∈D2 A c M,φ k≠j := fun k hk he=>hn (mem_union.mpr (Or.inl (mem_image.mpr ⟨k,hk,he⟩)))
      have hp := p2_zero A c M φ j hφ'
      have hl := (mem_filter.mp hj).2
      simp [loss,I,hV',hp] at hl
    have hb := card_le_card hsub
    have hc := card_union_le ((D2 A c M).image φ) V
    have hdi : ((D2 A c M).image φ).card≤(D2 A c M).card := card_image_le
    have hdd := card_le_card hD2
    change (B.card:ℤ)≤_
    omega
  refine ⟨ha,hf,hh,hr,hO,hXcard,hYsub,hWX,hWsmall,?_,hSb,hLnn,hLmax,?_,hLsum,hLcount⟩
  · intro i hi
    have he := (mem_filter.mp hi).2
    have hle := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>(ind_bounds (A i j=0)).1)
    change (∑ j∈Oset c,I (A i j=0))≤rz A i at hle
    omega
  · intro j hj
    have he := hpB j
    have hp := p2_cap A c M φ hinj j
    unfold H0 p
    omega

end MyersonSupportSurplusPreData
#print axioms MyersonSupportSurplusPreData.predata
