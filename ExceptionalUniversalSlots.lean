module
public import ExceptionalUniversalExtra
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportSurplusSlots
variable {n : ℕ}

public theorem pool_card (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ) (e : ix n) (m : ℕ)
    (P : Data A R c e m) :
    let M := (univ : Finset (ix n))\R
    let V := ∑ i∈M,Vrow A c i
    ((good A c e).card:ℤ)≥((dense A R e).card:ℤ)+V+loss A c+(n:ℤ)-(R.card:ℤ)+2 := by
  classical
  dsimp
  let G := good A c e
  let O := Oset c
  let Bad := O.filter (fun j=>A e j≠0)
  have hO : (O.card:ℤ)=(n:ℤ)-((Cset c).card:ℤ) := by rw [cardO c P.status,←cardC]
  have hpart : G.card+Bad.card=O.card := by
    have hd : Disjoint G Bad := disjoint_left.mpr (fun j hj hk=>(mem_filter.mp hk).2 (mem_filter.mp hj).2)
    have he : G∪Bad=O := by
      ext j
      by_cases h : A e j=0 <;> simp [G,Bad,good,O,h]
    rw [←card_union_of_disjoint hd,he]
  have hpart' : (G.card:ℤ)+(Bad.card:ℤ)=(O.card:ℤ) := by exact_mod_cast hpart
  have hbad : (Bad.card:ℤ)≤emass A c e := by
    rw [←count_filter]
    unfold emass
    apply sum_le_sum
    intro j _
    have h := P.residues e j
    have hh : A e j=0 ∨ A e j=1 ∨ A e j=2 := by omega
    rcases hh with h|h|h <;> simp [h,I,base]
  obtain ⟨hS0,hE0,hB0,hcharge,hVnn,hV0,_⟩ := basic A R c e m P
  have hbudget := P.budget
  have hV : 0≤∑ i∈marks R e,Vrow A c i := sum_nonneg (fun i _=>hVnn i)
  have hD0 : 0≤((dense A R e).card:ℤ) := by positivity
  have hp := pool_scalar (R.card:ℤ) ((n:ℤ)-(R.card:ℤ)) ((Cset c).card:ℤ)
    ((dense A R e).card:ℤ) (emass A c e) (loss A c) (Vrow A c e)
    (∑ i∈marks R e,Vrow A c i) (exsum A R c e)
    (((dense A R e).card:ℤ)+(∑ i∈marks R e,Vrow A c i)+Vrow A c e)
    ((G.card:ℤ)-((dense A R e).card:ℤ)-(∑ i∈marks R e,Vrow A c i)-Vrow A c e)
    P.fmin P.hmin (by have :=P.rmin; omega) ⟨hD0,hE0,hB0,hVnn e,hV,hS0⟩
    hbudget hcharge hV0 (by omega) (by omega)
  have heM : e∈(univ\R : Finset (ix n)) := by simp [P.exception]
  have hs := sum_erase_add (univ\R : Finset (ix n)) (Vrow A c) heM
  change (∑ i∈marks R e,Vrow A c i)+Vrow A c e=∑ i∈(univ\R : Finset (ix n)),Vrow A c i at hs
  change (G.card:ℤ)≥((dense A R e).card:ℤ)+_+_+_-_+_
  omega

public theorem dense_two_all (F T a b f N : ℤ)
    (hn : 0≤F ∧ 0≤T ∧ 0≤a ∧ 0≤b) (hf : F+T=f) (ho : a+b=N)
    (hN : 5≤N) (hm : (F+2*T+a+2*b)%3=1) (hnmod : (f+N)%3=0)
    (hF : F≤4) :
    0≤denseOne F a ∧ denseOne F a≤a ∧ 2≤F+denseOne F a ∧ F+denseOne F a≤4 ∧
    (denseTwo F a=0 ∨ denseTwo F a=2) ∧ (denseTwo F a=2 → a≤2) := by
  have hmod : (F+a)%3=2 := by omega
  unfold denseTwo denseOne
  omega

-- Choose actual balanced V columns and disjoint injective dense two
-- placements, reserving an optional U column in advance.
public theorem slots_all (A : ix n → ix n → ℤ) (R K : Finset (ix n)) (c : ix n → ℤ)
    (e : ix n) (m : ℕ) (P : Data A R c e m) (hK : K.card≤1) :
    let M := (univ : Finset (ix n))\R
    ∃ V : Finset (ix n), ∃ φ : ix n→ix n,
      V⊆good A c e\K ∧ (V.card:ℤ)=∑ i∈M,Vrow A c i ∧
      (∀ i∈D2 A c M,φ i∈good A c e\(V∪K) ∧ A i (φ i)=2) ∧
      Set.InjOn φ (↑(D2 A c M):Set (ix n)) ∧ D2 A c M⊆dense A R e := by
  classical
  dsimp
  let M := (univ : Finset (ix n))\R
  let D := D2 A c M
  let G := good A c e
  let v := ∑ i∈M,Vrow A c i
  have hpool := pool_card A R c e m P
  change (G.card:ℤ)≥((dense A R e).card:ℤ)+v+loss A c+(n:ℤ)-(R.card:ℤ)+2 at hpool
  obtain ⟨_,_,hB,_,hV,_,he⟩ := basic A R c e m P
  have hv : 0≤v := sum_nonneg (fun i _=>hV i)
  have hdsub : D⊆dense A R e := by
    intro i hi
    have him := (mem_filter.mp hi).1
    have hid := (mem_filter.mp hi).2
    have hp : i∈M ∧ rz A i=0 ∧ F A c i≤4 := by
      by_contra hn
      simp [db,hn] at hid
    have hne : i≠e := by intro h; subst i; omega
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,him⟩,hp.2.1⟩
  have hD : D.card≤(dense A R e).card := card_le_card hdsub
  have hD' : (D.card:ℤ)≤((dense A R e).card:ℤ) := by exact_mod_cast hD
  have hr := P.rmin
  have hcard_sub (X Y : Finset (ix n)) : (X.card:ℤ)-(Y.card:ℤ)≤((X\Y).card:ℤ) := by
    have hle := card_le_card (show X∩Y⊆Y from inter_subset_right)
    have hx := card_le_card (show X∩Y⊆X from inter_subset_left)
    rw [card_sdiff,inter_comm Y X,Nat.cast_sub hx]
    exact sub_le_sub_left (by exact_mod_cast hle) _
  have hK' : (K.card:ℤ)≤1 := by exact_mod_cast hK
  have hG := hcard_sub G K
  have hvle : v.toNat≤(G\K).card := by omega
  obtain ⟨V,hVsub,hVc⟩ := exists_subset_card_eq hvle
  have hVc' : (V.card:ℤ)=v := by rw [hVc,Int.toNat_of_nonneg hv]
  let L := G\(V∪K)
  have hL := hcard_sub G (V∪K)
  have hVK : ((V∪K).card:ℤ)≤(V.card:ℤ)+(K.card:ℤ) := by exact_mod_cast card_union_le V K
  have hL' : (L.card:ℤ)≥(D.card:ℤ)+2 := by dsimp [L]; omega
  let Q i := L.filter (fun j=>A i j=2)
  have hQ (i : ix n) (hi : i∈D) : D.card≤(Q i).card := by
    have him := (mem_filter.mp hi).1
    have hid := (mem_filter.mp hi).2
    have hp : i∈M ∧ rz A i=0 ∧ F A c i≤4 := by
      by_contra hn
      simp [db,hn] at hid
    have hdb : denseTwo (F A c i) (a A c i)=2 := by simpa [db,hp] using hid
    obtain ⟨hF,hT,ha,hb,hz,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c i P.residues P.status
    have hn' := P.nsize
    have hO := cardO c P.status
    have hC := cardC c
    have hm := P.margins.1 i
    rw [←hs] at hm
    have hN : 5≤((Oset c).card:ℤ) := by
      have hh := P.hmin
      have hf := P.fmin
      have hm3 := P.mmin
      omega
    have hd := dense_two_all (F A c i) (T A c i) (a A c i) (b A c i)
      ((Cset c).card:ℤ) ((Oset c).card:ℤ) ⟨hF,hT,ha,hb⟩ (by omega) (by omega) hN hm (by omega) hp.2.2
    have ha2 := hd.2.2.2.2.2 hdb
    have hLO : L⊆Oset c := fun j hj=>(mem_filter.mp (mem_sdiff.mp hj).1).1
    have hzero (j : ix n) : A i j≠0 := cnt_zero (A i) 0 hp.2.1 j
    have hsum : (∑ j∈L,I (A i j=1))+(∑ j∈L,I (A i j=2))=(L.card:ℤ) := by
      rw [←sum_add_distrib]
      have h := sum_congr (s₁:=L) rfl (fun j _=>show I (A i j=1)+I (A i j=2)=1 by
        have h := P.residues i j
        have hh : A i j=1 ∨ A i j=2 := by have :=hzero j; omega
        rcases hh with h|h <;> simp [I,h])
      simpa using h
    have haL : (∑ j∈L,I (A i j=1))≤a A c i := sum_le_sum_of_subset_of_nonneg hLO (fun j _ _=>(ind_bounds _).1)
    rw [count_filter L (fun j=>A i j=2)] at hsum
    change (∑ j∈L,I (A i j=1))+((Q i).card:ℤ)=(L.card:ℤ) at hsum
    omega
  obtain ⟨φ,hφ,hinj⟩ := greedy D Q e hQ
  exact ⟨V,φ,hVsub,hVc',fun i hi=>mem_filter.mp (hφ i hi),hinj,hdsub⟩

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.pool_card
#print axioms MyersonSupportExceptionalUniversal.slots_all
