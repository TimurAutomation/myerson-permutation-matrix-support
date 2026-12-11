module
public import SurplusAdmission
namespace MyersonSupportSurplusSlots
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusRowPlan MyersonSupportSurplusAdmission
variable {n : ℕ}

@[expose] public def vr (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (i : ix n) : ℤ :=
  if i∈M then repair (F A c i) (T A c i) (a A c i) (b A c i) else 0
@[expose] public def tr (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (i : ix n) : ℤ :=
  if i∈M then trimCap (F A c i) (T A c i) (a A c i) (b A c i) else 0
@[expose] public def db (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (i : ix n) : ℤ :=
  if i∈M ∧ rz A i=0 ∧ F A c i≤4 then denseTwo (F A c i) (a A c i) else 0
@[expose] public def D2 (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) :=
  M.filter (fun i=>db A c M i=2)
@[expose] public def dense (A : ix n → ix n → ℤ) (M : Finset (ix n)) :=
  M.filter (fun i=>rz A i=0)

public theorem greedy {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (B : α→Finset β) (default : β)
    (hB : ∀ i∈S,S.card≤(B i).card) :
    ∃ φ : α→β,(∀ i∈S,φ i∈B i) ∧ Set.InjOn φ (↑S : Set α) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _=>default,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨φ,hφ,hinj⟩ := ih (fun k hk=>by have := hB k (mem_insert_of_mem hk); rw [card_insert_of_notMem hi] at this; omega)
    have hbig := hB i (mem_insert_self i S)
    rw [card_insert_of_notMem hi] at hbig
    have hsmall : (S.image φ).card≤S.card := card_image_le
    obtain ⟨j,hj,hjfree⟩ : ∃ j∈B i,j∉S.image φ := by
      by_contra! h
      have hh := card_le_card h
      omega
    let ψ k := if k=i then j else φ k
    refine ⟨ψ,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with e|e
      · subst k; simp [ψ,hj]
      · have hk' : k≠i := fun h=>hi (h ▸ e)
        simp [ψ,hk',hφ k e]
    · intro a ha b hb hab
      have ha' : a∈insert i S := ha
      have hb' : b∈insert i S := hb
      rcases mem_insert.mp ha' with ea|ea <;> rcases mem_insert.mp hb' with eb|eb
      · exact ea.trans eb.symm
      · subst a
        have hn : b≠i := fun h=>hi (h ▸ eb)
        simp [ψ,hn] at hab
        exact False.elim (hjfree (mem_image.mpr ⟨b,eb,hab.symm⟩))
      · subst b
        have hn : a≠i := fun h=>hi (h ▸ ea)
        simp [ψ,hn] at hab
        exact False.elim (hjfree (mem_image.mpr ⟨a,ea,hab⟩))
      · have ha0 : a≠i := fun h=>hi (h ▸ ea)
        have hb0 : b≠i := fun h=>hi (h ▸ eb)
        exact hinj ea eb (by simpa [ψ,ha0,hb0] using hab)

public theorem count_filter {α : Type*} [DecidableEq α] (S : Finset α) (p : α→Prop) [DecidablePred p] :
    (∑ i∈S,I (p i))=((S.filter p).card:ℤ) := by
  unfold I
  rw [←sum_filter]
  simp

public theorem point_budget (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (i : ix n)
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2) (hm : Margins A 1)
    (hnmod : (n:ℤ)%3=0) (hf : 7≤((Cset c).card:ℤ)) (ho : 5≤((Oset c).card:ℤ))
    (hmark : i∈M) (he : 0≤excess A c i) :
    0≤tr A c M i ∧ 0≤vr A c M i ∧
    tr A c M i+3*vr A c M i+db A c M i≤excess A c i ∧
    (db A c M i=0 ∨ db A c M i=2) ∧
    (db A c M i=2 → rz A i=0 ∧ a A c i≤2) := by
  obtain ⟨hF,hT,ha',hb,hz,hfc,hoc,h1,h2,hct,hsumr⟩ := row_counts A c i ha hc
  have hC := cardC c
  have hO := cardO c hc
  have hsum : (F A c i+2*T A c i+a A c i+2*b A c i)%3=1 := by rw [hsumr]; exact hm.1 i
  have hN : (((Cset c).card:ℤ)+((Oset c).card:ℤ))%3=0 := by omega
  have hr := repair_exact (F A c i) (T A c i) (a A c i) (b A c i) (rz A i)
    ((Cset c).card:ℤ) ((Oset c).card:ℤ) ⟨hF,hT,ha',hb,hz⟩ hfc hoc (by omega) hN hsum
  rw [show excess A c i=charge (F A c i) (T A c i) (b A c i) (rz A i)-1 by simp [excess,defect_eq A c i ha hc]] at he ⊢
  simp only [tr,vr,hmark,ite_true]
  have hw := (k_w (rz A i) hz).2.2.1
  have hch : F A c i≤charge (F A c i) (T A c i) (b A c i) (rz A i) := by unfold charge; omega
  by_cases hd:rz A i=0 ∧ F A c i≤4
  · have hh := dense_plan (F A c i) (T A c i) (a A c i) (b A c i)
      ((Cset c).card:ℤ) ((Oset c).card:ℤ) ⟨hF,hT,ha',hb⟩ (by omega) hf (by omega) ho hsum hN hd.2
    have hdb : db A c M i=denseTwo (F A c i) (a A c i) := by simp [db,hmark,hd]
    rw [hdb]
    have htr := hr.2.2.2.1
    have h2 := hh.2.2.2.2.1
    refine ⟨hr.1,hr.2.2.1,?_,h2,?_⟩
    · rcases h2 with e|e
      · omega
      · have hcharge := (hh.2.2.2.2.2 e).2.2
        rw [hd.1]
        omega
    · intro he
      exact ⟨hd.1,(hh.2.2.2.2.2 he).1⟩
  · have hdb : db A c M i=0 := by simp [db,hmark,hd]
    rw [hdb]
    have htr := hr.2.2.2.1
    exact ⟨hr.1,hr.2.2.1,by omega,Or.inl rfl,by omega⟩

public theorem slots (A : ix n → ix n → ℤ) (c : ix n → ℤ) (M : Finset (ix n)) (W : ix n)
    (h f r S : ℤ) (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2) (hm : Margins A 1)
    (hnmod : (n:ℤ)%3=0)
    (hf : f=((Cset c).card:ℤ)) (ho : ((Oset c).card:ℤ)=h+r-f)
    (hh : 2*f+10≤h) (hf7 : 7≤f) (hr : r=(M.card:ℤ)) (hr2 : 2≤r)
    (hS : S=∑ i∈M,excess A c i) (hSb : S≤h-2*f-3)
    (hEx : ∀ i∈M,0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i))
    (hW : W∈M) (hWs : rz A W>0 ∧ a A c W+b A c W≤f-7) :
    ∃ (V : Finset (ix n)) (φ : ix n→ix n),
      V⊆Oset c ∧ (∀ j∈V,A W j=0) ∧ (V.card:ℤ)=∑ i∈M,vr A c M i ∧
      (∀ i∈D2 A c M,φ i∈Oset c\V ∧ A i (φ i)=2) ∧
      Set.InjOn φ (↑(D2 A c M) : Set (ix n)) ∧
      (∑ i∈M,tr A c M i)+3*(∑ i∈M,vr A c M i)+(∑ i∈M,db A c M i)≤S := by
  classical
  let O := Oset c
  let Z := O.filter (fun j=>A W j=0)
  let D := D2 A c M
  have hp (i : ix n) (hi : i∈M) := point_budget A c M i ha hc hm hnmod (by omega) (by omega) hi (hEx i hi).1
  have hsum := sum_le_sum (s:=M) (fun i hi=>(hp i hi).2.2.1)
  simp only [sum_add_distrib,←mul_sum] at hsum
  rw [←hS] at hsum
  have htr0 := sum_nonneg (s:=M) (fun i hi=>(hp i hi).1)
  have hv0 := sum_nonneg (s:=M) (fun i hi=>(hp i hi).2.1)
  have hdb0 := sum_nonneg (s:=M) (fun i hi=>show 0≤db A c M i by rcases (hp i hi).2.2.2.1 with e|e <;> omega)
  let K := ∑ i∈M,vr A c M i
  have hK0 : 0≤K := hv0
  have hK : 3*K≤S := by dsimp [K]; omega
  have hZ : (Z.card:ℤ)=(O.card:ℤ)-(a A c W+b A c W) := by
    have he (j : ix n) : I (A W j=0)+I (A W j=1)+I (A W j=2)=1 := by
      have hh : A W j=0 ∨ A W j=1 ∨ A W j=2 := by have :=ha W j; omega
      rcases hh with e|e|e <;> simp [I,e]
    have hsum' := sum_congr (s₁:=O) rfl (fun j _=>he j)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hsum'
    rw [count_filter] at hsum'
    change (Z.card:ℤ)+a A c W+b A c W=(O.card:ℤ) at hsum'
    omega
  have hKZ : K.toNat≤Z.card := by
    have he : (K.toNat:ℤ)=K := Int.toNat_of_nonneg hK0
    change (Z.card:ℤ)=(O.card:ℤ)-(a A c W+b A c W) at hZ
    change (O.card:ℤ)=h+r-f at ho
    omega
  obtain ⟨V,hV,hVK⟩ := exists_subset_card_eq hKZ
  have hVcard : (V.card:ℤ)=K := by rw [hVK,Int.toNat_of_nonneg hK0]
  have hVO : V⊆O := hV.trans (filter_subset _ _)
  let B i := (O\V).filter (fun j=>A i j=2)
  have hB (i : ix n) (hi : i∈D) : D.card≤(B i).card := by
    have him := (mem_filter.mp hi).1
    have hid := (mem_filter.mp hi).2
    have ⟨hz,ha2⟩ := (hp i him).2.2.2.2 hid
    have hzero (j : ix n) : A i j≠0 := cnt_zero (A i) 0 hz j
    have htw : (∑ j∈O,I (A i j=2))=(O.card:ℤ)-a A c i := by
      have he (j : ix n) : I (A i j=1)+I (A i j=2)=1 := by
        have hh : A i j=1 ∨ A i j=2 := by have :=ha i j; have :=hzero j; omega
        rcases hh with e|e <;> simp [I,e]
      have hsum' := sum_congr (s₁:=O) rfl (fun j _=>he j)
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hsum'
      change a A c i+(∑ j∈O,I (A i j=2))=(O.card:ℤ) at hsum'
      omega
    have hsplit : (∑ j∈O\V,I (A i j=2))+(∑ j∈V,I (A i j=2))=∑ j∈O,I (A i j=2) := sum_sdiff hVO
    rw [count_filter] at hsplit
    have hVle : (∑ j∈V,I (A i j=2))≤(V.card:ℤ) := by simpa using sum_le_sum (s:=V) (fun j _=>(ind_bounds (A i j=2)).2)
    have hDle := card_le_card (filter_subset _ _ : D⊆M)
    change (B i).card≥D.card
    change ((B i).card:ℤ)+(∑ j∈V,I (A i j=2))=∑ j∈O,I (A i j=2) at hsplit
    change D.card≤M.card at hDle
    change (O.card:ℤ)=h+r-f at ho
    omega
  obtain ⟨φ,hφ,hinj⟩ := greedy D B W hB
  refine ⟨V,φ,hVO,fun j hj=>(mem_filter.mp (hV hj)).2,hVcard,?_,hinj,hsum⟩
  intro i hi
  exact mem_filter.mp (hφ i hi)

end MyersonSupportSurplusSlots
#print axioms MyersonSupportSurplusSlots.point_budget
#print axioms MyersonSupportSurplusSlots.slots
