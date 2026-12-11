module
public import SurplusPreData
namespace MyersonSupportSurplusColumns
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportLaminarRound MyersonSupportProjectedNetwork MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan MyersonSupportSurplusSlots MyersonSupportSurplusWeights MyersonSupportSurplusPreData
variable {n : ℕ}

@[expose] public def ac (A : ix n → ix n → ℤ) (M : Finset (ix n)) (j : ix n) := ∑ i∈M,I (A i j=1)
@[expose] public def bc (A : ix n → ix n → ℤ) (M : Finset (ix n)) (j : ix n) := ∑ i∈M,I (A i j=2)

public theorem column_counts (A : ix n → ix n → ℤ) (c : ix n → ℤ) (R M : Finset (ix n)) (j : ix n)
    (hM : M=univ\R) (hrep : ∀ i∈R,A i=word c) :
    cnt (fun i=>A i j) 1=ac A M j+(R.card:ℤ)*I (c j≠2) ∧
    cnt (fun i=>A i j) 2=bc A M j+(R.card:ℤ)*I (c j=2) ∧
    (∑ i∈M,I (A i j=0))=cz A j := by
  have he (k : ℤ) : (∑ i∈R,I (A i j=k))=(R.card:ℤ)*I (word c j=k) := by
    calc
      _ = ∑ i∈R,I (word c j=k) := sum_congr rfl (fun i hi=>by rw [hrep i hi])
      _ = _ := by simp
  have hs (k : ℤ) : (∑ i∈R,I (A i j=k))+(∑ i∈M,I (A i j=k))=cnt (fun i=>A i j) k := by rw [hM]; exact sum_add_sum_compl _ _
  have h1 := hs 1
  have h2 := hs 2
  have h0 := hs 0
  rw [he] at h1 h2 h0
  unfold ac bc
  change _ ∧ _ ∧ (∑ i∈M,I (A i j=0))=cnt (fun i=>A i j) 0
  by_cases hj:c j=2 <;> simp [word,hj,I] at h1 h2 h0 ⊢ <;> omega

public theorem col_local (h P t a b z q p p2 L v S : ℤ)
    (hh : 11≤h) (ha : 0≤a) (hb : 0≤b) (hz : 0≤z)
    (hp : 0≤p) (hL : 0≤L) (hv : 0≤v)
    (hbud : L+3*v≤S) (hS : S≤h-4)
    (hq : q=2*a+b+p-L)
    (ht : 3*t=2*h+2*a+b+4)
    (hP : 3*(P-t)=b+2*z+2) :
    q+(2*h+4-p)≤3*(t+v) ∧ t+v-q/3≤h ∧
    b+p2+2*z+2-(p2+3*v)≤3*(P-t-v) := by omega

public theorem col_C (h P t a b z q L S : ℤ)
    (hh : 11≤h) (ha : 0≤a) (hz : 0≤z)
    (hL : 0≤L) (hbud : L≤S) (hS : S≤h-3)
    (haS : a≤S)
    (hq : q=3*a+b-L)
    (ht : 3*t=h+2*a+b+4)
    (hP : 3*(P-2*t)=2*z-2*a-2) :
    q≤3*t ∧ t-q/3≤h ∧ 2*t-P≤a := by omega

public theorem block_scalar (h f P t Q : ℤ) (hf : 0≤f) (hh : 2*f+1≤h)
    (ht : 3*(P-t)=f+2) (hQ : Q≤f*(h+4)+2) :
    Q≤3*h*(P-t) := by nlinarith

public theorem fixed_columns (A L B : ix n → ix n → ℤ) (c : ix n → ℤ) (R M V : Finset (ix n)) (φ : ix n→ix n)
    (m : ℕ) (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m)
    (ha : Residues A) (hc : ∀ j,c j=0 ∨ c j=2) (hm : Margins A 1)
    (hM : M=univ\R) (hrep : ∀ i∈R,A i=word c)
    (S : ℤ) (hS : S=∑ i∈M,excess A c i)
    (hSb : S≤(R.card:ℤ)-2*((Cset c).card:ℤ)-3)
    (hh : 11≤(R.card:ℤ)) (hf7 : 7≤((Cset c).card:ℤ)) (hhf : 2*((Cset c).card:ℤ)+1≤(R.card:ℤ))
    (hEx : ∀ i∈M,0≤excess A c i ∧ (rz A i=0 → 1≤excess A c i))
    (hV : V⊆Oset c) (hVcard : (V.card:ℤ)=∑ i∈M,vr A c M i)
    (hφ : ∀ i∈D2 A c M,φ i∈Oset c\V ∧ A i (φ i)=2)
    (hbudget : (∑ i∈M,tr A c M i)+3*(∑ i∈M,vr A c M i)+(∑ i∈M,db A c M i)≤S)
    (hdb : ∀ i,db A c M i=0 ∨ db A c M i=2)
    (hL : ∀ i j,0≤L i j ∧ L i j≤tc A c i j) (hsL : ∀ i,(∑ j,L i j)=tr A c M i)
    (hB : ∀ i j,0≤B i j ∧ B i j≤oc A c i j) (hsB : ∀ i,(∑ j,B i j)=od A c M i) :
    let G := fixed A L B c M φ
    let P : ℕ := 2*m+2
    let Q : ℕ := 2*m-2
    let vc (j : ix n) := I (j∈V)
    (∀ j∈Oset c,word c j=1 ∧ cr G j+H0 A B c M φ (R.card:ℤ) j≤3*(target (fun i=>A i j) P Q+vc j) ∧
      target (fun i=>A i j) P Q+vc j-cr G j/3≤(R.card:ℤ) ∧
      cc (col A) G j true+2*cz A j+2-loss A c M V φ j≤3*((P:ℤ)-target (fun i=>A i j) P Q-vc j)) ∧
    (∀ j∉Oset c,word c j=2 ∧ cr G j≤3*(target (fun i=>A i j) P Q+vc j) ∧
      target (fun i=>A i j) P Q+vc j-cr G j/3≤(R.card:ℤ) ∧
      2*target (fun i=>A i j) P Q+2*vc j-(P:ℤ)≤cc (col A) G j false/3) ∧
    (∑ j,if word c j=2 then target (fun i=>A i j) P Q+vc j else 0)-bb (grp (word c)) G true/3≤
       (R.card:ℤ)*((P:ℤ)-target (word c) P Q) := by
  classical
  dsimp
  let G := fixed A L B c M φ
  let P : ℕ := 2*m+2
  let Q : ℕ := 2*m-2
  let h : ℤ := R.card
  let f : ℤ := (Cset c).card
  let tcj (j : ix n) := target (fun i=>A i j) P Q
  let lc (j : ix n) := ∑ i,L i j
  have hP : (P:ℤ)=2*(m:ℤ)+2 := by simp [P]
  have hS' : S≤h-4 := by
    change S≤(R.card:ℤ)-4
    omega
  have htbn (i j : ix n) : 0≤tb A c M φ i j := by unfold tb; have :=ind_bounds (i∈D2 A c M ∧ φ i=j); omega
  have htbsupp (i j : ix n) (h : tb A c M φ i j≠0) : i∈M ∧ j∈Oset c ∧ A i j=2 := by
    have hh : i∈D2 A c M ∧ φ i=j := by by_contra hn; simp [tb,I,hn] at h
    obtain ⟨hi,hj⟩ := hh
    have he := hφ i hi
    rw [hj] at he
    exact ⟨(mem_filter.mp hi).1,(mem_sdiff.mp he.1).1,he.2⟩
  have hL0 (i j : ix n) (hi : i∉M) : L i j=0 := zero_weight (L i) (fun j=>(hL i j).1) (by rw [hsL]; simp [tr,hi]) j
  have hB0 (i j : ix n) (hi : i∉M) : B i j=0 := zero_weight (B i) (fun j=>(hB i j).1) (by rw [hsB]; simp [od,hi]) j
  have hG0 (i j : ix n) (hi : i∉M) : G i j=0 := by
    have ht : tb A c M φ i j=0 := by by_contra hn; exact hi (htbsupp i j hn).1
    simp [G,fixed,hi,hL0 i j hi,hB0 i j hi,ht]
  have hLnn (j : ix n) : 0≤lc j := sum_nonneg (fun i _=>(hL i j).1)
  have hpsum (j : ix n) : 0≤p A B c M φ j := by
    unfold p p2
    exact add_nonneg (sum_nonneg (fun i _=>(hB i j).1)) (sum_nonneg (fun i _=>htbn i j))
  have hlall : (∑ j,lc j)=∑ i∈M,tr A c M i := by
    unfold lc
    rw [sum_comm]
    simp_rw [hsL]
    symm
    apply sum_subset (subset_univ M)
    intro i _ hi
    simp [tr,hi]
  have hdb0 := sum_nonneg (s:=M) (fun i _=>show 0≤db A c M i by rcases hdb i with e|e <;> omega)
  have hbud (j : ix n) : lc j+3*I (j∈V)≤S := by
    have hl := single_le_sum (fun j _=>hLnn j) (mem_univ j)
    have hv : I (j∈V)≤(V.card:ℤ) := by
      by_cases hj:j∈V
      · have hvp : 0<V.card := card_pos.mpr ⟨j,hj⟩
        rw [show I (j∈V)=1 by simp [I,hj]]
        exact_mod_cast hvp
      · simp [I,hj]
    omega
  have htcount (j : ix n) := column_counts A c R M j hM hrep
  have hmass (j : ix n) : (∑ i∈M,mass (A i j))=2*ac A M j+bc A M j := by
    unfold ac bc
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases hh with e|e|e <;> simp [mass,I,e]
  have hGsum (j : ix n) : cr G j=2*ac A M j+bc A M j+I (c j=2)*ac A M j+p A B c M φ j-lc j := by
    have hbase : (∑ i,if i∈M then mass (A i j)+I (j∈Cset c ∧ A i j=1) else 0)=2*ac A M j+bc A M j+I (c j=2)*ac A M j := by
      rw [←sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_add_distrib,hmass]
      have he (i : ix n) : I (j∈Cset c ∧ A i j=1)=I (c j=2)*I (A i j=1) := by
        by_cases hj:c j=2 <;> by_cases hi:A i j=1 <;> simp [I,Cset,hj,hi]
      simp_rw [he,←mul_sum]
      rfl
    simp [G,fixed,cr,p,p2,lc,sum_sub_distrib,sum_add_distrib,hbase]
    ring
  have hCboost (j : ix n) (hj:c j=2) : p A B c M φ j=0 := by
    unfold p
    have hBj (i : ix n) : B i j=0 := by have he:=hB i j; simp [oc,Oset,hj,I] at he; omega
    have hp2 := p2_zero A c M φ j (fun i hi he=>by have hh:=(mem_sdiff.mp (hφ i hi).1).1; rw [he] at hh; simp [Oset,hj] at hh)
    simp [hBj,hp2]
  have hone (j : ix n) (hj:c j=2) : cc (col A) G j false=3*ac A M j := by
    have he (i : ix n) : (if col A i j=false then G i j else 0)=if i∈M then 3*I (A i j=1) else 0 := by
      by_cases hi:i∈M
      · have hL' := hL i j
        have hB' := hB i j
        have ht : tb A c M φ i j=0 := by by_contra hn; have he:=(htbsupp i j hn).2.1; simp [Oset,hj] at he
        have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
        rcases hh with e|e|e <;> simp [G,fixed,hi,e,hj,tc,oc,Oset,Cset,mass,I,col,ht] at hL' hB' ⊢ <;> omega
      · simp [hi,hG0 i j hi]
    unfold cc
    simp_rw [he]
    rw [←sum_filter]
    simp [ac,mul_sum]
  have htwo (j : ix n) (hj:c j=0) : cc (col A) G j true≤bc A M j+p2 A c M φ j := by
    have he (i : ix n) : (if col A i j=true then G i j else 0)≤(if i∈M then I (A i j=2) else 0)+tb A c M φ i j := by
      have hB' := hB i j
      have hL' := hL i j
      have ht := htbn i j
      by_cases hi:i∈M <;> by_cases ha2:A i j=2
      · simp [G,fixed,hi,ha2,hj,oc,I,col,mass] at hB' ⊢; omega
      · simp [col,ha2,I,hi]; omega
      · simp [hG0 i j hi,hi]; omega
      · simp [col,ha2,I,hi]; omega
    have hs := sum_le_sum (s:=univ) (fun i _=>he i)
    rw [sum_add_distrib] at hs
    have he' : (∑ i,if i∈M then I (A i j=2) else 0)=bc A M j := by rw [←sum_filter]; simp [bc]
    rw [he'] at hs
    exact hs
  have haS (j : ix n) (hj:c j=2) : ac A M j≤S := by
    rw [hS]
    apply sum_le_sum
    intro i hi
    have he := hEx i hi
    by_cases hij:A i j=1
    · have hF : 1≤F A c i := by
        have hjC : j∈Cset c := by simp [Cset,hj]
        have hs := single_le_sum (f:=fun k=>I (A i k=1)) (fun k _=>(ind_bounds _).1) hjC
        have he : I (A i j=1)=1 := by simp [I,hij]
        rw [he] at hs
        exact hs
      by_cases hz:rz A i=0
      · simpa [I,hij] using he.2 hz
      · have hr := row_counts A c i ha hc
        have hw := (k_w (rz A i) hr.2.2.2.2.1).2.2.2.2 (by omega)
        rw [show excess A c i=charge (F A c i) (T A c i) (b A c i) (rz A i)-1 by simp [excess,defect_eq A c i ha hc]]
        unfold charge
        simp [I,hij]
        omega
    · simpa [I,hij] using he.1
  have hline (j : ix n) := line_counts (fun i=>A i j) m hn (by omega) (fun i=>ha i j) (hm.2 j)
  have hcolO (j : ix n) (hj:j∈Oset c) :
      word c j=1 ∧ cr G j+H0 A B c M φ h j≤3*(tcj j+I (j∈V)) ∧
      tcj j+I (j∈V)-cr G j/3≤h ∧
      cc (col A) G j true+2*cz A j+2-loss A c M V φ j≤3*((P:ℤ)-tcj j-I (j∈V)) := by
    have hj0 := (mem_filter.mp hj).2
    have hc' := htcount j
    simp [I,hj0] at hc'
    have hq := hGsum j
    simp [I,hj0] at hq
    have ht := hline j
    dsimp at ht
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*tcj j=_ ∧ 3*((P:ℤ)-tcj j)=_ at ht
    have hz : cnt (fun i=>A i j) 0=cz A j := rfl
    have hres := col_local h (P:ℤ) (tcj j) (ac A M j) (bc A M j) (cz A j) (cr G j) (p A B c M φ j) (p2 A c M φ j) (lc j) (I (j∈V)) S
      hh (sum_nonneg (fun i _=>(ind_bounds _).1)) (sum_nonneg (fun i _=>(ind_bounds _).1)) (cnt_nn _ 0) (hpsum j) (hLnn j) (ind_bounds _).1
      (hbud j) hS' (by omega) (by omega) (by omega)
    have htw := htwo j hj0
    exact ⟨by simp [word,hj0],hres.1,hres.2.1,by unfold loss; omega⟩
  have hcolC (j : ix n) (hj:j∉Oset c) :
      word c j=2 ∧ cr G j≤3*(tcj j+I (j∈V)) ∧ tcj j+I (j∈V)-cr G j/3≤h ∧
      2*tcj j+2*I (j∈V)-(P:ℤ)≤cc (col A) G j false/3 := by
    have hj2 : c j=2 := by
      rcases hc j with e|e
      · exact False.elim (hj (by simp [Oset,e]))
      · exact e
    have hv0 : I (j∈V)=0 := by simp [I,show j∉V from fun hi=>hj (hV hi)]
    have hc' := htcount j
    simp [I,hj2] at hc'
    have hq := hGsum j
    rw [hCboost j hj2] at hq
    simp [I,hj2] at hq
    have ht := hline j
    dsimp at ht
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*tcj j=_ ∧ 3*((P:ℤ)-tcj j)=_ at ht
    have hz : cnt (fun i=>A i j) 0=cz A j := rfl
    have hres := col_C h (P:ℤ) (tcj j) (ac A M j) (bc A M j) (cz A j) (cr G j) (lc j) S
      hh (sum_nonneg (fun i _=>(ind_bounds _).1)) (cnt_nn _ 0) (hLnn j) (by have :=hbud j; have :=ind_bounds (j∈V); omega) (by omega) (haS j hj2) (by omega) (by omega) (by omega)
    have ho := hone j hj2
    rw [hv0]
    exact ⟨by simp [word,hj2],by omega,by omega,by omega⟩
  refine ⟨hcolO,hcolC,?_⟩
  have htrF (i : ix n) (hi:i∈M) : tr A c M i≤F A c i := by
    have hnF : 0≤F A c i := sum_nonneg (fun _ _=>(ind_bounds _).1)
    simp [tr,hi,trimCap]; omega
  have hlC : (∑ j∈Cset c,lc j)≤∑ j∈Cset c,ac A M j := by
    have hle := sum_le_sum_of_subset_of_nonneg (subset_univ (Cset c)) (fun j _ _=>hLnn j)
    rw [hlall] at hle
    have hs := sum_le_sum (s:=M) htrF
    have he : (∑ j∈Cset c,ac A M j)=∑ i∈M,F A c i := by unfold ac F; rw [sum_comm]
    omega
  have hcolident (j : ix n) (hj:j∈Cset c) : 3*tcj j-cr G j=h+4-ac A M j+lc j := by
    have hj2 := (mem_filter.mp hj).2
    have ht := hline j
    dsimp at ht
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*tcj j=_ ∧ _ at ht
    have hc' := htcount j
    simp [I,hj2] at hc'
    have hq := hGsum j
    rw [hCboost j hj2] at hq
    simp [I,hj2] at hq
    omega
  have hsum := sum_congr (s₁:=Cset c) rfl hcolident
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hsum
  have hbound : 3*(∑ j∈Cset c,tcj j)-(∑ j∈Cset c,cr G j)≤f*(h+4) := by
    dsimp [f]
    linarith only [hsum,hlC]
  have hwrep : ∀ j,word c j=1 ∨ word c j=2 := by intro j; by_cases h:c j=2 <;> simp [word,h]
  have hwordcnt : cnt (word c) 2=f ∧ cnt (word c) 0=0 := by
    constructor
    · calc
        cnt (word c) 2 = cnt c 2 := by
          unfold cnt
          apply sum_congr rfl
          intro j _
          by_cases hj:c j=2 <;> simp [I,word,hj]
        _ = f := (cardC c).symm
    · unfold cnt
      apply sum_eq_zero
      intro j _
      rcases hwrep j with e|e <;> simp [e,I]
  have hwordm : (∑ j,word c j)%3=1 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<R.card by omega)
    simpa [hrep i hi] using hm.1 i
  have hwordline := line_counts (word c) m hn (by omega) (fun j=>by rcases hwrep j with e|e <;> omega) hwordm
  dsimp at hwordline
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 3*((P:ℤ)-target (word c) P Q)=_ at hwordline
  have hwordP : 3*((P:ℤ)-target (word c) P Q)=f+2 := by omega
  have htC : (∑ j,if word c j=2 then tcj j+I (j∈V) else 0)=∑ j∈Cset c,tcj j := by
    have he (j : ix n) : (if word c j=2 then tcj j+I (j∈V) else 0)=if j∈Cset c then tcj j else 0 := by
      by_cases hj:c j=2
      · have hv : j∉V := by intro h; have :=hV h; simp [Oset,hj] at this
        simp [word,hj,I,hv,Cset]
      · simp [word,hj,Cset]
    simp_rw [he]
    rw [←sum_filter]
    simp
  have hbC : bb (grp (word c)) G true=∑ j∈Cset c,cr G j := by
    unfold bb
    -- bb is the sum of column totals on the selected group
    simp [grp,word,Cset,cr,sum_filter]
  change (∑ j,if word c j=2 then tcj j+I (j∈V) else 0)-bb (grp (word c)) G true/3≤h*((P:ℤ)-target (word c) P Q)
  rw [htC,hbC]
  have hQ : 3*((∑ j∈Cset c,tcj j)-(∑ j∈Cset c,cr G j)/3)≤f*(h+4)+2 := by omega
  have hfinal := block_scalar h f (P:ℤ) (target (word c) P Q) _ (by positivity) hhf hwordP hQ
  linarith

end MyersonSupportSurplusColumns
#print axioms MyersonSupportSurplusColumns.column_counts
#print axioms MyersonSupportSurplusColumns.col_local
#print axioms MyersonSupportSurplusColumns.col_C
#print axioms MyersonSupportSurplusColumns.block_scalar
#print axioms MyersonSupportSurplusColumns.fixed_columns
