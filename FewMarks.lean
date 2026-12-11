module
public import FewMarksRows
public import FewMarksSingleton
namespace MyersonSupportFewMarks
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportLaminarRound MyersonSupportProjectedNetwork MyersonSupportRoundedCertificate MyersonSupportZeroCGeometry
variable {n : ℕ}

theorem outside_all (m h r a b z t k v : ℤ)
    (hm3 : 3≤m) (hn : 3*m=h+r) (hh : r=3 ∨ r=2)
    (hc : 0≤a ∧ 0≤b ∧ 0≤z)
    (hs : a+b+z=r) (hm : (h+a+2*b)%3=1)
    (ht : 3*t=2*h+2*a+b+4)
    (hk : 2*a+b≤k ∧ k≤3*(a+b)) (hv : v≤3*b) :
    (k+2)/3+I (2≤z)≤t ∧ t-k/3≤h ∧
      (v+2)/3+2*I (2≤z)≤2*m+2-t := by
  have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  have hb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
  rcases hh with hh|hh <;> rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;>
    subst r <;> subst a <;> subst b <;>
    by_cases hz : 2≤z <;> simp only [I,hz,ite_true,ite_false] <;> omega

theorem inside_all (m h r a b z t : ℤ)
    (hm3 : 3≤m) (hn : 3*m=h+r) (hh : r=3 ∨ r=2)
    (hc : 0≤a ∧ 0≤b ∧ 0≤z)
    (hs : a+b+z=r) (hm : (2*h+a+2*b)%3=1)
    (ht : 3*t=h+2*a+b+4) :
    (3*(a+b)+2)/3+I (r=3 ∧ a+2*b=1)≤t ∧ t-(3*(a+b))/3≤h ∧
    2*t+I (r=3 ∧ a+2*b=1)-(2*m+2)≤(3*a)/3 ∧ t-(a+b)≤h := by
  have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  have hb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
  rcases hh with hh|hh <;> rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;>
    subst r <;> subst a <;> subst b <;> norm_num [I] <;> omega

public theorem few_marks (A : ix n → ix n → ℤ) (R : Finset (ix n)) (j0 : ix n) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m)
    (ha : Residues A) (hm : Margins A 1)
    (hh : (R.card:ℤ)=(n:ℤ)-3 ∨ (R.card:ℤ)=(n:ℤ)-2)
    (hrep : ∀ i∈R,∀ j,A i j=if j=j0 then 2 else 1)
    : Within A (4*m) := by
  classical
  let P : ℕ := 2*m+2
  let Q : ℕ := 2*m-2
  have hPQ : (P:ℤ)-(Q:ℤ)=4 := by
    dsimp [P,Q]
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    omega
  have hP : (P:ℤ)=2*(m:ℤ)+2 := by simp [P]
  have hPQmod : ((P:ℤ)-(Q:ℤ))%3=1 := by omega
  have hn9 : 9≤(n:ℤ) := by omega
  let M := (univ : Finset (ix n))\R
  let O := (univ : Finset (ix n)).erase j0
  let h : ℤ := R.card
  let r : ℤ := (n:ℤ)-h
  let a j := count A M j 1
  let b j := count A M j 2
  let z j := count A M j 0
  let v (j : ix n) : ℤ := if j=j0 then 2 else 1
  let res (j : ix n) : ℤ := if j=j0 then I (r=3 ∧ a j0+2*b j0=1) else I (2≤z j)
  have hh' : r=3 ∨ r=2 := by dsimp [r,h]; omega
  have hM : (M.card:ℤ)=r := by
    unfold M r h
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
  have hO : (O.card:ℤ)=(n:ℤ)-1 := by
    unfold O
    rw [card_erase_of_mem (mem_univ j0),card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1≤n)]
    norm_num
  have hOmem (j : ix n) : j∈O ↔ j≠j0 := by simp [O]
  have hMmem (i : ix n) : i∈M ↔ i∉R := by simp [M]
  have hcounts (j : ix n) : 0≤a j ∧ 0≤b j ∧ 0≤z j ∧ a j+b j+z j=r := by
    have hh := count_sum A M j ha
    exact ⟨count_nn A M j 1,count_nn A M j 2,count_nn A M j 0,by dsimp [a,b,z]; omega⟩
  have hmarked (j : ix n) : (∑ i∈M,A i j)=a j+2*b j := by
    unfold a b count
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases hv with e|e|e <;> simp [e,I]
  have hsumcol (j : ix n) : (∑ i,A i j)=h*v j+a j+2*b j := by
    have hs := sum_add_sum_compl R (fun i=>A i j)
    change (∑ i∈R,A i j)+(∑ i∈M,A i j)=∑ i,A i j at hs
    have he : (∑ i∈R,A i j)=h*v j := by
      calc
        _ = ∑ _i∈R,v j := sum_congr rfl (fun i hi=>hrep i hi j)
        _ = _ := by simp [h,nsmul_eq_mul]
    rw [he,hmarked] at hs
    omega
  have hmod (j : ix n) (hj : j≠j0) : (h+a j+2*b j)%3=1 := by
    have he := hm.2 j
    rw [hsumcol] at he
    simpa [v,hj] using he
  have hCmod : (2*h+a j0+2*b j0)%3=1 := by
    have he := hm.2 j0
    rw [hsumcol] at he
    simpa [v,mul_comm h 2] using he
  have hmasscol (j : ix n) : (∑ i,mass (A i j))=h*mass (v j)+2*a j+b j := by
    have hs := sum_add_sum_compl R (fun i=>mass (A i j))
    change (∑ i∈R,mass (A i j))+(∑ i∈M,mass (A i j))=∑ i,mass (A i j) at hs
    have he : (∑ i∈R,mass (A i j))=h*mass (v j) := by
      calc
        _ = ∑ _i∈R,mass (v j) := sum_congr rfl (fun i hi=>by rw [hrep i hi j])
        _ = _ := by simp [h,nsmul_eq_mul]
    have hmass : (∑ i∈M,mass (A i j))=2*a j+b j := by
      unfold a b count
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
      rcases hv with e|e|e <;> simp [e,I,mass]
    rw [he,hmass] at hs
    omega
  have htcol (j : ix n) : 3*target (fun i=>A i j) P Q=h*mass (v j)+2*a j+b j+4 := by
    have he := target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hPQmod.symm)
    rw [hmasscol] at he
    rw [add_sub_assoc,hPQ] at he
    omega
  have htn (j : ix n) : 0≤res j := by unfold res; split <;> exact (ind_bounds _).1
  obtain ⟨F,hF0,hFbounds,hFC,hrows⟩ := weights_all A R j0 m hn hm3 ha hm
  have hcell (i j : ix n) : 0≤F i j ∧ F i j≤3 ∧ (A i j=0 → F i j=0) := by
    by_cases hi : i∈R
    · simp [hF0 i hi j]
    · have he := hFbounds i hi j
      have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
      rcases hh with e|e|e <;> simp [e,mass] at he ⊢ <;> omega
  have hsumF (j : ix n) : cr F j=∑ i∈M,F i j := by
    unfold cr
    symm
    apply sum_subset (subset_univ M)
    intro i _ hi
    exact hF0 i (by simpa [M] using hi) j
  have hcolbounds (j : ix n) : 2*a j+b j≤cr F j ∧ cr F j≤3*(a j+b j) := by
    rw [hsumF]
    have hlow : (∑ i∈M,mass (A i j))=2*a j+b j := by
      unfold a b count
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
      rcases hv with e|e|e <;> simp [e,I,mass]
    have hhigh : (∑ i∈M,3*I (A i j≠0))=3*(a j+b j) := by
      unfold a b count
      rw [←sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro i _
      have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
      rcases hv with e|e|e <;> simp [e,I]
    constructor
    · rw [←hlow]
      exact sum_le_sum (fun i hi=>(hFbounds i ((hMmem i).mp hi) j).1)
    · rw [←hhigh]
      apply sum_le_sum
      intro i hi
      have he := hcell i j
      by_cases h0:A i j=0 <;> simp [I,h0,he.2.2] <;> omega
  have htwo (j : ix n) : cc (col A) F j true≤3*b j := by
    unfold cc b count
    rw [mul_sum]
    have he : (∑ i,if col A i j=true then F i j else 0)=∑ i∈M,if col A i j=true then F i j else 0 := by
      symm
      apply sum_subset (subset_univ M)
      intro i _ hi
      simp [hF0 i (by simpa [M] using hi) j]
    rw [he]
    apply sum_le_sum
    intro i hi
    have he := hcell i j
    by_cases h2 : A i j=2 <;> simp [col,I,h2] <;> omega
  have hFCsum : cr F j0=3*(a j0+b j0) := by
    rw [hsumF]
    unfold a b count
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [hFC i ((hMmem i).mp hi)]
    have hv : A i j0=0 ∨ A i j0=1 ∨ A i j0=2 := by have :=ha i j0; omega
    rcases hv with e|e|e <;> simp [e,I]
  have hFCone : cc (col A) F j0 false=3*a j0 := by
    unfold cc a count
    rw [mul_sum]
    have he : (∑ i,if col A i j0=false then F i j0 else 0)=∑ i∈M,if col A i j0=false then F i j0 else 0 := by
      symm
      apply sum_subset (subset_univ M)
      intro i _ hi
      simp [hF0 i (by simpa [M] using hi) j0]
    rw [he]
    apply sum_congr rfl
    intro i hi
    rw [hFC i ((hMmem i).mp hi)]
    have hv : A i j0=0 ∨ A i j0=1 ∨ A i j0=2 := by have :=ha i j0; omega
    rcases hv with e|e|e <;> simp [col,I,e]
  have hcols (j : ix n) :
      (cr F j+2)/3+res j≤target (fun i=>A i j) P Q ∧
      target (fun i=>A i j) P Q-cr F j/3≤h ∧
      (if v j=2 then 2*target (fun i=>A i j) P Q+res j-(P:ℤ)≤cc (col A) F j false/3
      else (cc (col A) F j true+2)/3+2*res j≤(P:ℤ)-target (fun i=>A i j) P Q) := by
    have hc := hcounts j
    have ht := htcol j
    by_cases hj : j=j0
    · subst j
      have he := inside_all (m:ℤ) h r (a j0) (b j0) (z j0) (target (fun i=>A i j0) P Q)
        (by omega) (by omega : 3*(m:ℤ)=h+r) hh' ⟨hc.1,hc.2.1,hc.2.2.1⟩ hc.2.2.2 hCmod (by simpa [v,mass] using ht)
      rw [hFCsum,hFCone]
      simpa [v,res,hP] using And.intro he.1 (And.intro he.2.1 he.2.2.1)
    · have he := outside_all (m:ℤ) h r (a j) (b j) (z j) (target (fun i=>A i j) P Q)
        (cr F j) (cc (col A) F j true) (by omega) (by omega : 3*(m:ℤ)=h+r) hh' ⟨hc.1,hc.2.1,hc.2.2.1⟩ hc.2.2.2 (hmod j hj)
        (by simpa [v,mass,hj,mul_comm h 2] using ht) (hcolbounds j) (htwo j)
      simpa [v,res,hj,hP] using he
  let W := M.filter (fun i=>(∑ j,A i j)=1)
  let K := O.filter (fun j=>2≤z j)
  have hW : (W.card:ℤ)≤r := by
    have he : (W.card:ℤ)≤(M.card:ℤ) := by exact_mod_cast card_le_card (filter_subset (fun i=>(∑ j,A i j)=1) M)
    omega
  have hK : (K.card:ℤ)=∑ j∈O,I (2≤z j) := by unfold K I; rw [←sum_filter]; simp
  have hressum : (∑ j,res j)=I (r=3 ∧ a j0+2*b j0=1)+(K.card:ℤ) := by
    have he := sum_erase_add (univ : Finset (ix n)) res (mem_univ j0)
    change (∑ j∈O,res j)+res j0=∑ j,res j at he
    have he' : (∑ j∈O,res j)=∑ j∈O,I (2≤z j) := sum_congr rfl (fun j hj=>by simp [res,(hOmem j).mp hj])
    rw [he',←hK] at he
    simpa [res,add_comm] using he.symm
  have hholes : ((n:ℤ)-2)*(W.card:ℤ)≤∑ j∈O,count A W j 0 := by
    have hrow (i : ix n) (hi : i∈W) : (n:ℤ)-2≤∑ j∈O,I (A i j=0) := by
      have hsum := (mem_filter.mp hi).2
      have hnonzero : (∑ j∈O,I (A i j≠0))≤1 := by
        have hle := sum_le_sum (s:=O) (f:=fun j=>I (A i j≠0)) (g:=A i) (fun j _=>by
          have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
          rcases hv with e|e|e <;> simp [I,e])
        have htot := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>(ha i j).1)
        omega
      have he : (∑ j∈O,I (A i j=0))+(∑ j∈O,I (A i j≠0))=(n:ℤ)-1 := by
        rw [←sum_add_distrib]
        have he : (∑ j∈O,(I (A i j=0)+I (A i j≠0)))=∑ _j∈O,(1:ℤ) := sum_congr rfl (fun j _=>by by_cases h:A i j=0 <;> simp [I,h])
        rw [he,sum_const,nsmul_eq_mul,hO]
        norm_num
      omega
    unfold count
    rw [sum_comm]
    have he := sum_le_sum (s:=W) (fun i hi=>hrow i hi)
    rw [sum_const,nsmul_eq_mul] at he
    simpa only [mul_comm] using he
  have hzw (j : ix n) : count A W j 0≤z j :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ M) (fun i _ _=>(ind_bounds _).1)
  have hbudget' : (W.card:ℤ)≤∑ j,res j := by
    rw [hressum]
    have hWcases : W.card=0 ∨ W.card=1 ∨ W.card=2 ∨ W.card=3 := by omega
    rcases hh' with h3|h2
    · have hsum := sum_le_sum (s:=O) (f:=fun j=>count A W j 0)
          (g:=fun j=>1+2*I (2≤z j)) (fun j hj=>by
            have hz := hzw j
            have hh := hcounts j
            by_cases h : 2≤z j <;> simp [I,h] <;> omega)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum,←hK] at hsum
      have hK0 : 0≤(K.card:ℤ) := by positivity
      have hI0 := ind_bounds (r=3 ∧ a j0+2*b j0=1)
      by_cases hw0 : W.card=0
      · omega
      by_cases hw1 : W.card=1
      · by_cases hk0 : K.card=0
        · have hz1 (j : ix n) (hj : j≠j0) : z j≤1 := by
            by_contra! hbad
            have hmK : j∈K := by simp [K,O,hj,show 2≤z j by omega]
            have hpos := card_pos.mpr ⟨j,hmK⟩
            omega
          obtain ⟨i0,hi0⟩ := card_eq_one.mp hw1
          have hiW : i0∈W := by simp [hi0]
          have hiM := (mem_filter.mp hiW).1
          have hs0 := (mem_filter.mp hiW).2
          have hMc : M.card=3 := by omega
          have hnmod : (n:ℤ)%3=0 := by omega
          have htwono (i : ix n) (hi : i∈M) : A i j0≠2 := by
            intro he
            apply singleton_no_two A M j0 i0 i ha hm hnmod hMc hiM hi hs0 he
            · intro j hj
              have hh := hmod j hj
              rw [hmarked]
              omega
            · exact hz1
          have hb0 : b j0=0 := by
            unfold b count
            exact sum_eq_zero (fun i hi=>by simp [I,htwono i hi])
          have hc := hcounts j0
          have hs1 : a j0+2*b j0=1 := by omega
          simp [I,h3,hs1,hw1]
        · omega
      · rcases hWcases with he|he|he|he
        · exact False.elim (hw0 he)
        · exact False.elim (hw1 he)
        · have he' : (W.card:ℤ)=2 := by exact_mod_cast he
          rw [he'] at hholes ⊢
          omega
        · have he' : (W.card:ℤ)=3 := by exact_mod_cast he
          rw [he'] at hholes ⊢
          omega
    · have hsum := sum_le_sum (s:=O) (f:=fun j=>count A W j 0)
          (g:=fun j=>2*I (2≤z j)) (fun j hj=>by
            have hz := hzw j
            have hh := hcounts j
            have hm' := hmod j ((hOmem j).mp hj)
            have hz' : z j=0 ∨ z j=2 := by omega
            rcases hz' with e|e <;> simp [I,e] <;> omega)
      rw [←mul_sum,←hK] at hsum
      have hn' : 0≤(K.card:ℤ) := by positivity
      have hI0 := ind_bounds (r=3 ∧ a j0+2*b j0=1)
      rcases hWcases with he|he|he|he
      · have he' : (W.card:ℤ)=0 := by exact_mod_cast he
        rw [he']
        omega
      · have he' : (W.card:ℤ)=1 := by exact_mod_cast he
        rw [he'] at hholes ⊢
        omega
      · have he' : (W.card:ℤ)=2 := by exact_mod_cast he
        rw [he'] at hholes ⊢
        omega
      · omega
  have htotal : total F=3*(∑ i,if i∈R then 0 else target (A i) P Q)-3*(W.card:ℤ) := by
    have he (i : ix n) : rr F i=3*(if i∈R then 0 else target (A i) P Q)-3*I (i∈W) := by
      by_cases hi : i∈R
      · simp [rr,hF0 i hi,hi,W,M,I]
      · have he := (hrows i hi).2.2
        simpa [hi,W,M,I] using he
    unfold total
    simp_rw [he,sum_sub_distrib,←mul_sum,MyersonSupportZeroBoost.sum_indicator]
  have hword (j : ix n) : v j=1 ∨ v j=2 := by unfold v; split <;> simp
  have htargetv : target v P Q=2*(m:ℤ)+1 := by
    unfold target
    have he : (∑ j,mass (v j))=2*(n:ℤ)-1 := by
      have hsplit := sum_erase_add (univ : Finset (ix n)) (fun j=>mass (v j)) (mem_univ j0)
      change (∑ j∈O,mass (v j))+mass (v j0)=∑ j,mass (v j) at hsplit
      have he : (∑ j∈O,mass (v j))=2*((n:ℤ)-1) := by
        calc
          _ = ∑ _j∈O,(2:ℤ) := sum_congr rfl (fun j hj=>by simp [v,mass,(hOmem j).mp hj])
          _ = _ := by rw [sum_const,nsmul_eq_mul,hO]; ring
      rw [he] at hsplit
      have hjmass : mass (v j0)=1 := by simp [v,mass]
      rw [hjmass] at hsplit
      omega
    rw [he,add_sub_assoc,hPQ]
    omega
  have hb : bb (grp v) F true=cr F j0 := by
    unfold bb grp
    rw [sum_eq_single j0]
    · simp [v]
    · intro j _ hj
      simp [v,hj]
    · simp
  have hblock : (∑ j,if v j=2 then target (fun i=>A i j) P Q else 0)-bb (grp v) F true/3≤h*((P:ℤ)-target v P Q) := by
    have he : (∑ j,if v j=2 then target (fun i=>A i j) P Q else 0)=target (fun i=>A i j0) P Q := by
      rw [sum_eq_single j0]
      · simp [v]
      · intro j _ hj; simp [v,hj]
      · simp
    rw [he,hb,hFCsum,htargetv]
    have hc := hcounts j0
    have ht := htcol j0
    have he := inside_all (m:ℤ) h r (a j0) (b j0) (z j0) (target (fun i=>A i j0) P Q)
      (by omega) (by omega : 3*(m:ℤ)=h+r) hh' ⟨hc.1,hc.2.1,hc.2.2.1⟩ hc.2.2.2 hCmod (by simpa [v,mass] using ht)
    rw [hP]
    have heq : 2*(m:ℤ)+2-(2*(m:ℤ)+1)=1 := by omega
    rw [heq,mul_one]
    omega
  refine ⟨P,Q,by dsimp [P,Q]; omega,?_⟩
  apply rounded_to_signed A F R v P Q (fun _=>0) (fun _=>0) res ha hm hPQmod
    (by omega) hword (fun i hi=>funext (hrep i hi)) (fun i=>⟨by rfl,by rfl,htn i⟩)
    (by simp) hcell (fun i hi=>⟨rfl,hF0 i hi⟩)
  · intro i hi
    simpa [hP] using And.intro (hrows i hi).1 (hrows i hi).2.1
  · intro j
    simpa [h] using hcols j
  · simp only [add_zero]
    rw [htotal]
    omega
  · simpa [h] using hblock

end MyersonSupportFewMarks
#print axioms MyersonSupportFewMarks.outside_all
#print axioms MyersonSupportFewMarks.inside_all
#print axioms MyersonSupportFewMarks.few_marks
