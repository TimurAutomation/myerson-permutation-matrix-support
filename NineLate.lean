module
public import NineRows
namespace MyersonSupportNineLate
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportLaminarRound MyersonSupportProjectedNetwork MyersonSupportRoundedCertificate MyersonSupportZeroCGeometry
variable {n : ℕ}

-- All outside columns in the late small cases have enough capacity
-- even if every available marked cell is fully boosted.
theorem outside_scalar (h a b z t k v : ℤ)
    (hh : h=6 ∨ h=7) (hc : 0≤a ∧ 0≤b ∧ 0≤z)
    (hs : a+b+z=9-h) (hm : (h+a+2*b)%3=1)
    (ht : 3*t=2*h+2*a+b+4)
    (hk : 2*a+b≤k ∧ k≤3*(a+b)) (hv : v≤3*b) :
    (k+2)/3+I (2≤z)≤t ∧ t-k/3≤h ∧
      (v+2)/3+2*I (2≤z)≤8-t ∧ (z>0 → h=7 → z=2) := by
  have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  have hb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
  rcases hh with hh|hh <;> rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;>
    subst h <;> subst a <;> subst b <;> norm_num at hm <;>
    try (by_cases hz : 2≤z <;> simp only [I,hz,ite_true,ite_false] <;> omega)

theorem inside_scalar (h a b z t : ℤ)
    (hh : h=6 ∨ h=7) (hn : 0≤a ∧ 0≤b ∧ 0≤z)
    (hs : a+b+z=9-h) (hm : a+2*b=h-5)
    (ht : 3*t=h+2*a+b+4) :
    (3*(a+b)+2)/3+I (h=6)≤t ∧ t-(3*(a+b))/3≤h ∧
    2*t+I (h=6)-8≤(3*a)/3 ∧ t-(a+b)≤h := by
  rcases hh with h|h <;> subst h <;> simp [I] <;> omega

public theorem late_nine (A : ix 9 → ix 9 → ℤ) (R : Finset (ix 9)) (j0 : ix 9)
    (ha : Residues A) (hm : Margins A 1)
    (hh : R.card=6 ∨ R.card=7)
    (hrep : ∀ i∈R,∀ j,A i j=if j=j0 then 2 else 1)
    (hC : ∑ i∈univ\R,A i j0=(R.card:ℤ)-5) :
    Within A 12 := by
  classical
  let M := (univ : Finset (ix 9))\R
  let O := (univ : Finset (ix 9)).erase j0
  let h : ℤ := R.card
  let a j := count A M j 1
  let b j := count A M j 2
  let z j := count A M j 0
  let v (j : ix 9) : ℤ := if j=j0 then 2 else 1
  let res (j : ix 9) : ℤ := if j=j0 then I (h=6) else I (2≤z j)
  have hh' : h=6 ∨ h=7 := by rcases hh with e|e <;> simp [h,e]
  have hM : (M.card:ℤ)=9-h := by
    unfold M h
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ R)]
    norm_num
  have hO : (O.card:ℤ)=8 := by simp [O]
  have hOmem (j : ix 9) : j∈O ↔ j≠j0 := by simp [O]
  have hMmem (i : ix 9) : i∈M ↔ i∉R := by simp [M]
  have hcounts (j : ix 9) : 0≤a j ∧ 0≤b j ∧ 0≤z j ∧ a j+b j+z j=9-h := by
    have hh := count_sum A M j ha
    exact ⟨count_nn A M j 1,count_nn A M j 2,count_nn A M j 0,by dsimp [a,b,z]; omega⟩
  have hmarked (j : ix 9) : (∑ i∈M,A i j)=a j+2*b j := by
    unfold a b count
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
    rcases hv with e|e|e <;> simp [e,I]
  have hC' : a j0+2*b j0=h-5 := by rw [←hmarked]; exact hC
  have hsumcol (j : ix 9) : (∑ i,A i j)=h*v j+a j+2*b j := by
    have hs := sum_add_sum_compl R (fun i=>A i j)
    change (∑ i∈R,A i j)+(∑ i∈M,A i j)=∑ i,A i j at hs
    have he : (∑ i∈R,A i j)=h*v j := by
      calc
        _ = ∑ _i∈R,v j := sum_congr rfl (fun i hi=>hrep i hi j)
        _ = _ := by simp [h,nsmul_eq_mul]
    rw [he,hmarked] at hs
    omega
  have hmod (j : ix 9) (hj : j≠j0) : (h+a j+2*b j)%3=1 := by
    have he := hm.2 j
    rw [hsumcol] at he
    simpa [v,hj] using he
  have hmasscol (j : ix 9) : (∑ i,mass (A i j))=h*mass (v j)+2*a j+b j := by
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
  have htcol (j : ix 9) : 3*target (fun i=>A i j) 8 4=h*mass (v j)+2*a j+b j+4 := by
    have he := target_exact (fun i=>A i j) 8 4 (fun i=>ha i j) (by simpa using hm.2 j)
    rw [hmasscol] at he
    norm_num at he
    omega
  have htn (j : ix 9) : 0≤res j := by unfold res; split <;> exact (ind_bounds _).1
  obtain ⟨F,hF0,hFbounds,hFC,hrows⟩ := MyersonSupportNineRows.weights A R j0 ha hm
  have hcell (i j : ix 9) : 0≤F i j ∧ F i j≤3 ∧ (A i j=0 → F i j=0) := by
    by_cases hi : i∈R
    · simp [hF0 i hi j]
    · have he := hFbounds i hi j
      have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
      rcases hh with e|e|e <;> simp [e,mass] at he ⊢ <;> omega
  have hsumF (j : ix 9) : cr F j=∑ i∈M,F i j := by
    unfold cr
    symm
    apply sum_subset (subset_univ M)
    intro i _ hi
    exact hF0 i (by simpa [M] using hi) j
  have hcolbounds (j : ix 9) : 2*a j+b j≤cr F j ∧ cr F j≤3*(a j+b j) := by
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
  have htwo (j : ix 9) : cc (col A) F j true≤3*b j := by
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
  have hcols (j : ix 9) :
      (cr F j+2)/3+res j≤target (fun i=>A i j) 8 4 ∧
      target (fun i=>A i j) 8 4-cr F j/3≤h ∧
      (if v j=2 then 2*target (fun i=>A i j) 8 4+res j-8≤cc (col A) F j false/3
      else (cc (col A) F j true+2)/3+2*res j≤8-target (fun i=>A i j) 8 4) := by
    have hc := hcounts j
    have ht := htcol j
    by_cases hj : j=j0
    · subst j
      have he := inside_scalar h (a j0) (b j0) (z j0) (target (fun i=>A i j0) 8 4)
        hh' ⟨hc.1,hc.2.1,hc.2.2.1⟩ hc.2.2.2 hC' (by simpa [v,mass] using ht)
      rw [hFCsum,hFCone]
      simpa [v,res] using And.intro he.1 (And.intro he.2.1 he.2.2.1)
    · have he := outside_scalar h (a j) (b j) (z j) (target (fun i=>A i j) 8 4)
        (cr F j) (cc (col A) F j true) hh' ⟨hc.1,hc.2.1,hc.2.2.1⟩ hc.2.2.2 (hmod j hj)
        (by simpa [v,mass,hj,mul_comm h 2] using ht) (hcolbounds j) (htwo j)
      simpa [v,res,hj] using And.intro he.1 (And.intro he.2.1 he.2.2.1)
  let W := M.filter (fun i=>(∑ j,A i j)=1)
  let K := O.filter (fun j=>2≤z j)
  have hW : (W.card:ℤ)≤9-h := by
    have he : (W.card:ℤ)≤(M.card:ℤ) := by exact_mod_cast card_le_card (filter_subset (fun i=>(∑ j,A i j)=1) M)
    omega
  have hK : (K.card:ℤ)=∑ j∈O,I (2≤z j) := by unfold K I; rw [←sum_filter]; simp
  have hressum : (∑ j,res j)=I (h=6)+(K.card:ℤ) := by
    have he := sum_erase_add (univ : Finset (ix 9)) res (mem_univ j0)
    change (∑ j∈O,res j)+res j0=∑ j,res j at he
    have he' : (∑ j∈O,res j)=∑ j∈O,I (2≤z j) := sum_congr rfl (fun j hj=>by simp [res,(hOmem j).mp hj])
    rw [he',←hK] at he
    simpa [res,add_comm] using he.symm
  have hholes : 7*(W.card:ℤ)≤∑ j∈O,count A W j 0 := by
    have hrow (i : ix 9) (hi : i∈W) : 7≤∑ j∈O,I (A i j=0) := by
      have hsum := (mem_filter.mp hi).2
      have hnonzero : (∑ j∈O,I (A i j≠0))≤1 := by
        have hle := sum_le_sum (s:=O) (f:=fun j=>I (A i j≠0)) (g:=A i) (fun j _=>by
          have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have :=ha i j; omega
          rcases hv with e|e|e <;> simp [I,e])
        have htot := sum_le_sum_of_subset_of_nonneg (subset_univ O) (fun j _ _=>(ha i j).1)
        omega
      have he : (∑ j∈O,I (A i j=0))+(∑ j∈O,I (A i j≠0))=8 := by
        rw [←sum_add_distrib]
        have he : (∑ j∈O,(I (A i j=0)+I (A i j≠0)))=∑ _j∈O,(1:ℤ) := sum_congr rfl (fun j _=>by by_cases h:A i j=0 <;> simp [I,h])
        rw [he,sum_const,nsmul_eq_mul,hO]
        norm_num
      omega
    unfold count
    rw [sum_comm]
    have he := sum_le_sum (s:=W) (fun i hi=>hrow i hi)
    simpa [mul_comm] using he
  have hzw (j : ix 9) : count A W j 0≤z j :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ M) (fun i _ _=>(ind_bounds _).1)
  have hbudget' : (W.card:ℤ)≤∑ j,res j := by
    rw [hressum]
    rcases hh' with h6|h7
    · have hsum := sum_le_sum (s:=O) (f:=fun j=>count A W j 0)
          (g:=fun j=>1+2*I (2≤z j)) (fun j hj=>by
            have hz := hzw j
            have hh := hcounts j
            by_cases h : 2≤z j <;> simp [I,h] <;> omega)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum,←hK] at hsum
      rw [h6] at *
      simp [I]
      omega
    · have hsum := sum_le_sum (s:=O) (f:=fun j=>count A W j 0)
          (g:=fun j=>2*I (2≤z j)) (fun j hj=>by
            have hz := hzw j
            have hh := hcounts j
            have hm' := hmod j ((hOmem j).mp hj)
            have hz' : z j=0 ∨ z j=2 := by omega
            rcases hz' with e|e <;> simp [I,e] <;> omega)
      rw [←mul_sum,←hK] at hsum
      simp [h7,I]
      omega
  have htotal : total F=3*(∑ i,if i∈R then 0 else target (A i) 8 4)-3*(W.card:ℤ) := by
    have he (i : ix 9) : rr F i=3*(if i∈R then 0 else target (A i) 8 4)-3*I (i∈W) := by
      by_cases hi : i∈R
      · simp [rr,hF0 i hi,hi,W,M,I]
      · have he := (hrows i hi).2.2
        simpa [hi,W,M,I] using he
    unfold total
    simp_rw [he,sum_sub_distrib,←mul_sum,MyersonSupportZeroBoost.sum_indicator]
  have hword (j : ix 9) : v j=1 ∨ v j=2 := by unfold v; split <;> simp
  have htargetv : target v 8 4=7 := by
    unfold target
    have he : (∑ j,mass (v j))=17 := by
      have hsplit := sum_erase_add (univ : Finset (ix 9)) (fun j=>mass (v j)) (mem_univ j0)
      change (∑ j∈O,mass (v j))+mass (v j0)=∑ j,mass (v j) at hsplit
      have he : (∑ j∈O,mass (v j))=16 := by
        calc
          _ = ∑ _j∈O,(2:ℤ) := sum_congr rfl (fun j hj=>by simp [v,mass,(hOmem j).mp hj])
          _ = _ := by rw [sum_const,nsmul_eq_mul,hO]; norm_num
      rw [he] at hsplit
      simpa [v,mass] using hsplit.symm
    rw [he]
    decide
  have hb : bb (grp v) F true=cr F j0 := by
    unfold bb grp
    rw [sum_eq_single j0]
    · simp [v]
    · intro j _ hj
      simp [v,hj]
    · simp
  have hblock : (∑ j,if v j=2 then target (fun i=>A i j) 8 4 else 0)-bb (grp v) F true/3≤h*(8-target v 8 4) := by
    have he : (∑ j,if v j=2 then target (fun i=>A i j) 8 4 else 0)=target (fun i=>A i j0) 8 4 := by
      rw [sum_eq_single j0]
      · simp [v]
      · intro j _ hj; simp [v,hj]
      · simp
    rw [he,hb,hFCsum,htargetv]
    have hc := hcounts j0
    have ht := htcol j0
    have he := inside_scalar h (a j0) (b j0) (z j0) (target (fun i=>A i j0) 8 4)
      hh' ⟨hc.1,hc.2.1,hc.2.2.1⟩ hc.2.2.2 hC' (by simpa [v,mass] using ht)
    omega
  refine ⟨8,4,by decide,?_⟩
  apply rounded_to_signed A F R v 8 4 (fun _=>0) (fun _=>0) res ha hm (by decide)
    (by omega) hword (fun i hi=>funext (hrep i hi)) (fun i=>⟨by rfl,by rfl,htn i⟩)
    (by simp) hcell (fun i hi=>⟨rfl,hF0 i hi⟩)
  · intro i hi
    simpa using And.intro (hrows i hi).1 (hrows i hi).2.1
  · intro j
    simpa [h] using hcols j
  · simp only [add_zero]
    rw [htotal]
    omega
  · simpa [h] using hblock

end MyersonSupportNineLate
#print axioms MyersonSupportNineLate.outside_scalar
#print axioms MyersonSupportNineLate.inside_scalar
#print axioms MyersonSupportNineLate.late_nine
