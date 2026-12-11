module
public import ExceptionalOneData
namespace MyersonSupportExceptionalThree
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportUniformCompletion MyersonSupportZeroCGeometry MyersonSupportExceptionalOne
variable {n : ℕ}

theorem one_hole_counts (v : ix n → ℤ) (e : ix n)
    (hz : v e=0) (hn : ∀ i,i≠e → v i≠0) : cnt v 0=1 := by
  classical
  unfold cnt
  rw [sum_eq_single e]
  · simp [I,hz]
  · intro j _ hj
    simp [I,hn j hj]
  · simp

theorem line_cap (v : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm3 : 3≤m)
    (hv : ∀ j,0≤v j ∧ v j≤2) (hm : (∑ j,v j)%3=1) :
    3*target v (2*m+2) (2*m-2)=(∑ j,mass (v j))+4 ∧
    3*((2*(m:ℤ)+2)-target v (2*m+2) (2*m-2))=2*cnt v 0+cnt v 2+2 := by
  have hPQ : ((2*m+2:ℕ):ℤ)-((2*m-2:ℕ):ℤ)=4 := by
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    omega
  have h := target_exact v (2*m+2) (2*m-2) hv (by omega)
  rw [add_sub_assoc,hPQ] at h
  have hm' := (MyersonSupportNineRows.mass_counts v hv).1
  have hc := cnt_sum v hv
  omega

-- At h=3, the actual forward resource forces a single-one exception,
-- every ordinary marked row zero on C and nonzero everywhere on O.
theorem pattern (A : ix n → ix n → ℤ) (R : Finset (ix n)) (e j0 : ix n) (m : ℕ)
    (P : Data A R e j0 m) (h3 : R.card=3) :
    A e j0=1 ∧ (∀ j,j≠j0 → A e j=0) ∧
      (∀ i,i∉R → i≠e → A i j0=0 ∧ ∀ j,j≠j0 → A i j≠0) := by
  classical
  have hE0 : 0≤emass A e j0 := by
    unfold emass
    exact sum_nonneg (fun j _=>by unfold base; split <;> (try split) <;> omega)
  have hB0 : 0≤loss A j0 := sum_nonneg (fun j _=>le_max_right _ _)
  have hD0 : 0≤((dense A R e).card:ℤ) := by positivity
  have hb := P.budget
  rw [h3] at hb
  norm_num at hb
  have hE : emass A e j0=0 := by omega
  have hB : loss A j0=0 := by omega
  have hEzero (j : ix n) (hj : j≠j0) : A e j=0 := by
    have hm : j∈outside j0 := by simp [outside,hj]
    have h := single_le_sum (f:=fun j=>base (A e j)) (fun j _=>by unfold base; split <;> (try split) <;> omega) hm
    change base (A e j)≤emass A e j0 at h
    have hv := P.residues e j
    have hcases : A e j=0 ∨ A e j=1 ∨ A e j=2 := by omega
    rcases hcases with he|he|he <;> simp [he,base,hE] at h ⊢
  have hEone : A e j0=1 := by
    have hz : (∑ j∈outside j0,A e j)=0 := sum_eq_zero (fun j hj=>hEzero j (mem_erase.mp hj).1)
    have hs := sum_erase_add (univ : Finset (ix n)) (A e) (mem_univ j0)
    change (∑ j∈outside j0,A e j)+A e j0=∑ j,A e j at hs
    have hm := P.margins.1 e
    have hv := P.residues e j0
    omega
  have hCzero (i : ix n) (hi : i∉R) (hne : i≠e) : A i j0=0 := by
    have hm : i∈marks R e := by simp [marks,hi,hne]
    have h := single_le_sum (f:=fun i=>A i j0) (fun i _=>(P.residues i j0).1) hm
    have hh := P.cbudget
    rw [h3,hE,hB] at hh
    norm_num at hh
    have hv := P.residues i j0
    omega
  have hcz (j : ix n) (hj : j≠j0) : cz A j≤1 := by
    have hm : j∈outside j0 := by simp [outside,hj]
    have h := single_le_sum (f:=fun j=>max (cz A j-1) 0) (fun _ _=>le_max_right _ _) hm
    change max (cz A j-1) 0≤loss A j0 at h
    omega
  refine ⟨hEone,hEzero,fun i hi hne=>⟨hCzero i hi hne,?_⟩⟩
  intro j hj hz
  have he := count_zero_le A ({e,i} : Finset (ix n)) j
  unfold count at he
  rw [sum_insert (by simp [Ne.symm hne]),sum_singleton] at he
  simp [I,hz,hEzero j hj] at he
  have hc := hcz j hj
  omega

-- Direct rational uniform selection, with a common integer denominator.
-- This also meets the lower column quota when the repeated block has
-- only three rows. No flow cut or large-dimension assumption is needed.
public theorem actual_three (A : ix n → ix n → ℤ) (R : Finset (ix n)) (e j0 : ix n) (m : ℕ)
    (P0 : Data A R e j0 m) (h3 : R.card=3) : Within A (4*m) := by
  classical
  have ha := P0.residues
  have hm := P0.margins
  have hn := P0.nsize
  have hm3 := P0.mmin
  have heR := P0.exception
  let P : ℕ := 2*m+2
  let Q : ℕ := 2*m-2
  let N : ℤ := (n:ℤ)-1
  let s : ℤ := 3*N
  let W := marks R e
  let O := outside j0
  let v (j : ix n) : ℤ := if j=j0 then 2 else 1
  let ur (i : ix n) := I (i=e)
  let uc (j : ix n) := I (j=j0)
  let B (i j : ix n) : ℤ :=
    if i∈R then 0 else if i=e then s*I (j=j0) else
      if j=j0 then 0 else N*mass (A i j)+4
  let d (j : ix n) : ℤ := if j=j0 then s else 6*N+12
  obtain ⟨he1,heO,hWpat⟩ := pattern A R e j0 m P0 h3
  have hN : 8≤N := by dsimp [N]; omega
  have hs : 0<s := by dsimp [s]; omega
  have hPQ : (P:ℤ)-(Q:ℤ)=4 := by
    dsimp [P,Q]
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    omega
  have hP : (P:ℤ)=2*(m:ℤ)+2 := by simp [P]
  have hO : (O.card:ℤ)=N := by
    unfold O outside N
    rw [card_erase_of_mem (mem_univ j0),card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1≤n)]
    norm_num
  have heM : e∈(univ\R : Finset (ix n)) := by simp [heR]
  have hW : (W.card:ℤ)=N-3 := by
    unfold W marks
    have hRc : R.card≤n := by simpa using card_le_univ R
    have hpos : 1≤n-R.card := by omega
    rw [card_erase_of_mem heM,card_sdiff,inter_univ,card_univ,Fintype.card_fin,Nat.cast_sub hpos,Nat.cast_sub hRc,h3]
    dsimp [N]
    norm_num
    omega
  have hWi (i : ix n) : i∈W ↔ i∉R ∧ i≠e := by simp [W,marks,and_comm]
  have hOmem (j : ix n) : j∈O ↔ j≠j0 := by simp [O,outside]
  have hsplit (f : ix n → ℤ) : (∑ i,f i)=(∑ i∈R,f i)+f e+∑ i∈W,f i := by
    have h1 := sum_add_sum_compl R f
    have h2 := sum_erase_add (univ\R : Finset (ix n)) f heM
    change (∑ i∈W,f i)+f e=(∑ i∈univ\R,f i) at h2
    change (∑ i∈R,f i)+(∑ i∈univ\R,f i)=∑ i,f i at h1
    omega
  have hsplitO (f : ix n → ℤ) : (∑ j,f j)=f j0+∑ j∈O,f j := by
    have h := sum_erase_add (univ : Finset (ix n)) f (mem_univ j0)
    change (∑ j∈O,f j)+f j0=∑ j,f j at h
    omega
  have hword (j : ix n) : v j=1 ∨ v j=2 := by unfold v; split <;> simp
  have hrep (i : ix n) (hi : i∈R) : A i=v := funext (P0.repeated i hi)
  have hBW (i : ix n) (hi : i∈W) (j : ix n) :
      B i j=if j=j0 then 0 else N*mass (A i j)+4 := by
    obtain ⟨hiR,hie⟩ := (hWi i).1 hi
    simp [B,hiR,hie]
  have hBE (j : ix n) : B e j=s*I (j=j0) := by simp [B,heR]
  have hBR (i : ix n) (hi : i∈R) (j : ix n) : B i j=0 := by simp [B,hi]
  have hzRow (i : ix n) (hi : i∈W) : cnt (A i) 0=1 :=
    one_hole_counts (A i) j0 (hWpat i ((hWi i).1 hi).1 ((hWi i).1 hi).2).1
      (hWpat i ((hWi i).1 hi).1 ((hWi i).1 hi).2).2
  have hzCol (j : ix n) (hj : j≠j0) : cnt (fun i=>A i j) 0=1 := by
    apply one_hole_counts _ e (heO j hj)
    intro i hie
    by_cases hi : i∈R
    · simp [hrep i hi,v,hj]
    · exact (hWpat i hi hie).2 j hj
  have htargetE : target (A e) P Q=2 := by
    have hh := (line_cap (A e) m hn hm3 (ha e) (hm.1 e)).1
    change 3*target (A e) P Q=_ at hh
    rw [hsplitO (fun j=>mass (A e j)),he1,sum_eq_zero (fun j hj=>by simp [heO j ((hOmem j).1 hj),mass])] at hh
    norm_num [mass] at hh
    omega
  have htargetC : target (fun i=>A i j0) P Q=3 := by
    have hh := (line_cap (fun i=>A i j0) m hn hm3 (fun i=>ha i j0) (hm.2 j0)).1
    change 3*target (fun i=>A i j0) P Q=_ at hh
    rw [hsplit (fun i=>mass (A i j0)),he1] at hh
    have hRmass : (∑ i∈R,mass (A i j0))=3 := by
      calc
        _ = ∑ _i∈R,(1:ℤ) := sum_congr rfl (fun i hi=>by simp [hrep i hi,v,mass])
        _ = _ := by simp [h3]
    have hWmass : (∑ i∈W,mass (A i j0))=0 := sum_eq_zero (fun i hi=>by simp [(hWpat i ((hWi i).1 hi).1 ((hWi i).1 hi).2).1,mass])
    rw [hRmass,hWmass] at hh
    norm_num [mass] at hh
    omega
  have htV : target v P Q=2*(m:ℤ)+1 := by
    have hmass : (∑ j,mass (v j))=1+2*N := by
      rw [hsplitO]
      have hsum : (∑ j∈O,mass (v j))=2*N := by
        calc
          _ = ∑ _j∈O,(2:ℤ) := sum_congr rfl (fun j hj=>by simp [v,((hOmem j).1 hj),mass])
          _ = _ := by rw [sum_const,nsmul_eq_mul,hO]; ring
      rw [hsum]
      simp [v,mass]
    unfold target
    rw [hmass,add_sub_assoc,hPQ]
    dsimp [N]
    omega
  have hrow (i : ix n) (hi : i∈W) :
      (∑ j,B i j)=s*target (A i) P Q ∧
      (∑ j,two (A i j) (B i j))≤s*((P:ℤ)-target (A i) P Q) := by
    obtain ⟨hiz,honz⟩ := hWpat i ((hWi i).1 hi).1 ((hWi i).1 hi).2
    have hmass := (line_cap (A i) m hn hm3 (ha i) (hm.1 i)).1
    change 3*target (A i) P Q=_ at hmass
    rw [hsplitO (fun j=>mass (A i j)),hiz] at hmass
    rw [show mass 0=0 by decide,zero_add] at hmass
    have hsum : (∑ j,B i j)=N*(∑ j∈O,mass (A i j))+4*N := by
      rw [hsplitO (B i),hBW i hi j0]
      simp only [ite_true,zero_add]
      have hh : (∑ j∈O,B i j)=∑ j∈O,(N*mass (A i j)+4) := sum_congr rfl (fun j hj=>by simp [hBW i hi,((hOmem j).1 hj)])
      rw [hh,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,hO]
      ring
    have htwo : (∑ j,two (A i j) (B i j))=(N+4)*cnt (A i) 2 := by
      have hh (j : ix n) : two (A i j) (B i j)=(N+4)*I (A i j=2) := by
        by_cases hj : j=j0
        · subst j; simp [hBW i hi,hiz,two,I]
        · by_cases hv : A i j=2 <;> simp [hBW i hi,hj,two,I,hv,mass]
      simp_rw [hh,←mul_sum,cnt]
    have ht := (line_cap (A i) m hn hm3 (ha i) (hm.1 i)).2
    rw [hzRow i hi] at ht
    have hcount : cnt (A i) 2≤N := by
      have h := cnt_sum (A i) (ha i)
      have :=cnt_nn (A i) 1
      rw [hzRow i hi] at h
      dsimp [N]
      omega
    refine ⟨?_,?_⟩
    · rw [hsum]
      dsimp [s]
      have he := congrArg (fun x : ℤ=>N*x) hmass
      try dsimp at he
      nlinarith only [he]
    · rw [htwo,hP]
      dsimp [s]
      have he := congrArg (fun x : ℤ=>N*x) ht
      try dsimp at he
      nlinarith only [he,hcount]
  have hcol (j : ix n) (hj : j≠j0) :
      (∑ i,B i j)+d j=s*target (fun i=>A i j) P Q ∧
      (∑ i,two (A i j) (B i j))≤s*((P:ℤ)-target (fun i=>A i j) P Q) := by
    have hmass := (line_cap (fun i=>A i j) m hn hm3 (fun i=>ha i j) (hm.2 j)).1
    change 3*target (fun i=>A i j) P Q=_ at hmass
    rw [hsplit (fun i=>mass (A i j)),heO j hj] at hmass
    have hRmass : (∑ i∈R,mass (A i j))=6 := by
      calc
        _ = ∑ _i∈R,(2:ℤ) := sum_congr rfl (fun i hi=>by simp [hrep i hi,v,hj,mass])
        _ = _ := by simp [h3]
    rw [hRmass,show mass 0=0 by decide,add_zero] at hmass
    have hsum : (∑ i,B i j)=N*(∑ i∈W,mass (A i j))+4*(N-3) := by
      rw [hsplit (fun i=>B i j),sum_eq_zero (fun i hi=>hBR i hi j),hBE j]
      simp [I,hj]
      have hh : (∑ i∈W,B i j)=∑ i∈W,(N*mass (A i j)+4) := sum_congr rfl (fun i hi=>by simp [hBW i hi,hj])
      rw [hh,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,hW]
      ring
    have htwo : (∑ i,two (A i j) (B i j))=(N+4)*cnt (fun i=>A i j) 2 := by
      have hh (i : ix n) : two (A i j) (B i j)=(N+4)*I (A i j=2) := by
        by_cases hi : i∈R
        · simp [hBR i hi,hrep i hi,v,hj,two,I]
        · by_cases hie : i=e
          · subst i; simp [hBE,heO j hj,two,I,hj]
          · have hw := (hWi i).2 ⟨hi,hie⟩
            by_cases hv : A i j=2 <;> simp [hBW i hw,hj,two,I,hv,mass]
      simp_rw [hh,←mul_sum,cnt]
    have ht := (line_cap (fun i=>A i j) m hn hm3 (fun i=>ha i j) (hm.2 j)).2
    rw [hzCol j hj] at ht
    have hcount : cnt (fun i=>A i j) 2≤N := by
      have h := cnt_sum (fun i=>A i j) (fun i=>ha i j)
      have :=cnt_nn (fun i=>A i j) 1
      rw [hzCol j hj] at h
      dsimp [N]
      omega
    refine ⟨?_,?_⟩
    · rw [hsum]
      simp only [d,hj,ite_false,s]
      have he := congrArg (fun x : ℤ=>N*x) hmass
      try dsimp at he
      nlinarith only [he]
    · rw [htwo,hP]
      dsimp [s]
      have he := congrArg (fun x : ℤ=>N*x) ht
      try dsimp at he
      nlinarith only [he,hcount]
  refine ⟨P,Q,by dsimp [P,Q]; omega,?_⟩
  apply complete_scaled A B R v P Q s hs ur uc (fun _=>0) (fun _=>0) d ha hm (by omega)
    (by omega) hword hrep
  · intro i
    exact ⟨(ind_bounds _).1,(ind_bounds _).1,by omega,by omega⟩
  · simp [ur,uc,I]
  · simp
  · intro i hi
    have hie : i≠e := fun he=>heR (he ▸ hi)
    exact ⟨by simp [ur,I,hie],rfl,hBR i hi⟩
  · intro i j
    by_cases hi : i∈R
    · simp [hBR i hi j,hs.le]
    · by_cases hie : i=e
      · subst i
        by_cases hj : j=j0
        · subst j; simp [hBE,I,he1,hs.le]
        · simp [hBE,I,hj,hs.le]
      · have hiW := (hWi i).2 ⟨hi,hie⟩
        by_cases hj : j=j0
        · subst j; simp [hBW i hiW,hs.le]
        · have hv := ha i j
          have hnz := (hWpat i hi hie).2 j hj
          have hc : A i j=1 ∨ A i j=2 := by omega
          rcases hc with h|h <;> simp [hBW i hiW,hj,h,mass,s] <;> omega
  · intro i hi
    by_cases hie : i=e
    · subst i
      have hsum : (∑ j,B e j)=s := by simp [hBE,I]
      have htwo : (∑ j,two (A e j) (B e j))=0 := sum_eq_zero (fun j _=>by by_cases hj : j=j0 <;> simp [hj,hBE,I,two,he1])
      rw [hsum,htwo,htargetE]
      constructor
      · simp [ur,I]
      · have hp : 4≤(P:ℤ) := by omega
        simp only [ur,I,ite_true,Int.reduceMul,add_zero,sub_zero]
        exact mul_nonneg hs.le (by omega)
    · have h := hrow i ((hWi i).2 ⟨hi,hie⟩)
      simpa [ur,I,hie] using h
  · intro j
    by_cases hj : j=j0 <;> simp [d,hj,h3,s] <;> omega
  · intro j
    by_cases hj : j=j0
    · subst j
      have hsum : (∑ i,B i j0)=s := by
        rw [hsplit (fun i=>B i j0),sum_eq_zero (fun i hi=>hBR i hi j0),hBE j0,sum_eq_zero (fun i hi=>by simp [hBW i hi])]
        simp [I]
      have htwo : (∑ i,two (A i j0) (B i j0))=0 := by
        apply sum_eq_zero
        intro i _
        by_cases hi : i∈R
        · simp [hBR i hi j0,two]
        · by_cases hie : i=e
          · subst i; simp [he1,two]
          · simp [hBW i ((hWi i).2 ⟨hi,hie⟩),two]
      rw [hsum,htwo,htargetC]
      constructor
      · simp [d,uc,I]
        ring
      · have hp : 6≤(P:ℤ) := by omega
        simp only [d,uc,I,two,v,ite_true,zero_add,Int.reduceMul,add_zero,sub_zero]
        have ht : 1≤(P:ℤ)-3-2 := by omega
        simpa using mul_le_mul_of_nonneg_left ht hs.le
    · have hh := hcol j hj
      simpa [uc,I,hj,two,v] using hh
  · rw [htV,hsplitO (fun j=>two (v j) (d j))]
    have hzero : (∑ j∈O,two (v j) (d j))=0 := sum_eq_zero (fun j hj=>by simp [two,v,((hOmem j).1 hj)])
    rw [hzero,hP]
    simp [v,d,two,h3]
    nlinarith only [hs]

end MyersonSupportExceptionalThree
#print axioms MyersonSupportExceptionalThree.pattern
#print axioms MyersonSupportExceptionalThree.actual_three
