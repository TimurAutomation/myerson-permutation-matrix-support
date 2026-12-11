module
public import BackwardF1Geometry
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCUpper MyersonSupportSurplusAdmission
variable {n : ℕ}

-- All repair rows come from the very same failed positive cut.
set_option maxHeartbeats 0 in
public theorem f1_repair_rows (A : ix n→ix n→ℤ) (O X T J : Finset (ix n))
    (H0 loss u b H : ix n→ℤ) (C0 h r aC bC zC : ℤ) (extra:Bool)
    (ha:Residues A) (D:ReserveData A O J H0 loss u b H C0 extra)
    (hT:T⊆X) (hq:7≤(T.card:ℤ)) (hO:(O.card:ℤ)=h+r-1)
    (hh:6≤h) (hn:(h+r)%3=0)
    (haC:0≤aC) (hbC:0≤bC) (hab:0<aC+bC) (hbudget:aC+2*bC≤h-5)
    (j0:ix n) (hC: j0∉O) (hq0:count A T j0 0≤r-aC-bC)
    (hcase: ((∀ i∈T,A i j0=0 ∧ (∑ j∈O,I (A i j=0))≤2) ∧
       (∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)<4*(T.card:ℤ) ∧
       h-4<(T.card:ℤ) ∧ 2*h-8<((O.filter (fun j=>cz A j=0 ∧ count A T j 1≤1)).card:ℤ)) ∨
       (h+3<2*count A T j0 0 ∧ 2*h-4<((O.filter (fun j=>cz A j=0 ∧ count A T j 1≤1)).card:ℤ))) :
    ∃ U : Finset (ix n), U⊆T ∧ (U.card:ℤ)=(h-aC)/3 ∧
      ∀ i∈U,A i j0=0 ∧ 6≤∑ j∈O,I (A i j=2) := by
  classical
  let Q := T.filter (fun i=>A i j0=0)
  let B := O.filter (fun j=>cz A j=0 ∧ count A T j 1≤1)
  let K := ((h-aC)/3).toNat
  let L := Q.filter (fun i=>(∑ j∈O,I (A i j=2))≤5)
  let E := Q\L
  have hK0 : 0≤(h-aC)/3 := by omega
  have hK : (K:ℤ)=(h-aC)/3 := Int.toNat_of_nonneg hK0
  have hQ : (Q.card:ℤ)=count A T j0 0 := by
    unfold count Q
    rw [MyersonSupportSurplusSlots.count_filter]
  have hsub : L⊆Q := filter_subset _ _
  have hE : E.card=Q.card-L.card := card_sdiff_of_subset hsub
  by_cases he : K≤E.card
  · obtain ⟨U,hUE,hcard⟩ := exists_subset_card_eq he
    refine ⟨U,hUE.trans (sdiff_subset.trans (filter_subset _ _)),by rw [hcard,hK],?_⟩
    intro i hi
    have hh := mem_sdiff.mp (hUE hi)
    refine ⟨(mem_filter.mp hh.1).2,?_⟩
    by_contra! h
    exact hh.2 (mem_filter.mpr ⟨hh.1,by omega⟩)
  · exfalso
    have hL : (Q.card:ℤ)-(K:ℤ)+1≤(L.card:ℤ) := by have :=card_le_card hsub; omega
    have hLT : L⊆T := hsub.trans (filter_subset _ _)
    have hBO : B⊆O := filter_subset _ _
    have hrow (i : ix n) (hi:i∈L) : (B.card:ℤ)-5≤∑ j∈B,I (A i j=1) := by
      have ht := sum_le_sum_of_subset_of_nonneg hBO (f:=fun j=>I (A i j=2)) (fun j _ _=>(ind_bounds _).1)
      have hbudget := (mem_filter.mp hi).2
      have hs : (∑ j∈B,I (A i j=1))+(∑ j∈B,I (A i j=2))=(B.card:ℤ) := by
        rw [←sum_add_distrib]
        calc
          _ = ∑ j∈B,(1:ℤ) := by
            apply sum_congr rfl
            intro j hj
            have hz := (mem_filter.mp hj).2.1
            have hno : A i j≠0 := by
              intro e
              have hh:=single_le_sum (f:=fun k=>I (A k j=0)) (fun k _=>(ind_bounds _).1) (mem_univ i)
              change I (A i j=0)≤cz A j at hh
              simp [I,e,hz] at hh
            have ha' := ha i j
            have hh : A i j=1 ∨ A i j=2 := by omega
            rcases hh with e|e <;> simp [I,e]
          _ = _ := by simp
      omega
    have hcol (j : ix n) (hj:j∈B) : (∑ i∈L,I (A i j=1))≤1 := by
      have he := sum_le_sum_of_subset_of_nonneg hLT (f:=fun i=>I (A i j=1)) (fun i _ _=>(ind_bounds _).1)
      exact he.trans (mem_filter.mp hj).2.2
    have hs := sum_le_sum (s:=L) (fun i hi=>hrow i hi)
    have ht := sum_le_sum (s:=B) (fun j hj=>hcol j hj)
    rw [sum_comm] at hs
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs ht
    have hmul : (L.card:ℤ)*((B.card:ℤ)-5)≤(B.card:ℤ) := hs.trans ht
    rcases hcase with ⟨hm,hbad,hbig,hdense⟩|⟨hbig,hdense⟩
    · have hQT : Q=T := by
        ext i
        simp only [Q,mem_filter]
        exact ⟨And.left,fun hi=>⟨hi,(hm i hi).1⟩⟩
      rw [hQT] at hL hQ
      have hL2 : 2≤(L.card:ℤ) := by omega
      change 2*h-8<(B.card:ℤ) at hdense
      by_cases h9:9≤h
      · have hb : 0≤(B.card:ℤ)-5 := by omega
        have hprod := mul_le_mul_of_nonneg_right hL2 hb
        omega
      · have hL5 : 5≤(L.card:ℤ) := by omega
        have hr : (T.card:ℤ)+1≤r := by omega
        have hbigN : 5*((O.card:ℤ)-7)≥4*(T.card:ℤ) := by omega
        have hrow' (i : ix n) (hi:i∈L) : (O.card:ℤ)-7≤∑ j∈O,I (A i j=1) := by
          have hz := (hm i (hLT hi)).2
          have hb := (mem_filter.mp hi).2
          have hs : (∑ j∈O,I (A i j=0))+(∑ j∈O,I (A i j=1))+(∑ j∈O,I (A i j=2))=(O.card:ℤ) := by
            rw [←sum_add_distrib,←sum_add_distrib]
            calc
              _ = ∑ j∈O,(1:ℤ) := by
                apply sum_congr rfl
                intro j hj
                have ha' := ha i j
                have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
                rcases hh with e|e|e <;> simp [I,e]
              _ = _ := by simp
          omega
        have hloc (j : ix n) (hj:j∈O) : 5*count A L j 1≤(L.card:ℤ)*MyersonSupportSurplusNetwork.g A X O b H T j := by
          have hcount := sum_le_sum_of_subset_of_nonneg hLT (f:=fun i=>I (A i j=1)) (fun i _ _=>(ind_bounds _).1)
          change count A L j 1≤count A T j 1 at hcount
          have hc : count A L j 1≤(L.card:ℤ) := by
            unfold count
            have h := sum_le_sum (s:=L) (f:=fun i=>I (A i j=1)) (g:=fun _=>(1:ℤ)) (fun i _=>(ind_bounds _).2)
            simpa using h
          have hnn := count_nn A L j 1
          have hcap := D.caps j hj
          have hnon := D.nonneg j
          have htwo := count_nn A T j 2
          rw [MyersonSupportSurplusNetwork.raw A X O T b H ha hT j hj]
          have hg : min 5 (count A L j 1)≤min (H j) (count A T j 1+min (b j) (2*count A T j 2)) := by omega
          by_cases h5:5≤count A L j 1
          · rw [min_eq_left h5] at hg
            have hp := mul_le_mul_of_nonneg_left hg (show 0≤(L.card:ℤ) by positivity)
            omega
          · rw [min_eq_right (by omega : count A L j 1≤5)] at hg
            have hp := mul_le_mul_of_nonneg_left hg (show 0≤(L.card:ℤ) by positivity)
            have hp' := mul_le_mul_of_nonneg_right hL5 hnn
            omega
        have hs := sum_le_sum (s:=L) (fun i hi=>hrow' i hi)
        rw [sum_comm] at hs
        simp only [sum_const,nsmul_eq_mul] at hs
        change (L.card:ℤ)*((O.card:ℤ)-7)≤∑ j∈O,count A L j 1 at hs
        have ht := sum_le_sum (s:=O) (fun j hj=>hloc j hj)
        rw [←mul_sum,←mul_sum] at ht
        have hp := mul_le_mul_of_nonneg_left hs (by decide : (0:ℤ)≤5)
        have hp' := mul_le_mul_of_nonneg_left hbigN (show 0≤(L.card:ℤ) by positivity)
        have hstrict := mul_lt_mul_of_pos_left hbad (show 0<(L.card:ℤ) by omega)
        nlinarith only [hp,hp',ht,hstrict]
    · change 2*h-4<(B.card:ℤ) at hdense
      have hL2 : 2≤(L.card:ℤ) := by omega
      by_cases h7:7≤h
      · have hb : 0≤(B.card:ℤ)-5 := by omega
        have hprod := mul_le_mul_of_nonneg_right hL2 hb
        omega
      · have hL5 : 5≤(L.card:ℤ) := by omega
        have hb : 0≤(B.card:ℤ)-5 := by omega
        have hprod := mul_le_mul_of_nonneg_right hL5 hb
        omega

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f1_repair_rows
