module
public import BackwardF1MandatoryActual
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry MyersonSupportZeroCUpper MyersonSupportNoSurplusGeometry
variable {n : ℕ}

-- The two large global capacity estimates retain both the reserve
-- credit and the precise bad-dense count.
public theorem f1_global_sum (A : ix n→ix n→ℤ) (O X T J : Finset (ix n))
    (H0 loss u b H : ix n→ℤ) (C0 : ℤ) (extra : Bool)
    (ha : Residues A) (D : ReserveData A O J H0 loss u b H C0 extra)
    (hLoss : ∀ j,0≤loss j ∧ loss j≤2) (hT : T⊆X) (hq:7≤(T.card:ℤ)) :
    let B := O.filter (fun j=>cz A j=0 ∧ count A T j 1≤1)
    let G := MyersonSupportSurplusNetwork.g A X O b H T
    2*(O.card:ℤ)-(∑ j∈O,loss j)≤(∑ j∈O,G j)+3*(∑ j∈O,u j) ∧
    4*(O.card:ℤ)-2*(B.card:ℤ)-(∑ j∈O,loss j)-(J.card:ℤ)≤
      (∑ j∈O,G j)+3*(∑ j∈O,u j) := by
  classical
  dsimp
  let B := O.filter (fun j=>cz A j=0 ∧ count A T j 1≤1)
  have h1 := sum_le_sum (s:=O) (fun j hj=>((one_col_bound A O X T J H0 loss u b H C0 extra ha D hLoss hT j hj).2.2.2.2.1 hq).1)
  have h2 := sum_le_sum (s:=O) (fun j hj=>show 4-2*I (j∈B)-loss j-I (j∈J)≤MyersonSupportNoSurplusGeometry.charge A X O T b H u j by
    have he := ((one_col_bound A O X T J H0 loss u b H C0 extra ha D hLoss hT j hj).2.2.2.2.1 hq).2
    simpa only [show I (cz A j=0 ∧ count A T j 1≤1)=I (j∈B) by simp [I,B,hj]] using he)
  unfold MyersonSupportNoSurplusGeometry.charge at h1 h2
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum] at h1
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,indicator_card_subset O B (filter_subset _ _),indicator_card_subset O J D.specialSub,sum_add_distrib,←mul_sum] at h2
  simp only [sum_const,nsmul_eq_mul] at h1 h2
  change 2*(O.card:ℤ)-(∑ j∈O,loss j)≤(∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)+3*(∑ j∈O,u j) ∧
    4*(O.card:ℤ)-2*(B.card:ℤ)-(∑ j∈O,loss j)-(J.card:ℤ)≤
      (∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)+3*(∑ j∈O,u j)
  exact ⟨by omega,by omega⟩

theorem f1_large_geometry (A : ix n→ix n→ℤ) (O X T J : Finset (ix n))
    (H0 loss u b H : ix n→ℤ) (C0 h r aC bC zC : ℤ) (extra:Bool)
    (ha:Residues A) (D:ReserveData A O J H0 loss u b H C0 extra)
    (hLoss:∀ j,0≤loss j ∧ loss j≤2) (hT:T⊆X) (hq:7≤(T.card:ℤ))
    (hO:(O.card:ℤ)=h+r-1) (hh:6≤h) (hqle:(T.card:ℤ)≤r)
    (haC:0≤aC) (hbC:0≤bC) (hab:0<aC+bC) (hbudget:aC+2*bC≤h-5)
    (hcount:aC+bC+zC=r)
    (hC:C0=min ((h+4-aC-2*bC)/3) ((aC+2*zC-2)/3)) (hCnn:0≤C0)
    (hslot:(∑ j∈O,loss j)≤2*(r-(T.card:ℤ)))
    (j0:ix n)
    (hcase: ((∀ i∈T,A i j0=0) ∧ (∑ j∈O,count A T j 0)≤2*(T.card:ℤ) ∧
       (T.card:ℤ)≤zC ∧ (∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)<4*(T.card:ℤ)) ∨
       (count A T j0 1≤aC ∧ count A T j0 0≤zC ∧
       (∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)+3*(C0+∑ j∈O,u j)<
          4*(T.card:ℤ)-count A T j0 1-2*count A T j0 2)) :
    let B := O.filter (fun j=>cz A j=0 ∧ count A T j 1≤1)
    5≤(B.card:ℤ) ∧ h<2*zC ∧
    ((∀ i∈T,A i j0=0) ∧ (J.card:ℤ)≤1 ∧ h-4<(T.card:ℤ) ∧ 2*h-8<(B.card:ℤ) ∨
     (h+3<2*count A T j0 0 ∧ 2*h-4<(B.card:ℤ))) := by
  classical
  dsimp
  let B := O.filter (fun j=>cz A j=0 ∧ count A T j 1≤1)
  let q : ℤ := T.card
  change 5≤(B.card:ℤ) ∧ h<2*zC ∧
    ((∀ i∈T,A i j0=0) ∧ (J.card:ℤ)≤1 ∧ h-4<(T.card:ℤ) ∧ 2*h-8<(B.card:ℤ) ∨
     (h+3<2*count A T j0 0 ∧ 2*h-4<(B.card:ℤ)))
  have hJ := D.specialCount
  have hJL := D.specialLimit
  rcases hcase with ⟨hz,hholes,hqz,hbad⟩|⟨h1,h0,hbad⟩
  · have hc3 : 3≤C0 := by omega
    have hJ1 : (J.card:ℤ)≤1 := by omega
    have h2 := mandatory_sum A O X T J H0 loss u b H C0 extra ha D hLoss hT hholes 2 (Or.inl rfl) (by omega)
    have h4 := mandatory_sum A O X T J H0 loss u b H C0 extra ha D hLoss hT hholes 4 (Or.inr rfl) (by omega)
    norm_num at h2 h4
    change 4*(O.card:ℤ)≤(∑ j∈O,MyersonSupportSurplusNetwork.g A X O b H T j)+4*(J.card:ℤ)+(∑ j∈O,loss j)+2*(B.card:ℤ)+8 at h4
    exact ⟨by omega,by omega,Or.inl ⟨hz,hJ1,by omega,by omega⟩⟩
  · obtain ⟨hg2,hg4⟩ := f1_global_sum A O X T J H0 loss u b H C0 extra ha D hLoss hT hq
    have hc := count_sum A T j0 ha
    have ha := count_nn A T j0 1
    have hb := count_nn A T j0 2
    have hz := count_nn A T j0 0
    change 4*(O.card:ℤ)-2*(B.card:ℤ)-(∑ j∈O,loss j)-(J.card:ℤ)≤_ at hg4
    exact ⟨by omega,by omega,Or.inr ⟨by omega,by omega⟩⟩

end MyersonSupportBackwardWeights
#print axioms MyersonSupportBackwardWeights.f1_global_sum
#print axioms MyersonSupportBackwardWeights.f1_large_geometry
