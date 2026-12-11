module
public import NineFrontier
namespace MyersonSupportFewMarks
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportZeroCGeometry
variable {n : ℕ}

-- With three marked rows, ordinary columns of margin 1 and at most
-- one zero, a singleton row excludes every marked C-two. This is
-- precisely the missing no-reserve implication, independent of n.
public theorem singleton_no_two (A : ix n → ix n → ℤ) (M : Finset (ix n)) (j0 i0 i : ix n)
    (ha : Residues A) (hm : Margins A 1) (hn : (n:ℤ)%3=0)
    (hM : M.card=3) (h0 : i0∈M) (hi : i∈M)
    (hs : (∑ j,A i0 j)=1) (h2 : A i j0=2)
    (hmod : ∀ j,j≠j0 → (∑ k∈M,A k j)%3=1)
    (hz : ∀ j,j≠j0 → count A M j 0≤1) : False := by
  classical
  have hsmall (j : ix n) : A i0 j≤1 := by
    have h := single_le_sum (f:=A i0) (fun j _=>(ha i0 j).1) (mem_univ j)
    omega
  have hne : i≠i0 := by
    intro he
    subst i
    have :=hsmall j0
    omega
  let S := M.erase i0
  have hiS : i∈S := mem_erase.mpr ⟨hne,hi⟩
  have hS : S.card=2 := by simp [S,card_erase_of_mem h0,hM]
  have hK : (S.erase i).card=1 := by simp [card_erase_of_mem hiS,hS]
  obtain ⟨k,hk⟩ := card_eq_one.mp hK
  have hkS : k∈S := mem_of_mem_erase (by rw [hk]; simp)
  have hkne : k≠i := (mem_erase.mp (show k∈S.erase i by rw [hk]; simp)).1
  have hsplit (v : ix n → ℤ) : (∑ j∈M,v j)=v i0+v i+v k := by
    have he := sum_erase_add M v h0
    have hf := sum_erase_add S v hiS
    change (∑ j∈S,v j)+v i0=∑ j∈M,v j at he
    rw [hk,sum_singleton] at hf
    omega
  have hlocal (j : ix n) (hj : j≠j0) : 2-A i j≤A i0 j := by
    have h := hmod j hj
    rw [hsplit (fun k=>A k j)] at h
    have h' := hz j hj
    unfold count at h'
    rw [hsplit (fun k=>I (A k j=0))] at h'
    have h0' := ha i0 j
    have hi' := ha i j
    have hk' := ha k j
    have hv0 := hsmall j
    by_cases e0 : A i0 j=0 <;> by_cases ei : A i j=0 <;> by_cases ek : A k j=0 <;>
      simp [I,e0,ei,ek] at h' <;> omega
  let O := (univ : Finset (ix n)).erase j0
  have hO : (O.card:ℤ)=(n:ℤ)-1 := by
    have hn' : 1≤n := by have := j0.isLt; omega
    unfold O
    rw [card_erase_of_mem (mem_univ j0),card_univ,Fintype.card_fin,Nat.cast_sub hn']
    norm_num
  have hpart (v : ix n → ℤ) : (∑ j∈O,v j)+v j0=∑ j,v j := sum_erase_add _ _ (mem_univ j0)
  have hdef := sum_le_sum (s:=O) (f:=fun j=>2-A i j) (g:=A i0)
    (fun j hj=>hlocal j ((mem_erase.mp hj).1))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hO] at hdef
  have hupper := sum_le_sum (s:=O) (f:=A i) (g:=fun _=>(2:ℤ)) (fun j _=>(ha i j).2)
  rw [sum_const,nsmul_eq_mul,hO] at hupper
  have hp := hpart (A i)
  have hp0 := hpart (A i0)
  have hr := hm.1 i
  have hnn := (ha i0 j0).1
  omega

end MyersonSupportFewMarks
#print axioms MyersonSupportFewMarks.singleton_no_two
