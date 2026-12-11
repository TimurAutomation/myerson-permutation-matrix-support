module
public import ExceptionalCut
namespace MyersonSupportExceptionalCut
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve
variable {n : ℕ}

-- Exact forward budget retains the exceptional outside mass. No
-- Backward-only premise has entered the argument.
public theorem actual_resource (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (ha : Residues A) (hw : WeakA A r c) (hF : Forward A r c)
    (he : cnt r 0=1) :
    G A r c-((n:ℤ)-repeatCount A r c-1)+MyersonSupportReserveCut.E A r c+OutsideReserve A c
        ≤repeatCount A r c-2*cnt c 2-1 := by
  have hr := hw.1
  have hc := hw.2.1
  have hc' : ∀ j,0≤c j ∧ c j≤2 := fun j=>by rcases hc j with h|h <;> omega
  have hc1 : cnt c 1=0 := by
    unfold cnt
    apply sum_eq_zero
    intro j _
    rcases hc j with h|h <;> simp [I,h]
  have hcs := cnt_sum c hc'
  have hcharge := forward_charge A r c ha hr hc
  unfold Forward at hF
  omega

@[expose] public def cap (x y z p v H : ℤ) : ℤ :=
    min H (x+min (2*y) (2*z+2-p-3*v))

-- Sum the proved pointwise estimates on the actual finite outside
-- column set, counting dense columns separately, with no bound on n.
theorem summed_large_cuts (O : Finset (ix n))
    (x y w z p v H : ix n → ℤ)
    (h r f D E L V0 q : ℤ)
    (hO : (O.card:ℤ)=h+r-f)
    (hn : 12≤h+r) (hf : 1≤f) (hh : 2*f+1≤h)
    (hq : 3≤q) (hr : q+D≤r)
    (hpos : 0≤D ∧ 0≤E ∧ 0≤L ∧ 0≤V0)
    (hL : L≤E) (hDE : D+E≤h-2*f-1)
    (hV0 : 0<V0 → 3*V0≤f-4-E)
    (hcount : ∀ j∈O, 0≤x j ∧ 0≤y j ∧ 0≤w j ∧ 0≤p j ∧ 0≤v j ∧
        x j+y j+w j=q ∧ w j≤z j ∧ 4≤H j)
    (hdense : (∑ j∈O,I (z j=0))≤L)
    (hbudget : (∑ j∈O,max (z j-1) 0)+(∑ j∈O,p j)+3*(∑ j∈O,v j)
        ≤h-2*f-1-E+D+3*V0) :
    4*q≤∑ j∈O,cap (x j) (y j) (z j) (p j) (v j) (H j) := by
  classical
  let B := ∑ j∈O,max (z j-1) 0
  let P2 := ∑ j∈O,p j
  let V := ∑ j∈O,v j
  let g := ∑ j∈O,cap (x j) (y j) (z j) (p j) (v j) (H j)
  have hbase : 2*(h+r-f)-B-P2-3*V≤g := by
    have hs := sum_le_sum (s:=O) (f:=fun j=>2-max (z j-1) 0-p j-3*v j)
        (g:=fun j=>cap (x j) (y j) (z j) (p j) (v j) (H j)) (fun j hj=>by
          obtain ⟨hx,hy,hw,hp,hv,hq',hz,hH⟩:=hcount j hj
          exact pointwise q (z j) (x j) (y j) (w j) (p j) (v j) (H j) hq
            ⟨hx,hy,hw,hp,hv⟩ hq' hz hH)
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,hO] at hs
    dsimp [B,P2,V,g]
    omega
  have hlarge (hq5 : 5≤q) : 4*(h+r-f)-2*L-B-P2-3*V≤g := by
    have hs := sum_le_sum (s:=O)
      (f:=fun j=>4-2*I (z j=0)-max (z j-1) 0-p j-3*v j)
      (g:=fun j=>cap (x j) (y j) (z j) (p j) (v j) (H j)) (fun j hj=>by
        obtain ⟨hx,hy,hw,hp,hv,hq',hz,hH⟩:=hcount j hj
        have hn : 0≤x j ∧ 0≤y j ∧ 0≤w j ∧ 0≤p j ∧ 0≤v j := ⟨hx,hy,hw,hp,hv⟩
        by_cases h0 : z j=0
        · have hb := pointwise q (z j) (x j) (y j) (w j) (p j) (v j) (H j) hq hn hq' hz hH
          simpa [cap,I,h0] using hb
        · have hb := pointwise_large q (z j) (x j) (y j) (w j) (p j) (v j) (H j) hq5 hn hq' hz (by omega) hH
          simpa [cap,I,h0] using hb)
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,←mul_sum,hO] at hs
    dsimp [B,P2,V,g]
    omega
  exact all_large_cuts h r f D E L V0 B P2 V q g hn hf hh hq hr hpos hL hDE hV0 hbudget hbase hlarge

end MyersonSupportExceptionalCut
#print axioms MyersonSupportExceptionalCut.actual_resource
#print axioms MyersonSupportExceptionalCut.summed_large_cuts
