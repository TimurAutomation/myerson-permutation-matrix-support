module
public import IntervalFactor
namespace MyersonSupportIntervalFactor
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportConcreteReserve MyersonSupportFixedFactor
variable {n : ℕ}

-- Separate upper and reverse-lower max-flow certificates are sufficient
-- for the SAME bounded factor. This is the exact step shared by both A
-- signs, not an assertion that either certificate exists unconditionally.
public theorem combine_upper_lower (A C X Y : ix n → ix n → ℤ)
    (d dy br bc L H : ix n → ℤ)
    (hcap : ∀ e,0≤lo d (fun _=>0) (fun _=>0) L e ∧
       lo d (fun _=>0) (fun _=>0) L e≤hi C d br bc H e)
    (hdy : ∀ i,dy i≤d i)
    (hX : Factor A C X d (fun _=>0) br (fun _=>0) bc (fun _=>0) H)
    (hY : Factor A C Y dy (fun _=>0) br (fun _=>0) bc L L) :
    ∃ Z,Factor A C Z d (fun _=>0) br (fun _=>0) bc L H := by
  classical
  obtain ⟨x,hx,hxb⟩ := (factor_net_iff A C d (fun _=>0) br (fun _=>0) bc (fun _=>0) H).mp ⟨X,hX⟩
  obtain ⟨y,hy,hyb⟩ := (factor_net_iff A C dy (fun _=>0) br (fun _=>0) bc L L).mp ⟨Y,hY⟩
  let lo0 := lo d (fun _=>0) (fun _=>0) L
  let hi0 := hi C d br bc H
  apply (factor_iff_cuts A C d (fun _=>0) br (fun _=>0) bc L H hcap).mpr
  intro S
  let delta (lo1 hi1 : E n → ℤ) (e : E n) :=
    (if src A e∉S ∧ dst A e∈S then hi1 e else 0)-
    (if src A e∈S ∧ dst A e∉S then lo1 e else 0)
  have he (lo1 hi1 : E n → ℤ) :
      (∑ e,delta lo1 hi1 e)=inCut (src A) (dst A) hi1 S-outCut (src A) (dst A) lo1 S := by
    simp [delta,inCut,outCut,sum_sub_distrib]
  have hbal (z : E n → ℤ) (hz : ∀ v,balance (src A) (dst A) z v=0) :
      (∑ e,delta z z e)=0 := by
    rw [he]
    have hb := balance_cut (src A) (dst A) z S
    simp only [hz,sum_const_zero] at hb
    omega
  change outCut (src A) (dst A) lo0 S ≤ inCut (src A) (dst A) hi0 S
  have hsum : 0≤∑ e,delta lo0 hi0 e := by
    by_cases ht : sink∈S
    · have hp (e : E n) : delta x x e≤delta lo0 hi0 e := by
        have h := hx e
        rcases e with ⟨a,i⟩|(⟨i,j⟩|u)
        · have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
          rcases ha with h0|h0|h0|h0 <;> subst a <;>
            simp only [lo,hi,edge] at h <;>
            simp [delta,lo0,hi0,lo,hi,src,dst,ht] at h ⊢ <;>
            (repeat' split <;> omega)
          all_goals by_cases hs : source∈S <;> by_cases hr : node 0 i∈S <;> simp [hs,hr] <;> omega
        · simp [lo,hi] at h
          simp [delta,lo0,hi0,lo,hi]
          repeat' split <;> omega
        · simp [lo,hi] at h
          simp [delta,lo0,hi0,lo,hi,src,dst,ht]
          split <;> omega
      exact (hbal x hxb).ge.trans (sum_le_sum (fun e _=>hp e))
    · have hL (i : ix n) : L i≤H i := by
        simpa [lo,hi,edge] using (hcap (edge 3 i)).2
      have hp0 (i : ix n) : delta y y (edge 0 i) -
          (if source∈S then d i-dy i else 0)≤delta lo0 hi0 (edge 0 i) := by
        have hh := hy (edge 0 i)
        simp [edge,lo,hi] at hh
        have hdi := hdy i
        by_cases hs : source∈S <;> by_cases hr : node 0 i∈S <;>
          simp [delta,lo0,hi0,lo,hi,src,dst,edge,hs,hr] <;> omega
      have hp1 (i : ix n) : delta y y (edge 1 i)≤delta lo0 hi0 (edge 1 i) := by
        have hh := hy (edge 1 i)
        simp [edge,lo,hi] at hh
        by_cases hs : node 0 i∈S <;> by_cases hr : node 1 i∈S <;>
          simp [delta,lo0,hi0,lo,hi,src,dst,edge,hs,hr] <;> omega
      have hp2 (i : ix n) : delta y y (edge 2 i)≤delta lo0 hi0 (edge 2 i) := by
        have hh := hy (edge 2 i)
        simp [edge,lo,hi] at hh
        by_cases hs : node 2 i∈S <;> by_cases hr : node 3 i∈S <;>
          simp [delta,lo0,hi0,lo,hi,src,dst,edge,hs,hr] <;> omega
      have hp3 (i : ix n) : delta y y (edge 3 i)≤delta lo0 hi0 (edge 3 i) := by
        have hh := hy (edge 3 i)
        simp [edge,lo,hi] at hh
        by_cases hs : node 3 i∈S <;>
          simp [delta,lo0,hi0,lo,hi,src,dst,edge,hs,ht] <;> omega
      have hpc (i j : ix n) : delta y y (cell i j)≤delta lo0 hi0 (cell i j) := by
        have hh := hy (cell i j)
        simp [cell,lo,hi] at hh
        simp [delta,lo0,hi0,lo,hi,cell]
        repeat' split <;> omega
      have hpr : delta y y ret+(if source∈S then (∑ i : ix n, (d i-dy i)) else 0)
          ≤delta lo0 hi0 ret := by
        have hh := hy ret
        simp [ret,lo,hi] at hh
        by_cases hs : source∈S <;>
          simp [delta,lo0,hi0,lo,hi,src,dst,ret,hs,ht,sum_sub_distrib] <;> omega
      have h0 := sum_le_sum (s:=univ) (fun i _=>hp0 i)
      have h1 := sum_le_sum (s:=univ) (fun i _=>hp1 i)
      have h2 := sum_le_sum (s:=univ) (fun i _=>hp2 i)
      have h3 := sum_le_sum (s:=univ) (fun i _=>hp3 i)
      have hc := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>hpc i j))
      have hb := hbal y hyb
      rw [sum_edges] at hb ⊢
      rw [sum_sub_distrib] at h0
      by_cases hs : source∈S <;> simp only [hs,ite_true,ite_false,sum_const_zero,sub_zero,add_zero] at h0 hpr <;>
        linarith only [h0,h1,h2,h3,hc,hpr,hb]
  rw [he] at hsum
  omega

end MyersonSupportIntervalFactor
#print axioms MyersonSupportIntervalFactor.combine_upper_lower
