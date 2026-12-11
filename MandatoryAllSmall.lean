module
public import MandatoryCases
public import MandatoryAdmissionFactored
namespace MyersonSupportMandatorySmall
open Finset BigOperators
-- Coarse bounds cover the entire unbounded parameter range; the
-- exact affine certificates close only the exceptional scalar tuples.
theorem crude_local_one (h r x y z xx yy zz p s : ℤ)
    (H : Admitted h r 1 x y z xx yy zz p s) :
    1-z-p-s≤cost x y z zz p s := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hq,hr,hm,hp,hs⟩ := H
  unfold cost
  rcases hp with hp|⟨hp,hpy⟩ <;> rcases hs with hs|⟨hs,hp0,hz0⟩ <;>
    simp only [hp,hs] at * <;> split <;> omega

theorem crude_local_many (h r q x y z xx yy zz p s : ℤ)
    (hq : 2≤q ∧ q≤6) (H : Admitted h r q x y z xx yy zz p s) :
    2*q-2*z-2*q*p-2*q*s≤q*cost x y z zz p s := by
  obtain ⟨hx,hy,hz,hxx,hyy,hzz,hsum,hr,hm,hp,hs⟩ := H
  have he : q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by omega
  rcases he with e|e|e|e|e <;> rw [e] <;> rw [e] at hsum <;> unfold cost <;>
    rcases hp with hp|⟨hp,hpy⟩ <;> rcases hs with hs|⟨hs,hp0,hz0⟩ <;>
    simp only [hp,hs] at * <;> split <;> omega

set_option maxHeartbeats 0 in
public theorem all_small {ι : Type*} [Fintype ι]
    (x y z xx yy zz p s : ι→ℤ) (h r a b q sm : ℤ)
    (hh:6≤h) (hr:1≤r) (ha:0≤a) (hb:0≤b) (hab:0<a+b ∧ a+2*b≤h-5)
    (hn:12≤h+r ∧ (h+r)%3=0) (hc:(2*h+a+2*b)%3=1)
    (hq:1≤q ∧ q≤6 ∧ q≤r-a-b)
    (hsm:sm=max 0 (4-min ((h+4-a-2*b)/3) ((a+2*(r-a-b)-2)/3)))
    (hs4:sm≤4) (hN:(Fintype.card ι:ℤ)=h+r-1)
    (hz:(∑ j,z j)≤2*q) (hp:(∑ j,p j)≤a+b) (hp2:(∑ j,p j)≤r-q)
    (hs:(∑ j,s j)≤sm) (hx:(∑ j,z j)≤∑ j,x j)
    (H:∀ j,Admitted h r q (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j))
    (hfree : h = 7 → r = 8 → a = 2 → b = 0 → q = 6 → ∀ j, s j = 0) :
    4*q≤∑ j,cost (x j) (y j) (z j) (zz j) (p j) (s j) := by
  classical
  let G j := cost (x j) (y j) (z j) (zz j) (p j) (s j)
  change 4*q≤∑ j,G j
  have hcrude : if q=1 then h+r-1-2-(∑ j,p j)-(∑ j,s j)≤∑ j,G j
      else 2*(h+r-1)-4-2*(∑ j,p j)-2*(∑ j,s j)≤∑ j,G j := by
    by_cases hq1:q=1
    · simp only [hq1,ite_true]
      have ht := sum_le_sum (s:=univ) (fun j (_:j∈univ)=>crude_local_one h r (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j) (by simpa only [hq1] using H j))
      rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib] at ht
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,hN] at ht
      change _≤∑ j,G j at ht
      omega
    · simp only [hq1,ite_false]
      have ht := sum_le_sum (s:=univ) (fun j (_:j∈univ)=>crude_local_many h r q (x j) (y j) (z j) (xx j) (yy j) (zz j) (p j) (s j) (by omega) (H j))
      simp_rw [sum_sub_distrib,←mul_sum] at ht
      simp only [sum_const,card_univ,nsmul_eq_mul,hN] at ht
      change _≤q*∑ j,G j at ht
      have hqcases:q=2∨q=3∨q=4∨q=5∨q=6 := by omega
      rcases hqcases with e|e|e|e|e <;> rw [e] at ht hz <;> omega
  by_contra! hbad
  have hH: h≤12 := by
    split at hcrude <;> omega
  have hR:r≤13 := by
    split at hcrude <;> omega
  have hc' : (if q=1 then h+r-1-2-a-b-sm else 2*(h+r-1)-4-2*(a+b)-2*sm)<4*q := by
    by_cases e : q=1 <;> simp only [e,ite_true,ite_false] at hcrude ⊢ <;> omega
  rcases crude_or_exception h r a b q ⟨hh,hH⟩ ⟨hr,hR⟩ ha hb hab hn hc hq sm hsm hc' with 
    e|e|e|e|e|e|e|e|e|e|e|e|e
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_1 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_2 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_3 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_4 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_5 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_6 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_7 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    have hf := hfree eh er ea eb eq
    have hs0 : (∑ j,s j)≤0 := by simp [hf]
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hx hbad
    exact (not_le_of_gt hbad) (case_8 x y z xx yy zz p s hN hz hp hs0 hx H hf)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_9 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_10 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_11 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_12 x y z xx yy zz p s hN hz hp hs hx H)
  · obtain ⟨eh,er,ea,eb,eq,esm⟩ := e
    subst h; subst r; subst a; subst b; subst q; subst sm
    norm_num at hN hz hp hs hx hbad
    exact (not_le_of_gt hbad) (case_13 x y z xx yy zz p s hN hz hp hs hx H)

end MyersonSupportMandatorySmall
#print axioms MyersonSupportMandatorySmall.all_small
