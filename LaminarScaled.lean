module
public import AReserve

namespace MyersonSupportLaminarRound
open Finset BigOperators MyersonSupportReserveCut MyersonSupportConcreteReserve MyersonSupportFixedFactor MyersonSupportLiftBridge
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

public abbrev LV (I J K L : Type*) := MyersonSupport.CV I J K ⊕ (L ⊕ Bool)
public abbrev LE (I J K L : Type*) := MyersonSupport.CE I J K ⊕ (I ⊕ (J ⊕ (L ⊕ Unit)))
noncomputable local instance : DecidableEq (LV I J K L) := Classical.decEq _

@[expose] public def root : LV I J K L := .inr (.inr false)
@[expose] public def hub : LV I J K L := .inr (.inr true)
@[expose] public def ls (c : I → J → K) (g : J → L) : LE I J K L → LV I J K L
  | .inl e => .inl (MyersonSupport.cs c e)
  | .inr (.inl _) => root
  | .inr (.inr (.inl j)) => .inl (MyersonSupport.cc j)
  | .inr (.inr (.inr (.inl k))) => .inr (.inl k)
  | .inr (.inr (.inr (.inr _))) => hub
@[expose] public def ld (c : I → J → K) (g : J → L) : LE I J K L → LV I J K L
  | .inl e => .inl (MyersonSupport.cd c e)
  | .inr (.inl i) => .inl (MyersonSupport.cr i)
  | .inr (.inr (.inl j)) => .inr (.inl (g j))
  | .inr (.inr (.inr (.inl _))) => hub
  | .inr (.inr (.inr (.inr _))) => root

@[expose] public def arcs (u : I → K → ℤ) (x : I → J → ℤ) (w : J → K → ℤ)
    (r : I → ℤ) (s : J → ℤ) (b : L → ℤ) (t : ℤ) : LE I J K L → ℤ
  | .inl (.inl (i,k)) => u i k
  | .inl (.inr (.inl (i,j))) => x i j
  | .inl (.inr (.inr (j,k))) => w j k
  | .inr (.inl i) => r i
  | .inr (.inr (.inl j)) => s j
  | .inr (.inr (.inr (.inl k))) => b k
  | .inr (.inr (.inr (.inr _))) => t

@[expose] public def rc (c : I → J → K) (X : I → J → ℤ) (i : I) (k : K) := ∑ j, if c i j=k then X i j else 0
@[expose] public def cc (c : I → J → K) (X : I → J → ℤ) (j : J) (k : K) := ∑ i, if c i j=k then X i j else 0
@[expose] public def rr (X : I → J → ℤ) (i : I) := ∑ j,X i j
@[expose] public def cr (X : I → J → ℤ) (j : J) := ∑ i,X i j
@[expose] public def bb (g : J → L) (X : I → J → ℤ) (k : L) := ∑ j, if g j=k then cr X j else 0
@[expose] public def total (X : I → J → ℤ) := ∑ i, rr X i

theorem balances (c : I → J → K) (g : J → L)
    (u : I → K → ℤ) (x : I → J → ℤ) (w : J → K → ℤ)
    (r : I → ℤ) (s : J → ℤ) (b : L → ℤ) (t : ℤ) :
    let a := arcs u x w r s b t
    (∀ i, balance (ls c g) (ld c g) a (.inl (MyersonSupport.cr i))=(∑ k,u i k)-r i) ∧
    (∀ i k, balance (ls c g) (ld c g) a (.inl (MyersonSupport.crc i k))=rc c x i k-u i k) ∧
    (∀ j k, balance (ls c g) (ld c g) a (.inl (MyersonSupport.ccc j k))=w j k-cc c x j k) ∧
    (∀ j, balance (ls c g) (ld c g) a (.inl (MyersonSupport.cc j))=s j-∑ k,w j k) ∧
    (∀ k, balance (ls c g) (ld c g) a (.inr (.inl k))=b k-∑ j,if g j=k then s j else 0) ∧
    balance (ls c g) (ld c g) a hub=t-∑ k,b k ∧
    balance (ls c g) (ld c g) a root=(∑ i,r i)-t := by
  classical
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [balance,ls,ld,arcs,MyersonSupport.cs,MyersonSupport.cd,MyersonSupport.cr,MyersonSupport.crc,MyersonSupport.ccc,MyersonSupport.cc,root,hub,
      Fintype.sum_sum_type,Fintype.sum_prod_type,←Finset.sum_ite_irrel]
    rw [sum_comm]
    simp
  · intro i k
    simp [balance,ls,ld,arcs,MyersonSupport.cs,MyersonSupport.cd,MyersonSupport.cr,MyersonSupport.crc,MyersonSupport.ccc,MyersonSupport.cc,root,hub,rc,
      Fintype.sum_sum_type,Fintype.sum_prod_type,Prod.mk.injEq,ite_and,←Finset.sum_ite_irrel]
    rw [sum_comm]
    simp
  · intro j k
    simp [balance,ls,ld,arcs,MyersonSupport.cs,MyersonSupport.cd,MyersonSupport.cr,MyersonSupport.crc,MyersonSupport.ccc,MyersonSupport.cc,root,hub,cc,
      Fintype.sum_sum_type,Fintype.sum_prod_type,Prod.mk.injEq,ite_and,←Finset.sum_ite_irrel]
  · intro j
    simp [balance,ls,ld,arcs,MyersonSupport.cs,MyersonSupport.cd,MyersonSupport.cr,MyersonSupport.crc,MyersonSupport.ccc,MyersonSupport.cc,root,hub,
      Fintype.sum_sum_type,Fintype.sum_prod_type,←Finset.sum_ite_irrel]
    rw [sum_comm]
    simp
  · intro k
    simp [balance,ls,ld,arcs,MyersonSupport.cs,MyersonSupport.cd,MyersonSupport.cr,MyersonSupport.crc,MyersonSupport.ccc,MyersonSupport.cc,root,hub,
      Fintype.sum_sum_type,Fintype.sum_prod_type]
  · simp [balance,ls,ld,arcs,MyersonSupport.cs,MyersonSupport.cd,MyersonSupport.cr,MyersonSupport.crc,MyersonSupport.ccc,MyersonSupport.cc,root,hub,
      Fintype.sum_sum_type,Fintype.sum_prod_type]
  · simp [balance,ls,ld,arcs,MyersonSupport.cs,MyersonSupport.cd,MyersonSupport.cr,MyersonSupport.crc,MyersonSupport.ccc,MyersonSupport.cc,root,hub,
      Fintype.sum_sum_type,Fintype.sum_prod_type]

@[expose] public def scaled (c : I → J → K) (g : J → L) (F : I → J → ℤ) :=
  arcs (rc c F) F (cc c F) (rr F) (cr F) (bb g F) (total F)

theorem scaled_bal (c : I → J → K) (g : J → L) (F : I → J → ℤ) (v : LV I J K L) :
    balance (ls c g) (ld c g) (scaled c g F) v=0 := by
  classical
  have h := balances c g (rc c F) F (cc c F) (rr F) (cr F) (bb g F) (total F)
  rcases v with ⟨i|⟨⟨i,k⟩|⟨⟨j,k⟩|j⟩⟩⟩|⟨k|b⟩
  · rw [show Sum.inl (Sum.inl i)=Sum.inl (MyersonSupport.cr i) from rfl,show scaled c g F=arcs (rc c F) F (cc c F) (rr F) (cr F) (bb g F) (total F) from rfl,h.1]
    rw [show (∑ k,rc c F i k)=rr F i from MyersonSupport.sum_category (c i) (F i)]
    ring
  · exact (h.2.1 i k).trans (sub_self _)
  · exact (h.2.2.1 j k).trans (sub_self _)
  · rw [show Sum.inl (Sum.inr (Sum.inr (Sum.inr j)))=Sum.inl (MyersonSupport.cc j) from rfl,show scaled c g F=arcs (rc c F) F (cc c F) (rr F) (cr F) (bb g F) (total F) from rfl,h.2.2.2.1]
    rw [show (∑ k,cc c F j k)=cr F j from MyersonSupport.sum_category (fun i=>c i j) (fun i=>F i j)]
    ring
  · exact (h.2.2.2.2.1 k).trans (sub_self _)
  · cases b
    · exact h.2.2.2.2.2.2.trans (sub_self _)
    · have he : (∑ k,bb g F k)=total F := by
        unfold bb total rr cr
        rw [sum_comm (f:=F)]
        exact MyersonSupport.sum_category g (fun j=>∑ i,F i j)
      exact h.2.2.2.2.2.1.trans (by rw [he]; ring)

-- Every balanced flow on the existing laminar graph is exactly its
-- cell matrix and the induced aggregate degrees. One shared extraction.
theorem balanced_is_scaled (c : I → J → K) (g : J → L) (z : LE I J K L → ℤ)
    (hbal : ∀ v,balance (ls c g) (ld c g) z v=0) :
    ∃ X : I → J → ℤ,scaled c g X=z := by
  classical
  let X i j := z (.inl (.inr (.inl (i,j))))
  let U i k := z (.inl (.inl (i,k)))
  let V j k := z (.inl (.inr (.inr (j,k))))
  let R i := z (.inr (.inl i))
  let S j := z (.inr (.inr (.inl j)))
  let B k := z (.inr (.inr (.inr (.inl k))))
  let T := z (.inr (.inr (.inr (.inr ()))))
  have he : arcs U X V R S B T=z := by
    funext e
    rcases e with ⟨⟨i,k⟩|⟨⟨i,j⟩|⟨j,k⟩⟩⟩|⟨i|⟨j|⟨k|u⟩⟩⟩
    all_goals rfl
  have h := balances c g U X V R S B T
  rw [he] at h
  have hU i k : rc c X i k=U i k := by have hh:=h.2.1 i k; rw [hbal] at hh; omega
  have hV j k : cc c X j k=V j k := by have hh:=h.2.2.1 j k; rw [hbal] at hh; omega
  have hR i : rr X i=R i := by
    have hh:=h.1 i
    rw [hbal,←sum_congr rfl (fun k _=>hU i k),show (∑ k,rc c X i k)=rr X i from MyersonSupport.sum_category (c i) (X i)] at hh
    omega
  have hS j : cr X j=S j := by
    have hh:=h.2.2.2.1 j
    rw [hbal,←sum_congr rfl (fun k _=>hV j k),show (∑ k,cc c X j k)=cr X j from MyersonSupport.sum_category (fun i=>c i j) (fun i=>X i j)] at hh
    omega
  have hB k : bb g X k=B k := by
    have hh:=h.2.2.2.2.1 k
    rw [hbal] at hh
    unfold bb
    simp only [hS]
    omega
  have hT : total X=T := by
    have hh:=h.2.2.2.2.2.2
    rw [hbal] at hh
    unfold total
    simp only [hR]
    omega
  refine ⟨X,?_⟩
  unfold scaled
  have heU : rc c X=U := by funext i k; exact hU i k
  have heV : cc c X=V := by funext j k; exact hV j k
  have heR : rr X=R := by funext i; exact hR i
  have heS : cr X=S := by funext j; exact hS j
  have heB : bb g X=B := by funext k; exact hB k
  rw [heU,heV,heR,heS,heB,hT,he]

public theorem factor_iff_cuts (c : I → J → K) (g : J → L) (lo hi : LE I J K L → ℤ)
    (hcap : ∀ e,0≤lo e ∧ lo e≤hi e) :
    letI : DecidableEq (LV I J K L) := Classical.decEq _
    (∃ X : I → J → ℤ,∀ e,lo e≤scaled c g X e ∧ scaled c g X e≤hi e) ↔
      ∀ S : Finset (LV I J K L),outCut (ls c g) (ld c g) lo S ≤ inCut (ls c g) (ld c g) hi S := by
  classical
  let L0 (e : LE I J K L) := (lo e).toNat
  let H0 (e : LE I J K L) := (hi e).toNat
  have hL (e : LE I J K L) : (L0 e:ℤ)=lo e := Int.toNat_of_nonneg (hcap e).1
  have hH (e : LE I J K L) : (H0 e:ℤ)=hi e := Int.toNat_of_nonneg ((hcap e).1.trans (hcap e).2)
  have hLH (e : LE I J K L) : L0 e≤H0 e := by have := hL e; have := hH e; have := hcap e; omega
  have h := bounded_flow_iff_cuts (ls c g) (ld c g) L0 H0 (fun _=>0) hLH (by simp)
  have h' : (∃ z, (∀ e,lo e≤z e ∧ z e≤hi e) ∧ ∀ v,balance (ls c g) (ld c g) z v=0) ↔
      ∀ S : Finset (LV I J K L),outCut (ls c g) (ld c g) lo S ≤ inCut (ls c g) (ld c g) hi S := by
    simpa only [hL,hH,sum_const_zero,neg_zero,zero_add] using h
  rw [←h']
  constructor
  · rintro ⟨X,hX⟩
    exact ⟨scaled c g X,hX,scaled_bal c g X⟩
  · rintro ⟨z,hz,hbal⟩
    obtain ⟨X,hX⟩ := balanced_is_scaled c g z hbal
    exact ⟨X,by rw [hX]; exact hz⟩

@[expose] public def Bracket (s a b : ℤ) : Prop := a/s≤b ∧ b≤(a+2)/s

-- Simultaneously round the two color layers, full rows and columns,
-- column partition totals, and global total. Integral cells preserved.
public theorem round_laminar (c : I → J → K) (g : J → L) (F : I → J → ℤ) 
    (hf : ∀ i j,0≤F i j ∧ F i j≤3) :
    ∃ X : I → J → ℤ,
      (∀ i j,Bracket 3 (F i j) (X i j)) ∧
      (∀ i k,Bracket 3 (rc c F i k) (rc c X i k)) ∧
      (∀ j k,Bracket 3 (cc c F j k) (cc c X j k)) ∧
      (∀ i,Bracket 3 (rr F i) (rr X i)) ∧
      (∀ j,Bracket 3 (cr F j) (cr X j)) ∧
      (∀ k,Bracket 3 (bb g F k) (bb g X k)) ∧
      Bracket 3 (total F) (total X) := by
  classical
  let W := scaled c g F
  have hn (e : LE I J K L) : 0≤W e := by
    rcases e with ⟨⟨i,k⟩|⟨⟨i,j⟩|⟨j,k⟩⟩⟩|⟨i|⟨j|⟨k|u⟩⟩⟩
    all_goals simp only [W,scaled,arcs,rc,cc,rr,cr,bb,total]
    all_goals repeat' first | apply sum_nonneg; intro _ _ | split
    all_goals first | exact (hf _ _).1 | omega
  obtain ⟨z,hz,hbal⟩ := scaled_circulation (ls c g) (ld c g)
    (fun e=>W e/3) (fun e=>(W e+2)/3) W 3 (by omega)
    (fun e=>by have h:=hn e; omega)
    (fun e=>by omega) (scaled_bal c g F)
  obtain ⟨X,hX⟩ := balanced_is_scaled c g z hbal
  have hh (e : LE I J K L) := hz e
  rw [←hX] at hh
  exact ⟨X,fun i j=>hh (.inl (.inr (.inl (i,j)))),
    fun i k=>hh (.inl (.inl (i,k))),
    fun j k=>hh (.inl (.inr (.inr (j,k)))),
    fun i=>hh (.inr (.inl i)),
    fun j=>hh (.inr (.inr (.inl j))),
    fun k=>hh (.inr (.inr (.inr (.inl k)))),
    hh (.inr (.inr (.inr (.inr ()))))⟩

-- General common denominator; original denominator-three theorem retained.
def ScaledBracket (s a b : ℤ) : Prop := a/s≤b ∧ b≤(a+s-1)/s

theorem round_laminar_scaled (c : I → J → K) (g : J → L) (F : I → J → ℤ) (s : ℤ) (hs : 0<s)
    (hf : ∀ i j,0≤F i j ∧ F i j≤s) :
    ∃ X : I → J → ℤ,
      (∀ i j,ScaledBracket s (F i j) (X i j)) ∧
      (∀ i k,ScaledBracket s (rc c F i k) (rc c X i k)) ∧
      (∀ j k,ScaledBracket s (cc c F j k) (cc c X j k)) ∧
      (∀ i,ScaledBracket s (rr F i) (rr X i)) ∧
      (∀ j,ScaledBracket s (cr F j) (cr X j)) ∧
      (∀ k,ScaledBracket s (bb g F k) (bb g X k)) ∧
      ScaledBracket s (total F) (total X) := by
  classical
  let W := scaled c g F
  have hn (e : LE I J K L) : 0≤W e := by
    rcases e with ⟨⟨i,k⟩|⟨⟨i,j⟩|⟨j,k⟩⟩⟩|⟨i|⟨j|⟨k|u⟩⟩⟩
    all_goals simp only [W,scaled,arcs,rc,cc,rr,cr,bb,total]
    all_goals repeat' first | apply sum_nonneg; intro _ _ | split
    all_goals first | exact (hf _ _).1 | omega
  obtain ⟨z,hz,hbal⟩ := scaled_circulation (ls c g) (ld c g)
    (fun e=>W e/s) (fun e=>(W e+s-1)/s) W s hs
    (fun e=>Int.ediv_nonneg (hn e) hs.le)
    (fun e=>by
      have h0 := Int.emod_nonneg (W e) (by omega : s≠0)
      have h1 := Int.ediv_mul_add_emod (W e) s
      have h2 := Int.emod_lt_of_pos (W e+s-1) hs
      have h3 := Int.ediv_mul_add_emod (W e+s-1) s
      rw [mul_comm s (W e/s),mul_comm s ((W e+s-1)/s)]
      constructor <;> linarith) (scaled_bal c g F)
  obtain ⟨X,hX⟩ := balanced_is_scaled c g z hbal
  have hh (e : LE I J K L) := hz e
  rw [←hX] at hh
  exact ⟨X,fun i j=>hh (.inl (.inr (.inl (i,j)))),
    fun i k=>hh (.inl (.inl (i,k))),
    fun j k=>hh (.inl (.inr (.inr (j,k)))),
    fun i=>hh (.inr (.inl i)),
    fun j=>hh (.inr (.inr (.inl j))),
    fun k=>hh (.inr (.inr (.inr (.inl k)))),
    hh (.inr (.inr (.inr (.inr ()))))⟩

end MyersonSupportLaminarRound
#print axioms MyersonSupportLaminarRound.round_laminar

#print axioms MyersonSupportLaminarRound.round_laminar_scaled

#print axioms MyersonSupportLaminarRound.balanced_is_scaled
#print axioms MyersonSupportLaminarRound.factor_iff_cuts
