module
public import Geometry

namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportBlockFactor
variable {n : ℕ}

public theorem color_sum (a : ix n → ℤ) (ha : ∀ j,0 ≤ a j ∧ a j ≤ 2) :
    (∑ j,a j)=cnt a 1+2*cnt a 2 := by
  unfold cnt
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h := ha j
  have e : a j=0 ∨ a j=1 ∨ a j=2 := by omega
  rcases e with e|e|e <;> norm_num [I,e]

@[expose] public def lowRows (A : ix n → ix n → ℤ) (R : Finset (ix n)) : Finset (ix n) :=
  univ.filter (fun i=>i∉R ∧ cnt (A i) 1 ≤ 2)
@[expose] public def Long (A : ix n → ix n → ℤ) (R : Finset (ix n)) (i : ix n) : Prop :=
  i∈lowRows A R ∧ 3*((lowRows A R).card:ℤ) ≤ cnt (A i) 2
@[expose] public def markedTwo (A : ix n → ix n → ℤ) (R : Finset (ix n)) (i j : ix n) : ℤ :=
  I (i∉R ∧ A i j=2)
@[expose] public def markedTwoCol (A : ix n → ix n → ℤ) (R : Finset (ix n)) (j : ix n) : ℤ :=
  ∑ i,markedTwo A R i j

-- No sorted long-row selection is required. The threshold is 3 times
-- the total number of low-one marked rows, including the short rows.
theorem marked_two_round (A : ix n → ix n → ℤ) (R : Finset (ix n))
    (g : ix n → Bool) (ha : Residues A) (hm : Margins A 0) :
    ∃ X : ix n → ix n → ℤ,
      (∀ i j,0 ≤ X i j ∧ X i j ≤ markedTwo A R i j) ∧
      (∀ i∈R, rowLoad X i=0) ∧
      (∀ i, Long A R i → 3*rowLoad X i=cnt (A i) 2-cnt (A i) 1+3) ∧
      (∀ i,i∉R → ¬Long A R i →
        cnt (A i) 2-2 ≤ 3*rowLoad X i ∧ 3*rowLoad X i ≤ cnt (A i) 2+2) ∧
      (∀ j,markedTwoCol A R j-2 ≤ 3*colLoad X j ∧
        3*colLoad X j ≤ markedTwoCol A R j+3) ∧
      (∀ k, (∑ j,if g j=k then markedTwoCol A R j else 0)-2 ≤ 3*blockLoad g X k ∧
        3*blockLoad g X k ≤ (∑ j,if g j=k then markedTwoCol A R j else 0)+
          3*((lowRows A R).card:ℤ)+2) := by
  classical
  let q : ℤ := (lowRows A R).card
  let D : ℤ := n.factorial
  let a (i : ix n) := cnt (A i) 1
  let b (i : ix n) := cnt (A i) 2
  let E (i : ix n) := if Long A R i then (D/b i)*(3-a i) else 0
  let F (i j : ix n) := markedTwo A R i j*(D+E i)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.factorial_pos n
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hab (i : ix n) : 0 ≤ a i ∧ 0 ≤ b i ∧ b i ≤ (n:ℤ) ∧ (a i+2*b i)%3=0 := by
    have ha0 := cnt_nn (A i) 1
    have hb0 := cnt_nn (A i) 2
    have hz0 := cnt_nn (A i) 0
    have ht := cnt_sum (A i) (ha i)
    have hm' := hm.1 i
    rw [color_sum (A i) (ha i)] at hm'
    exact ⟨ha0,hb0,by dsimp [b]; omega,hm'⟩
  have hlong (i : ix n) (hi : Long A R i) :
      i∉R ∧ a i ≤ 2 ∧ 1 ≤ q ∧ 3*q ≤ b i := by
    have hh : i∉R ∧ a i ≤ 2 := by simpa [lowRows,a] using hi.1
    have hcard : 0 < (lowRows A R).card := card_pos.mpr ⟨i,hi.1⟩
    exact ⟨hh.1,hh.2,by dsimp [q]; exact_mod_cast hcard,hi.2⟩
  have hE0 (i : ix n) : 0 ≤ E i := by
    by_cases hi : Long A R i
    · have hl := hlong i hi
      have hb := (hab i).2.1
      simp [E,hi]
      exact mul_nonneg (Int.ediv_nonneg hD.le hb) (by omega)
    · simp [E,hi]
  have hEB (i : ix n) (hi : Long A R i) : E i*b i=D*(3-a i) := by
    have hl := hlong i hi
    have hb := hab i
    have hpos : 0 < b i := by omega
    have hcast : (b i).toNat ≤ n := by omega
    have hnat : 0 < (b i).toNat := by omega
    have hdvd : b i ∣ D := by
      have hd := Nat.dvd_factorial hnat hcast
      have hh : ((b i).toNat:ℤ) ∣ (n.factorial:ℤ) := Int.ofNat_dvd.mpr hd
      rwa [Int.toNat_of_nonneg hpos.le] at hh
    have hc := Int.ediv_mul_cancel hdvd
    simp only [E,hi,if_true]
    calc
      D / b i*(3-a i)*b i = (D/b i*b i)*(3-a i) := by ring
      _ = _ := by rw [hc]
  have hEq (i : ix n) (hi : Long A R i) : q*E i ≤ D := by
    have hl := hlong i hi
    have hh := hEB i hi
    have he := hE0 i
    have ha0 := (hab i).1
    have hmul := mul_le_mul_of_nonneg_right hl.2.2.2 he
    have hmul2 := mul_nonneg hD.le ha0
    nlinarith
  have hEle (i : ix n) : E i ≤ D := by
    by_cases hi : Long A R i
    · have hq' := (hlong i hi).2.2.1
      have he := hE0 i
      have h := hEq i hi
      have hm := mul_le_mul_of_nonneg_right hq' he
      nlinarith
    · simp [E,hi,hD.le]
  have hcell (i j : ix n) : 0 ≤ F i j ∧ F i j ≤ (3*D)*markedTwo A R i j := by
    have h0 := hE0 i
    have h1 := hEle i
    by_cases e : i∉R ∧ A i j=2 <;> simp [F,markedTwo,I,e] <;> omega
  have hrowCap (i : ix n) : (∑ j,markedTwo A R i j)=if i∈R then 0 else b i := by
    by_cases hi : i∈R <;> simp [markedTwo,I,hi,b,cnt]
  have hrowF (i : ix n) : rowLoad F i=(if i∈R then 0 else b i)*(D+E i) := by
    unfold rowLoad F
    rw [←sum_mul,hrowCap]
  have hrowLong (i : ix n) (hi : Long A R i) :
      rowLoad F i=D*(b i-a i+3) := by
    rw [hrowF,if_neg (hlong i hi).1]
    have he := hEB i hi
    nlinarith
  have hrowOther (i : ix n) (hi : i∉R) (hl : ¬Long A R i) : rowLoad F i=D*b i := by
    rw [hrowF,if_neg hi]
    simp [E,hl,mul_comm]
  have hrowMod (i : ix n) : (b i-a i+3)%3=0 := by
    have h := hab i
    omega
  let lr (i : ix n) := if i∈R then 0 else if Long A R i then (b i-a i+3)/3 else b i/3
  let ur (i : ix n) := if i∈R then 0 else if Long A R i then (b i-a i+3)/3 else (b i+2)/3
  let B (j : ix n) := markedTwoCol A R j
  let C (k : Bool) := ∑ j,if g j=k then B j else 0
  let lc (j : ix n) := B j/3
  let uc (j : ix n) := (B j+3)/3
  let lb (k : Bool) := C k/3
  let ub (k : Bool) := (C k+3*q+2)/3
  have hB0 (j : ix n) : 0 ≤ B j := sum_nonneg (fun i _=>(ind_bounds _).1)
  have hC0 (k : Bool) : 0 ≤ C k := by
    apply sum_nonneg
    intro j _
    split
    · exact hB0 j
    · omega
  have hlr (i : ix n) : 0 ≤ lr i := by
    have hh := hab i
    by_cases hi : i∈R
    · simp [lr,hi]
    · by_cases hl : Long A R i
      · have he := hlong i hl
        simp [lr,hi,hl]
        omega
      · simp [lr,hi,hl]
        omega
  have hr (i : ix n) : (3*D)*lr i ≤ rowLoad F i ∧ rowLoad F i ≤ (3*D)*ur i := by
    by_cases hi : i∈R
    · simp [lr,ur,hi,hrowF]
    · by_cases hl : Long A R i
      · rw [hrowLong i hl]
        simp only [lr,ur,hi,hl,if_false,if_true]
        have hmod := hrowMod i
        have hh : 3*((b i-a i+3)/3)=b i-a i+3 := by omega
        constructor <;> nlinarith
      · rw [hrowOther i hi hl]
        simp only [lr,ur,hi,hl,if_false]
        have he : 3*(b i/3) ≤ b i ∧ b i ≤ 3*((b i+2)/3) := by omega
        have h1 := mul_le_mul_of_nonneg_left he.1 hD.le
        have h2 := mul_le_mul_of_nonneg_left he.2 hD.le
        constructor <;> nlinarith
  let Z (j : ix n) := ∑ i,markedTwo A R i j*E i
  have hZ0 (j : ix n) : 0 ≤ Z j := sum_nonneg (fun i _=>mul_nonneg (ind_bounds _).1 (hE0 i))
  have hZ (j : ix n) : Z j ≤ D := by
    by_cases hq0 : q=0
    · have hh (i : ix n) : E i=0 := by
        by_cases hi : Long A R i
        · have := (hlong i hi).2.2.1
          omega
        · simp [E,hi]
      simp [Z,hh,hD.le]
    · have hh : q*Z j ≤ D*q := by
        unfold Z
        rw [mul_sum,show q=(∑ i,I (i∈lowRows A R)) by rw [MyersonSupportZeroBoost.sum_indicator],mul_sum]
        apply sum_le_sum
        intro i _
        by_cases hi : Long A R i
        · have he := hEq i hi
          have hl := hi.1
          by_cases e : i∉R ∧ A i j=2
          · simpa [markedTwo,I,e,hl] using he
          · simp [markedTwo,I,e,hl,hD.le]
        · simp [E,hi]
          exact mul_nonneg hD.le (ind_bounds _).1
      have he : 0 < q := by omega
      exact (Int.mul_le_mul_left he).mp (by simpa [mul_comm] using hh)
  have hcolF (j : ix n) : colLoad F j=D*B j+Z j := by
    unfold colLoad F Z B markedTwoCol
    simp_rw [mul_add]
    rw [sum_add_distrib,←sum_mul]
    ring
  have hc (j : ix n) : (3*D)*lc j ≤ colLoad F j ∧ colLoad F j ≤ (3*D)*uc j := by
    rw [hcolF]
    have h0 := hZ0 j
    have h1 := hZ j
    have he : 3*(B j/3) ≤ B j ∧ B j+1 ≤ 3*((B j+3)/3) := by omega
    have h2 := mul_le_mul_of_nonneg_left he.1 hD.le
    have h3 := mul_le_mul_of_nonneg_left he.2 hD.le
    dsimp [lc,uc]
    constructor <;> nlinarith
  have hZsum : (∑ j,Z j) ≤ 3*D*q := by
    unfold Z
    rw [sum_comm]
    have he : (∑ i,(∑ j,markedTwo A R i j*E i)) ≤ ∑ i,3*D*I (i∈lowRows A R) := by
      apply sum_le_sum
      intro i _
      rw [←sum_mul,hrowCap]
      by_cases hi : Long A R i
      · have hl := hlong i hi
        have he := hEB i hi
        have h0 := (hab i).1
        have hh := mul_nonneg hD.le h0
        simp [hl.1,I,hi.1]
        nlinarith
      · simp [E,hi]
        exact mul_nonneg (by omega) (ind_bounds _).1
    rw [←mul_sum,MyersonSupportZeroBoost.sum_indicator] at he
    exact he
  have hblockF (k : Bool) : blockLoad g F k=D*C k+∑ j,if g j=k then Z j else 0 := by
    unfold blockLoad C
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases e : g j=k <;> simp [e,hcolF]
  have hb (k : Bool) : (3*D)*lb k ≤ blockLoad g F k ∧ blockLoad g F k ≤ (3*D)*ub k := by
    rw [hblockF]
    have h0 : 0 ≤ ∑ j,if g j=k then Z j else 0 := by
      apply sum_nonneg
      intro j _
      split
      · exact hZ0 j
      · omega
    have h1 : (∑ j,if g j=k then Z j else 0) ≤ 3*D*q := by
      apply le_trans _ hZsum
      apply sum_le_sum
      intro j _
      by_cases e : g j=k <;> simp [e,hZ0 j]
    have he : 3*(C k/3) ≤ C k ∧ C k+3*q ≤ 3*((C k+3*q+2)/3) := by omega
    have h2 := mul_le_mul_of_nonneg_left he.1 hD.le
    have h3 := mul_le_mul_of_nonneg_left he.2 hD.le
    dsimp [lb,ub]
    constructor <;> nlinarith
  obtain ⟨X,hX,hxr,hxc,hxb⟩ := round_blocks g F (3*D) (by omega) (markedTwo A R)
    lr ur lc uc lb ub ⟨hlr,fun j=>Int.ediv_nonneg (hB0 j) (by decide),fun k=>Int.ediv_nonneg (hC0 k) (by decide)⟩ hcell hr hc hb
  refine ⟨X,hX,?_,?_,?_,?_,?_⟩
  · intro i hi
    have h := hxr i
    simp [lr,ur,hi] at h
    omega
  · intro i hi
    have h := hxr i
    have hl := hlong i hi
    have hm := hrowMod i
    simp [lr,ur,hl.1,hi] at h
    change 3*rowLoad X i=b i-a i+3
    omega
  · intro i hi hl
    have h := hxr i
    simp [lr,ur,hi,hl] at h
    change b i-2 ≤ 3*rowLoad X i ∧ 3*rowLoad X i ≤ b i+2
    omega
  · intro j
    have h := hxc j
    change B j/3 ≤ colLoad X j ∧ colLoad X j ≤ (B j+3)/3 at h
    change B j-2 ≤ 3*colLoad X j ∧ 3*colLoad X j ≤ B j+3
    omega
  · intro k
    have h := hxb k
    change C k/3 ≤ blockLoad g X k ∧ blockLoad g X k ≤ (C k+3*q+2)/3 at h
    change C k-2 ≤ 3*blockLoad g X k ∧ 3*blockLoad g X k ≤ C k+3*q+2
    omega

end MyersonSupportNested
#print axioms MyersonSupportNested.marked_two_round


namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportBlockFactor
variable {n : ℕ}

def trimTwo (m : ℕ) (F y : ℤ) : ℤ := min y ((2*(m:ℤ)+3-F)/2)
def chooseOne (a F t y : ℤ) : ℤ := max F (min a (t-y))
def posRepair (t x y : ℤ) : ℤ := max 0 (t-x-y)
def negRepair (t x y : ℤ) : ℤ := max 0 (x+y-t)

-- Exact per-row choice for both multiplicity branches. All C ones remain
-- selected; any trim is paid by a genuine outside two.
theorem marked_row_choice (m : ℕ) (f q a b z F y yC : ℤ)
    (hm : 6 ≤ m) (hf : 4 ≤ f ∧ f ≤ (m:ℤ))
    (hq : 0 ≤ q ∧ 2*q+5 ≤ 2*(m:ℤ)+3)
    (hcounts : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ z ∧ a+b+z=3*(m:ℤ)+2)
    (hmod : (a+2*b)%3=0)
    (hF : 0 ≤ F ∧ F ≤ a ∧ F+yC ≤ f)
    (hy : 0 ≤ yC ∧ yC ≤ y ∧ y ≤ b)
    (long : Bool)
    (hl : long=true → a ≤ 2 ∧ 3*y=b-a+3)
    (hs : long=false → b-2 ≤ 3*y ∧ 3*y ≤ b+2 ∧ (a ≤ 2 → b < 3*q)) :
    let P := 2*(m:ℤ)+3
    let t := (2*a+b+3)/3
    let Y := trimTwo m F y
    let x := chooseOne a F t Y
    let U := posRepair t x Y
    let V := negRepair t x Y
    0 ≤ Y ∧ yC ≤ Y ∧ Y ≤ y ∧ F ≤ x ∧ x ≤ a ∧
    0 ≤ U ∧ 0 ≤ V ∧ x+Y=t+V-U ∧ Y ≤ P-t-2*U-V ∧
    3*V ≤ F ∧ U ≤ 1 ∧
    (0 < U → a ≤ 2 ∧ long=false) ∧
    (Y < y → a-F ≤ F-2) ∧
    (b ≤ f-2 → Y=y) ∧
    (a-F ≥ F-1 → a-F ≤ 3*(x-F)) := by
  dsimp
  let P := 2*(m:ℤ)+3
  let t := (2*a+b+3)/3
  let Y := trimTwo m F y
  let x := chooseOne a F t Y
  let U := posRepair t x Y
  let V := negRepair t x Y
  change 0 ≤ Y ∧ yC ≤ Y ∧ Y ≤ y ∧ F ≤ x ∧ x ≤ a ∧
    0 ≤ U ∧ 0 ≤ V ∧ x+Y=t+V-U ∧ Y ≤ P-t-2*U-V ∧
    3*V ≤ F ∧ U ≤ 1 ∧ (0 < U → a ≤ 2 ∧ long=false) ∧
    (Y < y → a-F ≤ F-2) ∧ (b ≤ f-2 → Y=y) ∧
    (a-F ≥ F-1 → a-F ≤ 3*(x-F))
  have ht : 3*t=2*a+b+3 := by dsimp [t]; omega
  have hY : 0 ≤ Y ∧ yC ≤ Y ∧ Y ≤ y ∧ F+2*Y ≤ P := by
    dsimp [Y,trimTwo,P]
    omega
  have hx : F ≤ x ∧ x ≤ a := by dsimp [x,chooseOne]; omega
  have huv : 0 ≤ U ∧ 0 ≤ V ∧ x+Y=t+V-U := by dsimp [U,V,posRepair,negRepair]; omega
  have hcap : x+2*Y+3*U ≤ P → Y ≤ P-t-2*U-V := by omega
  have hlong (hL : long=true) : Y=y ∧ x=a ∧ U=0 ∧ V=0 ∧ t+y ≤ P := by
    have hh := hl hL
    have htp : t+y ≤ P := by dsimp [P]; omega
    have he : t-y=a := by omega
    have hFy : F+2*y ≤ P := by omega
    have hYe : Y=y := by dsimp [Y,trimTwo,P] at *; omega
    have hxe : x=a := by dsimp [x,chooseOne]; omega
    have hU : U=0 := by dsimp [U,posRepair]; omega
    have hV : V=0 := by dsimp [V,negRepair]; omega
    exact ⟨hYe,hxe,hU,hV,htp⟩
  have hshort (hS : long=false) : t+y ≤ P ∧ 2*a+1 ≤ 3*(t-Y) := by
    have hh := hs hS
    constructor
    · dsimp [P]; omega
    · omega
  have htrim (hS : long=false) (hT : Y<y) : t-Y ≤ F ∧ a-F ≤ F-2 := by
    have hh := hshort hS
    have hsr := hs hS
    have he : Y=(P-F)/2 := by dsimp [Y,trimTwo,P] at *; omega
    have hFbig : P < F+2*y := by dsimp [Y,trimTwo,P] at *; omega
    constructor <;> dsimp [P] at * <;> omega
  have hnoU (hS : long=false) (hT : Y<y) : U=0 := by
    have hh := (htrim hS hT).1
    dsimp [U,posRepair]; omega
  have hUpos (hS : long=false) (hU : 0<U) : a ≤ 2 ∧ U=1 ∧ x=a ∧ Y=y ∧ y ≤ q ∧ V=0 := by
    have hsr := hs hS
    have hYe : Y=y := by
      by_contra he
      have hu0 := hnoU hS (by omega)
      omega
    have hxe : x=a := by
      have hU' : x+Y<t := by dsimp [U,posRepair] at hU; omega
      dsimp [x,chooseOne] at *
      omega
    have ha2 : a ≤ 2 := by
      have hU' : a+y<t := by dsimp [U,posRepair] at hU; omega
      omega
    have hyq : y ≤ q := by have := hsr.2.2 ha2; omega
    have hV : V=0 := by dsimp [V,negRepair,U,posRepair] at *; omega
    have hu1 : U=1 := by dsimp [U,posRepair] at *; omega
    exact ⟨ha2,hu1,hxe,hYe,hyq,hV⟩
  have hVp (hS : long=false) (hV : 0<V) : x=F ∧ U=0 := by
    have hh := hshort hS
    have hV' : x+Y>t := by dsimp [V,negRepair] at hV; omega
    constructor
    · dsimp [x,chooseOne] at *
      omega
    · dsimp [U,posRepair]
      omega
  have hpositive : x+2*Y+3*U ≤ P := by
    cases long
    · rename_i _
      by_cases hU : 0<U
      · have hh := hUpos rfl hU
        dsimp [P]
        omega
      · by_cases hV : 0<V
        · have hh := hVp rfl hV
          omega
        · have hh := hshort rfl
          omega
    · have hh := hlong rfl
      omega
  refine ⟨hY.1,hY.2.1,hY.2.2.1,hx.1,hx.2,huv.1,huv.2.1,huv.2.2,hcap hpositive,?_,?_,?_,?_,?_,?_⟩
  · cases long
    · by_cases hV : 0<V
      · have hv := hVp rfl hV
        have ht' := (hshort rfl).2
        omega
      · omega
    · have hh := hlong rfl
      omega
  · cases long
    · by_cases hU : 0<U
      · have hh := hUpos rfl hU
        omega
      · omega
    · have hh := hlong rfl
      omega
  · intro hU
    cases long
    · exact ⟨(hUpos rfl hU).1,rfl⟩
    · have hh := hlong rfl
      omega
  · intro hT
    cases long
    · exact (htrim rfl hT).2
    · have hh := hlong rfl
      omega
  · intro hb
    cases long
    · have hsr := hs rfl
      have hFy : F+2*y ≤ P := by dsimp [P]; omega
      dsimp [Y,trimTwo,P] at *
      omega
    · exact (hlong rfl).1
  · intro hgood
    cases long
    · have hh := (hshort rfl).2
      dsimp [x,chooseOne] at *
      omega
    · have hh := hlong rfl
      omega

theorem trim_near_row (m : ℕ) (f a b z F y : ℤ)
    (hm : 6 ≤ m) (hf : 4 ≤ f ∧ f ≤ (m:ℤ) ∧ f%3=1)
    (ha : a=3*(m:ℤ)+1-f) (hb : b=f-1) (hz : z=2) (hF : F=0)
    (hy : b-2 ≤ 3*y ∧ 3*y ≤ b+2) :
    let t := (2*a+b+3)/3
    let Y := trimTwo m F y
    let x := chooseOne a F t Y
    let U := posRepair t x Y
    let V := negRepair t x Y
    Y=(f-1)/3 ∧ 3*x=2*a+3 ∧ U=0 ∧ V=0 := by
  dsimp [trimTwo,chooseOne,posRepair,negRepair]
  omega

-- Choose exactly the surviving subset of already rounded outside twos;
-- no bit is inserted, and every C bit is preserved.
theorem trim_row_bits (A : ix n → ℤ) (c : ix n → ℤ) (X : ix n → ℤ)
    (Y : ℤ)
    (hx : ∀ j,0 ≤ X j ∧ X j ≤ I (A j=2))
    (hY : (∑ j, I (c j=2)*X j) ≤ Y ∧ Y ≤ ∑ j,X j) :
    ∃ Z : ix n → ℤ,
      (∀ j,0 ≤ Z j ∧ Z j ≤ X j) ∧
      (∀ j,c j=2 → Z j=X j) ∧ (∑ j,Z j)=Y := by
  classical
  let S := univ.filter (fun j=>c j≠2 ∧ X j=1)
  let C := ∑ j,I (c j=2)*X j
  have hx01 (j : ix n) : X j=0 ∨ X j=1 := by
    have h := hx j
    have h1 := ind_bounds (A j=2)
    omega
  have hsum : (∑ j,X j)=C+(S.card:ℤ) := by
    rw [←MyersonSupportZeroBoost.sum_indicator S]
    unfold C
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases hx01 j with e|e <;> by_cases h : c j=2 <;> simp [S,I,e,h]
  have ht : (Y-C).toNat ≤ S.card := by omega
  obtain ⟨T,hTS,hT⟩ := exists_subset_card_eq ht
  let Z (j : ix n) := if c j=2 then X j else I (j∈T)
  have hsub (j : ix n) : 0 ≤ Z j ∧ Z j ≤ X j := by
    by_cases e : c j=2
    · simp [Z,e,(hx j).1]
    · by_cases h : j∈T
      · have hs : c j≠2 ∧ X j=1 := by simpa [S] using hTS h
        simp [Z,e,I,h,hs.2]
      · simp [Z,e,I,h,(hx j).1]
  refine ⟨Z,hsub,fun j h=>by simp [Z,h],?_⟩
  have hsplit (j : ix n) : Z j=I (c j=2)*X j+I (j∈T) := by
    by_cases e : c j=2
    · have hn : j∉T := by
        intro h
        have hs : c j≠2 ∧ X j=1 := by simpa [S] using hTS h
        exact hs.1 e
      simp [Z,e,I,hn]
    · simp [Z,e,I]
  simp_rw [hsplit]
  rw [sum_add_distrib,MyersonSupportZeroBoost.sum_indicator,hT]
  change C+((Y-C).toNat:ℤ)=Y
  omega

end MyersonSupportNested
#print axioms MyersonSupportNested.marked_row_choice
#print axioms MyersonSupportNested.trim_near_row
#print axioms MyersonSupportNested.trim_row_bits


namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportBlockFactor
variable {n : ℕ}

@[expose] public noncomputable def ordRows (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : Finset (ix n) :=
  by classical exact univ.filter (fun i=>r i≠0 ∧ repeated (A i) c)

public theorem ordRows_mem (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (i : ix n) :
    i∈ordRows A r c ↔ r i≠0 ∧ repeated (A i) c := by
  classical
  simp [ordRows]

public theorem ordRows_card (A : ix n → ix n → ℤ) (r c : ix n → ℤ) :
    ((ordRows A r c).card:ℤ)=repeatCount A r c := by
  classical
  rw [←MyersonSupportZeroBoost.sum_indicator (ordRows A r c)]
  unfold repeatCount
  apply sum_congr rfl
  intro i _
  simp [ordRows_mem]

theorem lowRows_card_eq (A : ix n → ix n → ℤ) (r c : ix n → ℤ) :
    ((lowRows A (ordRows A r c)).card:ℤ)=lowCount A r c := by
  classical
  rw [←MyersonSupportZeroBoost.sum_indicator (lowRows A (ordRows A r c))]
  unfold lowCount
  apply sum_congr rfl
  intro i _
  simp [lowRows,ordRows_mem,Marked]

public theorem lowRows_T_bound (A : ix n → ix n → ℤ) (r c u v : ix n → ℤ)
    (ha : Residues A) (h2 : WeakCert (Tr (opp A)) u v)
    (hJ : ∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2)
    (hR : ∀ i, r i≠0 ∧ repeated (A i) c → v i≠2) :
    ((lowRows A (ordRows A r c)).card:ℤ)+cnt v 2 ≤ (n:ℤ)-repeatCount A r c := by
  classical
  let R := ordRows A r c
  have hs := h2.2.2.2.1
  have hj := h2.2.2.2.2.2.2.1
  have hp (i : ix n) : I (i∈lowRows A R)+I (v i=2) ≤ 1-I (i∈R) := by
    by_cases e : v i=2
    · have hn : i∉R := fun h=>hR i ((ordRows_mem A r c i).1 h) e
      have hinside := (secCols_inColor A c u v ha hJ i).1 e
      have hsplit := split_color (A i) c 1
      have hnonneg := outColor_nn (A i) c 1
      have hlow : ¬cnt (A i) 1 ≤ 2 := by omega
      simp [I,lowRows,e,hn,hlow]
    · by_cases h : i∈R
      · simp [I,lowRows,e,h]
      · simp [I,lowRows,e,h]
        split <;> omega
  have hp' := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hp i)
  rw [sum_add_distrib,sum_sub_distrib,MyersonSupportZeroBoost.sum_indicator,MyersonSupportZeroBoost.sum_indicator] at hp'
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hp'
  change ((lowRows A R).card:ℤ)+cnt v 2 ≤ (n:ℤ)-(R.card:ℤ) at hp'
  rw [show (R.card:ℤ)=repeatCount A r c from ordRows_card A r c] at hp'
  exact hp'

-- A single threshold works even for the former separate r=2,3 branches.
public theorem canonical_thresholds (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hm6 : 6 ≤ m)
    (ha : Residues A) (hm : Margins A 0)
    (r c u v : ix n → ℤ)
    (h1 : WeakCert A r c) (h2 : WeakCert (Tr (opp A)) u v)
    (hJ : ∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2)
    (hR : ∀ i, r i≠0 ∧ repeated (A i) c → v i≠2)
    (hf4 : 4 ≤ cnt c 2)
    (hhit : hitCount A c v ≤ repeatCount (Tr (opp A)) u v-3*cnt v 2+1) :
    let h := repeatCount A r c
    let f := cnt c 2
    let j := repeatCount (Tr (opp A)) u v
    let rr := (n:ℤ)-h
    let N := (n:ℤ)-f
    let q := ((lowRows A (ordRows A r c)).card:ℤ)
    let r0 := rr-nearCount A r c
    let b := badCount A r c v
    f ≤ (m:ℤ) ∧ 1 ≤ rr ∧ 2*q+5 ≤ 2*(m:ℤ)+3 ∧
    0 ≤ N-3*q-7 ∧ 0 ≤ 3*N-2*j-9*q-13 ∧
    (h<2*(m:ℤ)+3 → 6*q ≤ h-3*f+6 ∧ 3*f-1 ≤ h-r0 ∧ cnt v 2+3*b+8 ≤ h-r0) := by
  dsimp
  let h := repeatCount A r c
  let f := cnt c 2
  let j := repeatCount (Tr (opp A)) u v
  let rr := (n:ℤ)-h
  let N := (n:ℤ)-f
  let q := ((lowRows A (ordRows A r c)).card:ℤ)
  let r0 := rr-nearCount A r c
  let b := badCount A r c v
  change f ≤ (m:ℤ) ∧ 1 ≤ rr ∧ 2*q+5 ≤ 2*(m:ℤ)+3 ∧
    0 ≤ N-3*q-7 ∧ 0 ≤ 3*N-2*j-9*q-13 ∧
    (h<2*(m:ℤ)+3 → 6*q ≤ h-3*f+6 ∧ 3*f-1 ≤ h-r0 ∧ cnt v 2+3*b+8 ≤ h-r0)
  have hh : 3*f ≤ h := h1.2.2.2.2.2.2.1
  have hle : h ≤ (n:ℤ) := repeatCount_le_size A r c
  have hfm : f%3=1 := h1.2.2.2.2.1
  have h4 : 4 ≤ f := hf4
  have hjf : j ≤ f := secCols_le_primary A c u v hJ
  have hs := h2.2.2.2.1
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqT : q+cnt v 2 ≤ rr := lowRows_T_bound A r c u v ha h2 hJ hR
  have hsum : h+rr=(n:ℤ) := by dsimp [rr]; ring
  have hN : N=(n:ℤ)-f := rfl
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  all_goals
    by_cases hr4 : 4 ≤ rr
    · have hh' := canonical_resource_bounds A m hn hm6 ha hm r c u v h1 h2 hJ hR hf4 hhit hr4
      dsimp at hh'
      rw [←lowRows_card_eq A r c] at hh'
      change 2*j*(q-1) ≤ h-3*f ∧ 6*q ≤ h-3*f+6 ∧
        (h<2*(m:ℤ)+3 → 3*f-1 ≤ h-r0 ∧ cnt v 2+3*b+8 ≤ h-r0) at hh'
      first | omega | (intro hlo; exact ⟨hh'.2.1,(hh'.2.2 hlo).1,(hh'.2.2 hlo).2⟩)
    · first | omega | (intro hlo; omega)

-- Convert the target of a concrete line to its residue counts.
theorem positive_target_counts (a : ix n → ℤ) (m : ℕ)
    (ha : ∀ j,0 ≤ a j ∧ a j ≤ 2) (hm : (∑ j,a j)%3=0) :
    target a (2*m+3) (2*m)=(2*cnt a 1+cnt a 2+3)/3 := by
  have ht := target_exact a (2*m+3) (2*m) ha (by rw [hm]; push_cast; omega)
  have hmass : (∑ j,mass (a j))=2*cnt a 1+cnt a 2 := by
    unfold cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h := ha j
    have e : a j=0 ∨ a j=1 ∨ a j=2 := by omega
    rcases e with e|e|e <;> norm_num [mass,I,e]
  rw [hmass] at ht
  push_cast at ht
  omega

-- Row profiles after trimming, still before allocation of column repairs.
-- The Boolean Long flag is the actual threshold of the proven rounding.
public structure MarkedProfiles (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ) (m : ℕ) where
  X0 : ix n → ix n → ℤ
  X : ix n → ix n → ℤ
  x : ix n → ℤ
  ur : ix n → ℤ
  vr : ix n → ℤ
  rawBits : ∀ i j, 0 ≤ X0 i j ∧ X0 i j ≤ markedTwo A R i j
  trimBits : ∀ i j, 0 ≤ X i j ∧ X i j ≤ X0 i j
  preserveC : ∀ i j,c j=2 → X i j=X0 i j
  ordinaryZero : ∀ i∈R,x i=0 ∧ ur i=0 ∧ vr i=0
  rowQuotas : ∀ i,i∉R →
    inColor (A i) c 1 ≤ x i ∧ x i ≤ cnt (A i) 1 ∧
    0 ≤ ur i ∧ ur i ≤ 1 ∧ 0 ≤ vr i ∧ 3*vr i ≤ inColor (A i) c 1 ∧
    x i+rowLoad X i=target (A i) (2*m+3) (2*m)+vr i-ur i ∧
    rowLoad X i ≤ ((2*m+3:ℕ):ℤ)-target (A i) (2*m+3) (2*m)-2*ur i-vr i
  positiveShort : ∀ i,0<ur i → i∈lowRows A R ∧ ¬Long A R i
  trimBad : ∀ i j,X i j<X0 i j → outColor (A i) c 1 ≤ inColor (A i) c 1-2
  noTrimSmallTwo : ∀ i,cnt (A i) 2 ≤ cnt c 2-2 → ∀ j,X i j=X0 i j
  goodOne : ∀ i,i∉R → outColor (A i) c 1 ≥ inColor (A i) c 1-1 →
    outColor (A i) c 1 ≤ 3*(x i-inColor (A i) c 1)
  nearOne : ∀ i,i∉R → Near (A i) c →
    3*x i=2*cnt (A i) 1+3 ∧ ur i=0 ∧ vr i=0
  roundedCol : ∀ j,markedTwoCol A R j-2 ≤ 3*colLoad X0 j ∧
    3*colLoad X0 j ≤ markedTwoCol A R j+3
  roundedBlock : ∀ k : Bool,
    (∑ j,if (decide (c j=2):Bool)=k then markedTwoCol A R j else 0)-2 ≤
      3*blockLoad (fun j=>decide (c j=2)) X0 k ∧
    3*blockLoad (fun j=>decide (c j=2)) X0 k ≤
      (∑ j,if (decide (c j=2):Bool)=k then markedTwoCol A R j else 0)+3*((lowRows A R).card:ℤ)+2

-- This constructs actual bits, not a scalar profile whose realizability
-- would be another unproved assumption.
public theorem make_marked_profiles (A : ix n → ix n → ℤ) (R : Finset (ix n))
    (c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hm6 : 6 ≤ m)
    (ha : Residues A) (hm : Margins A 0)
    (hf : 4 ≤ cnt c 2 ∧ cnt c 2 ≤ (m:ℤ) ∧ cnt c 2%3=1)
    (hq : 2*((lowRows A R).card:ℤ)+5 ≤ 2*(m:ℤ)+3) :
    Nonempty (MarkedProfiles A R c m) := by
  classical
  obtain ⟨X0,hbits,hR0,hlong,hshort,hcol,hblock⟩ :=
    marked_two_round A R (fun j=>decide (c j=2)) ha hm
  let f := cnt c 2
  let q : ℤ := (lowRows A R).card
  let a (i : ix n) := cnt (A i) 1
  let b (i : ix n) := cnt (A i) 2
  let z (i : ix n) := cnt (A i) 0
  let F (i : ix n) := inColor (A i) c 1
  let y (i : ix n) := rowLoad X0 i
  let yC (i : ix n) := ∑ j,I (c j=2)*X0 i j
  let t (i : ix n) := target (A i) (2*m+3) (2*m)
  let Y (i : ix n) := if i∈R then 0 else trimTwo m (F i) (y i)
  let x (i : ix n) := if i∈R then 0 else chooseOne (a i) (F i) (t i) (Y i)
  let U (i : ix n) := if i∈R then 0 else posRepair (t i) (x i) (Y i)
  let V (i : ix n) := if i∈R then 0 else negRepair (t i) (x i) (Y i)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hcnt (i : ix n) : 0 ≤ a i ∧ 0 ≤ b i ∧ 0 ≤ z i ∧ a i+b i+z i=3*(m:ℤ)+2 := by
    have h := cnt_sum (A i) (ha i)
    exact ⟨cnt_nn (A i) 1,cnt_nn (A i) 2,cnt_nn (A i) 0,by dsimp [a,b,z]; omega⟩
  have hraw (i j : ix n) : 0 ≤ X0 i j ∧ X0 i j ≤ I (A i j=2) := by
    have h := hbits i j
    by_cases e : i∈R <;> by_cases d : A i j=2 <;> simp [markedTwo,I,e,d] at h ⊢ <;> omega
  have hFy (i : ix n) : 0 ≤ F i ∧ F i ≤ a i ∧ F i+yC i ≤ f := by
    have hsplit := split_color (A i) c 1
    have ho := outColor_nn (A i) c 1
    have hin := inColor_total (A i) c (ha i)
    have h0 := inColor_nn (A i) c 0
    have h1 := inColor_nn (A i) c 1
    have hyc : yC i ≤ inColor (A i) c 2 := by
      unfold yC inColor
      apply sum_le_sum
      intro j _
      have h := hraw i j
      by_cases e : c j=2 <;> by_cases d : A i j=2 <;> simp [I,e,d] at h ⊢ <;> omega
    change 0 ≤ F i ∧ F i ≤ a i ∧ F i+yC i ≤ f
    exact ⟨h1,by dsimp [F,a]; omega,by dsimp [F,f]; omega⟩
  have hyb (i : ix n) : 0 ≤ yC i ∧ yC i ≤ y i ∧ y i ≤ b i := by
    refine ⟨sum_nonneg (fun j _=>mul_nonneg (ind_bounds _).1 (hraw i j).1),?_,?_⟩
    · unfold yC y rowLoad
      apply sum_le_sum
      intro j _
      have h := (hraw i j).1
      by_cases e : c j=2 <;> simp [I,e,h]
    · exact sum_le_sum (fun j _=>(hraw i j).2)
  have ht (i : ix n) : t i=(2*a i+b i+3)/3 := positive_target_counts (A i) m (ha i) (hm.1 i)
  have hrow (i : ix n) (hi : i∉R) :
      0 ≤ Y i ∧ yC i ≤ Y i ∧ Y i ≤ y i ∧ F i ≤ x i ∧ x i ≤ a i ∧
      0 ≤ U i ∧ 0 ≤ V i ∧ x i+Y i=t i+V i-U i ∧
      Y i ≤ ((2*m+3:ℕ):ℤ)-t i-2*U i-V i ∧
      3*V i ≤ F i ∧ U i ≤ 1 ∧ (0<U i → a i ≤ 2 ∧ ¬Long A R i) ∧
      (Y i<y i → a i-F i ≤ F i-2) ∧ (b i ≤ f-2 → Y i=y i) ∧
      (a i-F i ≥ F i-1 → a i-F i ≤ 3*(x i-F i)) := by
    have hmod := hm.1 i
    rw [color_sum (A i) (ha i)] at hmod
    have hh := marked_row_choice m f q (a i) (b i) (z i) (F i) (y i) (yC i)
      hm6 ⟨hf.1,hf.2.1⟩ ⟨hq0,hq⟩ (hcnt i) hmod (hFy i) (hyb i)
      (decide (Long A R i))
      (fun e=>by
        have hl : Long A R i := of_decide_eq_true e
        exact ⟨by simpa [lowRows,a] using (Finset.mem_filter.mp hl.1).2.2,hlong i hl⟩)
      (fun e=>by
        have hl : ¬Long A R i := of_decide_eq_false e
        refine ⟨(hshort i hi hl).1,(hshort i hi hl).2,?_⟩
        intro ha2
        by_contra hbb
        exact hl ⟨by simp [lowRows,hi,a,ha2],by change 3*q ≤ b i; omega⟩)
    simpa [Y,x,U,V,hi,ht i] using hh
  have htrim (i : ix n) : ∃ Z : ix n → ℤ,
      (∀ j,0 ≤ Z j ∧ Z j ≤ X0 i j) ∧
      (∀ j,c j=2 → Z j=X0 i j) ∧ (∑ j,Z j)=Y i := by
    by_cases hi : i∈R
    · have hzero (j : ix n) : X0 i j=0 := by
        have hh := hbits i j
        simp [markedTwo,I,hi] at hh
        omega
      exact ⟨fun _=>0,by simp [hzero],by simp [hzero],by simp [Y,hi]⟩
    · exact trim_row_bits (A i) c (X0 i) (Y i) (hraw i) ⟨(hrow i hi).2.1,(hrow i hi).2.2.1⟩
  choose X hX hXC hXrow using htrim
  have hYrow (i : ix n) : rowLoad X i=Y i := hXrow i
  have hstrict (i j : ix n) (he : X i j<X0 i j) : Y i<y i := by
    have hsum : (∑ k,X i k)+(X0 i j-X i j) ≤ ∑ k,X0 i k := by
      have hdiff := single_le_sum (s:=univ) (fun k _=>sub_nonneg.mpr (hX i k).2) (mem_univ j)
      rw [sum_sub_distrib] at hdiff
      omega
    change rowLoad X i+(X0 i j-X i j) ≤ rowLoad X0 i at hsum
    rw [hYrow] at hsum
    change Y i < rowLoad X0 i
    omega
  have hN (i : ix n) (hi : i∉R) (hnr : Near (A i) c) :
      3*x i=2*a i+3 ∧ U i=0 ∧ V i=0 := by
    have hcounts := near_counts (A i) c (ha i) hnr
    have hF0 := hnr.2.2.1
    have hnotlong : ¬Long A R i := by
      intro e
      have hh : a i ≤ 2 := by simpa [lowRows,a] using (Finset.mem_filter.mp e.1).2.2
      dsimp [a,f] at *
      omega
    have hh := trim_near_row m f (a i) (b i) (z i) (F i) (y i)
      hm6 hf (by dsimp [a,f]; omega) (by dsimp [b,f]; omega)
      hcounts.2.2.1 hF0 (hshort i hi hnotlong)
    simpa [x,U,V,Y,hi,ht i] using ⟨hh.2.1,hh.2.2.1,hh.2.2.2⟩
  refine ⟨⟨X0,X,x,U,V,hbits,hX,hXC,?_,?_,?_,?_,?_,?_,hN,hcol,hblock⟩⟩
  · intro i hi
    simp [x,U,V,hi]
  · intro i hi
    have hh := hrow i hi
    rw [hYrow]
    exact ⟨hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.2.1⟩
  · intro i hp
    have hi : i∉R := by intro e; simp [U,e] at hp
    have hh := hrow i hi
    have hh' := hh.2.2.2.2.2.2.2.2.2.2.2.1 hp
    exact ⟨by simp [lowRows,hi,a,hh'.1],hh'.2⟩
  · intro i j he
    have hi : i∉R := by
      intro e
      have hh := hbits i j
      simp [markedTwo,I,e] at hh
      have := (hX i j).1
      omega
    have hh := hrow i hi
    have he' := hh.2.2.2.2.2.2.2.2.2.2.2.2.1 (hstrict i j he)
    have hs := split_color (A i) c 1
    dsimp [a,F] at he'
    omega
  · intro i hb j
    by_contra hne
    have hle := (hX i j).2
    have he : X i j<X0 i j := by omega
    have hi : i∉R := by
      intro e
      have hh := hbits i j
      simp [markedTwo,I,e] at hh
      have := (hX i j).1
      omega
    have hh := hrow i hi
    have hh' := hh.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb
    have hstrict' := hstrict i j he
    omega
  · intro i hi hg
    have hh := hrow i hi
    have hs := split_color (A i) c 1
    have hh' : a i-F i ≥ F i-1 := by dsimp [a,F]; omega
    have hh'' := hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hh'
    dsimp [a,F] at hh''
    omega

end MyersonSupportNested
#print axioms MyersonSupportNested.canonical_thresholds
#print axioms MyersonSupportNested.make_marked_profiles
