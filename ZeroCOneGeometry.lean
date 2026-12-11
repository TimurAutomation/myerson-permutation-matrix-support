module
public import ZeroCGeneral
public import ZeroCGeometry
namespace MyersonSupportZeroCOneGeometry
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportBoostFlow MyersonSupportZeroCGeometry
variable {n : ℕ}

@[expose] public def g (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (j : ix n) :=
  colCost A (MyersonSupportZeroCFlow.cellCap A R C) (MyersonSupportZeroCGeneral.twoCap A R C S) (MyersonSupportZeroCGeneral.totalCap A R C S) T j
@[expose] public def u (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) (j : ix n) :=
  MyersonSupportZeroCGeneral.reserve A R C S j
@[expose] public def ch (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (j : ix n) :=
  g A R C S T j+3*u A R C S j

public theorem raw_formula (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (j : ix n)
    (ha : Residues A) (hj : j∉C) (hT : ∀ i∈T,i∉R) :
    g A R C S T j =
      min (2*(R.card:ℤ)+4-3*u A R C S j)
        (count A T j 1+min (2*cz A j+2-6*u A R C S j) (2*count A T j 2)) := by
  have h1 : (∑ i∈T,if A i j=2 then 0 else MyersonSupportZeroCFlow.cellCap A R C i j)=count A T j 1 := by
    unfold count
    apply sum_congr rfl
    intro i hi
    have h : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := ha i j; omega
    rcases h with e|e|e <;> simp [MyersonSupportZeroCFlow.cellCap,hT i hi,hj,e,I]
  have h2 : (∑ i∈T,if A i j=2 then MyersonSupportZeroCFlow.cellCap A R C i j else 0)=2*count A T j 2 := by
    unfold count
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    by_cases h : A i j=2 <;> simp [MyersonSupportZeroCFlow.cellCap,hT i hi,hj,h,I]
  unfold g colCost
  rw [h1,h2]
  simp [MyersonSupportZeroCGeneral.twoCap,MyersonSupportZeroCGeneral.totalCap,hj,u]

public theorem raw_C (A : ix n → ix n → ℤ) (R C S T : Finset (ix n)) (j : ix n) (hj : j∈C) :
    g A R C S T j=0 := by
  simp [g,colCost,MyersonSupportZeroCFlow.cellCap,MyersonSupportZeroCGeneral.twoCap,MyersonSupportZeroCGeneral.totalCap,hj]

public theorem u_O (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) (j : ix n) (hj : j∉C) :
    u A R C S j=min ((2*(R.card:ℤ))/3) (max 0 ((cz A j-1)/3))+I (j∈S) := by
  simp [u,MyersonSupportZeroCGeneral.reserve,MyersonSupportZeroCFlow.reserve,hj]
public theorem u_C (A : ix n → ix n → ℤ) (R C S : Finset (ix n)) (j : ix n) (hj : j∈C) :
    u A R C S j=min (((R.card:ℤ)+4)/3) ((2*((n:ℤ)-(R.card:ℤ))-2)/3) := by
  simp [u,MyersonSupportZeroCGeneral.reserve,MyersonSupportZeroCFlow.reserve,hj]

-- Single exact scalar local lemma for both cut families. No finite-size
-- restriction or sampling; the special bit is an actual chosen column.
public theorem local_bounds (h q a b zt z s : ℤ)
    (hh : 5≤h) (hhmod : h%3=2) (hq : 0≤q) (ha : 0≤a) (hb : 0≤b) (hz : 0≤zt ∧ zt≤z)
    (hs : a+b+zt=q) (hsbit : 0≤s ∧ s≤1) (hsz : s=1 → 2≤z ∧ z≤3) :
    let u := min ((2*h)/3) (max 0 ((z-1)/3))+s
    let g := min (2*h+4-3*u) (a+min (2*z+2-6*u) (2*b))
    0≤u ∧ 0≤g ∧
    min 2 (q-zt)-2*s≤g ∧
    min 4 (q-zt)-2*I (z=0)-4*s≤g ∧
    min 5 a≤g ∧
    (z≤1 → s=0 ∧ min 2 (q-zt)≤g) ∧
    (4≤q → 1≤g+3*u) ∧
    (5≤q → 2≤g+3*u) ∧
    (7≤q → 4-2*I (z=0 ∧ a≤1)-s≤g+3*u ∧
      (7≤z → 4+min (2*h-6) (z-7)≤g+3*u)) := by
  dsimp
  let u0 := min ((2*h)/3) (max 0 ((z-1)/3))
  let u := u0+s
  let g := min (2*h+4-3*u) (a+min (2*z+2-6*u) (2*b))
  have hs' : s=0 ∨ s=1 := by omega
  have hbase : 0≤u0 ∧ 3*u0≤2*h ∧ 6*u0≤2*z+2 := by dsimp [u0]; omega
  have hclip : 0≤u ∧ 2*h+4-3*u≥5 ∧ 2*z+2-6*u≥0 := by
    rcases hs' with e|e
    · have hhh : 3*u0≤2*h := hbase.2.1
      dsimp [u]
      omega
    · have hz' := hsz e
      have hu0 : u0=0 := by dsimp [u0]; omega
      dsimp [u]
      omega
  have hcap2 : s=0 → z≥1 → 4≤2*z+2-6*u := by
    intro he hz'
    dsimp [u,u0]
    omega
  have hcap0 : z=0 → u=0 := by
    intro hz'
    have hs0 : s=0 := by by_contra! hne; have := hsz (by omega); omega
    dsimp [u,u0]
    omega
  have hzsmall : u=0 → z≤3 := by intro he; dsimp [u,u0] at he; omega
  have hzsmall1 : u=1 → z≤6 := by intro he; dsimp [u,u0] at he; omega
  have hgn : 0≤g := by try dsimp [g]; omega
  have h2 : min 2 (q-zt)-2*s≤g := by
    rcases hs' with e|e
    · by_cases hz0:z=0
      · have hu0:=hcap0 hz0
        try dsimp [g]
        omega
      · have hc:=hcap2 e (by omega)
        try dsimp [g]
        omega
    · omega
  have h4 : min 4 (q-zt)-2*I (z=0)-4*s≤g := by
    rcases hs' with e|e
    · by_cases hz0:z=0
      · have hu0:=hcap0 hz0
        simp [I,hz0,g]; omega
      · have hc:=hcap2 e (by omega)
        simp [I,hz0,g]; omega
    · have hI:=ind_bounds (z=0)
      omega
  have ha5 : min 5 a≤g := by try dsimp [g]; omega
  have hsmall : z≤1 → s=0 ∧ min 2 (q-zt)≤g := by
    intro hz'
    have h0:s=0 := by by_contra! hn; have := hsz (by omega); omega
    omega
  have hq4 : 4≤q → 1≤g+3*u := by
    intro hq'
    by_cases hu:u=0
    · have hz':=hzsmall hu
      try dsimp [g]
      omega
    · omega
  have hq5 : 5≤q → 2≤g+3*u := by
    intro hq'
    by_cases hu:u=0
    · have hz':=hzsmall hu
      try dsimp [g]
      omega
    · omega
  refine ⟨hclip.1,hgn,h2,h4,ha5,hsmall,hq4,hq5,?_⟩
  intro hq'
  change 4-2*I (z=0 ∧ a≤1)-s≤g+3*u ∧ (7≤z→4+min (2*h-6) (z-7)≤g+3*u)
  constructor
  · by_cases h0:z=0
    · have hu0:=hcap0 h0
      by_cases ha':a≤1 <;> simp [I,h0,ha',g] <;> omega
    · simp [I,h0]
      by_cases hu:u=0
      · have hz':=hzsmall hu
        try dsimp [g]
        omega
      · by_cases hu1:u=1
        · have hz':=hzsmall1 hu1
          rcases hs' with e|e
          · have hc:=hcap2 e (by omega)
            try dsimp [g]
            omega
          · omega
        · omega
  · intro hz'
    have hs0 : s=0 := by by_contra! hne; have := hsz (by omega); omega
    have hbound : min (2*h-2) (z-3)≤3*u := by dsimp [u,u0]; omega
    omega

end MyersonSupportZeroCOneGeometry
#print axioms MyersonSupportZeroCOneGeometry.local_bounds
