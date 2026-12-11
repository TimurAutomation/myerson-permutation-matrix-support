module
public import ExceptionalUniversalData
namespace MyersonSupportExceptionalUniversal
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportSurplusAdmission MyersonSupportSurplusRowPlan
variable {n : ℕ}

@[expose] public def Vrow (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i : ix n) := repair (F A c i) (T A c i) (a A c i) (b A c i)

public theorem basic (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ) (e : ix n) (m : ℕ)
    (P : Data A R c e m) :
    0≤exsum A R c e ∧ 0≤emass A c e ∧ 0≤loss A c ∧
    ((dense A R e).card:ℤ)+3*(∑ i∈marks R e,Vrow A c i)≤exsum A R c e ∧
    (∀ i,0≤Vrow A c i) ∧
    (0<Vrow A c e → 3*Vrow A c e≤((Cset c).card:ℤ)-4-emass A c e) ∧
    0<rz A e := by
  classical
  let f : ℤ := (Cset c).card
  let N : ℤ := (Oset c).card
  have hC := cardC c
  have hO := cardO c P.status
  have hN : N=(n:ℤ)-f := by dsimp [N,f]; omega
  have hbig : f+3≤N := by
    have :=P.hmin
    have :=P.rmin
    dsimp [f] at *
    omega
  have hS0 : 0≤exsum A R c e := sum_nonneg (fun i hi=>(P.charges i hi).1)
  have hE (i : ix n) : emass A c i=2*a A c i+b A c i := by
    unfold emass a b
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hv := P.residues i j
    have hh : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
    rcases hh with h|h|h <;> simp [h,base,I]
  have hE0 : 0≤emass A c e := by rw [hE]; have hh := row_counts A c e P.residues P.status; omega
  have hB0 : 0≤loss A c := sum_nonneg (fun _ _=>le_max_right _ _)
  have hbud := P.budget
  have hrepair (i : ix n) :
      0≤Vrow A c i ∧ (0<Vrow A c i → 3*Vrow A c i=F A c i-4-2*a A c i-b A c i-T A c i) := by
    obtain ⟨hF,hT,ha,hb,hz,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c i P.residues P.status
    have hm := P.margins.1 i
    rw [←hs] at hm
    have hn := P.nsize
    unfold Vrow repair
    omega
  have hdense (i : ix n) (hz : rz A i=0) : Vrow A c i=0 := by
    obtain ⟨hF,hT,ha,hb,hz0,hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c i P.residues P.status
    change F A c i+T A c i≤f at hfc
    change a A c i+b A c i≤N at hoc
    have he := hrepair i
    by_contra hn
    have hv := he.2 (by omega)
    omega
  have hcharge (i : ix n) (hi : i∈marks R e) :
      I (rz A i=0)+3*Vrow A c i≤excess A c i := by
    have he := P.charges i hi
    have hV := hrepair i
    by_cases hz : rz A i=0
    · simp [I,hz,hdense i hz]
      exact he.2 hz
    · simp only [I,hz,ite_false,zero_add]
      by_cases hv : Vrow A c i=0
      · omega
      · have ht := hV.2 (by omega)
        have hcnt := row_counts A c i P.residues P.status
        have hw := (k_w (rz A i) (rz_nn A i)).2.2.2.2 (by have :=rz_nn A i; omega)
        unfold excess
        rw [defect_eq A c i P.residues P.status]
        unfold charge
        omega
  have hsum := sum_le_sum (s:=marks R e) (fun i hi=>hcharge i hi)
  rw [sum_add_distrib,←mul_sum,MyersonSupportSurplusSlots.count_filter] at hsum
  change ((dense A R e).card:ℤ)+3*(∑ i∈marks R e,Vrow A c i)≤exsum A R c e at hsum
  refine ⟨hS0,hE0,hB0,hsum,fun i=>(hrepair i).1,?_,?_⟩
  · intro hv
    have he := (hrepair e).2 hv
    have hcnt := row_counts A c e P.residues P.status
    rw [hE]
    omega
  · by_contra! hz
    have hz0 : rz A e=0 := by have :=rz_nn A e; omega
    obtain ⟨hF,hT,ha,hb,hz',hfc,hoc,h1,h2,hct,hs⟩ := row_counts A c e P.residues P.status
    rw [hE] at hbud
    change F A c e+T A c e≤f at hfc
    have hh := P.hmin
    have hr := P.rmin
    dsimp [f] at *
    omega

-- Even after reserving every genuine surplus column and each dense
-- two slot, the remaining pool has four units per column and enough
-- support for every ordinary sparse row. No dimension bound on f.
public theorem pool_scalar (h r f D E B V0 V S J G : ℤ)
    (hf : 1≤f) (hh : 2*f+1≤h) (hr : 2≤r)
    (hn : 0≤D ∧ 0≤E ∧ 0≤B ∧ 0≤V0 ∧ 0≤V ∧ 0≤S)
    (hb : S+E+B≤h-2*f-1) (hc : D+3*V≤S)
    (hv : 0<V0 → 3*V0≤f-4-E)
    (hJ : J≤D+V+V0) (hG : h+r-f-E-J≤G) :
    B+r+2≤G ∧ B+4≤G ∧
    (3≤r → B+4≤G-1) := by
  by_cases hv0:0<V0
  · have :=hv hv0
    omega
  · omega

end MyersonSupportExceptionalUniversal
#print axioms MyersonSupportExceptionalUniversal.basic
#print axioms MyersonSupportExceptionalUniversal.pool_scalar
