module

public import ThreeBody.EndpointSampleBits
public import ThreeBody.BlockWireSize

/-! TB-108. A self-delimiting sparse encoding of the expanded weak
signs. Repeated rows and monomials in different signs are paid in full. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Storage
open BlockArc BlockCheck BlockLearn.Binary MvPolynomial
open BlockLearn (Bits)

def Many {α : Type} (n : ℕ) (P : α → Prop) (xs : List α) :=
  xs.length ≤ n ∧ ∀ x ∈ xs, P x

def listCost (n h : ℕ) := n+1+n*h

theorem Many.len {α : Type} {n h : ℕ} {P : α → Prop} {xs : List α} (sz : Many n P xs)
    (w : Wire α) (bound : ∀ x, P x → w.len x ≤ h) : w.list.len xs ≤ listCost n h := by
  refine list_bound w xs (fun _ => 0) ?_ (fun x hx _ => bound x (sz.2 x hx))
  simpa using sz.1

structure Short {ι : Type} (D H : ℕ) (P : MvPolynomial ι ℚ) : Prop where
  degree : P.totalDegree ≤ D
  coeff : ∀ e, Bits H (P.coeff e)

namespace Short
variable {ι : Type} {D H E K : ℕ} {P Q : MvPolynomial ι ℚ}

theorem mono (u : Short D H P) (d : D ≤ E) (h : H ≤ K) : Short E K P :=
  ⟨u.degree.trans d,fun e => (u.coeff e).mono h⟩

theorem const {x : ℚ} (a : Bits H x) : Short D H (C x : MvPolynomial ι ℚ) := by
  classical
  refine ⟨by simp,fun e => ?_⟩
  rw [coeff_C]
  split
  · exact a
  · exact Bits.zero _

theorem var (i : ι) : Short 1 0 (X i : MvPolynomial ι ℚ) := by
  classical
  refine ⟨by simp,fun e => ?_⟩
  rw [coeff_X]
  split
  · exact Bits.one _
  · exact Bits.zero _

theorem add (a : Short D H P) (b : Short D K Q) : Short D (H+K+1) (P+Q) :=
  ⟨(totalDegree_add ..).trans (max_le a.degree b.degree),fun e => by
    simpa using (a.coeff e).add (b.coeff e)⟩

theorem sub (a : Short D H P) (b : Short D K Q) : Short D (H+K+1) (P-Q) :=
  ⟨(totalDegree_sub ..).trans (max_le a.degree b.degree),fun e => by
    rw [coeff_sub]; exact (a.coeff e).sub (b.coeff e)⟩

theorem scale (a : Short D H P) {v : ℚ} (b : Bits K v) : Short D (H+K) (P * C v) := by
  refine ⟨(totalDegree_mul ..).trans (by simpa using a.degree),fun e => ?_⟩
  rw [mul_comm,coeff_C_mul,mul_comm]
  exact (a.coeff e).mul b

theorem sum {n : ℕ} {f : Fin n → MvPolynomial ι ℚ} (a : ∀ i, Short D H (f i)) :
    Short D (n*(H+1)) (∑ i, f i) := by
  refine ⟨totalDegree_finsetSum_le fun i _ => (a i).degree,fun e => ?_⟩
  rw [coeff_sum]
  simpa using Bits.sum Finset.univ (fun i => (f i).coeff e) (fun i _ => (a i).coeff e)

theorem renameTo {κ : Type} (a : Short D H P) {f : ι → κ} (inj : Function.Injective f) :
    Short D H (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le ..).trans a.degree,fun e => ?_⟩
  by_cases mem : e ∈ (rename f P).support
  · rw [support_rename_of_injective inj] at mem
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp mem
    rw [coeff_rename_mapDomain f inj]
    exact a.coeff d
  · rw [notMem_support_iff.mp mem]
    exact Bits.zero _

theorem exponent (a : Short D H P) {e} (he : e ∈ P.support) (i) : e i ≤ D :=
  (le_degreeOf_of_mem_support i he).trans ((degreeOf_le_totalDegree _ _).trans a.degree)

theorem count [Fintype ι] (a : Short D H P) : P.support.card ≤ (D+1)^Fintype.card ι := by
  classical
  let f : P.support → ι → Fin (D+1) := fun e i =>
    ⟨e.val i,Nat.lt_succ_of_le (a.exponent e.property i)⟩
  have inj : Function.Injective f := fun _ _ eq =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun eq i))
  simpa using Fintype.card_le_of_injective f inj

def evalCost (n D H h : ℕ) := (D+1)^n * (H+n*(h*D)+1)

theorem evaluate [Fintype ι] {x : ι → ℚ} {h : ℕ} (a : Short D H P) (input : ∀ i, Bits h (x i)) :
    Bits (evalCost (Fintype.card ι) D H h) (eval x P) := by
  rw [eval_eq']
  refine (Bits.sum _ _ (h := H+Fintype.card ι*(h*D)) ?_).mono (Nat.mul_le_mul_right _ a.count)
  intro e he
  apply (a.coeff e).mul
  simpa only [Finset.card_univ] using product Finset.univ (fun i => x i ^ e i)
    (fun i _ => ((input i).pow _).mono (Nat.mul_le_mul_left h (a.exponent he i)))

end Short

abbrev Vars := Coord ⊕ Coord
abbrev SignPoly := MvPolynomial Vars ℚ
def coords : Vars ≃ Fin 42 := Fintype.equivFinOfCardEq (by simp [Vars,Coord,Physical,Body])
def physical : Physical ≃ Fin 18 := Fintype.equivFinOfCardEq (by simp [Physical,Body])

def exponentWire : Wire (Vars →₀ ℕ) :=
  (Wire.unary.indexed coords).via Finsupp.equivFunOnFinite Finsupp.equivFunOnFinite.symm
    Finsupp.equivFunOnFinite.symm_apply_apply

def polyWire : Wire SignPoly :=
  (exponentWire.pair Wire.rat).list.via
    (fun P => P.support.toList.map fun e => (e,P.coeff e))
    (fun xs => (xs.map fun z => monomial z.1 z.2).sum) (by
      intro P
      rw [List.map_map,Finset.sum_map_toList]
      exact P.as_sum.symm)

def formWire := polyWire.list.list
def recordWire : Wire EndpointDomain.Data :=
  (Wire.rat.pair (Wire.unary.pair ((formWire.pair formWire).list.pair
    (Wire.rat.indexed physical)))).via
      (fun a => (a.R,a.order,a.stages,a.answer))
      (fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩) (by intro a; rfl)

def polyCost (D H : ℕ) := listCost ((D+1)^42) (42*(D+1)+(4*H+7))

theorem poly_len {D H : ℕ} {P : SignPoly} (a : Short D H P) :
    polyWire.len P ≤ polyCost D H := by
  have card : P.support.card ≤ (D+1)^42 := by
    simpa [Fintype.card_congr coords] using a.count
  let xs := P.support.toList.map fun e => (e,P.coeff e)
  have size : Many ((D+1)^42) (fun z => z.1 ∈ P.support ∧ z.2 = P.coeff z.1) xs := by
    refine ⟨by simpa [xs] using card,?_⟩
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    exact ⟨Finset.mem_toList.mp he,rfl⟩
  apply size.len (exponentWire.pair Wire.rat)
  rintro ⟨e,c⟩ ⟨he,eq⟩
  change c = P.coeff e at eq
  subst c
  rw [Wire.pair_len]
  apply Nat.add_le_add _ (Wire.rat_bound (a.coeff e))
  exact Wire.index_bound coords fun i => by
    rw [Wire.unary_len]
    exact Nat.add_le_add_right (a.exponent he i) _

def FormSize (n w D H : ℕ) := Many n (Many w (Short (ι := Vars) D H))
def formCost (n w D H : ℕ) := listCost n (listCost w (polyCost D H))

theorem form_len {n w D H : ℕ} {f : EndpointRelation.Form} (a : FormSize n w D H f) :
    formWire.len f ≤ formCost n w D H :=
  a.len _ (fun _ row => row.len _ fun _ sign => poly_len sign)

def recordCost (m order n w D H A : ℕ) :=
  4*H+7 + (order+1 + (listCost (m+1) (formCost n w D H + formCost n w D H) + 18*(4*A+7)))

theorem record_len {d : EndpointDomain.Data} {m n w D H A : ℕ} (box : Bits H d.R)
    (stages : Many (m+1) (fun z => FormSize n w D H z.1 ∧ FormSize n w D H z.2) d.stages)
    (answer : ∀ i, Bits A (d.answer i)) :
    recordWire.len d ≤ recordCost m d.order n w D H A := by
  simp only [recordWire,Wire.via_len,Wire.pair_len,Wire.unary_len]
  apply Nat.add_le_add (Wire.rat_bound box)
  apply Nat.add_le_add (le_refl _)
  apply Nat.add_le_add _ (Wire.index_bound physical (fun i => Wire.rat_bound (answer i)))
  exact stages.len _ fun z hz => by
    rw [Wire.pair_len]; exact Nat.add_le_add (form_len hz.1) (form_len hz.2)

end ThreeBody.EndpointDiscovery.Storage
