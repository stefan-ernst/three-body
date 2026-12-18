module

public import ThreeBody.EndpointHullCost

/-! A public list of normalized monomials on the lifted pair.
Degree index zero already includes the affine functions. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull
open BlockArc BlockCheck Storage BlockLearn.Binary
open BlockLearn (Bits)

def width (d : ℕ) := 42+(d+1)^42
def number : Vars ≃ Fin 42 :=
  ((BlockLearn.number.sumCongr BlockLearn.number).trans finSumFinEquiv)

def index (d : ℕ) : Vars ⊕ (Vars → Fin (d+1)) ≃ Fin (width d) :=
  (number.sumCongr ((number.arrowCongr (Equiv.refl _)).trans finFunctionFinEquiv)).trans
    finSumFinEquiv

open MvPolynomial in
def family (r d : ℕ) : Family (width d) := fun i =>
  match (index d).symm i with
  | .inl j => X j * C ((2^r:ℚ)⁻¹)
  | .inr p =>
    let e := Finsupp.equivFunOnFinite.symm (fun j => (p j).val)
    monomial e (((2^r:ℚ) ^ e.sum (fun _ n => n))⁻¹)

def grid (m r t d a : ℕ) : Job (width d) := ⟨m,2^r,t,a,family r d⟩

open MvPolynomial in
theorem linear (r d : ℕ) (x y : Z) (j : Vars) :
    φ (family r d) x y (index d (.inl j)) = Sum.elim x y j / 2^r := by
  simp [φ,family,div_eq_mul_inv]

variable {r d n m t a : ℕ}

open MvPolynomial in
theorem short (hr : r ≤ n) (hd : d ≤ n) (i : Fin (width d)) :
    Short (42*n+1) (n*(42*n+1)) (family r d i) := by
  unfold family
  split
  · rename_i j _
    apply ((Short.var j).scale (Bits.two r).inv).mono (by omega)
    rw [zero_add]
    exact hr.trans (Nat.le_mul_of_pos_right _ (by omega))
  · rename_i p _
    let e : Vars →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (p j).val)
    have deg : e.sum (fun _ n => n) ≤ 42*n+1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      apply (Finset.sum_le_card_nsmul _ _ n (fun j _ => (Nat.le_of_lt_succ (p j).isLt).trans hd)).trans
      simp [Fintype.card_congr number]
    refine ⟨(totalDegree_monomial_le ..).trans deg,fun u => ?_⟩
    rw [coeff_monomial]
    split
    · exact (((Bits.two r).pow _).inv).mono (Nat.mul_le_mul hr deg)
    · exact Bits.zero _

open Polynomial

def budget : ℕ[X] :=
  let b := 42+(X+1)^42
  let D := 42*X+1
  let H := X*D
  let p := (D+1)^42
  3*X+2 + b + (b+(X+(b*b+X*b))) + D + H + (p+1+p*(42*(D+1)+(4*H+7)))

theorem cap (n : ℕ) : 3*n+2 ≤ budget.eval n := by
  simp only [budget,eval_add,eval_mul,eval_X,eval_ofNat]
  omega

theorem fits {q : Query} (hq : query.len q ≤ n) (hm : m ≤ n) (hr : r ≤ n)
    (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ n) : Fits (grid m r t d a) q (budget.eval n) := by
  have high := cap n
  have le : n ≤ budget.eval n := by omega
  have w : width d ≤ width n := by unfold width; gcongr
  have prec : precision (width d) a ≤ precision (width n) n := by unfold precision; gcongr
  refine ⟨hq.trans le,w.trans ?_,hm.trans le,ht.trans le,(Bits.two _).mono (hr.trans le),
    ha.trans le,prec.trans ?_,fun i => (short hr hd i).mono ?_ ?_,
    fun i => (poly_len (short hr hd i)).trans ?_⟩ <;>
    simp only [budget,eval_add,eval_mul,eval_pow,eval_one,eval_X,eval_ofNat,width,
      precision,polyCost,listCost] <;> omega

end ThreeBody.EndpointDiscovery.Hull
