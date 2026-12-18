module

public import ThreeBody.EndpointMargins
import Mathlib.Tactic.Positivity

/-! R20a §2. Transfer a polynomial in x/K to the public physical
features, with the same number of terms in the separator threshold. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc EndpointForms MvPolynomial

structure Monomials (b : ℕ) where
  K : ℚ
  one : 1 ≤ K
  D : ℕ
  power : Fin b → (Physical →₀ ℕ)
  distinct : Function.Injective power
  degree : ∀ i, (power i).sum (fun _ e => e) ≤ D
  cover : ∀ e : Physical →₀ ℕ, e.sum (fun _ n => n) ≤ D → ∃ i, power i = e

namespace Monomials
variable {b : ℕ} (m : Monomials b)

def features : Features b where
  poly i := monomial (m.power i) ((m.K ^ (m.power i).sum (fun _ n => n))⁻¹)
  J := m.D
  nonneg := by positivity

def scaled (x : State) : State := fun k => x k / m.K

theorem regular {u : Tile} (box : ∀ x, u.contains x → ‖x‖ ≤ (m.K:ℝ)) :
    m.features.RegularOn u := by
  have one : 1 ≤ (m.K:ℝ) := by exact_mod_cast m.one
  have pos := zero_lt_one.trans_le one
  let P (i) := (m.features.poly i).map (algebraMap ℚ ℝ)
  have info (i) : Chart.mass (P i) * (m.K:ℝ)^(P i).totalDegree = 1 ∧
      (P i).totalDegree ≤ m.D := by
    have eq : P i = monomial (m.power i)
        (((m.K:ℝ) ^ (m.power i).sum (fun _ n => n))⁻¹) := by
      simp [P,features]
    rw [eq,Chart.mass_monomial,totalDegree_monomial _ (by positivity),
      abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]
    exact ⟨rfl,m.degree i⟩
  constructor
  · exact fun x hx i => (CellLie.eval_box one (box x hx) (P i)).trans_eq (info i).1
  · intro x hx y hy i
    apply (CellLie.eval_lip one (box x hx) (box y hy) (P i)).trans
    rw [(info i).1,one_mul,dist_eq_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [features] using (Nat.cast_le (α := ℝ)).mpr (info i).2

theorem value_eq (i : Fin b) (x : State) :
    m.features.φ x i = ∏ k ∈ (m.power i).support, m.scaled x k ^ m.power i k := by
  simp only [Features.φ,features,value,map_monomial,eval_monomial,scaled,div_pow,
    Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Finsupp.prod,Finsupp.sum,
    map_inv₀,map_pow]
  rw [div_eq_inv_mul]
  rfl

def functional (P : MvPolynomial Physical ℝ) : Functional b where
  toFun v := ∑ i, P.coeff (m.power i) * v i
  map_add' := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum,mul_left_comm]

theorem represent {P : MvPolynomial Physical ℝ} {H : ℕ}
    (degree : P.totalDegree ≤ m.D) (size : ∀ e, |P.coeff e| ≤ 2^H) :
    Height (m.functional P) H ∧
      ∀ x, m.functional P (m.features.φ x) = eval (m.scaled x) P := by
  constructor
  · intro i
    simpa [functional,Pi.single_apply] using size (m.power i)
  intro x
  have sub : P.support ⊆ Finset.univ.image m.power := by
    intro e he
    obtain ⟨i,eq⟩ := m.cover e ((le_totalDegree he).trans degree)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩
  rw [eval_eq,Finset.sum_subset sub (by
    intro e _ he
    rw [notMem_support_iff.mp he,zero_mul]),Finset.sum_image m.distinct.injOn]
  simp only [functional,LinearMap.coe_mk,AddHom.coe_mk,value_eq]

end Monomials
end ThreeBody.EndpointDiscovery
