module

public import ThreeBody.JetLocal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! TB-75. A common exponent for every Taylor order and both signs.
The exponent is chosen before the horizon, launch and tube witnesses. -/
@[expose] public noncomputable section
namespace ThreeBody.BlockLearn
namespace Reference
open Form Form.Near

private def Exp (f : ℕ → ℝ) := ∃ a : ℕ, ∀ n, 0 ≤ f n ∧ f n ≤ 2^(a*(n+1))

namespace Exp
variable {f g : ℕ → ℝ}

private theorem const {C : ℝ} (h : 0 ≤ C) : Exp (fun _ => C) := by
  obtain ⟨k,hk⟩ := exists_nat_gt C
  exact ⟨k,fun n => ⟨h,hk.le.trans ((show (k:ℝ) ≤ 2^k by exact_mod_cast Nat.lt_two_pow_self.le).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))))⟩⟩

private theorem mul (a : Exp f) (b : Exp g) : Exp (fun n => f n * g n) := by
  obtain ⟨i,e⟩ := a
  obtain ⟨j,d⟩ := b
  refine ⟨i+j,fun n => ⟨mul_nonneg (e n).1 (d n).1,?_⟩⟩
  rw [Nat.add_mul,pow_add]
  exact mul_le_mul (e n).2 (d n).2 (d n).1 (by positivity)

private theorem sup (a : Exp f) (b : Exp g) : Exp (fun n => max (f n) (g n)) := by
  obtain ⟨i,e⟩ := a
  obtain ⟨j,d⟩ := b
  refine ⟨i+j,fun n => ⟨le_max_of_le_left (e n).1,?_⟩⟩
  rw [Nat.add_mul]
  exact max_le ((e n).2.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    ((d n).2.trans (pow_le_pow_right₀ (by norm_num) (by omega)))

private theorem add (a : Exp f) (b : Exp g) : Exp (fun n => f n + g n) := by
  obtain ⟨k,e⟩ := mul (sup a b) (const (by norm_num : (0:ℝ) ≤ 2))
  refine ⟨k,fun n => ⟨add_nonneg (a.choose_spec n).1 (b.choose_spec n).1,?_⟩⟩
  apply le_trans _ (e n).2
  dsimp only
  rw [mul_two]
  exact add_le_add (le_max_left ..) (le_max_right ..)

private theorem pow (a : Exp f) (k : ℕ) : Exp (fun n => f n ^ k) := by
  obtain ⟨i,e⟩ := a
  refine ⟨i*k,fun n => ⟨pow_nonneg (e n).1 _,?_⟩⟩
  rw [mul_right_comm,pow_mul]
  exact pow_le_pow_left₀ (e n).1 (e n).2 _

local macro "bound_exp" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | apply Exp.add
    | apply Exp.sup
    | apply Exp.pow
    | apply Exp.mul
    | exact Exp.const (by positivity))

private theorem budget_bound {r K : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ K) (a : Exp f) :
    Exp (fun n => budget r (f n) K) := by
  have inv : Exp (fun n => invSize (f n)) := by
    unfold invSize multSize gapSize adjSize many Form.cross
    bound_exp
  have jac : Exp (fun n => jacSize (f n)) := by
    unfold jacSize Near.slope dcube pair delta cube many Form.cross
    bound_exp
  unfold budget transportSize diagonalSize odeSize force pair delta cube many Form.cross
  bound_exp

end Exp

theorem uniform_budget (m d : ℕ) {A R K : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ R) (hk : 0 ≤ K) :
    ∃ a : ℕ, ∀ n, budget (2^d) (max A (4*(R / ulp (Cell.bits m n)))) K ≤ 2^(a*(n+1)) := by
  have bits : Exp (fun n => (2:ℝ)^Cell.bits m n) := by
    refine ⟨2*m+4,fun n => ⟨by positivity,pow_le_pow_right₀ (by norm_num) ?_⟩⟩
    unfold Cell.bits
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_le_mul_right n (show 3 ≤ 2*m+4 by omega)
    omega
  have t := (Exp.const ha).sup ((Exp.const (by norm_num : (0:ℝ) ≤ 4)).mul ((Exp.const hr).mul bits))
  obtain ⟨a,h⟩ := Exp.budget_bound (by positivity : (0:ℝ) ≤ 2^d) hk t
  exact ⟨a,fun n => by simpa only [ulp,one_div,div_inv_eq_mul] using (h n).2⟩

end Reference

namespace Cell
open BlockArc BlockCheck Chart Reference

/-- Uniform reference law. No lower bound on Taylor order, no restriction
on the auxiliary learner budgets, and no sign-dependent exponent. -/
theorem local_jets (μ : Body → ℚ) (m d : ℕ) (R : ℝ) (hr : 1 ≤ R) :
    ∃ a : ℕ, ∀ (c : Setup), c.depth = d → d ≤ m → 20*m+10 ≤ c.n → 2^c.box+1 ≤ R →
      ∀ q : Query, q.m = μ → (∀ i j, i ≠ j → 0 < q.square i j) →
      Safe q.m (c.step q) R → ∀ (mesh : ℕ → Z) (flow : ℕ → Z → Z), Motion c q mesh flow R →
      ∀ r ≥ 0, ∀ ρ ≤ clearance m d c.n, ∀ (G : Set Z) (φ : ℕ → CZ → CZ),
      Tubes m d c.box c.n r ρ mesh flow G φ → ∀ (J : ℝ) (g : ℕ),
      let F := data c q mesh flow R J g
      Form.Local F (slope F) q (2^(a*(c.n+1))) := by
  let A := max 3 (max (4*R) (∑ j, |(μ j:ℝ)|))
  have size : 3 ≤ A := le_max_left _ _
  have radius : 4*R ≤ A := le_max_of_le_right (le_max_left _ _)
  obtain ⟨K,hk,quad⟩ := JetQuadratic.quadratic size
  obtain ⟨a,big⟩ := uniform_budget m d (by linarith : 0 ≤ A) (zero_le_one.trans hr) hk
  refine ⟨a,?_⟩
  intro c eq hd hn hR q hm apart safe mesh flow motion r hw ρ room G φ tubes J g
  subst d
  have mass (j) : |(q.m j:ℝ)| ≤ A := by
    rw [hm]
    exact le_max_of_le_right (le_max_of_le_right
      (Finset.single_le_sum (f := fun i => |(μ i:ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
  let h : Cells c q mesh flow R m :=
    ⟨r,ρ,G,φ,tubes,hw,room,hd,hn,hR,safe,motion,apart⟩
  apply h.assemble J g size mass radius (le_max_left _ _) (le_max_right _ _) quad
  simpa [Form.rate] using big c.n

end Cell
end ThreeBody.BlockLearn
