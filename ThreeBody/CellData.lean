module

public import ThreeBody.CellLift
public import ThreeBody.CellTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-74. Assemble the actual analytic premises of the launch-only
learner from the analytic tubes, real flow identities and bounded
one-cell solutions. The local polynomials are determined by the query. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Cell
open BlockArc BlockCheck Chart

def data (c : Setup) (q : Query) (mesh : ℕ → Z) (flow : ℕ → Z → Z)
    (R J : ℝ) (g : ℕ) : c.Data where
  mesh := mesh
  flow := flow
  localPoly j := poly q.m (c.step q) j.val
  J := J
  M := R+1
  H := R
  g := g

/-- Only the real flow facts. No polynomial or variation data occur. -/
structure Motion (c : Setup) (q : Query) (mesh : ℕ → Z) (flow : ℕ → Z → Z) (R : ℝ) : Prop where
  initial : mesh 0 = graph q.input.p q.input.v
  origin : ∀ x, flow 0 x = x
  along : ∀ i k, i+k ≤ 2^c.n → flow k (mesh i) = mesh (i+k)
  semi : ∀ i k t, i+k+t ≤ 2^c.n → ∀ x, ‖x-mesh i‖ ≤ ulp (4*c.u) →
    flow (k+t) x = flow t (flow k x)
  cell : ∀ i < 2^c.n, ∀ x, ‖x-mesh i‖ ≤ ulp (4*c.u) → Arc q.m (c.step q) R x (flow 1 x)

variable {c : Setup} {q : Query} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
  {R J : ℝ} {g m : ℕ} {r ρ : ℝ} {G : Set Z} {φ : ℕ → CZ → CZ}

/-- Exact cells for comparison with an independently accepted arc.
The successful check need not use this partition. -/
theorem Motion.at_mesh (h : Motion c q mesh flow R) (i : ℕ) (hi : i < 2^c.n) :
    Arc q.m (c.step q) R (mesh i) (mesh (i+1)) := by
  rw [← h.along i 1 hi]
  exact h.cell i hi _ (by rw [sub_self,norm_zero]; exact (ulp_pos _).le)

theorem zone_small (hj : J+1 ≤ 2^(2*c.u)) {i : ℕ} {x : Z}
    (hx : (data c q mesh flow R J g).zone i x) : ‖x-mesh i‖ ≤ ulp (2*c.u) := by
  apply hx.trans
  apply (mul_le_mul_of_nonneg_right hj (ulp_pos _).le).trans
  rw [ulp,ulp,show 4*c.u = 2*c.u + 2*c.u by omega, pow_add]
  exact le_of_eq (by field_simp)

/-- Integration at arbitrary admissible budgets. `J` may be increased
to pay for the separate launch-variation estimate. -/
theorem analytic (g : ℕ) (a : Tubes m c.depth c.box c.n r ρ mesh flow G φ)
    (hr : 0 ≤ r) (hρ : ρ ≤ clearance m c.depth c.n) (hd : c.depth ≤ m)
    (hn : 20*m+10 ≤ c.n) (hu : (c.n+1)^2 ≤ 2*c.u)
    (hR : 2^c.box ≤ R) (hj : 5*R ≤ J) (hk : 2^(3*c.n+2*m+1) ≤ J) (hJ : J+1 ≤ 2^(2*c.u))
    (hl : 5*c.D+1 ≤ c.l) (safe : Safe q.m (c.step q) R)
    (motion : Motion c q mesh flow R) (promise : Promise mesh flow c.n (4*c.u) c.box c.d c.A) :
    (data c q mesh flow R J g).Analytic q := by
  have big : 1 ≤ J := by linarith [safe.1]
  have hs : (c.n+1)^2 ≤ 4*c.u := by omega
  have zone {i : ℕ} (hi : i ≤ 2^c.n) {x : Z} (hx : (data c q mesh flow R J g).zone i x) :
      ‖x‖ ≤ R :=
    ((pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 2^c.box)).mpr
      (a.box_bound hρ hd hn hu hi (zone_small hJ hx))).trans hR
  refine ⟨motion.initial,promise,fun i hi x hx => a.box_bound hρ hd hn hs hi hx,
    motion.origin,motion.along,motion.semi,?_,fun j i => safe.budget (Nat.le_of_lt_succ j.isLt) hl i,
    ?_,?_,?_⟩
  · intro i k hi x y hx hy
    exact (a.flow_lip hr hρ hd hn hu hi (zone_small hJ hx) (zone_small hJ hy)).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  · intro i hi x hx
    exact ⟨_,safe.expansion (motion.cell i hi x hx),fun j l => coeff_poly _ _ _ j.val l⟩
  · intro i hi s x y hx hy
    cases s with
    | none => exact le_mul_of_one_le_left (norm_nonneg (x-y)) big
    | some j =>
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans big)
        (norm_nonneg (x-y)))).mpr
      exact fun l => (safe.small.lip (zone hi hx) (zone hi hy) l j.val).trans
        (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  · intro i hi s x hx l
    apply add_le_add_left
    cases s with
    | none => exact (norm_le_pi_norm x l).trans (zone hi hx)
    | some j =>
      exact (safe.small.value (zone hi hx) l j.val).trans (mul_le_of_le_one_right
        (zero_le_one.trans safe.1) (pow_le_one₀ (by norm_num) (by norm_num)))

def setup (n u d box b : ℕ) : Setup :=
  ⟨n,u,d,box,b,b,5*(16*u)+1,0⟩

/-- One degree-two budget for the long maps, linear degree and zero
log-height for the local coefficients. No assumed (P), Taylor series,
local polynomial bounds, or Lipschitz premises. -/
theorem from_tubes (m d box : ℕ) (hd : d ≤ m) {r : ℝ} (hr : 1/(2:ℝ)^m ≤ r) :
    ∃ Q : Polynomial ℕ, Q.natDegree ≤ 2 ∧
      ∀ n ≥ 20*m+10, ∀ u : ℕ, (n+1)^2 ≤ 2*u →
      ∀ (q : Query) (mesh : ℕ → Z) (flow : ℕ → Z → Z) (R J : ℝ) (g : ℕ),
      let c := setup n u d box (Q.eval (n+4*u))
      2^box ≤ R → 5*R ≤ J → 2^(3*n+2*m+1) ≤ J → J+1 ≤ 2^(2*u) →
      Safe q.m (c.step q) R → Motion c q mesh flow R →
      ∀ ρ ≤ clearance m d n, ∀ (G : Set Z) (φ : ℕ → CZ → CZ),
        Tubes m d box n r ρ mesh flow G φ → (data c q mesh flow R J g).Analytic q := by
  obtain ⟨Q,dQ,p⟩ := Chart.promise m d box hd hr
  refine ⟨Q,dQ,?_⟩
  intro n hn u hu q mesh flow R J g c hR hj hk hJ safe motion ρ hρ G φ a
  exact analytic (c := c) g a ((by positivity : (0:ℝ) ≤ 1/2^m).trans hr) hρ hd hn hu
    hR hj hk hJ le_rfl safe motion (p n hn (4*u) (by omega) ρ hρ mesh flow G φ a)

end ThreeBody.BlockLearn.Cell
