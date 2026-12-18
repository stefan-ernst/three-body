module

public import ThreeBody.PredictionMotion
import ThreeBody.JetUniform
import Mathlib.Tactic.Positivity

/-! TB-73. Separate the planetary tube construction from the local
coefficient estimates. The former sees only the two signs, not the
requested date, precision, Taylor order or search budgets. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockCheck BlockLearn MeasureTheory Filter Set

def RealTubes (μ : ℚ) (x : Relative) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ k : ℕ, ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ m ≥ d,
    ∃ r ≥ 1/(2:ℝ)^m, ∀ᶠ B : ℕ in atTop, ∀ y : Launch, dyadic B y →
    let q := query μ y 0 0
    let start := graph q.input.p q.input.v
    let n := d+B/5
    (∀ i j, i ≠ j → 0 < q.square i j) → ‖reference μ x - start‖ ≤ L / 2^B →
    ∀ σ : ℚ, |σ| = 1 →
      ∃ (z : ℕ → Z) (flow : ℕ → Z → Z) (G : Set Z) (φ : ℕ → Chart.CZ → Chart.CZ),
        RealFlow (masses μ) (σ / 2^d) start n z flow ∧
        Chart.Tubes m d k n r (2^m * Chart.horizon d n / 2^B) z flow G φ

/-- TB-75 interface. One exponent suffices for all large horizons
and all larger orders, with the actual slope and the same signed IVP.
No bound on a computed approximation is requested. -/
def JetLaw (μ : ℚ) : Prop :=
  ∀ (k d m : ℕ) (r : ℝ), d ≤ m → 1/(2:ℝ)^m ≤ r →
    ∃ a : ℕ, ∀ᶠ n : ℕ in atTop, 20*m+10 ≤ n →
    let R := (2:ℝ)^k+1
    R ≤ 2^n → ∀ t ≥ (n+1)^2, ∀ b : ℕ,
    let c := Cell.setup n (t^4) d k b
    ∀ q : Query, q.m = masses μ → (∀ i j, i ≠ j → 0 < q.square i j) →
    Cell.Safe q.m (c.step q) R →
    ∀ (z : ℕ → Z) (flow : ℕ → Z → Z), Cell.Motion c q z flow R →
    ∀ ρ ≤ Chart.clearance m d n, ∀ (G : Set Z) (φ : ℕ → Chart.CZ → Chart.CZ),
    Chart.Tubes m d k n r ρ z flow G φ →
    let F := Cell.data c q z flow R (Cell.loss m n R) (t^2)
    ∃ H ≤ (2:ℝ)^(a*(n+1)), Form.Local F (Cell.slope F) q H

theorem jetLaw (μ : ℚ) : JetLaw μ := by
  intro k d m r hd hr
  let R := (2:ℝ)^k+1
  obtain ⟨a,localData⟩ := Cell.local_jets (masses μ) m d R (le_add_of_nonneg_left (by positivity))
  refine ⟨a,Eventually.of_forall fun n hn _ t _ b => ?_⟩
  intro c q mass apart safe z flow motion ρ hρ G φ tube
  exact ⟨_,le_rfl,localData c rfl hd hn le_rfl q mass apart safe z flow motion r
    ((by positivity : (0:ℝ) ≤ 1/2^m).trans hr) ρ hρ G φ tube (Cell.loss m n R) (t^2)⟩

theorem RealTubes.restart {μ : ℚ} {x : Relative} (tubes : RealTubes μ x) : Restart μ x := by
  intro L hL
  obtain ⟨k,physical⟩ := tubes L hL
  let R := (2:ℝ)^k+1
  refine ⟨k,R,le_rfl,?_⟩
  intro d₀
  obtain ⟨e,safe⟩ := Cell.depth (masses μ) (show 1 ≤ R from le_add_of_nonneg_left (by positivity))
  obtain ⟨d,hd,m,hm,r,hr,flows⟩ := physical (max d₀ e)
  obtain ⟨a,jets⟩ := jetLaw μ k d m r hm hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 jets
  refine ⟨d,(le_max_left _ _).trans hd,m,hm,a,r,hr,?_⟩
  filter_upwards [flows,eventually_ge_atTop (5*(N+d+20*m+10+k+1))] with B paths big
  intro y grid T _ p q apart near t ht b
  let n := d+B/5
  let c := Cell.setup n (t^4) d k b
  have hn : 20*m+10 ≤ n := by unfold n; omega
  have room : (n+1)^2 ≤ t := grid_scale (q := q) (by omega : 5*d ≤ B) ht
  have hu : (n+1)^2 ≤ 2*t^4 := room.trans ((Nat.le_pow (by decide : 0 < 4)).trans (by omega))
  have unit : |q.σ| = 1 := by unfold Query.σ; split <;> norm_num
  have step : Cell.Safe q.m (c.step q) R :=
    safe d ((le_max_right _ _).trans hd) q.σ unit.le
  obtain ⟨z,flow,G,φ,real,tube⟩ := paths y grid apart near q.σ unit
  have motion : Cell.Motion c q z flow R :=
    RealFlow.motion (c := c) (q := q) real tube ((by positivity : (0:ℝ) ≤ 1/2^m).trans hr)
      (Chart.mesh_le le_rfl) hm hn hu step le_rfl
  have cap : R ≤ 2^n := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show k+1 ≤ n by unfold n; omega))
    rw [pow_succ,mul_two]
    exact add_le_add le_rfl (one_le_pow₀ (by norm_num))
  exact ⟨z,flow,G,φ,motion,tube,hN n (by unfold n; omega) hn cap t room b q rfl apart
    step z flow motion _ (Chart.mesh_le le_rfl) G φ tube⟩

theorem of_real_tubes (A : Algorithm) {μ : ℚ} (hm : 0 < μ)
    {S : Set Relative} (pos : 0 < volume S)
    (ordinary : ∀ x ∈ S, ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j))
    (cover : ∀ x ∈ S, RealTubes μ x) : R16c :=
  of_tubes A hm pos ordinary fun x hx => (cover x hx).restart

end ThreeBody.PredictionTarget
