module

public import ThreeBody.PredictionRange
public import ThreeBody.CellVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Specialize the signed learner to the complete grid horizon.
The query never carries `B`, a chart, a reference trajectory, a growth
exponent or an approximating polynomial. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockCheck BlockLearn MeasureTheory Filter Set

theorem cell_range {m n d k a t : ℕ} {Q : Polynomial ℕ} {R H : ℝ}
    (deg : Q.natDegree ≤ 2) (cost : 25*Q.eval 1 ≤ n) (large : 81 ≤ n)
    (hd : d ≤ m) (hn : 20*m+10 ≤ n) (hk : k ≤ n) (ha : a ≤ n)
    (ht : (n+1)^2 ≤ t) (hR : 1 ≤ R) (cap : R ≤ 2^n)
    (hH : 0 ≤ H) (jets : H ≤ 2^(a*(n+1)))
    (q : Query) (z : ℕ → Z) (flow : ℕ → Z → Z) :
    let c := Cell.setup n (t^4) d k (Q.eval (n+4*t^4))
    Uniform.Range 9 t c (Cell.data c q z flow R (Cell.loss m n R) (t^2)) H := by
  have nt : n+1 ≤ t := (Nat.le_pow (by decide : 0 < 2)).trans ht
  have big : 81 ≤ t := by omega
  have poly := quadratic_budget deg (by omega : 1 ≤ t) (by omega : n ≤ t) (by omega)
  have j : Cell.loss m n R ≤ 2^t := by
    apply (mul_le_mul_of_nonneg_right cap (by positivity : (0:ℝ) ≤ 2^(2*Cell.bits m n))).trans
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold Cell.bits
    nlinarith [Nat.mul_le_mul_right n large]
  have compact : R+1 ≤ 2^t := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) nt)
    rw [pow_succ]
    linarith
  have rh := zero_le_one.trans hR
  have kh : k ≤ t^9 := (show k ≤ t by omega).trans (Nat.le_pow (by decide))
  refine ⟨by omega,show n ≤ t by omega,show d ≤ t by omega,rfl,rfl,kh,poly,poly,
    local_budget big,Nat.zero_le _,⟨?_,j⟩,⟨add_nonneg rh zero_le_one,compact⟩,
    cap.trans (pow_le_pow_right₀ (by norm_num) (show n ≤ t by omega)),hH,?_⟩
  · change 0 ≤ Cell.loss m n R
    unfold Cell.loss
    positivity
  · apply jets.trans
    apply pow_le_pow_right₀ (by norm_num)
    rw [sq] at ht
    exact (Nat.mul_le_mul_right _ (show a ≤ n+1 by omega)).trans ht

/-- The three analytic obligations on a single mesh. The dyadic horizon
includes the last requested date even when it is a power of two. -/
def Window (q : Query) (B m d k a t b : ℕ) (R r : ℝ) : Prop :=
  let n := d+B/5
  let c := Cell.setup n (t^4) d k b
  ∃ (z : ℕ → Z) (flow : ℕ → Z → Z) (G : Set Z) (φ : ℕ → Chart.CZ → Chart.CZ),
    Cell.Motion c q z flow R ∧
    Chart.Tubes m d k n r (2^m * Chart.horizon d n / 2^B) z flow G φ ∧
    let F := Cell.data c q z flow R (Cell.loss m n R) (t^2)
    ∃ H ≤ (2:ℝ)^(a*(n+1)), Form.Local F (Cell.slope F) q H

/-- All constants may depend on the reference and on the graph
displacement factor. The real box precedes the choice of a safe step.
`b` is the unused long-map degree field of the setup, not advice. -/
def Restart (μ : ℚ) (x : Relative) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (k : ℕ) (R : ℝ), 2^k+1 ≤ R ∧
    ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ m ≥ d, ∃ (a : ℕ) (r : ℝ), 1/(2:ℝ)^m ≤ r ∧
    ∀ᶠ B : ℕ in atTop, ∀ y : Launch,
    ∀ T : ℚ, |T| ≤ horizon B → ∀ p : ℕ, let q := query μ y T p
    (∀ i j, i ≠ j → 0 < q.square i j) →
    ‖reference μ x - graph q.input.p q.input.v‖ ≤ L / 2^B →
    ∀ t ≥ (Uniform.inputSize B q + 4)^2, ∀ b, Window q B m d k a t b R r

/-- TB-67: put the setup outside the node quantifier. The same mesh,
degree and training budgets serve both signs and all rational nodes,
including ones with denominators much larger than `2^B`. -/
def Common (μ : ℚ) (x : Relative) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ C d k : ℕ, ∃ Q : Polynomial ℕ, Q.natDegree ≤ 2 ∧
    ∀ᶠ B : ℕ in atTop, ∀ y : Launch,
    ∀ T : ℚ, |T| ≤ horizon B → ∀ p : ℕ, let q := query μ y T p
    (∀ i j, i ≠ j → 0 < q.square i j) →
    ‖reference μ x - graph q.input.p q.input.v‖ ≤ L / 2^B →
    (∀ t ≥ (Uniform.inputSize B q + 4)^2,
      let n := d+B/5
      let c := Cell.setup n (t^4) d k (Q.eval (n+4*t^4))
      ∃ (F : c.Data) (H : ℝ), Uniform.Range 9 t c F H ∧
        F.Analytic q ∧ F.Variation (Cell.slope F) ∧ Form.Local F (Cell.slope F) q H) ∧
    (q.p = 0 → ∃ n d z, |q.T| ≤ (2:ℚ)^n / 2^d ∧ Cells q n d z C)

theorem Restart.common {μ : ℚ} {x : Relative} (h : Restart μ x) : Common μ x := by
  intro L hL
  obtain ⟨k,R,boxR,windows⟩ := h L hL
  have hR : 1 ≤ R := (le_add_of_nonneg_left (by positivity)).trans boxR
  obtain ⟨d₀,safe⟩ := Cell.depth (masses μ) hR
  obtain ⟨d,hd,m,hm,a,r,hr,all⟩ := windows d₀
  obtain ⟨Q,deg,learner⟩ := Cell.learner m d k hm hr
  obtain ⟨C,hC⟩ := exists_nat_gt R
  refine ⟨C,d,k,Q,deg,?_⟩
  filter_upwards [all,eventually_ge_atTop (5*(d+20*m+10+k+a+C+81+25*Q.eval 1))]
    with B win big
  intro y T ht p q apart close
  let n := d+B/5
  have hn : 20*m+10 ≤ n := by unfold n; omega
  have cap : R ≤ 2^n := hC.le.trans (by
    exact_mod_cast (show C ≤ 2^n from (show C ≤ n by unfold n; omega).trans Nat.lt_two_pow_self.le))
  have date : |q.T| ≤ (2:ℚ)^n/2^d := date_cover ht
  have step := safe d hd q.σ (by unfold Query.σ; split <;> norm_num)
  have get := win y T ht p apart close
  constructor
  · intro t ht'
    have room : (n+1)^2 ≤ t := grid_scale (q := q) (by omega : 5*d ≤ B) ht'
    have hu : (n+1)^2 ≤ 2*t^4 := room.trans ((Nat.le_pow (by decide : 0 < 4)).trans (by omega))
    let b := Q.eval (n+4*t^4)
    let c := Cell.setup n (t^4) d k b
    obtain ⟨z,flow,G,φ,motion,tubes,H,jets,localData⟩ := get t ht' b
    let F := Cell.data c q z flow R (Cell.loss m n R) (t^2)
    obtain ⟨analytic,variation⟩ := learner n hn _ hu q z flow R (t^2) boxR cap step motion
      _ (Chart.mesh_le le_rfl) G φ tubes
    have hp : 0 ≤ H := le_trans (by norm_num) localData.size
    exact ⟨F,H,cell_range deg (by unfold n; omega) (by unfold n; omega)
      hm hn (by unfold n; omega) (by unfold n; omega) room hR cap hp jets q z flow,
       analytic,variation,localData⟩
  · intro _
    obtain ⟨z,flow,_,_,motion,_⟩ := get _ le_rfl 0
    refine ⟨n,d,z,date,motion.initial,?_⟩
    intro i hi
    obtain ⟨w,start,stop,eq⟩ := motion.at_mesh i hi
    exact ⟨w,start,stop,fun s hs => ⟨(eq s hs).1.trans hC.le,(eq s hs).2⟩⟩

theorem Restart.nearby {μ : ℚ} {x : Relative} (h : Restart μ x) : Nearby μ x := by
  intro L hL
  obtain ⟨C,d,k,Q,_,all⟩ := h.common L hL
  refine ⟨C,?_⟩
  filter_upwards [all] with B win
  intro y _ T ht p q apart close
  obtain ⟨get,cells⟩ := win y T ht p apart close
  refine ⟨fun t ht' => ?_,cells⟩
  obtain ⟨F,H,range,analytic,variation,localData⟩ := get t ht'
  exact ⟨_,F,Cell.slope F,H,range,date_cover ht,analytic,variation,localData⟩

theorem of_tubes (A : Algorithm) {μ : ℚ} (hm : 0 < μ) {S : Set Relative}
    (pos : 0 < volume S)
    (ordinary : ∀ x ∈ S, ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j))
    (cover : ∀ x ∈ S, Restart μ x) : R16c :=
  of_horizons A hm pos ordinary fun x hx => (cover x hx).nearby

end ThreeBody.PredictionTarget
