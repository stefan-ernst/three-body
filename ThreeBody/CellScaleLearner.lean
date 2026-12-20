module
public import ThreeBody.CellScalePhysical
public import ThreeBody.JetUniform
public import ThreeBody.PredictionNodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-158. The common polynomial uses fixed phase patches. After it
has been chosen, the IVPs, label variations and jets need only local
disks about the exact mesh. Their radii can shrink with the horizon. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockCheck BlockLearn Metric Filter Set

variable {μ h : ℚ} {k m d n : ℕ} {z : ℕ → Z}

private theorem room (hd : d ≤ m) (hn : 20*m+10 ≤ n) :
    Chart.radius m d n ≤ rad m n / 2 := by
  have eq : Chart.radius m d n = 1/(2:ℝ)^(m+3*(n-d)) := by
    have H : Chart.horizon d n = (2:ℝ)^(n-d) := by
      unfold Chart.horizon
      rw [← div_eq_mul_one_div, div_eq_mul_inv, pow_sub₀ _ (by norm_num) (by omega)]
    rw [Chart.radius,H,pow_add,Nat.mul_comm 3,pow_mul,div_div]
  rw [eq,← half]
  exact ulp_anti (by omega)

/-- Use small positive identity patches covering every sample. The
larger ambient tube in `charts` is inside the independent restart disk. -/
theorem Tubular.localTubes (tube : Tubular μ h k m n z)
    (hd : d ≤ m) (hk : k ≤ m) (hn : 20*m+10 ≤ n)
    (inside : ∀ i ≤ 2^n, ‖scaled k (z i)‖ ≤ 1/2) :
    Chart.Tubes m d k n (rad m n / 4) 0 z (samples (masses μ) h)
      ((fun i => scaled k (z i)) '' Iic (2^n)) (longMap (masses μ) h k) := by
  refine ⟨?_,fun i hi => ⟨_,mem_image_of_mem _ hi,by simp⟩,
    fun _ _ _ _ x _ => longMap_real x,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact inside i hi
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨id,fun _ _ => analyticAt_id,fun _ _ => by simp,
    fun _ _ _ => rfl,fun _ _ _ _ => le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (by norm_num)),?_⟩
  intro j hj u hu
  have inc : closedBall (id u) (Chart.radius m d n) ⊆
      closedBall (inputPoint k (z i)) (rad m n) := by
    apply closedBall_subset_closedBall'
    change _ + dist u (Chart.embed (scaled k (z i))) ≤ _
    linarith [mem_closedBall.mp hu,room hd hn]
  obtain ⟨hol,bd⟩ := tube i hi j hj
  exact ⟨hol.mono inc,fun v hv => (bd v (inc hv)).trans (pow_le_pow_right₀ (by norm_num) hk)⟩

/-- The scheduler needs one choice of constants before the precision,
time sign and launch. The horizon witness is mathematical only. -/
theorem training_input (mass : Body → ℚ) (k d m : ℕ) (hd : d ≤ m) (hk : k ≤ m)
    (Q : Polynomial ℕ) (deg : Q.natDegree ≤ 2) :
    let R := (2:ℝ)^k+1
    ∃ C N : ℕ, ∀ n ≥ N, ∀ B ≥ n, ∀ q : Query, q.m = mass →
      (∀ i j, i ≠ j → 0 < q.square i j) →
      |q.T| ≤ (2:ℚ)^n/2^d → Cell.Safe q.m (q.σ/2^d) R →
      ∀ (z : ℕ → Z) (flow : ℕ → Z → Z) (r : ℝ) (G : Set Z) (φ : ℕ → Chart.CZ → Chart.CZ),
      0 ≤ r → RealFlow q.m (q.σ/2^d) (graph q.input.p q.input.v) n z flow →
      ∀ ρ ≤ Chart.clearance m d n, Chart.Tubes m d k n r ρ z flow G φ →
      (∀ s ≥ (n+1)^2, Promise z flow n s k (Q.eval (n+s)) (Q.eval (n+s))) →
      Admissible B C q ∧ ∀ t ≥ (Uniform.inputSize B q + 4)^2,
        Trained (Cell.setup n (t^4) d k (Q.eval (n+4*t^4))) q t := by
  intro R
  have hr : 1 ≤ R := le_add_of_nonneg_left (by positivity)
  obtain ⟨a,jets⟩ := Cell.local_jets mass m d R hr
  obtain ⟨C,hC⟩ := exists_nat_gt R
  obtain ⟨threshold,ready⟩ := Uniform.threshold 9
  refine ⟨C,20*m+10+a+C+81+25*Q.eval 1+threshold,?_⟩
  intro n big B hB q eq apart date safe z flow r G φ width real ρ clear tubes promise
  have hn : 20*m+10 ≤ n := by omega
  have cap : R ≤ 2^n := hC.le.trans (by exact_mod_cast
    (show C ≤ 2^n from (show C ≤ n by omega).trans Nat.lt_two_pow_self.le))
  have motion (t : ℕ) (ht : (n+1)^2 ≤ 2*t^4) (b : ℕ) :
      Cell.Motion (Cell.setup n (t^4) d k b) q z flow R :=
    RealFlow.motion (c := Cell.setup n (t^4) d k b) real tubes width clear hd hn ht safe le_rfl
  have both (t) (ht : (Uniform.inputSize B q + 4)^2 ≤ t) :
      Uniform.Horizon q 9 t ∧ Trained (Cell.setup n (t^4) d k (Q.eval (n+4*t^4))) q t := by
    have scale : (n+1)^2 ≤ t :=
      (Nat.pow_le_pow_left (by unfold Uniform.inputSize; omega) 2).trans ht
    have hu : (n+1)^2 ≤ 2*t^4 :=
      scale.trans ((Nat.le_pow (by decide : 0 < 4)).trans (by omega))
    let b := Q.eval (n+4*t^4)
    let c := Cell.setup n (t^4) d k b
    let F := Cell.data c q z flow R (Cell.loss m n R) (t^2)
    have mo := motion t hu b
    obtain ⟨analytic,variation⟩ := Cell.learner_of_promise hd hn hu (t^2) le_rfl cap safe mo
      width clear tubes (promise _ (by change (n+1)^2 ≤ 4*t^4; omega))
    have localData := jets c rfl hd hn le_rfl q eq apart safe z flow mo r width ρ clear G φ
      tubes (Cell.loss m n R) (t^2)
    have range := cell_range (a := a) (k := k) deg (by omega) (by omega)
      hd hn (by omega) (by omega) scale hr cap (by positivity) le_rfl q z flow
    have nt : n+1 ≤ t := (Nat.le_pow (by decide : 0 < 2)).trans scale
    have start := ready ⟨t,c,F,_,range,0,le_rfl,zero_le_one⟩ (show threshold ≤ t by omega)
    have bounds := Uniform.bounds range analytic start
    have pos : 0 < c.u := by
      change 0 < t^4
      have : 0 < t := by omega
      positivity
    exact ⟨⟨c,F,Cell.slope F,_,range,date,analytic,variation,localData⟩,
      F,_,range,bounds,variation,localData,(Uniform.small_error range start).2,
        Form.close bounds variation localData pos apart⟩
  refine ⟨⟨fun t ht => (both t ht).1,?_⟩,fun t ht => (both t ht).2⟩
  · intro _
    have mo := motion ((n+1)^2) (by
      exact (Nat.le_pow (by decide : 0 < 4)).trans (by omega)) 0
    refine ⟨n,d,z,date,mo.initial,?_⟩
    intro i hi
    obtain ⟨w,start,stop,eq⟩ := mo.at_mesh i hi
    exact ⟨w,start,stop,fun s hs => ⟨(eq s hs).1.trans hC.le,(eq s hs).2⟩⟩

theorem training (μ : ℚ) (k d m : ℕ) (hd : d ≤ m) (hk : k ≤ m)
    (Q : Polynomial ℕ) (deg : Q.natDegree ≤ 2) :
    let R := (2:ℝ)^k+1
    ∃ C N : ℕ, ∀ n ≥ N, ∀ B ≥ n, ∀ q : Query, q.m = masses μ →
      (∀ i j, i ≠ j → 0 < q.square i j) →
      |q.T| ≤ (2:ℚ)^n/2^d → Cell.Safe q.m (q.σ/2^d) R →
      ∀ (z : ℕ → Z) (flow : ℕ → Z → Z) (r : ℝ) (G : Set Z) (φ : ℕ → Chart.CZ → Chart.CZ),
      0 ≤ r → RealFlow q.m (q.σ/2^d) (graph q.input.p q.input.v) n z flow →
      Chart.Tubes m d k n r 0 z flow G φ →
      (∀ s ≥ (n+1)^2, Promise z flow n s k (Q.eval (n+s)) (Q.eval (n+s))) →
      Admissible B C q ∧ ∀ t ≥ (Uniform.inputSize B q + 4)^2,
        Trained (Cell.setup n (t^4) d k (Q.eval (n+4*t^4))) q t := by
  obtain ⟨C,N,h⟩ := training_input (masses μ) k d m hd hk Q deg
  refine ⟨C,N,fun n hn B hB q eq a t s z f r G φ w real =>
    h n hn B hB q eq a t s z f r G φ w real 0 ?_⟩
  have := Chart.horizon_pos d n
  unfold Chart.clearance
  positivity

theorem learner (μ : ℚ) (k d m : ℕ) (hd : d ≤ m) (hk : k ≤ m)
    (Q : Polynomial ℕ) (deg : Q.natDegree ≤ 2) :
    let R := (2:ℝ)^k+1
    ∃ C N : ℕ, ∀ n ≥ N, ∀ B ≥ n, ∀ q : Query, q.m = masses μ →
      (∀ i j, i ≠ j → 0 < q.square i j) →
      |q.T| ≤ (2:ℚ)^n/2^d → Cell.Safe q.m (q.σ/2^d) R →
      ∀ (z : ℕ → Z) (flow : ℕ → Z → Z) (r : ℝ) (G : Set Z) (φ : ℕ → Chart.CZ → Chart.CZ),
      0 ≤ r → RealFlow q.m (q.σ/2^d) (graph q.input.p q.input.v) n z flow →
      Chart.Tubes m d k n r 0 z flow G φ →
      (∀ s ≥ (n+1)^2, Promise z flow n s k (Q.eval (n+s)) (Q.eval (n+s))) →
      Admissible B C q := by
  obtain ⟨C,N,h⟩ := training μ k d m hd hk Q deg
  exact ⟨C,N,fun n hn B hB q m a t s z f r G φ w real tube fit =>
    (h n hn B hB q m a t s z f r G φ w real tube fit).1⟩

open Topology in
theorem clear_grid {x : Relative} (ordinary : Regular (reference μ x)) :
    ∀ᶠ B : ℕ in atTop, Clear μ x (16 * (1/2^B)) := by
  have small := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  unfold Clear
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ ne => (ne h).elim
  have gap : 0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j) := ordinary i j h
  filter_upwards [small.eventually (gt_mem_nhds (div_pos gap (by norm_num : (0:ℝ) < 16)))]
    with B hb _
  rw [one_div_pow] at hb
  exact (mul_comm ..).le.trans (le_of_lt ((lt_div_iff₀ (by norm_num : (0:ℝ) < 16)).mp hb))

/-- A grid displacement in the relative coordinates costs no additional
factor. Take `b₀ = m+d`, so that `m+n = B` exactly. -/
theorem grid_ready (hm : 0 < μ) {K : Five → Relative} {w : Five} (turn : Turns μ K w)
    (hol : ∀ t, AnalyticAt ℝ K t) (rank : ∀ t, Function.Injective (fderiv ℝ K t))
    (period : PeriodOne K)
    (fibers : ∀ t u, K t = K u → ∃ j : Fin 5 → ℤ, u = t + fun i => (j i : ℝ))
    (geometry : StaticGeometry μ K) (θ : Five) :
    ∃ b C start : ℕ, GridReady (fun B => 2^(B-b)) μ C start (flatten (K θ)) := by
  obtain ⟨k,all⟩ := physicalMargin hm turn hol rank period fibers geometry
  obtain ⟨d₀,safe⟩ := Cell.depth (masses μ)
    (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
  obtain ⟨d,hd,m,large,Q,deg,run⟩ := all d₀
  have dm := (le_max_left d k).trans large
  have km := (le_max_right d k).trans large
  obtain ⟨C,N,learn⟩ := learner μ k d m dm km Q deg
  have ordinary : Regular (reference μ (K θ)) := by
    simpa only [zero_smul,add_zero] using! (turn θ).apart 0 (mem_univ _)
  obtain ⟨start,clear⟩ := eventually_atTop.1 (clear_grid ordinary)
  refine ⟨m+d,C,start+m+d+N+20*m+10,?_⟩
  intro B big y _ near T ht p q
  obtain ⟨apart,_⟩ := graph_transfer hm (by positivity) (clear B (by omega))
    (mul_le_mul_of_nonneg_left near (by norm_num)) T p
  let n := d+(B-(m+d))
  have hn : 20*m+10 ≤ n := by unfold n; omega
  let u := flatten.symm (embed y)
  have close : ‖u - K θ‖ ≤ 1/2^(m+n) := by
    rw [show m+n = B by unfold n; omega,norm_sub_rev]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro b
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    simpa [flatten,u] using (norm_le_pi_norm (flatten (K θ) - embed y) (index ((b,i),j))).trans near
  have sign : |q.σ| = 1 := by unfold Query.σ; split <;> norm_num
  obtain ⟨⟨real,tube,_,fit⟩,inside⟩ := run n hn θ u close q.σ sign
  have init : graph q.input.p q.input.v = reference μ u :=
    congrArg₂ graph (cast_center μ y 0) (cast_center μ y 1)
  have date : |q.T| ≤ (2:ℚ)^n/2^d := by
    rw [show n = d+(B-(m+d)) from rfl,pow_add,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
    exact ht
  exact ⟨apart,learn n (by unfold n; omega) B (by unfold n; omega) q rfl apart date
    (safe d hd q.σ sign.le) _ _ _ _ _ (by unfold rad; positivity) (by rw [init]; exact real)
    (tube.localTubes dm km hn inside) fit⟩

end ThreeBody.PredictionTarget.CellScale
