module

public import ThreeBody.ReturnKernel
public import ThreeBody.PredictionPatch
public import ThreeBody.PredictionIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. The real evaluation law is tested on individual commuting
maps. Existence of enough such maps is a conclusion of the return
argument. Neither holomorphic intertwining nor long maps are inputs. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnCell
open BlockArc BlockLearn PredictionTarget ReturnGroup Set Filter Metric Module
open Chart (CZ)
open scoped Topology

variable {M : Set Z} {S : M → M} {p : Body → ℚ} {h : ℚ} {x : M}

/-- One mesh, with all derivatives taken on the undamped series.
Only derivatives along visits are subject to the growth bound. -/
structure Returns (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M) : Prop where
  onto : Function.Surjective S
  step : ∀ y : M, realStep p h y = (S y).val
  estimates : ∃ (m : ℕ) (g : Z → Fin m → ℝ) (L : ℝ) (N : ℕ) (B : ℕ → ℝ),
    Paths M L ∧ 1 ≤ L ∧ g x = 0 ∧ (∀ y, g y.val = 0 → g (S y) = 0) ∧
    (∀ y : M, DifferentiableAt ℝ g y) ∧ Continuous (fun y : M => fderiv ℝ g y) ∧
    (∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range) ∧
    (∀ i (y : M), DifferentiableAt ℝ (samples p h i) y) ∧
    (∀ i, Continuous (fun y : M => fderiv ℝ (samples p h i) y)) ∧
    (∀ n ≥ N, 1 ≤ B n) ∧
    (∀ n ≥ N, ∀ i ≤ 2^(n+1), ∀ j : ℕ, ∀ u : Z,
      fderiv ℝ g (S^[j] x) u = 0 →
      ‖fderiv ℝ (samples p h i) (S^[j] x) u‖ ≤ B n * ‖u‖) ∧
    ∀ n ≥ N, ∀ y, ∃ i ≤ 2^n, 3*(B n*L)*(n+2:ℝ)^2 * dist (S^[i] x) y ≤ 1

theorem Returns.along (a : Returns p h S x) (i : ℕ) (y : M) :
    samples p h i y = (S^[i] y).val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [samples,Function.iterate_succ_apply',← samples,ih,a.step,Function.iterate_succ_apply']

theorem Returns.rotation [CompactSpace M] (a : Returns p h S x) :
    Nonempty (Rotation S x) := by
  obtain ⟨m,g,L,N,B,paths,hl,hx,preserve,dg,cg,rank,df,cf,hb,bound,net⟩ := a.estimates
  have cost (n) (hn : n ≥ N) := one_le_mul_of_one_le_of_one_le (hb n hn) hl
  have dense := dense_visits (fun i : ℕ => S^[i] x) N (fun n => B n * L) cost net
  have zero (y : M) : g y = 0 := by
    have cont : Continuous (fun z : M => g z) := continuous_iff_continuousAt.mpr
      fun z => (dg z).continuousAt.comp continuous_subtype_val.continuousAt
    apply dense.induction_on y (p := fun z => g z = 0) (isClosed_eq cont continuous_const)
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact preserve _ ih
  refine of_visits a.onto N (fun n => B n * L) cost ?_ net
  intro n hn i hi y z
  have est := restricted paths g zero dg (samples p h i) (df i) (B n)
    (zero_le_one.trans (hb n hn)) (on_closure _ dense _ cg rank _ (cf i) _ (bound n hn i hi)) y z
  rw [a.along,a.along] at est
  exact est

theorem transitive (r : Rotation S x) (a b : M) :
    ∃ f : M → M, Continuous f ∧ Function.Commute f S ∧ f a = b := by
  let c := r.add b (r.neg a)
  refine ⟨r.add c,r.joint.comp (continuous_const.prodMk continuous_id),?_,?_⟩
  · intro y
    have step (z) : r.add (S x) z = S z := r.shift 1 z
    rw [← step y,← step (r.add c y),← r.assoc,r.comm c, r.assoc]
  · unfold c
    rw [r.assoc,r.comm (r.neg a),r.cancel,r.comm,r.zero]

def raw (k : ℕ) (z : CZ) := (2:ℂ)^k • z

theorem raw_input (k : ℕ) (z : Z) : raw k (inputPoint k z) = Chart.embed z := by
  funext i
  simp [raw,inputPoint,scaled]
  field_simp

/-- A germ in ambient displacement coordinates. Test evaluation at
each `y` only for symmetries moving `a` to the local point `P u`.
No existence of such a symmetry is assumed. -/
structure Germ (S : M → M) (k : ℕ) (r : ℝ) (a : M) (K : M → CZ → CZ) : Prop where
  pos : 0 < r
  hol : ∀ y, AnalyticOnNhd ℂ (K y) (ball 0 r)
  cap : ∀ y, ∀ u ∈ ball (0:CZ) r, ‖raw k (K y u)‖ + 1 ≤ 2^k
  fix : ∀ y : M, ‖inputPoint k y - inputPoint k a‖ < r →
    K a (inputPoint k y - inputPoint k a) = inputPoint k y
  real : ∃ P : Z → M, P 0 = a ∧ ContinuousAt P 0 ∧ ∀ y,
    ∀ᶠ u in 𝓝 0, ∀ f : M → M, Continuous f → Function.Commute f S → f a = P u →
      K y (Chart.embed u) = inputPoint k (f y)

variable {k : ℕ} {r : ℝ} {a : M} {K : M → CZ → CZ}

theorem Germ.intertwine (g : Germ S k r a K) (ret : Returns p h S x)
    (rot : Rotation S x) (safe : Cell.Safe p h (2^k+1)) (y : M) {u : CZ} (hu : u ∈ ball 0 r) :
    complexStep p h (raw k (K y u)) = raw k (K (S y) u) := by
  have hol (z : M) : AnalyticOnNhd ℂ (fun v => raw k (K z v)) (ball 0 r) :=
    fun v hv => (show AnalyticAt ℂ (fun _ : CZ => (2:ℂ)^k) v from analyticAt_const).smul
      (g.hol z v hv)
  have next : AnalyticOnNhd ℂ (complexStep p h ∘ fun v => raw k (K y v)) (ball 0 r) :=
    fun v hv => (step_analytic safe ((g.cap y v hv).trans
      (le_add_of_nonneg_right zero_le_one))).comp (f := fun w => raw k (K y w)) (hol y v hv)
  refine real_slice_identity g.pos next (hol (S y)) ?_ hu
  obtain ⟨P,_,_,test⟩ := g.real
  filter_upwards [test y,test (S y)] with v hv hv'
  obtain ⟨f,hf,comm,eq⟩ := transitive rot a (P v)
  simp only [Function.comp_apply]
  rw [hv f hf comm eq,hv' f hf comm eq,comm y,raw_input,raw_input,step_real,ret.step]

end ThreeBody.ReturnCell
