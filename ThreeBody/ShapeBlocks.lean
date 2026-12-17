module

public import ThreeBody.SliceBlocks
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Topology.DenseEmbedding
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-64 / R16b. Recover a Gram entry by a finite family of jets,
fix the marker angle on the momentum level, and sum a requested
prefix of the angular rate without a periodic primitive. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ShapeBlocks
open Set

/-- Two velocity-product derivatives give the missing skew entry
times the squared departure from a scalar acceleration matrix. -/
theorem skew_equation {P W : ℝ → V3} {X Y : V3} {a b c t : ℝ}
    (hp : ∀ k, HasDerivAt (fun s => P s k) ((a • X + b • Y) k) t)
    (hw : ∀ k, HasDerivAt (fun s => W s k) ((b • X + c • Y) k) t) :
    let x := dot X (P t)
    let y := dot Y (W t)
    let S := dot X (W t) + dot Y (P t)
    let pp := deriv (fun s => dot (P s) (P s)) t
    let pw := deriv (fun s => dot (P s) (W s)) t
    b * (2*a*x + b*S - pp) + (a-c) * (2*pw - (a+c)*S - 2*b*(x+y)) =
      (b^2 + (a-c)^2) * (dot X (W t) - dot Y (P t)) := by
  dsimp only
  obtain ⟨pp,pw⟩ := SliceBlocks.kinetic hp hw
  rw [pp.deriv, pw.deriv]
  ring

/-- If the coefficient is not identically zero, each dense line has a
nonzero Taylor coefficient at its origin. Compactness gives one finite
set of orders for all starting phases. -/
theorem jet_cover {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (line : X → ℝ → X) (d : ℕ → X → ℝ)
    (dense : ∀ x, DenseRange (line x)) (cont : ∀ j, Continuous (d j))
    (an : ∀ x t, AnalyticAt ℝ (d 0 ∘ line x) t)
    (jets : ∀ x j, d j x = iteratedDeriv j (d 0 ∘ line x) 0)
    (nonzero : d 0 ≠ 0) :
    ∃ I : Finset ℕ, ∀ x, 0 < ∑ j ∈ I, d j x ^ 2 := by
  let U := fun j => {x | d j x ≠ 0}
  have cover : (univ : Set X) ⊆ ⋃ j, U j := by
    intro x _
    apply mem_iUnion.mpr
    cases h : analyticOrderAt (d 0 ∘ line x) 0 with
    | top =>
      have zero := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 (an x)).mp h
      exact False.elim (nonzero ((dense x).equalizer (cont 0) continuous_const zero))
    | coe n =>
      refine ⟨n, ?_⟩
      change d n x ≠ 0
      rw [jets]
      exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (an x 0)).mp h).2
  obtain ⟨I,sub⟩ := isCompact_univ.elim_finite_subcover U
    (fun j => isOpen_ne_fun (cont j) continuous_const) cover
  refine ⟨I, fun x => ?_⟩
  obtain ⟨j,hj,hn⟩ := mem_iUnion₂.mp (sub (mem_univ x))
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,hj,sq_pos_of_ne_zero hn⟩

/-- Restrict the torus functions to the launch line. Subtraction of
the known skew rate at each order avoids dividing by a vanishing
coefficient. The final denominator is supplied by `jet_cover`. -/
theorem corrected (d N : ℕ → ℝ → ℝ) (k r : ℝ → ℝ)
    (init : ∀ t, N 0 t = d 0 t * k t)
    (dk : ∀ t, HasDerivAt k (r t) t)
    (dd : ∀ j t, HasDerivAt (d j) (d (j+1) t) t)
    (step : ∀ j t, N (j+1) t = deriv (N j) t - d j t * r t) (j : ℕ) :
    N j = fun s => d j s * k s := by
  induction j with
  | zero => exact funext init
  | succ j ih =>
    funext s
    rw [step, ih, ((dd j s).fun_mul (dk s)).deriv, add_sub_cancel_right]

private theorem weighted {ι : Type*} (I : Finset ι) (d N : ι → ℝ)
    (pos : 0 < ∑ i ∈ I, d i ^ 2) (k : ℝ) (eq : ∀ i ∈ I, N i = d i * k) :
    (∑ i ∈ I, d i * N i) / (∑ i ∈ I, d i ^ 2) = k := by
  apply (div_eq_iff pos.ne').mpr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [eq i h]
  ring

/-- One analytic inverse on the whole nonexceptional jet domain, not
a choice of the first nonzero observation at each phase. Apply to
the six corrected observations indexed by two rows and three orders. -/
theorem analytic_readout {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (I : Finset ι) (d N : ι → X → ℝ) (x : X)
    (ad : ∀ i ∈ I, AnalyticAt ℝ (d i) x) (an : ∀ i ∈ I, AnalyticAt ℝ (N i) x)
    (pos : 0 < ∑ i ∈ I, d i x ^ 2) :
    let f := fun y => (∑ i ∈ I, d i y * N i y) / (∑ i ∈ I, d i y ^ 2)
    AnalyticAt ℝ f x ∧ ∀ k : ℝ, (∀ i ∈ I, N i x = d i x * k) → f x = k := by
  constructor
  · exact (I.analyticAt_fun_sum (fun i h => (ad i h).mul (an i h))).div
      (I.analyticAt_fun_sum (fun i h => (ad i h).pow 2)) pos.ne'
  · exact weighted I (fun i => d i x) (fun i => N i x) pos

/-- A single finite formula for the entire dense orbit. `X` is the
compact phase space, `chart` a local parametrization. Only the initial
observation is assumed to factor; the unknown `k` lives on time alone.
Use either nontrivial coefficient, or their sum of squares. -/
theorem finite_observer {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (line : X → ℝ → X) (x₀ : X) (d N : ℕ → X → ℝ) (k r : ℝ → ℝ)
    (dense : ∀ x, DenseRange (line x)) (cont : ∀ j, Continuous (d j))
    (an : ∀ x t, AnalyticAt ℝ (d 0 ∘ line x) t)
    (jets : ∀ x j, d j x = iteratedDeriv j (d 0 ∘ line x) 0)
    (nonzero : d 0 ≠ 0)
    (init : ∀ t, N 0 (line x₀ t) = d 0 (line x₀ t) * k t)
    (dk : ∀ t, HasDerivAt k (r t) t)
    (dd : ∀ j t, HasDerivAt (d j ∘ line x₀) (d (j+1) (line x₀ t)) t)
    (step : ∀ j t, N (j+1) (line x₀ t) =
      deriv (N j ∘ line x₀) t - d j (line x₀ t) * r t) :
    ∃ I : Finset ℕ, (∀ x, 0 < ∑ j ∈ I, d j x ^ 2) ∧
      let f := fun x => (∑ j ∈ I, d j x * N j x) / (∑ j ∈ I, d j x ^ 2)
      f ∘ line x₀ = k ∧ ∀ (chart : E → X) (z : E),
        (∀ j ∈ I, AnalyticAt ℝ (d j ∘ chart) z) →
        (∀ j ∈ I, AnalyticAt ℝ (N j ∘ chart) z) → AnalyticAt ℝ (f ∘ chart) z := by
  obtain ⟨I,pos⟩ := jet_cover line d dense cont an jets nonzero
  refine ⟨I,pos,?_,?_⟩
  · funext t
    have obs := corrected (fun j => d j ∘ line x₀) (fun j => N j ∘ line x₀)
      k r init dk dd step
    exact weighted I (fun j => d j (line x₀ t)) (fun j => N j (line x₀ t))
      (pos _) (k t) (fun j _ => congrFun (obs j) t)
  · intro chart z hd hn
    exact (analytic_readout I (fun j => d j ∘ chart) (fun j => N j ∘ chart)
      z hd hn (pos _)).1

/-- Planar order reduction. In units of the side length the two edges
are `(1,0)` and `(1/2,z)`. Equal radial products for the three edges
force equal squared speeds, with either orientation. -/
theorem planar_speeds {a b c d z : ℝ} (height : 4*z^2 = 3)
    (second : c/2 + z*d = a) (third : (a-c)/2 - z*(b-d) = a) :
    c^2+d^2 = a^2+b^2 ∧ (a-c)^2+(b-d)^2 = a^2+b^2 := by
  have nz : z ≠ 0 := by intro h; rw [h] at height; norm_num at height
  have hc : c = a/2 - z*b := by linarith
  have hd : d = z*a + b/2 := by
    apply mul_left_cancel₀ nz
    linear_combination second - hc/2 - a/4 * height
  rw [hc,hd]
  constructor <;> linear_combination (a^2+b^2)/4 * height

/-- Equal radius, radial product and speed imply equal lengths under
the common scalar fundamental solutions of the central equation. -/
theorem common_scale {q v r w : V3} (size : dot q q = dot r r)
    (radial : dot q v = dot r w) (speed : dot v v = dot w w) (a b : ℝ) :
    dot (a • q + b • v) (a • q + b • v) = dot (a • r + b • w) (a • r + b • w) := by
  simp [dot, Fin.sum_univ_three] at *
  linear_combination a^2 * size + 2*a*b * radial + b^2 * speed

/-- Both scalar constraints have polynomial cofactors off the graph.
`A,B` are marker coordinates, `p,q` their unfrozen rates. -/
theorem gauge {A B ρ : ℝ → ℝ} {t p q : ℝ}
    (da : HasDerivAt A (p + ρ t * (A t*q-B t*p) * B t) t)
    (db : HasDerivAt B (q - ρ t * (A t*q-B t*p) * A t) t)
    (dr : HasDerivAt ρ (-(ρ t)^2 * (2*(A t*p+B t*q))) t) :
    let e := fun s => ρ s * (A s^2 + B s^2) - 1
    HasDerivAt e (-ρ t * (2*(A t*p+B t*q)) * e t) t ∧
    HasDerivAt B (-q * e t + ρ t * (A t*p+B t*q) * B t) t := by
  dsimp only
  constructor
  · convert (dr.mul ((da.pow 2).add (db.pow 2))).sub_const 1 using 1
    norm_num
    ring
  · exact db.congr_deriv (by ring)

/-- The two transverse spin rows pair with each other. The gauge need
not commute with them. Its pairing with the axial row is enough. -/
theorem spatial_kernel {h A u v x y z w : ℝ} (spin : h ≠ 0) (marker : A ≠ 0)
    (a : h*y + u*w = 0) (b : -h*x + v*w = 0) (c : A*w = 0)
    (d : -u*x - v*y - A*z = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  obtain rfl := (mul_eq_zero.mp c).resolve_left marker
  have hx : x = 0 := (mul_eq_zero.mp (show h*x = 0 by linarith)).resolve_left spin
  have hy : y = 0 := (mul_eq_zero.mp (show h*y = 0 by linarith)).resolve_left spin
  exact ⟨hx,hy,(mul_eq_zero.mp (show A*z = 0 by rw [hx,hy] at d; linarith)).resolve_left marker,rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hamiltonian extension differs from the gauge field by
`−(J−h) X_α`. On a momentum-tangent curve even their derivatives agree. -/
theorem extension {g X : ℝ → E} {J : ℝ → ℝ} {v w : E} {t h : ℝ}
    (dg : HasDerivAt g v t) (dx : HasDerivAt X w t)
    (level : J t = h) (tangent : HasDerivAt J 0 t) :
    HasDerivAt (fun s => g s - (J s - h) • X s) v t := by
  simpa [level] using! dg.sub ((tangent.sub_const h).smul dx)

/-- A rounded squaring chain stays in the range where each local
estimate is valid. The guard budget includes every rounding. -/
theorem winding (e : ℕ → ℝ) {ε : ℝ} {n : ℕ} (eps : 0 ≤ ε)
    (init : e 0 ≤ ε) (budget : 3^n * (3*ε) ≤ 1)
    (step : ∀ j < n, e j ≤ 1 → e (j+1) ≤ 3 * e j + ε) :
    2 * e n + ε ≤ 3^n * (3*ε) := by
  induction n with
  | zero => simp only [pow_zero,one_mul]; linarith
  | succ n ih =>
    rw [pow_succ] at budget ⊢
    have small : 3^n * (3*ε) ≤ 1 := by linarith
    have h := ih small (fun j hj => step j (by omega))
    linarith [step n (by omega) (by linarith)]

/-- Combine the angle bound with the section error. The exact center
is a common translation, absorbed into the output map. -/
theorem readout {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R Q : E →L[ℝ] E} {x y : E} {convert : E →L[ℝ] F} {output center : F}
    {C r M δ ε : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (op : ‖convert‖ ≤ C) (iso : ‖R‖ ≤ 1) (angle : ‖R-Q‖ ≤ δ)
    (state : ‖x-y‖ ≤ r) (size : ‖y‖ ≤ M)
    (rounding : ‖convert (Q y) + center - output‖ ≤ ε) :
    ‖convert (R x) + center - output‖ ≤ C * (r + δ*M) + ε := by
  have rot : ‖R x - Q y‖ ≤ r + δ*M := by
    apply (norm_sub_le_norm_sub_add_norm_sub (R x) (R y) (Q y)).trans
    rw [← map_sub]
    exact add_le_add ((R.le_of_opNorm_le iso _).trans (by rwa [one_mul]))
      (((R-Q).le_of_opNorm_le angle _).trans (mul_le_mul_of_nonneg_left size hd))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (convert (Q y) + center) _).trans
  rw [add_sub_add_right_eq_sub, ← map_sub]
  exact add_le_add ((convert.le_of_opNorm_le op _).trans
    (mul_le_mul_of_nonneg_left rot hc)) rounding

end ThreeBody.ShapeBlocks
