module

public import SpatialKAM.Domain
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! Polarization of `p·dq − q·dp`. Keeping the two rotations distinct
until differentiation avoids angles and square roots of node actions. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open ThreeBody KAM.Planetary
open scoped ContDiff Topology

def wedge (u v : Node) := u.2 * v.1 - u.1 * v.2

def spatial (x y : Canonical) :=
  dot (x 1 0) (y 0 0) - dot (x 0 0) (y 1 0) +
  (dot (x 1 1) (y 0 1) - dot (x 0 1) (y 1 1))

def flat (x y : Flat) :=
  KAM.symplecticForm x.1.1 y.1.1 + KAM.symplecticForm x.1.2 y.1.2 +
    wedge x.2.1 y.2.1 + wedge x.2.2 y.2.2

def spatialB : Canonical →L[ℝ] Canonical →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ spatial (by intros; simp [spatial, dot, Fin.sum_univ_three]; ring)
    (by intros; simp [spatial, dot, Fin.sum_univ_three]; ring)
    (by intros; simp [spatial, dot, Fin.sum_univ_three]; ring)
    (by intros; simp [spatial, dot, Fin.sum_univ_three]; ring)).toContinuousBilinearMap

def flatB : Flat →L[ℝ] Flat →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ flat (by intros; simp [flat, wedge, KAM.symplecticForm, Fin.sum_univ_two]; ring)
    (by intros; simp [flat, wedge, KAM.symplecticForm, Fin.sum_univ_two]; ring)
    (by intros; simp [flat, wedge, KAM.symplecticForm, Fin.sum_univ_two]; ring)
    (by intros; simp [flat, wedge, KAM.symplecticForm, Fin.sum_univ_two]; ring)).toContinuousBilinearMap

def mixed (u : Node) (c s : ℝ) (v : Node) (d t : ℝ) :=
  c * d * (u.1 * v.1 + u.2 * v.2) + s * t

theorem Rotation.diag {u : Node} {c s : ℝ} (h : Rotation u c s) :
    mixed u c s u c s = 2 * c := by
  unfold Rotation sq at h
  unfold mixed
  rw [← pow_two s, h]
  ring

def twist (A B : V3 → V3) (q p : V3) := dot (A p) (B q) - dot (A q) (B p)

private def e₁ : V3 := ![1,0,0]
private def e₂ : V3 := ![0,1,0]
private def e₃ : V3 := ![0,0,1]

private theorem twist_spin (u : Node) (c s : ℝ) (v : Node) (d t : ℝ) (q p : V3) :
    let T := twist (turn u c s) (turn v d t)
    T q p = cross q p 0 * T e₂ e₃ + cross q p 1 * T e₃ e₁ +
      cross q p 2 * (mixed u c s v d t * wedge u v) := by
  have row (a b f g i j : ℝ) :
      (a * p 0 + b * p 1 + f * p 2) * (g * q 0 + i * q 1 + j * q 2) -
      (a * q 0 + b * q 1 + f * q 2) * (g * p 0 + i * p 1 + j * p 2) =
      cross q p 0 * (f * i - b * j) + cross q p 1 * (a * j - f * g) +
      cross q p 2 * (b * g - a * i) := by simp [cross]; ring
  have lin (w : Node) (a b : ℝ) (x : V3) (k : Fin 3) :
      turn w a b x k = turn w a b e₁ k * x 0 + turn w a b e₂ k * x 1 + turn w a b e₃ k * x 2 := by
    fin_cases k <;> simp [turn, e₁, e₂, e₃] <;> ring
  have col (k : Fin 3) :
      let A := turn u c s
      let B := turn v d t
      A p k * B q k - A q k * B p k =
        cross q p 0 * (A e₃ k * B e₂ k - A e₂ k * B e₃ k) +
        cross q p 1 * (A e₁ k * B e₃ k - A e₃ k * B e₁ k) +
        cross q p 2 * (A e₂ k * B e₁ k - A e₁ k * B e₂ k) := by
    dsimp only
    rw [lin u c s p, lin u c s q, lin v d t p, lin v d t q, row]
  have hz : twist (turn u c s) (turn v d t) e₁ e₂ = mixed u c s v d t * wedge u v := by
    simp [twist, dot, Fin.sum_univ_three, turn, e₁, e₂, mixed, wedge]
    ring
  rw [← hz]
  simp only [twist, dot, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => col k

theorem twist_vertical (u : Node) (c s : ℝ) (v : Node) (d t : ℝ) (q p : V3) {a : ℝ}
    (h : cross q p = vertical a) :
    twist (turn u c s) (turn v d t) q p = a * (mixed u c s v d t * wedge u v) := by
  simpa [h, vertical] using twist_spin u c s v d t q p

theorem twist_pair (u : Node) (c s : ℝ) (v : Node) (d t : ℝ) (q p Q P : V3) {g : ℝ}
    (h : cross q p + cross Q P = vertical g) :
    twist (turn u c s) (turn v d t) q p + twist (turn u c s) (turn v d t) Q P =
      g * (mixed u c s v d t * wedge u v) := by
  have h0 : cross q p 0 + cross Q P 0 = 0 := congrFun h 0
  have h1 : cross q p 1 + cross Q P 1 = 0 := congrFun h 1
  have h2 : cross q p 2 + cross Q P 2 = g := congrFun h 2
  rw [twist_spin, twist_spin u c s v d t Q P]
  rw [add_add_add_comm, add_add_add_comm (cross q p 0 * _), ← add_mul, ← add_mul, ← add_mul,
    h0, h1, h2, zero_mul, zero_mul, zero_add, zero_add]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem differentiate (B : F →L[ℝ] F →L[ℝ] ℝ) {f : E → F} {x : E}
    (h : AnalyticAt ℝ f x) (u v : E) :
    fderiv ℝ (fun y => B (f y) (fderiv ℝ f y v)) x u =
      B (fderiv ℝ f x u) (fderiv ℝ f x v) + B (f x) (fderiv ℝ (fderiv ℝ f) x u v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((h.contDiffAt (n := ω)).fderiv_right (m := ω) (by simp)).analyticAt.differentiableAt
  have hh := (B.hasFDerivAt.comp x h.differentiableAt.hasFDerivAt).clm_apply
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  rw [show fderiv ℝ (fun y => B (f y) (fderiv ℝ f y v)) x = _ from hh.fderiv]
  simp [add_comm]

theorem symplectic_of_primitive (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (ha : ∀ u v, A v u = -A u v) (hb : ∀ u v, B v u = -B u v)
    {f : E → F} {x : E} (h : AnalyticAt ℝ f x)
    (hp : ∀ᶠ y in 𝓝 x, ∀ v, B (f y) (fderiv ℝ f y v) = A y v) (u v : E) :
    B (fderiv ℝ f x u) (fderiv ℝ f x v) = A u v := by
  have hd (a b : E) := differentiate B h a b
  have eq (a b : E) : B (fderiv ℝ f x a) (fderiv ℝ f x b) +
      B (f x) (fderiv ℝ (fderiv ℝ f) x a b) = A a b := by
    have he : (fun y => B (f y) (fderiv ℝ f y b)) =ᶠ[𝓝 x] fun y => A y b :=
      hp.mono fun _ hy => hy b
    rw [← hd, he.fderiv_eq]
    exact DFunLike.congr_fun ((A.flip b).hasFDerivAt (x := x)).fderiv a
  have hs := (h.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega u v
  have he := eq v u
  rw [ha u v, hb (fderiv ℝ f x u), ← hs] at he
  linarith [eq u v]

end
end SpatialKAM.RPS
