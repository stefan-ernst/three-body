import ThreeBody.ReturnReuse

namespace Review.ReturnReuse
open ThreeBody ThreeBody.ReturnReuse Metric Matrix

theorem edges (s t : ℝ) :
    let x : V3 := s • ![1,1,0] + t • ![1/2,-1/2,1]
    let y : V3 := s • ![1,0,1] + t • ![-1/2,-1,1/2]
    let r := 2*s^2 + 3*t^2/2
    dot x x = r ∧ dot y y = r ∧ dot (y-x) (y-x) = r :=
  triangle s t

theorem masses (μ : ℝ) (r : Sides) (h : Equilateral r) :
    force ![3-2*μ,μ,μ] r = force ![1,1,1] r :=
  same_force μ r h

theorem force (m : Body → ℝ) (p : Triple) (R : V3 →ₗ[ℝ] V3)
    (iso : ∀ x, dot (R x) (R x) = dot x x) (i : Body) :
    accel m (fun j => R (p j)) i = R (accel m p i) :=
  gravity m p R iso i

theorem rotation {X : Type} (P R D : X → X) (x : X) (n : ℕ)
    (step : ∀ i < n, P (D^[i] x) = R (D^[i+1] x))
    (comm : ∀ i < n, P (R^[i] (D^[i] x)) = R^[i] (P (D^[i] x))) :
    P^[n] x = R^[n] (D^[n] x) :=
  restore P R D x n step comm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem linear {F : E → E} (D : E →L[ℂ] E) (b : E) {δ ε : ℝ}
    (err : ∀ x ∈ ball (0 : E) 1, ‖F x - (b + D x)‖ ≤ δ)
    (drift : ‖b‖ + δ ≤ ε) (gain : ‖D‖ + 2 * δ ≤ 1 + ε) :
    ‖F 0‖ ≤ ε ∧ ∀ x ∈ ball (0 : E) 1, ‖F x - F 0‖ ≤ 1 + ε :=
  tidal D b err drift gain

noncomputable def path (F : E → E) (a : E) (n : ℕ) (z : ℂ) :=
  (fun x => F x - F 0 + z • F 0)^[n] (z • a)

private theorem same (F : E → E) (a : E) (n : ℕ) : path F a n = marked F a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    rw [marked, ← ih, path, Function.iterate_succ_apply']
    rfl

variable {a : E} {F : E → E} {ε : ℝ} (he : 0 ≤ ε) (small : ‖a‖ ≤ 1/16)
  (shift : ‖F 0‖ ≤ ε) (hol : DifferentiableOn ℂ F (ball 0 1))
  (image : ∀ x ∈ ball (0 : E) 1, ‖F x - F 0‖ ≤ 1 + ε)
  (n : ℕ) (budget : n * ε ≤ 1/8)

include he small shift hol image budget in
theorem bounded (z : ℂ) (hz : ‖z‖ ≤ 2) :
    ‖path F a n z‖ ≤ 1/8 + 3 * (n * ε) ∧ DifferentiableAt ℂ (path F a n) z := by
  rw [same]
  exact tube he small shift hol image n budget z hz

include he small shift hol image budget in
theorem precision (g : E → ℂ) {B : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (bd : ∀ x ∈ ball (0 : E) 1, ‖g x‖ ≤ B)
    (q : ℕ) :
    ‖(∑ i ∈ Finset.range q, (i.factorial : ℂ)⁻¹ • iteratedDeriv i (g ∘ path F a n) 0)
      - g (F^[n] a)‖ ≤ 2*B / 2^q := by
  rw [same]
  exact readout he small shift hol image n budget g hg bd q

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem power {J : Type} [AddCommGroup J] [Module ℂ J] (T : J →ₗ[ℂ] J) (v : ι → J)
    (A : Matrix ι ι ℂ) (pull : ∀ i, T (v i) = ∑ j, A i j • v j)
    (eval : J →ₗ[ℂ] ℂ) (m : ℕ) (i : ι) :
    eval (T^[m] (v i)) = ((A ^ m) *ᵥ (fun j => eval (v j))) i :=
  substitute T v A pull eval m i

theorem cut (A : Matrix ι ι ℂ) (v g : ι → ℂ) (r s : ℕ) :
    g ⬝ᵥ ((A ^ (r+s)) *ᵥ v) =
      ∑ i, ((A ^ r) *ᵥ v) i * (g ᵥ* (A ^ s)) i :=
  separate A v g r s

end Review.ReturnReuse
