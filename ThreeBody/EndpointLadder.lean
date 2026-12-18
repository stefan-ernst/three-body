module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-103. Propagate a real secant estimate by squaring about an
invariant carrier. The only derivative data are at carrier points.
For a drifting graph, compose the local action and angle bounds. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointLadder

section Fixed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ok` can record actual existence of the block. Outside its domain
the map can be extended arbitrarily. -/
def Control (G : Set E) (A : E → E) (J : E → E →L[ℝ] E)
    (ok : E → Prop) (C : ℝ) :=
  ∀ z ∈ G, ∀ d : ℝ, 0 ≤ d → C*d ≤ 1 → ∀ x, ‖x-z‖ ≤ d →
    ok x ∧ ∀ y, ‖y-z‖ ≤ d →
      ‖A x - A y - J z (x-y)‖ ≤ C*d*‖x-y‖

variable {G : Set E} {A : E → E} {J : E → E →L[ℝ] E}
  {ok : E → Prop} {C B d : ℝ} {x y z : E}

theorem Control.gain (h : Control G A J ok C) (hz : z ∈ G)
    (hb : 1 ≤ B) (bd : ‖J z‖ ≤ B) (hd : 0 ≤ d) (room : C*d ≤ 1)
    (hx : ‖x-z‖ ≤ d) (hy : ‖y-z‖ ≤ d) :
    ‖A x - A y‖ ≤ 2*B*‖x-y‖ := by
  have err := (h z hz d hd room x hx).2 y hy
  apply (norm_le_norm_sub_add _ (J z (x-y))).trans
  refine (add_le_add err ((J z).le_opNorm _)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The second error is measured about the *true carrier image*.
Only the radius and the previous secant constant pay for both gains. -/
theorem Control.double (h : Control G A J ok C)
    (hc : 0 ≤ C) (hb : 1 ≤ B) (bd : ∀ z ∈ G, ‖J z‖ ≤ B)
    (inv : ∀ z ∈ G, A z ∈ G) :
    Control G (A ∘ A) (fun z => (J (A z)).comp (J z))
      (fun x => ok x ∧ ok (A x)) (8*B^2*C) := by
  intro z hz d hd small x hx
  have bp := zero_le_one.trans hb
  have h₂ : 2*B ≤ 8*B^2 := by nlinarith
  have h₁ : 1 ≤ 8*B^2 := by linarith
  have room : C*d ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hc hd)]
  have outer : C*(2*B*d) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hc hd)]
  have move (u : E) (hu : ‖u-z‖ ≤ d) : ‖A u - A z‖ ≤ 2*B*d :=
    (h.gain hz hb (bd z hz) hd room hu (by simpa)).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  have left := h z hz d hd room x hx
  have right := h _ (inv z hz) _ (by positivity) outer _ (move x hx)
  refine ⟨⟨left.1,right.1⟩,?_⟩
  intro y hy
  have g := h.gain hz hb (bd z hz) hd room hx hy
  have r := (right.2 _ (move y hy)).trans
    (mul_le_mul_of_nonneg_left g (by positivity))
  have l := ((J (A z)).le_opNorm _).trans
    (mul_le_mul (bd _ (inv z hz)) (left.2 y hy) (norm_nonneg _) bp)
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply]
  have decomp :
      A (A x) - A (A y) - J (A z) (J z (x-y)) =
      (A (A x) - A (A y) - J (A z) (A x-A y)) +
      J (A z) (A x-A y-J z (x-y)) := by rw [map_sub (J (A z)) (A x-A y)]; abel
  rw [decomp]
  refine (norm_add_le ..).trans ((add_le_add r l).trans ?_)
  have bound : 4*B^2+B ≤ 8*B^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right bound (show 0 ≤ C*d*‖x-y‖ by positivity)]

/-- No intermediate address is an argument of the induction. -/
theorem ladder {m : ℕ} (A : ℕ → E → E) (J : ℕ → E → E →L[ℝ] E)
    (ok : ℕ → E → Prop) (hc : 0 ≤ C) (hb : 1 ≤ B)
    (cell : Control G (A 0) (J 0) (ok 0) C)
    (bd : ∀ j < m, ∀ z ∈ G, ‖J j z‖ ≤ B)
    (inv : ∀ j < m, ∀ z ∈ G, A j z ∈ G)
    (step : ∀ j < m, A (j+1) = A j ∘ A j)
    (jet : ∀ j < m, J (j+1) = fun z => (J j (A j z)).comp (J j z))
    (run : ∀ j < m, ok (j+1) = fun x => ok j x ∧ ok j (A j x))
    (j : ℕ) (hj : j ≤ m) :
    Control G (A j) (J j) (ok j) ((8*B^2)^j*C) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    have lt : j < m := hj
    rw [step j lt,jet j lt,run j lt,pow_succ',mul_assoc]
    exact (ih lt.le).double (by positivity) hb (bd j lt) (inv j lt)

/-- A separate approximation to the derivative can be much coarser
than the value approximation. No derivative of the latter is used. -/
theorem Control.fit (h : Control G A J ok C) (hz : z ∈ G) (hd : 0 ≤ d)
    (room : C*d ≤ 1) (hx : ‖x-z‖ ≤ d) (hc : 0 ≤ C)
    {v : E} {P : E →L[ℝ] E} {ε η : ℝ}
    (val : ‖A z-v‖ ≤ ε) (jet : ‖J z-P‖ ≤ η) :
    ‖A x - (v + P (x-z))‖ ≤ C*d^2 + ε + η*d := by
  have r := ((h z hz d hd room x hx).2 z (by simpa)).trans
    (mul_le_mul_of_nonneg_left hx (by positivity))
  have t := ((J z-P).le_opNorm (x-z)).trans
    (mul_le_mul jet hx (norm_nonneg _) ((norm_nonneg _).trans jet))
  rw [show A x - (v + P (x-z)) =
      (A x-A z-J z (x-z) + (A z-v)) + (J z-P) (x-z) by
        rw [sub_apply]; abel]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ?_ val)) t)
  simpa only [pow_two,mul_assoc] using r

/-- Pay for a finer label mesh by reducing the largest radius. -/
theorem Control.thin (h : Control G A J ok C) (hz : z ∈ G) (hd : 0 ≤ d)
    (hx : ‖x-z‖ ≤ d) (hc : 0 ≤ C)
    {v : E} {P : E →L[ℝ] E} {η : ℝ}
    (small : C*d ≤ η/4) (unit : η ≤ 1)
    (val : ‖A z-v‖ ≤ d*η/4) (jet : ‖J z-P‖ ≤ η/4) :
    ‖A x - (v + P (x-z))‖ ≤ 3*(d*η)/4 := by
  apply (h.fit hz hd (by linarith) hx hc val jet).trans
  linarith [mul_le_mul_of_nonneg_right small hd]

/-- Old starts and all noisy middles belong to the inner separation
band. Doubling the input radius still leaves room in the outer band. -/
theorem bands {K L a r : ℝ} (hk : 1 ≤ K) (hl : 1 ≤ L)
    (hr : 0 ≤ r) (ha : 16*r ≤ a) :
    a ≤ 2*L*a ∧ L*a+3*r ≤ 2*L*a ∧
    K*(2*L*a) ≤ (16*L*K*a)/8 ∧ 2*L*a+r ≤ 2*(16*L*K*a) := by
  have h := mul_le_mul_of_nonneg_right hl (show 0 ≤ a by linarith)
  have k := mul_le_mul_of_nonneg_right hk (show 0 ≤ L*a by linarith)
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

/-- The pre-cell correction need not retract a neighbourhood onto
the leaf. Its derivative at a zero uses only the matrix value. -/
theorem correct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {R : E → F →L[ℝ] E} {D : E →L[ℝ] F}
    (pin : g z = 0) (dg : HasFDerivAt g D z) (dr : DifferentiableAt ℝ R z) :
    z - R z (g z) = z ∧ HasFDerivAt (fun x => x - R x (g x))
      (ContinuousLinearMap.id ℝ E - (R z).comp D) z := by
  refine ⟨by simp [pin],?_⟩
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (dr.hasFDerivAt.clm_apply dg)
  convert! h using 1
  ext v
  simp [pin]

/-- A projected half-response already lands in the next kernel.
Hence the middle correction disappears, also for redundant rows. -/
theorem projected (D P Q : E →L[ℝ] E) (F : E → E)
    (fix : ∀ v, Q (D (P v)) = D (P v)) :
    (F ∘ Q) ∘ (D.comp P) = F ∘ (D.comp P) := by
  funext v
  simp [fix]

end Fixed

section Drift

/-- Bounds on the deviation of the action and the lifted angle
from translation over a block. `a` is the initial action error. -/
def angle (L ε a t : ℝ) := t * (ε + L*(a + t*ε))

theorem angle_double {L ε a b t : ℝ} (hl : 0 ≤ L) (he : 0 ≤ ε) (ht : 0 ≤ t)
    (mid : b ≤ a+t*ε) :
    angle L ε a t + angle L ε b t ≤ angle L ε a (2*t) := by
  unfold angle
  linarith [mul_le_mul_of_nonneg_left mid (show 0 ≤ t*L by positivity),
    show 0 ≤ t^2*L*ε by positivity]

variable {E : Type*} [SeminormedAddCommGroup E] {L ε a t : ℝ}

/-- Both child domains fit and the accumulated endpoint errors
stay within the parent budget. -/
theorem drift_double {x y z u v w : E} {R S : ℝ}
    (hl : 0 ≤ L) (he : 0 ≤ ε) (ht : 0 ≤ t)
    (ix : ‖x‖ ≤ a) (room : a+2*t*ε ≤ R)
    (strip : ‖u‖ + angle L ε a (2*t) ≤ S)
    (left : ‖y-x‖ ≤ t*ε) (turn : ‖v-u‖ ≤ angle L ε a t) :
    ‖y‖ + t*ε ≤ R ∧ ‖v‖ + angle L ε ‖y‖ t ≤ S ∧
      (‖z-y‖ ≤ t*ε → ‖w-v‖ ≤ angle L ε ‖y‖ t →
        ‖z-x‖ ≤ 2*t*ε ∧ ‖w-u‖ ≤ angle L ε a (2*t)) := by
  have mid : ‖y‖ ≤ a+t*ε := by linarith [norm_le_norm_sub_add y x]
  have total := angle_double hl he ht mid
  refine ⟨by linarith,by linarith [norm_le_norm_sub_add v u],?_⟩
  intro right step
  exact ⟨by linarith [norm_sub_le_norm_sub_add_norm_sub z y x],
    by linarith [norm_sub_le_norm_sub_add_norm_sub w v u]⟩

end Drift
end ThreeBody.EndpointLadder
