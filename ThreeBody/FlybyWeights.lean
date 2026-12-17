module
public import ThreeBody.FlybyFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Approximate all reciprocal cubes on the same compact range.
The iteration below uses squared lengths only. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Flyby
open Escape Escape.Coupling Escape.Power

def rootInv (B S : ℝ) : ℕ → ℝ
  | 0 => 1/B
  | m+1 => let y := rootInv B S m; y*(3-S*y^2)/2

def factor (R B : ℝ) := 1-(R/(2*B))^2

theorem root_error {R B L : ℝ} (r : 0 < R) (l : R/2 ≤ L) (b : L ≤ B) (m : ℕ) :
    |1-L^3*(rootInv B (L^2) m)^3| ≤ 3*factor R B^(2^m:ℕ) := by
  have bp : 0 < B := by linarith
  have e : 0 < R/(2*B) := by positivity
  let z := fun m => L*rootInv B (L^2) m
  have bounds (n : ℕ) : 0 ≤ z n ∧ z n ≤ 1 ∧ 1-z n^2 ≤ factor R B^(2^n:ℕ) := by
    induction n with
    | zero =>
      simp only [z,rootInv,mul_one_div,pow_zero,pow_one]
      have p : R/(2*B) ≤ L/B := by
        rw [div_le_div_iff₀ (by positivity) bp]
        nlinarith
      exact ⟨e.le.trans p,(div_le_iff₀ bp).mpr (by linarith),
        sub_le_sub_left (pow_le_pow_left₀ e.le p 2) _⟩
    | succ n ih =>
      obtain ⟨lo,hi,d⟩ := ih
      have eq : z (n+1) = z n*(3-z n^2)/2 := by
        simp only [z,rootInv]
        ring
      have sq := pow_le_one₀ (n:=2) lo hi
      have res : 1-z (n+1)^2 = (1-z n^2)^2*(1-z n^2/4) := by rw [eq]; ring
      refine ⟨?_,?_,?_⟩
      · rw [eq]
        exact div_nonneg (mul_nonneg lo (by linarith)) (by norm_num)
      · nlinarith [mul_nonneg (sq_nonneg (1-z n^2)) (by linarith : 0 ≤ 1-z n^2/4)]
      rw [res,pow_succ (2:ℕ),pow_mul]
      exact (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)).trans
        (pow_le_pow_left₀ (sub_nonneg.mpr sq) d 2)
  obtain ⟨lo,hi,d⟩ := bounds m
  rw [← mul_pow]
  change |1-z m^3| ≤ _
  have sq := pow_le_one₀ (n:=2) lo hi
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ lo hi)),
    show 1-z m^3 = (1+z m+z m^2)*(1-z m) by ring]
  exact mul_le_mul (by linarith) (le_trans (by nlinarith) d) (sub_nonneg.mpr hi) (by norm_num)

def weight (B : ℝ) (m : ℕ) (p : Triple) (i j : Body) :=
  (rootInv B (separation (p i) (p j)^2) m)^3

def trial (a : Input) (B : ℝ) (m : ℕ) (u : Curve) (t : ℝ) : Triple :=
  let p := point a u t
  Cert.Plan.weighted a p (weight B m p)

def approxPull (a : Input) (B : ℝ) (m : ℕ) (u : Curve) (t : ℝ) : State :=
  (U t^2)⁻¹ • lift (trial a B m u t)

def rounds (a : Input) (B : ℝ) (m : ℕ) : ℕ → Curve
  | 0 => fun _ => 0
  | n+1 => prim (approxPull a B m (rounds a B m n))

theorem trial_cont (a : Input) (B : ℝ) (m : ℕ) {u : ℝ → State} (hu : ContinuousOn u ray) :
    ContinuousOn (trial a B m u) ray := by
  have ri : Continuous (fun s => rootInv B s m) := by
    induction m with
    | zero => exact continuous_const
    | succ m ih => simp only [rootInv]; fun_prop
  have p := point_cont a hu
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k => ?_
  unfold trial Cert.Plan.weighted
  apply continuousOn_finsetSum
  intro j _
  by_cases ij : i = j
  · simp [ij]; exact continuousOn_const
  simp only [ite_eq_right ij,weight]
  have w : ContinuousOn (fun t => rootInv B (separation (point a u t i) (point a u t j)^2) m) ray :=
    ri.comp_continuousOn (by unfold separation; fun_prop)
  fun_prop

theorem approx_cont (a : Input) (B : ℝ) (m : ℕ) {u : ℝ → State} (hu : ContinuousOn u ray) :
    ContinuousOn (approxPull a B m u) ray := by
  have c : ContinuousOn (fun t => lift (trial a B m u t)) ray := by
    have := trial_cont a B m hu
    unfold lift
    fun_prop
  have cu : ContinuousOn (fun t => U t ^ 2) ray := by unfold U; fun_prop
  exact (cu.inv₀ (fun _ hs => pow_ne_zero _ (Power.up hs).ne')).smul c

theorem rounds_cont (a : Input) (B : ℝ) (m n : ℕ) : ContinuousOn (rounds a B m n) ray := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => exact prim_cont (approx_cont a B m ih)

theorem rounds_real (a : Input) (B : ℝ) (m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lift (part (rounds a B m n t)) = rounds a B m n t := by
  cases n with
  | zero => funext i k; simp [rounds,lift,part]
  | succ n =>
    apply lift_prim (approx_cont a B m (rounds_cont a B m n)) _ ht
    intro s _
    funext i k
    simp only [lift,part,approxPull,Pi.smul_apply,Complex.real_smul,← Complex.ofReal_mul,
      Complex.ofReal_re]

end ThreeBody.Spatial.Flyby
