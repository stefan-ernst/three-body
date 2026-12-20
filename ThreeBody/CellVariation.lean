module

public import ThreeBody.CellLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-74. The same mathematical data satisfy both analytic interfaces
of the learner, including the true launch variations at every label. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Cell
open BlockArc BlockCheck Chart Set MvPolynomial

variable {c : Setup} {q : Query} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
  {R J : ℝ} {g m : ℕ} {r ρ : ℝ} {G : Set Z} {φ : ℕ → CZ → CZ}

def slope (F : c.Data) (key : c.Key) (j : Coord) : ℝ → ℝ :=
  deriv (fun t => F.label c.n (F.shifted j t) key)

def order (s : c.Slot) : ℕ :=
  match s with
  | none => 0
  | some j => j.val

theorem label_disk (J : ℝ) (g : ℕ) (a : Tubes m c.depth c.box c.n r ρ mesh flow G φ)
    (hr : 0 ≤ r) (hρ : ρ ≤ clearance m c.depth c.n) (hd : c.depth ≤ m)
    (hn : 20*m+10 ≤ c.n) (hR : 2^c.box+1 ≤ R)
    (safe : Safe q.m (c.step q) R) (motion : Motion c q mesh flow R)
    (key : c.Key) (j : Coord) :
    let F := data c q mesh flow R J g
    Disk (ulp (bits m c.n)) (R * (1/4)^order key.2.1)
      (fun t => F.label c.n (F.shifted j t) key) := by
  rcases key with ⟨w,s,l⟩
  let k := Setup.ticks (c.extra s) c.n w
  have hk : k ≤ 2^c.n := c.length_le _ _ _
  have along : flow k (mesh 0) = mesh k := by simpa using motion.along 0 k (by simpa using hk)
  obtain ⟨f,hol,bd,real⟩ := line_disk a hr hρ hd hn hR hk along j
    (poly q.m (c.step q) (order s) l)
  refine ⟨f,hol,fun u hu => (bd u hu).trans (safe.small.weighted l (order s)),?_⟩
  intro t ht
  rw [real t ht]
  cases s with
  | none => simp [poly,order,Setup.Data.label,Setup.Data.shifted,Setup.Data.observe,data,k]
  | some i => rfl

theorem variation (g : ℕ) (a : Tubes m c.depth c.box c.n r ρ mesh flow G φ)
    (hr : 0 ≤ r) (hρ : ρ ≤ clearance m c.depth c.n) (hd : c.depth ≤ m)
    (hn : 20*m+10 ≤ c.n) (hu : bits m c.n ≤ 6*c.u+1) (hR : 2^c.box+1 ≤ R)
    (hJ : R / ulp (bits m c.n) / ulp (bits m c.n) ≤ J)
    (safe : Safe q.m (c.step q) R) (motion : Motion c q mesh flow R) :
    let F := data c q mesh flow R J g
    F.Variation (slope F) ∧
    ∀ key j t, t ∈ Icc 0 c.stepSize →
      |slope F key j t| ≤ R * (1/4)^order key.2.1 / ulp (bits m c.n) := by
  have h (key : c.Key) (j : Coord) (t : ℝ) (ht : t ∈ Icc 0 c.stepSize) :=
    (label_disk J g a hr hρ hd hn hR safe motion key j).slope (ulp_pos _)
      (show t ∈ Icc 0 (ulp (bits m c.n)) from ⟨ht.1,ht.2.trans (ulp_anti hu)⟩)
  refine ⟨⟨fun key j t ht => (h key j t ht).1,?_⟩,fun key j t ht => (h key j t ht).2.1⟩
  intro key j t ht
  apply (h key j t ht).2.2.trans
  apply mul_le_mul_of_nonneg_right _ ht.1
  apply le_trans _ hJ
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (zero_le_one.trans safe.1)
      (pow_le_one₀ (by norm_num) (by norm_num))) (ulp_pos _).le) (ulp_pos _).le

def loss (m n : ℕ) (R : ℝ) := R * 2^(2*bits m n)

theorem margins {n u : ℕ} (hn : 20*m+10 ≤ n) (hu : (n+1)^2 ≤ 2*u)
    (hr : 1 ≤ R) (hr' : R ≤ 2^n) :
    5*R ≤ loss m n R ∧ 2^(3*n+2*m+1) ≤ loss m n R ∧
    loss m n R + 1 ≤ 2^(2*u) ∧ bits m n ≤ 6*u+1 ∧
    R / ulp (bits m n) / ulp (bits m n) ≤ loss m n R := by
  have room : n+2*bits m n+1 ≤ 2*u := by
    unfold bits
    nlinarith [Nat.mul_le_mul_right n hn]
  unfold loss
  refine ⟨?_,?_,?_,by omega,?_⟩
  · rw [mul_comm 5]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : (5:ℝ) ≤ 2^3)
      (pow_le_pow_right₀ (by norm_num) (by unfold bits; omega))) (zero_le_one.trans hr)
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 3*n+2*m+1 ≤ 2*bits m n by unfold bits; omega)).trans
        (le_mul_of_one_le_left (by positivity) hr)
  · apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) room)
    rw [pow_succ, pow_add]
    have big : (1:ℝ) ≤ 2^n * 2^(2*bits m n) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    linarith [mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ (2:ℝ)^(2*bits m n))]
  · rw [ulp, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one,
      Nat.mul_comm 2, pow_mul]
    exact le_of_eq (by ring)

/-- TB-158. Once the common polynomial has been paid for, the local
calculations do not need a uniform lower bound on the patch width. -/
theorem learner_of_promise {n u d box b : ℕ} (hd : d ≤ m)
    (hn : 20*m+10 ≤ n) (hu : (n+1)^2 ≤ 2*u)
    (g : ℕ) (hR : 2^box+1 ≤ R) (hR' : R ≤ 2^n)
    (safe : Safe q.m ((setup n u d box b).step q) R)
    (motion : Motion (setup n u d box b) q mesh flow R)
    (hr : 0 ≤ r) (hρ : ρ ≤ clearance m d n)
    (a : Tubes m d box n r ρ mesh flow G φ)
    (fit : Promise mesh flow n (4*u) box b b) :
    let F := data (setup n u d box b) q mesh flow R (loss m n R) g
    F.Analytic q ∧ F.Variation (slope F) := by
  obtain ⟨localJ,longJ,zone,stencil,second⟩ := margins hn hu safe.1 hR'
  exact ⟨analytic (c := setup n u d box b) g a hr hρ hd hn hu (by change 2^box ≤ R; linarith)
    localJ longJ zone le_rfl safe motion fit,
    (variation (c := setup n u d box b) g a hr hρ hd hn stencil hR second safe motion).1⟩

/-- Both analytic premises of `Uniform.Horizon` from the same tubes.
All parameters including the depth, sign, and precision refer to the
exact query and the same `Setup`. -/
theorem learner (m d box : ℕ) (hd : d ≤ m) {r : ℝ} (hr : 1/(2:ℝ)^m ≤ r) :
    ∃ Q : Polynomial ℕ, Q.natDegree ≤ 2 ∧
      ∀ n ≥ 20*m+10, ∀ u : ℕ, (n+1)^2 ≤ 2*u →
      ∀ (q : Query) (mesh : ℕ → Z) (flow : ℕ → Z → Z) (R : ℝ) (g : ℕ),
      let c := setup n u d box (Q.eval (n+4*u))
      let F := data c q mesh flow R (loss m n R) g
      2^box+1 ≤ R → R ≤ 2^n → Safe q.m (c.step q) R → Motion c q mesh flow R →
      ∀ ρ ≤ clearance m d n, ∀ (G : Set Z) (φ : ℕ → CZ → CZ),
        Tubes m d box n r ρ mesh flow G φ → F.Analytic q ∧ F.Variation (slope F) := by
  obtain ⟨Q,dQ,h⟩ := Chart.promise m d box hd hr
  refine ⟨Q,dQ,?_⟩
  intro n hn u hu q mesh flow R g c F hR hR' safe motion ρ hρ G φ a
  exact learner_of_promise hd hn hu g hR hR' safe motion
    ((by positivity : (0:ℝ) ≤ 1/2^m).trans hr) hρ a
    (h n hn (4*u) (by omega) ρ hρ mesh flow G φ a)

end ThreeBody.BlockLearn.Cell
