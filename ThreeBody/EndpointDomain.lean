module

public import ThreeBody.EndpointRelation
public import ThreeBody.PredictionGraphFlow
public import ThreeBody.BlockBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-97. A local start set at each doubling. The only existence
test is for a single cell. No barrier, orbit or gain in the data. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDomain
open BlockArc BlockCheck BlockLearn PredictionTarget Set
open EndpointRelation (Form holds start Runs rev)

structure Data where
  R : ℚ
  order : ℕ
  stages : List (Form × Form)
  answer : Answer

variable (q : Query) (c : Data)

def top := c.stages.length - 1
def step := q.T / 2^(top c)
def valid (x : Z) := Regular x ∧ liftState x = x
def domain (j : ℕ) (x : Z) :=
  valid x ∧ holds (c.stages[j]?.getD ([],[])).1 x x
def link (j : ℕ) (x y : Z) :=
  valid y ∧ holds (c.stages[j]?.getD ([],[])).2 x y
def jet (x : Z) (i : Coord) :=
  ∑ k ∈ Finset.range (c.order+1), MvPolynomial.eval x (Cell.poly q.m (step q c) k i)

/-- The continuation argument works for arbitrary start and link
predicates. By default use the rational tables without restriction. -/
structure Tests (D : ℕ → Z → Prop := domain c)
    (S : ℕ → Z → Z → Prop := link c) : Prop where
  mass : ∀ i, 0 < q.m i
  apart : ∀ i j, i ≠ j → 0 < q.square i j
  launch : D (top c) (start q)
  small : Cell.Safe q.m (step q c) c.R
  room : ∀ x, D 0 x → ‖x‖ + 1 ≤ (c.R:ℝ)
  nest : ∀ j, j < top c → ∀ x, D (j+1) x → D j x
  middle : ∀ j, j < top c → ∀ x y, D (j+1) x → S j x y → D j y
  double : ∀ j, j < top c → ∀ x y z, D (j+1) x →
    S j x y → S j y z → S (j+1) x z
  last : ∀ y, S (top c) (start q) y →
    ∀ i, |y (.inl i) - (c.answer i : ℝ)| ≤ 1/(10*2^q.p)

structure Pass : Prop extends Tests q c where
  base : ∀ x y, domain c 0 x → valid y →
    (∀ i, |jet q c x i - y i| ≤ (c.R:ℝ) * (1/2^c.order)) → link c 0 x y

/-- Common semantic consequence of the unrestricted and exact-leaf
base tests. The real arc is constructed below, never a verifier input. -/
structure Certified (D : ℕ → Z → Prop := domain c)
    (S : ℕ → Z → Z → Prop := link c) : Prop extends Tests q c D S where
  initial : ∀ x, D 0 x → valid x
  base : ∀ x y, D 0 x → valid y → Cell.Arc q.m (step q c) c.R x y →
    (∀ i, |jet q c x i - y i| ≤ (c.R:ℝ) * (1/2^c.order)) → S 0 x y

variable {q c}

theorem Pass.certified (a : Pass q c) : Certified q c :=
  ⟨a.toTests,fun _ hx => hx.1,fun x y hx hy _ => a.base x y hx hy⟩

theorem Pass.launch_room (a : Pass q c) : ‖start q‖ + 1 ≤ (c.R:ℝ) := by
  have down (j) (le : j ≤ top c) (hj : domain c j (start q)) : domain c 0 (start q) := by
    induction j with
    | zero => exact hj
    | succ j ih => exact ih (Nat.le_of_succ_le le) (a.nest j le _ hj)
  exact a.room _ (down _ le_rfl a.launch)

variable {D : ℕ → Z → Prop} {S : ℕ → Z → Z → Prop}

/-- Actual existence, including the positive reciprocal branch at
every real time in the cell, from every admitted base start. -/
theorem Certified.cell (a : Certified q c D S) {x : Z} (hx : D 0 x) :
    ∃ w : ℝ → Z, w 0 = x ∧ S 0 x (w 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, valid (w t) ∧ ‖w t‖ ≤ (c.R:ℝ) ∧
        HasDerivAt w (vector q.m (step q c) (w t)) t := by
  have arc := step_arc a.small (a.room x hx)
  have tail := (a.small.expansion arc).tail
  obtain ⟨w,init,finish,dw⟩ := arc
  have vx := a.initial x hx
  have good (t) (ht : t ∈ Icc (0:ℝ) 1) : valid (w t) :=
    (path_graph (m := q.m) (h := step q c) vx.1
      (init.trans vx.2.symm) dw ht).symm
  refine ⟨w,init,a.base _ _ hx (good 1 ⟨zero_le_one,le_rfl⟩) ⟨w,init,rfl,dw⟩ ?_,
    fun t ht => ⟨good t ht,dw t ht⟩⟩
  intro i
  rw [finish]
  simpa only [jet,← Cell.coeff_poly,ulp] using tail i c.order

/-- Time measured in cells. On a truncated block we still prove a
bound; only a completed block has to meet its endpoint relation. -/
theorem Certified.prefix (a : Certified q c D S) {z : ℝ → Z} {H : ℝ}
    (dz : ∀ t ∈ Icc 0 H, HasDerivAt z (vector q.m (step q c) (z t)) t)
    (j : ℕ) (hj : j ≤ top c) (s t : ℝ) (hs : 0 ≤ s)
    (ht : t ∈ Icc (0:ℝ) (2^j)) (endpt : s+t ≤ H) (hx : D j (z s)) :
    ‖z (s+t)‖ ≤ (c.R:ℝ) ∧ (t = 2^j → S j (z s) (z (s+t))) := by
  induction j generalizing s t with
  | zero =>
    rw [pow_zero] at ht ⊢
    obtain ⟨w,init,finish,dw⟩ := a.cell hx
    have eq : z (s+t) = w t := by
      apply unique_cell (smooth_field q.input.m (step q c)) (z := fun u => z (s+u)) ht.1
      · intro u hu
        have d := dz (s+u) ⟨add_nonneg hs hu.1,(add_le_add_right hu.2 _).trans endpt⟩
        simpa only [one_smul] using! d.scomp u ((hasDerivAt_id' u).const_add s)
      · exact fun u hu => (dw u (Icc_subset_Icc_right ht.2 hu)).2.2
      · simpa using init.symm
    rw [eq]
    exact ⟨(dw t ht).2.1, fun h => h.symm ▸ finish⟩
  | succ j ih =>
    have split : (2:ℝ)^(j+1) = 2^j + 2^j := by ring
    rw [split] at ht ⊢
    have pos : (0:ℝ) < 2^j := by positivity
    have lt : j < top c := hj
    have left := a.nest j lt _ hx
    by_cases early : t ≤ 2^j
    · exact ⟨(ih lt.le s t hs ⟨ht.1,early⟩ endpt left).1,by intro; linarith⟩
    have first := (ih lt.le s (2^j) hs ⟨pos.le,le_rfl⟩ (by linarith) left).2 rfl
    have mid := a.middle j lt _ _ hx first
    have right := ih lt.le (s+2^j) (t-2^j) (by linarith)
      ⟨by linarith, by linarith [ht.2]⟩ (by linarith) mid
    rw [show s+2^j+(t-2^j) = s+t by ring] at right
    exact ⟨right.1,fun e => a.double j lt _ _ _ hx first (right.2 (by linarith))⟩

/-- Confinement on actual prefixes gives ordinary continuation. This
also covers zero date: use the full cell count at the stationary time. -/
theorem Certified.sound (a : Certified q c D S) :
    Correct q.input q.T q.p (fun i => (c.answer i : ℝ)) := by
  apply EndpointRelation.of_prefix a.mass a.apart (zero_le_one.trans a.small.1)
  intro H z ht d init
  let h := |(step q c:ℝ)|
  have nn : 0 ≤ h := abs_nonneg _
  have date : h * 2^(top c) = |(q.T:ℝ)| := by
    unfold h step
    push_cast
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^top c),div_mul_cancel₀ _ (by positivity)]
  have sg : h * sign (rev q) = (step q c:ℝ) := by
    unfold h step
    push_cast
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^top c)]
    by_cases neg : (q.T:ℝ) < 0
    · simp [rev,sign,neg,abs_of_neg neg,neg_div]
    · simp [rev,sign,neg,abs_of_nonneg (le_of_not_gt neg)]
  obtain ⟨u,hu,eq,full⟩ : ∃ u ∈ Icc (0:ℝ) (2^top c), h*u = H ∧
      (H = |(q.T:ℝ)| → u = 2^top c) := by
    by_cases e : H = |(q.T:ℝ)|
    · exact ⟨_,right_mem_Icc.mpr (by positivity),date.trans e.symm,fun _ => rfl⟩
    obtain ⟨u,hu,b⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2^top c by positivity)
      (show ContinuousOn (fun t => h*t) _ from (continuous_const.mul continuous_id).continuousOn)
      (show H ∈ Icc (h*0) (h*2^top c) by rwa [mul_zero,date])
    exact ⟨u,hu,b,fun f => (e f).elim⟩
  let y := fun t => z (h*t)
  have dy (t) (b : t ∈ Icc 0 u) : HasDerivAt y (vector q.m (step q c) (y t)) t := by
    have dt := d (h*t) ⟨mul_nonneg nn b.1,(mul_le_mul_of_nonneg_left b.2 nn).trans_eq eq⟩
    simpa only [y,mul_one,smul_smul,sg] using!
      dt.scomp t ((hasDerivAt_id' t).const_mul h)
  have b := a.prefix dy _ le_rfl 0 u le_rfl hu (by simp) (by simpa [y,init] using a.launch)
  simp only [zero_add,y,mul_zero,init,eq] at b
  exact ⟨b.1,fun e => a.last _ (b.2 (full e))⟩

theorem Pass.cell (a : Pass q c) {x : Z} (hx : domain c 0 x) :
    ∃ w : ℝ → Z, w 0 = x ∧ link c 0 x (w 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, valid (w t) ∧ ‖w t‖ ≤ (c.R:ℝ) ∧
        HasDerivAt w (vector q.m (step q c) (w t)) t :=
  a.certified.cell hx

theorem Pass.prefix (a : Pass q c) {z : ℝ → Z} {H : ℝ}
    (dz : ∀ t ∈ Icc 0 H, HasDerivAt z (vector q.m (step q c) (z t)) t)
    (j : ℕ) (hj : j ≤ top c) (s t : ℝ) (hs : 0 ≤ s)
    (ht : t ∈ Icc (0:ℝ) (2^j)) (endpt : s+t ≤ H) (hx : domain c j (z s)) :
    ‖z (s+t)‖ ≤ (c.R:ℝ) ∧ (t = 2^j → link c j (z s) (z (s+t))) :=
  a.certified.prefix dz j hj s t hs ht endpt hx

theorem sound (a : Pass q c) :
    Correct q.input q.T q.p (fun i => (c.answer i : ℝ)) :=
  a.certified.sound

section Discovery

/-- Rational rows available for insertion can form an infinite set.
Every miss inserts a row from that set, leaving only such rows and
the original small dummy rows. The fuel bound is independent of the
order of violations. Separation and bisection are external. -/
theorem dictionary {b : ℕ} (a : ℕ) (available : Set (Row b))
    (box : ∀ v ∈ available, ∀ i, |v i| ≤ 1) :
    ∃ t : Table b Unit, t.Valid a ∧ t.used ≤ b*b + a*b ∧
      (∀ i, t.rows i ∈ available ∨ t.rows i = (Table.initial a ()).rows i) ∧
      ∀ v ∈ available, ∀ j, |t.solve v j| ≤ 2 := by
  let allowed (i : Fin b) (v : Row b) :=
    v ∈ available ∨ v = (Table.initial a ()).rows i
  suffices go : ∀ fuel : ℕ, ∀ t : Table b Unit, t.Valid a →
      (∀ i, allowed i (t.rows i)) → b*b + a*b ≤ t.used + fuel →
      ∃ s : Table b Unit, s.Valid a ∧ s.used ≤ b*b + a*b ∧
        (∀ i, allowed i (s.rows i)) ∧ ∀ v ∈ available, ∀ j, |s.solve v j| ≤ 2 from
    go (b*b+a*b) _ (Table.start a ()) (fun _ => Or.inr rfl) (by omega)
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro t ok rows budget
    by_cases done : ∀ v ∈ available, ∀ j, |t.solve v j| ≤ 2
    · exact ⟨t,ok,Table.limit ok,rows,done⟩
    push Not at done
    obtain ⟨v,hv,k,hk⟩ := done
    cases pickEq : pick (t.solve v) with
    | none => exact (hk.not_ge (small pickEq k)).elim
    | some j =>
      have next := Table.valid_replace v ok (box v hv) pickEq ()
      have limit := Table.limit next
      have used : (t.replace v j ()).used = t.used + 1 := rfl
      refine ih (fuel-1) (by omega) _ next ?_ (by omega)
      intro i
      change allowed i (t.rows.updateRow j v i)
      by_cases e : i = j
      · subst i
        rw [Matrix.updateRow_self]
        exact Or.inl hv
      · rw [Matrix.updateRow_ne e]
        exact rows i

/-- A new point need not have been sampled, or even be reachable.
Control a hidden normal row by fitting its k-th power to the same
features that define the enclosure. The coefficient functional `P`
is not needed by the algorithm. -/
theorem power_guard {b k : ℕ} (rows : Fin b → Fin b → ℝ) (w : Fin b → ℝ)
    (P : (Fin b → ℝ) →ₗ[ℝ] ℝ) {u r s : ℝ}
    (hk : k ≠ 0) (hs : 0 ≤ s)
    (weights : ∀ i, |w i| ≤ 3)
    (samples : ∀ i, |P (rows i)| ≤ 2 * r^k)
    (approx : |P (∑ i, w i • rows i) - u^k| ≤ r^k)
    (margin : (6*b+1 : ℝ) * r^k ≤ s^k) : |u| ≤ s := by
  have bound : |P (∑ i, w i • rows i)| ≤ b * (3 * (2 * r^k)) := by
    simp only [map_sum,map_smul,smul_eq_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => show
      |w i * P (rows i)| ≤ 3 * (2 * r^k) by
        rw [abs_mul]
        exact mul_le_mul (weights i) (samples i) (abs_nonneg _) (by norm_num)
  have le : |u|^k ≤ s^k := by
    rw [← abs_pow]
    have h := abs_sub_le (u^k) (P (∑ i, w i • rows i)) 0
    rw [sub_zero,sub_zero,abs_sub_comm (u^k)] at h
    exact h.trans ((add_le_add approx bound).trans (by linarith))
  exact le_of_not_gt fun e => (pow_lt_pow_left₀ e hs hk).not_ge le

/-- If every excluded point has a small-on-samples separating row,
the entire bounded-weight enclosure is safe, including points that
were never presented to the separation oracle. -/
theorem enclosure {X : Type*} {b : ℕ} {C : Set X} (feature : X → Fin b → ℝ)
    (rows : Fin b → Fin b → ℝ)
    (sep : ∀ x ∉ C, ∃ P : (Fin b → ℝ) →ₗ[ℝ] ℝ,
      (∀ i, |P (rows i)| ≤ 2) ∧ 6*b+1 < |P (feature x)|)
    {x : X} (w : Fin b → ℝ) (weights : ∀ i, |w i| ≤ 3)
    (eq : ∑ i, w i • rows i = feature x) : x ∈ C := by
  by_contra bad
  obtain ⟨P,small,large⟩ := sep x bad
  apply large.not_ge
  exact power_guard (k := 1) (r := 1) rows w P one_ne_zero (by positivity)
    weights (by simpa using small) (by simp [eq]) (by simp)

variable {E : Type*} [MetricSpace E] {x y z : E} {A P Q : E → E} {r L : ℝ}

/-- A provisional half map is fitted before the final domain is known.
All middles allowed by the refit are covered by the provisional band. -/
theorem pilot (hr : 0 ≤ r) (first : dist (P x) (A x) ≤ r/8)
    (refit : dist (Q x) (A x) ≤ r/8) (allowed : dist y (Q x) ≤ r) :
    dist y (P x) ≤ 2*r := by
  have h := dist_triangle y (Q x) (A x)
  have g := dist_triangle y (A x) (P x)
  rw [dist_comm (A x) (P x)] at g
  linarith

/-- Only the two starts, the true middle and an allowed middle are
used. No estimate on the derivative of the fitted polynomial. -/
theorem compose (hr : 0 ≤ r) (hl : 1 ≤ L)
    (left : dist y (A x) ≤ 2*r) (right : dist z (A y) ≤ 2*r)
    (gain : dist (A y) (A (A x)) ≤ L * dist y (A x))
    {R : ℝ} (budget : 8*L*r ≤ R) (fit : dist (P x) (A (A x)) ≤ R/8) :
    dist z (P x) ≤ R := by
  have h := dist_triangle z (A y) (A (A x))
  have g := dist_triangle z (A (A x)) (P x)
  rw [dist_comm (A (A x)) (P x)] at g
  linarith [mul_le_mul_of_nonneg_left left (zero_le_one.trans hl),
    mul_le_mul_of_nonneg_right hl hr]

/-- Margin for one descent, including the provisional band and the
outer feature enclosure. `u` is a normal component at the new start. -/
theorem descend {b k : ℕ} (rows : Fin b → Fin b → ℝ) (w : Fin b → ℝ)
    (F : (Fin b → ℝ) →ₗ[ℝ] ℝ) {u ρ : ℝ} (hk : k ≠ 0) (hρ : 0 ≤ ρ)
    (weights : ∀ i, |w i| ≤ 3)
    (samples : ∀ i, |F (rows i)| ≤ 2 * (21/20 * ρ)^k)
    (approx : |F (∑ i, w i • rows i) - u^k| ≤ (21/20 * ρ)^k)
    (margin : (6*b+1 : ℝ) * (21/20)^k ≤ (5/4)^k) :
    |u| ≤ 5/4 * ρ := by
  apply power_guard rows w F hk (by positivity) weights samples approx
  rw [mul_pow,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right margin (by positivity)

end Discovery
end ThreeBody.EndpointDomain
