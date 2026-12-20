module
public import ThreeBody.PredictionGround
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-153. Exact conservation on the entire transition box, and
inverse-length normal width with independent reciprocal perturbations. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

variable {μ h : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ R : ℝ} {k : ℕ}

structure Exact (μ h : ℚ) (w : Five) (D : Five → Frame → CZ)
    (P : Five → CZ → Frame) (R : ℝ) : Prop where
  flag : ∀ t, Flag (transition μ w D P h t) R 1
  frozen : ∀ t x, ‖x‖ ≤ R → (transition μ w D P h t x).2.2 = x.2.2
  push : ∀ t x, ‖x‖ ≤ R →
    complexStep (masses μ) h (D t x) = D (t+(h:ℝ) • w) (transition μ w D P h t x)

theorem exactStep (a : Atlas μ K J D P ρ) (turn : Turns μ K w)
    (cal : Calibrated μ K P) (ground : Ground μ K D) (hk : 2 ≤ k)
    (safe : Cell.Safe (masses μ) h (2^k+1)) (bd : ∀ t, ‖reference μ (K t)‖ ≤ 2^k/2)
    (mid : ∀ t, ∀ᶠ y : Slide in 𝓝 0, ∀ u : Frame, u.2.2 = 0 →
      (fderiv ℂ (transition μ w D P h t) (layer (Chart.embed y)) u).2.1 = u.2.1) :
    ∃ R > (0:ℝ), Exact μ h w D P R := by
  have big : (2:ℝ)^2 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  have small (t) : ‖reference μ (K t)‖+1 ≤ 2^k := by linarith [bd t]
  have lt (t) : ‖reference μ (K t)‖ < 2^k := by linarith [small t]
  have test (t) : RealFlag (transition μ w D P h t) := by
    filter_upwards [a.fixed turn ground safe small t,
      slide_near.eventually (a.last turn cal safe lt t),mid t] with x hx keep row
    exact ⟨hx,keep,row⟩
  obtain ⟨r,hr,b⟩ := a.step hk turn safe (fun t => by
    rw [base,Chart.norm_embed]; linarith [bd t]) test
  refine ⟨r,hr,fun t => (b t).1,?_,fun t => (b t).2⟩
  intro t x hx
  have hol : AnalyticOnNhd ℂ (fun x => (transition μ w D P h t x).2.2)
      (closedBall 0 (2*r)) :=
    fun u hu => analyticAt_snd.comp (analyticAt_snd.comp ((b t).1.hol u hu))
  exact hol.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_snd.comp analyticAt_snd) (convex_closedBall _ _).isPreconnected
    (mem_closedBall_self (by positivity)) (a.frozenGerm turn cal safe lt t).2
    (mem_closedBall_zero_iff.mpr (by linarith))

/-- `a` is the initial normal width. The final phase margin can be
chosen smaller than the chart radius independently of the horizon. -/
theorem Exact.run (s : Exact μ h w D P R) {a B : ℝ} (ha : 0 ≤ a) (one : 2*a ≤ 1)
    (thin : 2*a ≤ R/2) (room : B ≤ R) {i : ℕ}
    (time : 5*Flag.cost R 1*(i*a) ≤ 1)
    (t : Five) (x : Frame) (slide : ‖x.1‖ + 2*Flag.cost R 1*(i*a) ≤ B)
    (mid : ‖x.2.1‖ ≤ a) (off : ‖x.2.2‖ ≤ a^2) :
    ∃ y : Frame, (complexStep (masses μ) h)^[i] (D t x) = D (advanceBy w h t i) y ∧
      ‖y.1‖ ≤ B ∧ ‖y.2‖ ≤ 2*a ∧ y.2.2 = x.2.2 := by
  let C := Flag.cost R 1
  have hc : 0 ≤ C := zero_le_one.trans (Flag.cost_ge (s.flag t).pos le_rfl)
  let A := fun j : ℕ => ‖x.1‖ + 2*C*(j*a)
  let Y := fun j : ℕ => a + 5*C*(j*a)*a
  have limits (j : ℕ) (hj : j ≤ i) : A j ≤ B ∧ Y j ≤ 2*a := by
    have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ i) ha
    refine ⟨(add_le_add le_rfl (mul_le_mul_of_nonneg_left le (by positivity))).trans slide,?_⟩
    have b := (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 5*C)).trans time
    unfold Y
    linarith [mul_le_mul_of_nonneg_right b ha]
  have pair (y : Frame) (hy : ‖y.2.1‖ ≤ 2*a) (eq : y.2.2 = x.2.2) : ‖y.2‖ ≤ 2*a := by
    rw [Prod.norm_def,eq]
    exact max_le hy (off.trans (by nlinarith))
  have all (j : ℕ) (hj : j ≤ i) :
      ∃ y : Frame, (complexStep (masses μ) h)^[j] (D t x) = D (advanceBy w h t j) y ∧
        ‖y.1‖ ≤ A j ∧ ‖y.2.1‖ ≤ Y j ∧ y.2.2 = x.2.2 := by
    induction j with
    | zero => exact ⟨x,by simp,by simp [A],by simpa [Y] using mid,rfl⟩
    | succ j ih =>
      obtain ⟨y,e,fy,my,oy⟩ := ih (by omega)
      obtain ⟨l,u⟩ := limits j (by omega)
      have py := pair y (my.trans u) oy
      have small : ‖y‖ ≤ R := by
        rw [Prod.norm_def]; exact max_le (fy.trans (l.trans room)) (by linarith)
      let v := advanceBy w h t j
      obtain ⟨f,m,_⟩ := (s.flag v).step (fy.trans (l.trans room)) (py.trans thin)
        (py.trans one)
      refine ⟨_,?_,?_,?_,s.frozen v y small |>.trans oy⟩
      · rw [Function.iterate_succ_apply',e,advance_succ,s.push _ _ small]
      · apply f.trans
        unfold A at *
        rw [Nat.cast_succ]
        change ‖y.1‖ + C * ‖y.2‖ ≤ _
        linarith [mul_le_mul_of_nonneg_left py hc]
      · apply m.trans
        rw [oy]
        have est : ‖x.2.2‖ + ‖y.2‖^2 ≤ 5*a^2 := by
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) py 2]
        unfold Y at *
        rw [Nat.cast_succ]
        change ‖y.2.1‖ + C * _ ≤ _
        linarith [mul_le_mul_of_nonneg_left est hc]
  obtain ⟨y,e,f,m,o⟩ := all i le_rfl
  exact ⟨y,e,f.trans (limits i le_rfl).1,pair y (m.trans (limits i le_rfl).2) o,o⟩

theorem chord {p v : CZ} (hr : 0 < R) (hol : AnalyticOnNhd ℂ bias (closedBall p R))
    (bound : ∀ z ∈ closedBall p R, ‖bias z‖ ≤ 1) (zero : bias p = 0)
    (small : 4*‖v‖ ≤ R) {c : ℂ} (hc : ‖c‖ ≤ 2) :
    ‖bias (p+c • v) - c • bias (p+v)‖ ≤ 12*(‖v‖/R)^2 := by
  by_cases hv : v = 0
  · simp [hv,zero]
  have pos := div_pos (norm_pos_iff.mpr hv) hr
  have h := quadratic_tail hr zero_le_one hol bound (v := v) pos
    ((div_le_iff₀ hr).mpr (by linarith)) (by rw [div_mul_cancel₀ _ hr.ne'])
  have g := quadratic_tail hr zero_le_one hol bound (v := c • v)
    (div_pos (by positivity : 0 < 2*‖v‖) hr) ((div_le_iff₀ hr).mpr (by linarith))
    (by rw [div_mul_cancel₀ _ hr.ne',norm_smul]; gcongr)
  rw [zero,sub_zero,map_smul] at g
  rw [zero,sub_zero] at h
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c • fderiv ℂ bias p v) _).trans
  rw [norm_sub_rev (c • _),← smul_sub,norm_smul]
  rw [mul_div_assoc] at g
  linarith [mul_le_mul hc h (norm_nonneg _) (by norm_num)]

end ThreeBody.PredictionTarget.CellScale
