module

public import ThreeBody.PowerCurve
public import ThreeBody.PowerRead
public import ThreeBody.EscapeLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! End-to-end theorem for the integer tables and rational interval
returned by checkPower. No hypothesis about the producer or its precision. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Power.Proposal
open Cells Set Filter Topology

variable (q : Proposal) {d : ℤ} {t n bits : ℕ}

theorem inspected (e : q.inspect = some d) : q.valid d := by
  unfold inspect at e
  dsimp only at e
  split at e
  · rwa [← Option.some.inj e]
  · contradiction

-- The nonconstant velocity correction contains an explicit 2/U.
-- Its remaining factor is bounded on the whole compact box.
private theorem curve_limit (Q s : ℤ) (p : Table) :
    Tendsto ((curve Q s p).v Q) atTop (𝓝 (5*((Q:ℝ)-init p)/Q)) := by
  let a := 2*Q-2*init p
  let b := Q/5*s-a/2-init (D p)
  let w := add (C b) (D p)
  have top : Tendsto U atTop atTop :=
    tendsto_atTop_mono (fun s => show 5*s ≤ U s by unfold U; linarith)
      (tendsto_id.const_mul_atTop (by norm_num))
  have z : Tendsto (fun t => 2/U t*run w t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x:=2*(mass w:ℝ))).div_atTop top)
    refine (eventually_ge_atTop (0:ℝ)).mono fun t ht => ?_
    have u := up ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2/U t),
      show 2*(mass w:ℝ)/U t = 2/U t*mass w by ring]
    exact mul_le_mul_of_nonneg_left (bound _ _ _ (box ht).1 (box ht).2) (by positivity)
  have eq : (curve Q s p).v Q = fun t => 5*((a:ℝ)+2/U t*run w t)/(2*Q) := by
    funext t
    change 5*run (add (C a) (liftH w)) t / _ = _
    simp [run,H]
  rw [eq,show 5*((Q:ℝ)-init p)/Q = 5*((a:ℝ)+0)/(2*Q) by
    unfold a; push_cast; ring]
  exact ((z.const_add _).const_mul _).div_const _

/-- An accepted table encloses both outgoing speeds, even without a
finite-time query. No fit parameters are supplied to this theorem. -/
theorem verify_speeds (hd : q.inspect = some d) (f : Flight 1) :
    let (x,y) := q.speeds d
    ∃ c e, Tendsto f.u atTop (𝓝 c) ∧ Tendsto f.v atTop (𝓝 e) ∧
      c ∈ Icc (↑(x.mid-x.rad:ℚ)) (↑(x.mid+x.rad:ℚ)) ∧
      e ∈ Icc (↑(y.mid-y.rad:ℚ)) (↑(y.mid+y.rad:ℚ)) := by
  obtain ⟨c,e,_,hc,he,_⟩ := f.log_prediction one_pos le_rfl
  have h := fun t ht => (q.trajectory (q.inspected hd) f (T:=t) ht).2
  have a := le_of_tendsto (hc.sub (curve_limit q.Q 3 q.x)).abs
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (h t ht).1)
  have b := le_of_tendsto (he.sub (curve_limit q.Q 7 q.y)).abs
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (h t ht).2)
  refine ⟨c,e,hc,he,?_⟩
  simp only [mem_Icc]
  push_cast
  exact ⟨⟨by linarith [abs_le.mp a],by linarith [abs_le.mp a]⟩,
    ⟨by linarith [abs_le.mp b],by linarith [abs_le.mp b]⟩⟩

private theorem readout (ok : q.valid d)
    (hl : (roundDown q.Q (logPoint t n):ℝ) ∈ I)
    {p v : Path 3} (hp : Launch 1 (Icc 0 t) p v) :
    |separation (p t 0) (p t 1) - ((q.answer d t n).mid:ℝ)| ≤ ((q.answer d t n).rad:ℝ) := by
  have hq : 0 < q.Q := by
    simp only [valid,tests,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.1
  have pos : 0 < (q.Q:ℝ) := by exact_mod_cast hq
  have ht : (0:ℝ) ≤ t := by positivity
  have u := up ht
  let l := roundDown q.Q (logPoint t n)
  let y := (argument t:ℚ)*value (2/(argument t:ℚ)-1) l q.X.pos/q.Q
  have h : |L t - (l:ℝ)| ≤ 2/U t*((shift t+1:ℝ)/2^n) + 1/q.Q :=
    (abs_sub_le _ _ _).trans (add_le_add (log_bound t n) (rounded hq _))
  have box := Power.box ht
  have m : (0:ℝ) ≤ mass (q.X.pos.map diff) :=
    (abs_nonneg _).trans (bound _ _ _ box.1 box.2)
  have a := (vary q.X.pos box.1 box.2 hl).trans (mul_le_mul_of_nonneg_left h m)
  have e : (y:ℝ) = U t*eval q.X.pos (H t) l/q.Q := by
    unfold y
    rw [Rat.cast_div,Rat.cast_mul,eval_cast]
    simp [arg,H]
  have b : |U t*run q.X.pos t/q.Q - (y:ℝ)| ≤ U t*(mass (q.X.pos.map diff):ℝ)*
      (2/U t*((shift t+1:ℝ)/2^n)+1/q.Q)/q.Q := by
    rw [e,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos u,abs_of_pos pos,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a u.le) pos.le
  have z := (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add (q.distance ok ht hp) b)) (rounded hq y))
  change |separation (p t 0) (p t 1) - (roundDown q.Q y:ℝ)| ≤ _
  apply z.trans_eq
  simp only [answer]
  push_cast
  rw [arg]

/-- Increasing the log precision alone cannot get around the linear
residual allowance. This is a restriction of the checker, not a lower
bound for prediction from the launch. -/
theorem horizon {a : Answer} (hd : q.inspect = some d) (h : q.query d t n bits = some a) :
    33554432*(t:ℤ)*d*2^bits ≤ q.Q := by
  have ok := q.inspected hd
  simp only [valid,tests,Bool.and_eq_true,decide_eq_true_eq] at ok
  have pos : (0:ℝ) < q.Q := by exact_mod_cast ok.1.1.1
  unfold query at h
  dsimp only at h
  split at h
  · rename_i test
    have W := Rat.cast_le (K:=ℝ) |>.mpr test.2.2
    have ht : (0:ℝ) ≤ t := by positivity
    have m : (0:ℝ) ≤ mass (q.X.pos.map diff) :=
      (abs_nonneg _).trans (bound _ _ _ (box ht).1 (box ht).2)
    have u := up ht
    simp only [answer] at W
    push_cast at W
    rw [arg] at W
    have e : 2*(16777216*(t:ℝ)*(d/q.Q:ℝ))*2^bits ≤ 1 := by
      apply le_trans _ W
      gcongr
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    field_simp at e
    exact_mod_cast e
  · contradiction

theorem verify {a : Answer} (hd : q.inspect = some d) (h : q.query d t n bits = some a) :
    (∃ p v, Launch 1 (Ici 0) p v) ∧
    (∀ p v, Launch 1 (Icc 0 t) p v →
      separation (p t 0) (p t 1) ∈ Icc (↑(a.mid-a.rad:ℚ)) (↑(a.mid+a.rad:ℚ))) ∧
    (↑(a.mid+a.rad:ℚ):ℝ) - ↑(a.mid-a.rad:ℚ) ≤ (2^bits:ℝ)⁻¹ := by
  obtain ⟨f⟩ := exists_flight one_pos le_rfl
  refine ⟨⟨f.position,f.velocity,f.solves one_pos,by simp [Flight.position,f.x0,f.y0],
    by simp [Flight.velocity,f.u0,f.v0]⟩,?_⟩
  unfold query at h
  dsimp only at h
  split at h
  · rename_i test
    obtain ⟨l,r,w⟩ := test
    have hl : (roundDown q.Q (logPoint t n):ℝ) ∈ I :=
      ⟨Rat.cast_nonneg.mpr l,by exact_mod_cast r⟩
    change some (q.answer d t n) = some a at h
    rw [← Option.some.inj h]
    constructor
    · intro p v hp
      have e := abs_le.mp (q.readout (q.inspected hd) hl hp)
      rw [Rat.cast_sub,Rat.cast_add]
      exact ⟨by linarith,by linarith⟩
    · have W := Rat.cast_le (K:=ℝ) |>.mpr w
      push_cast at W ⊢
      rw [← one_div,le_div_iff₀ (by positivity)]
      linarith
  · contradiction

end ThreeBody.Escape.Power.Proposal
