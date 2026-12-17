module

public import EulerTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A labeled distance ratio detects the nonlinear shape change even
after forgetting orientation, scale and center-of-mass motion. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.EulerTail
open Space.Newton Real Filter
open scoped Topology RealInnerProductSpace

def short (t : ℝ) := ‖(gaps (X t)).1‖
def long (t : ℝ) := ‖(gaps (X t)).2.1‖
def ratio (t : ℝ) := long t / short t

theorem margin {t : ℝ} (ht : 0 ≤ t) :
    short t < 1-amp t/2 ∧ 1+amp t/2 < long t := by
  have ha := amp_pos t
  have hu := amp_le ht
  have left : (gaps (trial t)).1 = e t - (21:ℝ) • q t := by
    simp only [trial,gaps,base,line,shape,Prod.fst_add,Prod.snd_add]
    module
  have right : (gaps (trial t)).2.1 = e t + (21:ℝ) • q t := by
    simp only [trial,gaps,base,line,shape,Prod.fst_add,Prod.snd_add]
    module
  have l : ‖(gaps (trial t)).1‖ < 1-amp t := by
    apply lt_of_pow_lt_pow_left₀ 2 (by linarith)
    rw [left,norm_sub_sq_real,real_inner_smul_right,radial,(axes t).1,norm_smul]
    norm_num
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (small t) 2]
  have r : 1+amp t < ‖(gaps (trial t)).2.1‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [right,norm_add_sq_real,real_inner_smul_right,radial,(axes t).1]
    nlinarith [sq_nonneg ‖(21:ℝ) • q t‖]
  obtain ⟨a,b,_⟩ := split_bound (gaps_close (forecast t).1)
  have x := (abs_norm_sub_norm_le (gaps (X t)).1 (gaps (trial t)).1).trans a
  have y := (abs_norm_sub_norm_le (gaps (X t)).2.1 (gaps (trial t)).2.1).trans b
  unfold short long
  constructor <;> linarith [(abs_le.mp x).2,(abs_le.mp y).1,small_error ht]

theorem unequal {t : ℝ} (ht : 0 ≤ t) : short t < 1 ∧ 1 < long t := by
  constructor <;> linarith [(margin ht).1,(margin ht).2,amp_pos t]

theorem above {t : ℝ} (ht : 0 ≤ t) : 1 < ratio t := by
  have p : 19/20 ≤ short t := (clearance root ht).1
  exact (one_lt_div (by linarith : 0 < short t)).mpr ((unequal ht).1.trans (unequal ht).2)

theorem limit : Tendsto ratio atTop (𝓝 1) := by
  have ha : Tendsto amp atTop (𝓝 0) := by
    have h := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (show -L < 0 by linarith [limits.1]))
    simpa only [zero_div] using! h.div_const 1000000
  have h : Tendsto (fun t => 2*(41*amp t)) atTop (𝓝 0) := by
    simpa using (ha.const_mul 41).const_mul 2
  have b : ∀ᶠ t in atTop, ‖short t-1‖ ≤ 2*(41*amp t) ∧ ‖long t-1‖ ≤ 2*(41*amp t) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨a,b,_⟩ := split_bound (gaps_close (approach ht).1)
    have x := (abs_norm_sub_norm_le (gaps (X t)).1 (gaps (base t)).1).trans a
    have y := (abs_norm_sub_norm_le (gaps (X t)).2.1 (gaps (base t)).2.1).trans b
    rw [show (gaps (base t)).1 = e t by simp [gaps,base,line],(axes t).1] at x
    rw [show (gaps (base t)).2.1 = e t by simp [gaps,base,line],(axes t).1] at y
    exact ⟨x,y⟩
  have l : Tendsto short atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ => norm_nonneg _) (b.mono fun _ hb => hb.1))
  have r : Tendsto long atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ => norm_nonneg _) (b.mono fun _ hb => hb.2))
  simpa only [div_one] using! r.div l one_ne_zero

/-- Even deleting an arbitrary initial interval cannot make the
normalized shape periodic. -/
theorem nonperiodic {s P : ℝ} (hs : 0 ≤ s) (hp : 0 < P) :
    ¬ ∀ t ≥ s, ratio (t+P) = ratio t := by
  intro h
  have eq (n : ℕ) : ratio (s+n*P) = ratio s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,h _ (by simp; positivity),ih]
  have b := limit.comp (tendsto_atTop_add_const_left atTop s
    (tendsto_natCast_atTop_atTop.atTop_mul_const hp))
  have a : Tendsto (fun _ : ℕ => ratio s) atTop (𝓝 1) :=
    b.congr eq
  exact (above hs).ne (tendsto_nhds_unique a tendsto_const_nhds)

end ThreeBody.Foundation.EulerTail
