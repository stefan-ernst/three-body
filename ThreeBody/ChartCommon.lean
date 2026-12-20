module

public import ThreeBody.ChartAmbient
public import ThreeBody.ChartBudget
public import ThreeBody.ChartGlue
public import ThreeBody.ChartNormal
public import ThreeBody.ChartWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-68. One common polynomial on the union, from a chart family
for one scalar flow coordinate. Coordinates of the inputs (including
the chart centers) are already divided by the common box scale. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Chart
open Metric MvPolynomial

variable {ι : Type} [Fintype ι]

/-- On the fixed box the retraction is analytic, but the flow needs
to be analytic only on a shrinking tube around the retracted image.
`G` is a reference graph, not required to be invariant. -/
structure Atlas (m d n : ℕ) (r : ℝ) (G : Set (ι → ℝ)) (f : (ι → ℂ) → ℂ) : Prop where
  inside : ∀ z ∈ G, ‖z‖ ≤ 1/2
  patch : ∀ z ∈ G, ∃ P : (ι → ℂ) → ι → ℂ,
    let B := closedBall (embed z) (2*r)
    AnalyticOnNhd ℂ P B ∧
    (∀ u ∈ B, ‖u-P u‖ ≤ 2^m) ∧
    (∀ w ∈ G, embed w ∈ B → P (embed w) = embed w) ∧
    (∀ u ∈ B, ∀ v ∈ B, ‖P u - P v‖ ≤ 2^m * ‖u-v‖) ∧
    (∀ u ∈ B, AnalyticOnNhd ℂ f (closedBall (P u) (radius m d n))) ∧
    (∀ u ∈ B, ∀ v ∈ closedBall (P u) (radius m d n), ‖f v‖ ≤ 2^m)

variable {m d n s : ℕ} {r : ℝ} {G : Set (ι → ℝ)} {f : (ι → ℂ) → ℂ}

/-- Every requested argument is within this distance of *some*
reference point. It need not be the center picked by the gluing node. -/
def required (G : Set (ι → ℝ)) (n : ℕ) : Set (ι → ℝ) :=
  {x | ∃ z ∈ G, ‖x-z‖ ≤ 1/2^middle n}

private theorem mem_box {x z : ι → ℝ} {R : ℝ} (h : ‖x-z‖ ≤ R) :
    embed x ∈ closedBall (embed z) R := by
  rw [mem_closedBall_iff_norm, ← embed_sub, norm_embed]
  exact h

theorem Atlas.bounded (a : Atlas m d n r G f) (hn : 20*m+10 ≤ n)
    (hr : 1/(2:ℝ)^m ≤ r) {x : ι → ℝ} (hx : x ∈ required G n) :
    ‖x‖ ≤ 1 ∧ |(f (embed x)).re| ≤ 2^m := by
  obtain ⟨z,hz,hxz⟩ := hx
  obtain ⟨P,_,_,fix,_,_,bd⟩ := a.patch z hz
  have cen := mem_closedBall_self (x := embed z) (by linarith [show 0 < 1/(2:ℝ)^m by positivity] :
    0 ≤ 2*r)
  have b := bd _ cen
  rw [fix z hz cen] at b
  have small := (chart_room (d := d) hn hr).2.1
  refine ⟨by linarith [norm_le_norm_sub_add x z, a.inside z hz],
    (Complex.abs_re_le_norm _).trans (b _ (mem_box (hxz.trans ?_)))⟩
  apply le_trans _ (radius_lower m d n)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by unfold middle; omega))

/-- A chart gives one analytic sum valid throughout the *fixed*
box. On required arguments the error is small, even when the
reference point and this patch's center differ. -/
theorem Atlas.truncate (a : Atlas m d n r G f) (hn : 20*m+10 ≤ n)
    (hr : 1/(2:ℝ)^m ≤ r) (s : ℕ) {z : ι → ℝ} (hz : z ∈ G) :
    ∃ U : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ U (closedBall (embed z) (2*r)) ∧
      (∀ u ∈ closedBall (embed z) (2*r), ‖U u‖ ≤ 2^growth m (n+s)) ∧
      ∀ x ∈ required G n, ‖x-z‖ ≤ r →
        ‖U (embed x) - f (embed x)‖ ≤ 1/2^(4*(n+s)+2) := by
  obtain ⟨P,hp,disp,fix,lip,hf,bd⟩ := a.patch z hz
  obtain ⟨pos,le,room⟩ := disk_room m d n s
  obtain ⟨U,hu,bu,tail⟩ := two_radius hp disp hf bd pos le room
    (by positivity) (radius_pos m d n) (order m (n+s))
  refine ⟨U,hu,fun u h => (bu u h).trans (growth_bound m (n+s)),?_⟩
  rintro x ⟨w,hw,hxw⟩ hxz
  obtain ⟨slack,_,large⟩ := chart_room (d := d) hn hr
  have h₁ := mem_box (x := x) (z := z) (R := 2*r) (by linarith [norm_nonneg (x-z)])
  have h₂ := mem_box (x := w) (z := z) (R := 2*r) (by
    linarith [norm_sub_rev w x, norm_sub_le_norm_sub_add_norm_sub w x z, norm_nonneg (x-w)])
  have close : ‖embed x - embed w‖ ≤ 1/2^middle n := by
    rwa [← embed_sub, norm_embed]
  have dis := PlanetaryBlocks.retract (by positivity : 0 ≤ (2:ℝ)^m)
    (fix w hw h₂) (lip _ h₁ _ h₂) close (by simp : ‖embed w - embed w‖ ≤ 0)
  rw [add_zero] at dis
  exact (tail _ h₁ ((mul_le_mul_of_nonneg_left dis (by norm_num : (0:ℝ) ≤ 2)).trans
    large)).trans_eq (tail_cost _ _)

def localization (l R : ℕ) := l * Bits.rate l (4*R)

def cost (m c w t : ℕ) := weightCost m c w t + degree m t + height m c t

/-- TB-98. The constants in the approximation budget grow only
polynomially in the inverse width, even on a changing atlas. -/
theorem common_on {m n R c : ℕ} {r : ℝ} (hr : 1/(2:ℝ)^m ≤ r)
    (hR : 0 < R) (width : 1/(R:ℝ) ≤ r)
    (hc : Real.exp (2 * Fintype.card ι) ≤ (2:ℝ)^c) (s : ℕ)
    {G S : Set (ι → ℝ)} {f : (ι → ℂ) → ℂ}
    (inside : ∀ z ∈ G, ‖z‖ ≤ 1/2)
    (point : ∀ x ∈ S, ‖x‖ ≤ 1 ∧ |(f (embed x)).re| ≤ 2^m)
    (cover : ∀ x ∈ S, ∃ z ∈ G, ‖x-z‖ ≤ r/4)
    (patch : ∀ z ∈ G, ∃ U : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ U (closedBall (embed z) (2*r)) ∧
      (∀ u ∈ closedBall (embed z) (2*r), ‖U u‖ ≤ 2^growth m (n+s)) ∧
      ∀ x ∈ S, ‖x-z‖ ≤ r → ‖U (embed x) - f (embed x)‖ ≤ 1/2^(4*(n+s)+2)) :
    let B := cost m (c*R) (localization (Fintype.card ι) R) (n+s)
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ B ∧ mass p ≤ 2^B ∧
        ∀ x ∈ S, |eval x p - (f (embed x)).re| ≤ 1/2^(4*s) := by
  classical
  have pos := lt_of_lt_of_le (by positivity) hr
  have inv : r⁻¹ ≤ (R:ℝ) := (inv_le_comm₀ pos (by positivity)).mpr (by rwa [one_div] at width)
  have ac := ambient_at (ι := ι) pos (c*R) (by
    rw [pow_mul]
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right inv (by positivity :
      0 ≤ (2:ℝ) * Fintype.card ι))).trans
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hc _)
  have wc := weights_at (ι := ι) (by positivity : 0 < 4*R) (r := r/4) (by
    push_cast
    rw [mul_comm (4:ℝ), ← div_div]
    exact div_le_div_of_nonneg_right width (by norm_num))
  let C := c*R
  let t := n+s
  have local_fit (z) (hz : z ∈ G) :
      ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ degree m t ∧ mass p ≤ (2:ℝ)^height m C t ∧
         ∀ x ∈ S, ‖x-z‖ ≤ r →
          |eval x p - (f (embed x)).re| ≤ 1/2^(4*t+1) := by
    obtain ⟨U,hu,bu,tail⟩ := patch z hz
    obtain ⟨p,dp,mp,fit⟩ := ac (growth m t) (degree m t) z U
      ((inside z hz).trans (by norm_num)) hu bu
    refine ⟨p,dp,mp,?_⟩
    intro x hx h
    have e := (fit x h).trans_eq (tail_cost (growth m t) t)
    have e' := (Complex.abs_re_le_norm _).trans (tail x hx h)
    rw [Complex.sub_re] at e'
    apply (abs_sub_le _ (U (embed x)).re _).trans
    apply (add_le_add e e').trans_eq
    change 1/(2:ℝ)^(4*t+2) + 1/2^(4*t+2) = _
    rw [pow_succ]
    field_simp
    ring
  obtain ⟨α,fin,node,v,dv,mv,hv⟩ := wc (height m C t + 4*t + 2)
  obtain ⟨p,dp,mp,fit⟩ := glue pos (fun x hx => (point x hx).1)
    (F := fun x => (f (embed x)).re)
    (fun x hx => (point x hx).2.trans (pow_le_pow_right₀ (by norm_num) (height_ge m C t)))
    cover local_fit node v dv mv hv
  dsimp only [cost,weightCost,localization]
  refine ⟨p,dp.trans (Nat.le_add_right _ _),mp.trans ?_,fun x hx => (fit x hx).trans ?_⟩
  · exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by unfold t; omega))

theorem common_at {m d n R c : ℕ} {r : ℝ} (hr : 1/(2:ℝ)^m ≤ r)
    (hR : 0 < R) (width : 1/(R:ℝ) ≤ r)
    (hc : Real.exp (2 * Fintype.card ι) ≤ (2:ℝ)^c) (hn : 20*m+10 ≤ n) (s : ℕ)
    {G : Set (ι → ℝ)} {f : (ι → ℂ) → ℂ} (a : Atlas m d n r G f) :
    let B := cost m (c*R) (localization (Fintype.card ι) R) (n+s)
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ B ∧ mass p ≤ 2^B ∧
        ∀ x ∈ required G n, |eval x p - (f (embed x)).re| ≤ 1/2^(4*s) := by
  refine common_on hr hR width hc s a.inside (fun _ hx => a.bounded hn hr hx) ?_
    (fun _ hz => a.truncate hn hr s hz)
  rintro x ⟨z,hz,h⟩
  exact ⟨z,hz,h.trans (chart_room (d := d) hn hr).1⟩

/-- Uniform scalar common-polynomial theorem. The polynomial budget
precedes the graph and flow; the approximant follows them and is
chosen before any point in the union. -/
theorem common (m d : ℕ) {r : ℝ} (hr : 1/(2:ℝ)^m ≤ r) :
    ∃ q : Polynomial ℕ, q.natDegree ≤ 2 ∧ ∀ n s : ℕ, 20*m+10 ≤ n →
      ∀ (G : Set (ι → ℝ)) (f : (ι → ℂ) → ℂ), Atlas m d n r G f →
      ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ q.eval (n+s) ∧
        mass p ≤ 2^q.eval (n+s) ∧
        ∀ x ∈ required G n, |eval x p - (f (embed x)).re| ≤ 1/2^(4*s) := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (Real.exp (2 * Fintype.card ι))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨q,dq,hq⟩ := cost_polynomial m (c*2^m) (localization (Fintype.card ι) (2^m))
  refine ⟨q,dq,fun n s hn _ _ a => ?_⟩
  rw [hq]
  exact common_at hr (by positivity : 0 < (2:ℕ)^m) (by push_cast; exact hr) hc.le hn s a

end ThreeBody.Chart
