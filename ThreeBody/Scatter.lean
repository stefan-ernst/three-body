module

public import ThreeBody.ScatterCheck
public import ThreeBody.FlightCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the asymptotic velocity, log increment per doubling and
launch-epoch offset from the final three doublings of a checked arc. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Cells
open Filter Topology Set

def Ball.Contains (b : Ball) (x : ℝ) : Prop :=
  0 < b.den ∧ |(b.mid:ℝ) - b.den*x| ≤ (b.rad:ℝ)

theorem Ball.interval {b : Ball} {x : ℝ} (h : b.Contains x) :
    x ∈ Icc (((b.mid-b.rad:Int):ℝ)/b.den) (((b.mid+b.rad:Int):ℝ)/b.den) := by
  have pos : (0:ℝ) < b.den := Int.cast_pos.mpr h.1
  rw [mem_Icc, div_le_iff₀ pos, le_div_iff₀ pos, Int.cast_sub, Int.cast_add]
  constructor <;> linarith [abs_le.mp h.2]

theorem Ball.width {b : Ball} {x : ℝ} {p : ℕ} (h : b.Contains x) (hp : b.fits p = true) :
    ((b.mid+b.rad:Int):ℝ)/b.den - ((b.mid-b.rad:Int):ℝ)/b.den ≤ (2^p:ℝ)⁻¹ := by
  have pos : (0:ℝ) < b.den := Int.cast_pos.mpr h.1
  rw [fits, decide_eq_true_eq] at hp
  rw [← sub_div, inv_eq_one_div, div_le_div_iff₀ pos (by positivity), one_mul,
    Int.cast_add, Int.cast_sub, show (b.mid:ℝ)+b.rad-(b.mid-b.rad) = 2*b.rad by ring]
  exact_mod_cast hp

private theorem weighted {x e w : ℝ} (h : |x| ≤ e) (hw : 0 ≤ w) :
    -(w*e) ≤ w*x ∧ w*x ≤ w*e := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left h hw

namespace Fit

-- All three errors are in integer grid units. The slope is multiplied
-- by S, so differencing never needs to divide rounded observations.
structure Accurate (g : Fit) (c D A : ℝ) : Prop where
  pos : 0 < g.Q
  anchor : |(g.x:ℝ) - g.Q*(A+2*c*(g.S-1)+g.j*D)| ≤ (g.err:ℝ)
  speed : |(g.slope:ℝ) - 2*g.Q*g.S*c| ≤ 4*(g.err:ℝ)
  step : |(g.delta:ℝ) - g.Q*D| ≤ 6*(g.err:ℝ)

variable {g : Fit} {c D A : ℝ}

theorem Accurate.coefficients (h : g.Accurate c D A) :
    g.horizontal.Contains c ∧ g.logarithm.Contains D ∧ g.offset.Contains A := by
  have hq := h.pos
  have hs : (1:ℝ) ≤ g.S := by unfold S; push_cast; exact one_le_pow₀ (by norm_num)
  have sp : 0 < g.S := by unfold S; positivity
  refine ⟨⟨by simp only [horizontal]; positivity, ?_⟩, ⟨hq, ?_⟩,
    ⟨by simp only [offset]; positivity, ?_⟩⟩
  · simpa [horizontal] using h.speed
  · simpa [logarithm] using h.step
  · simp only [offset]
    push_cast
    have e := (abs_nonneg _).trans h.anchor
    have x := weighted h.anchor (Int.cast_nonneg sp.le)
    have y := weighted h.step (by positivity : 0 ≤ (g.j:ℝ)*g.S)
    have z := weighted h.speed (sub_nonneg.mpr hs)
    apply abs_le.mpr
    constructor <;> linarith only [x,y,z,e]

theorem Accurate.predict (h : g.Accurate c D A) (i : ℕ) {v : ℝ}
    (tail : |(g.Q:ℝ)*(v - (A+2*c*Request.time (g.j+i)+((g.j+i:ℕ):ℝ)*D))| ≤
      96*((g.j:ℝ)+i+2)*((g.Q/g.S+1:Int):ℝ)) :
    (g.forecast i).Contains v := by
  refine ⟨h.pos, ?_⟩
  have x := abs_le.mp h.anchor
  have y := weighted h.step (Nat.cast_nonneg i)
  have z := weighted h.speed (sub_nonneg.mpr (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^i))
  have t : Request.time (g.j+i) = (g.S:ℝ)*2^i-1 := by
    simp [Request.time, S, pow_add]
  rw [t, Nat.cast_add] at tail
  simp only [forecast]
  push_cast at tail ⊢
  apply abs_le.mpr
  constructor <;> linarith only [x,y,z,abs_le.mp tail]

end Fit

private theorem end_eq {Q : ℤ} {n m : Node} {cs : List Cell}
    (h : walk Q n cs = some m) : endpoint n cs = m := by
  induction cs generalizing n with
  | nil => simpa [endpoint, walk_nil] using h
  | cons c cs ih =>
    rw [walk_cons] at h
    split at h
    · exact ih h
    · contradiction

private theorem vertical_tail {f : Flight 1} {d t : ℝ}
    (hd : Tendsto f.v atTop (𝓝 d)) (ht : 0 ≤ t) :
    |f.v t-d| ≤ 3/(1+t) := by
  have b (s : ℝ) (hs : 0 ≤ s) := (force_bounds one_pos
    (by positivity : 0 < 1+s) (f.xb s hs).1 (by linarith [f.yb s hs] : 1+s ≤ f.y s)).2
  have hi := decreasing f.dv (fun s hs => (b s hs).2)
  have lo := increasing (fun s hs => shift_deriv (f.dv s hs) 3 hs)
    (fun s hs => by
      have l := (b s hs).1
      rw [mul_one, neg_div] at l
      linarith)
  have inf : Tendsto (fun s : ℝ => 1+s) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  have lim : Tendsto (fun s => f.v s-3/(1+s)) atTop (𝓝 d) := by
    simpa using hd.sub ((tendsto_const_nhds (x := (3:ℝ))).div_atTop inf)
  have l := le_of_tendsto hd ((eventually_ge_atTop t).mono fun _ h => hi ht (ht.trans h) h)
  have u := ge_of_tendsto lim ((eventually_ge_atTop t).mono fun _ h => lo ht (ht.trans h) h)
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  linarith

namespace Request
variable (q : Request)

private theorem rounded (hq : 0 < q.Q) {n : ℕ} (hn : q.j ≤ n) :
    (q.Q:ℝ)/2^n ≤ ((q.Q/2^q.j+1:Int):ℝ) := by
  have le : (2:ℝ)^q.j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  apply (div_le_div_of_nonneg_left (Int.cast_nonneg hq.le) (by positivity) le).trans
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Int.lt_ediv_add_one_mul_self q.Q (by positivity : (0:ℤ)<2^q.j)).le

private theorem tail {f : Flight 1} {c d A : ℝ} (hq : 0 < q.Q)
    (h : ∀ t ≥ 0, |f.base t - (A+2*c*t-2*fx 1 c d*Real.log (1+t))| ≤
      96*1*((2+Real.log (1+t))/(1+t))) (n : ℕ) (hn : q.j ≤ n) :
    |(q.Q:ℝ)*(f.base (time n) -
      (A+2*c*time n+(n:ℝ)*(-2*fx 1 c d*Real.log 2)))| ≤
      96*((n:ℝ)+2)*((q.Q/2^q.j+1:Int):ℝ) := by
  have hn' : (n:ℝ)*Real.log 2 ≤ n := mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have e := h _ (future n)
  rw [show 1+time n = 2^n by unfold time; ring, Real.log_pow] at e
  rw [abs_mul, abs_of_pos (Int.cast_pos.mpr hq),
    show A+2*c*time n+(n:ℝ)*(-2*fx 1 c d*Real.log 2) =
      A+2*c*time n-2*fx 1 c d*(n*Real.log 2) by ring]
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (q.Q:ℝ))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (q.rounded hq hn) (by positivity))
  field_simp
  linarith

private theorem vertical {f : Flight 1} {n : Node} {d : ℝ} (hq : 0 < q.Q)
    (hn : n.Covers q.Q f) (ht : n.tick = tick (q.j+2)) (hd : Tendsto f.v atTop (𝓝 d)) :
    (Ball.mk (16*n.v) (16*n.vel+3*(q.Q/2^q.j+1)) q.Q).Contains d := by
  have e := hn.2.2.2
  rw [show (n.tick:ℝ)/16 = time (q.j+2) by rw [ht, tick, time]; push_cast; ring] at e
  have r := weighted (vertical_tail hd (future (q.j+2))) (Int.cast_nonneg hq.le)
  rw [show 1+time (q.j+2) = 2^(q.j+2) by unfold time; ring] at r
  rw [show (q.Q:ℝ)*(3/2^(q.j+2)) = 3*(q.Q/2^(q.j+2):ℝ) by ring] at r
  have k := q.rounded hq (show q.j ≤ q.j+2 by omega)
  refine ⟨hq, ?_⟩
  dsimp
  push_cast at k ⊢
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp e]

private theorem observation {f : Flight 1} {n : Node} {m : ℤ} {i : ℕ} {M : ℕ → ℝ}
    (hq : 0 < q.Q) (hn : n.Covers q.Q f) (ht : n.tick = tick i) (hm : n.pos ≤ m)
    (hi : i ≤ q.j+2)
    (e : |(q.Q:ℝ)*(f.base (time i)-M i)| ≤
      96*((i:ℝ)+2)*((q.Q/2^q.j+1:Int):ℝ)) :
    |((2*n.x:Int):ℝ) - q.Q*M i| ≤ ((2*m + 96*(q.j+4:Int)*(q.Q/2^q.j+1):Int):ℝ) := by
  have a := q.sample hq hn ht hm
  have hp : (0:ℝ) < q.Q := Int.cast_pos.mpr hq
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp] at a
  have le : (i:ℝ) ≤ q.j+2 := by exact_mod_cast hi
  have u : (0:ℝ) ≤ ((q.Q/2^q.j+1:Int):ℝ) :=
    Int.cast_nonneg (add_nonneg (Int.ediv_nonneg hq.le (by positivity)) zero_le_one)
  have b := mul_le_mul_of_nonneg_right (by linarith : 96*((i:ℝ)+2) ≤ 96*(q.j+4:ℝ)) u
  push_cast at e b ⊢
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp a, abs_le.mp e, b]

private theorem accurate {a b z : Node} {f : Flight 1} {c d A : ℝ}
    (hq : 0 < q.Q) (ha : a.Covers q.Q f) (hb : b.Covers q.Q f) (hz : z.Covers q.Q f)
    (ta : a.tick = tick q.j) (tb : b.tick = tick (q.j+1)) (tz : z.tick = tick (q.j+2))
    (h : ∀ t ≥ 0, |f.base t - (A+2*c*t-2*fx 1 c d*Real.log (1+t))| ≤
      96*1*((2+Real.log (1+t))/(1+t))) :
    let x := 2*a.x
    let y := 2*b.x
    let slope := 2*z.x-2*y+x
    let E := 2*max a.pos (max b.pos z.pos) + 96*(q.j+4:Int)*(q.Q/2^q.j+1)
    ∀ v, (Fit.mk q.j q.Q x slope (y-x-slope) E v).Accurate c (-2*fx 1 c d*Real.log 2) A := by
  let M (i : ℕ) := A+2*c*time i+(i:ℝ)*(-2*fx 1 c d*Real.log 2)
  let m := max a.pos (max b.pos z.pos)
  have x := q.observation (m := m) (M := M) hq ha ta (le_max_left _ _) (by omega)
    (q.tail hq h _ le_rfl)
  have y := q.observation (m := m) (M := M) hq hb tb
    ((le_max_left _ _).trans (le_max_right _ _)) (by omega) (q.tail hq h _ (by omega))
  have w := q.observation (m := m) (M := M) hq hz tz
    ((le_max_right _ _).trans (le_max_right _ _)) le_rfl (q.tail hq h _ (by omega))
  dsimp only
  intro v
  refine ⟨hq, ?_, ?_, ?_⟩
  · simpa [Fit.S, M, time, m] using x
  all_goals
    simp only [Fit.S, M, time, m, pow_add] at x y w ⊢
    push_cast at x y w ⊢
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp x, abs_le.mp y, abs_le.mp w]

theorem recover (xs ys zs : List Cell) (hk : q.k = 1) (ok : q.check xs ys zs = true)
    (f : Flight 1) :
    let g := q.fit xs ys zs
    ∃ c d A : ℝ, Tendsto f.u atTop (𝓝 c) ∧ Tendsto f.v atTop (𝓝 d) ∧
      g.horizontal.Contains c ∧ g.vertical.Contains d ∧
      g.logarithm.Contains (-2*fx 1 c d*Real.log 2) ∧ g.offset.Contains A ∧
      Tendsto (fun t => f.base t - (A+2*c*t-2*fx 1 c d*Real.log (1+t))) atTop (𝓝 0) ∧
      ∀ i, (g.forecast i).Contains (f.base (time (q.j+i))) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hq,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i a ea
  split at ok <;> try contradiction
  rename_i b eb
  split at ok <;> try contradiction
  rename_i z ez
  have ha := walk_sound xs hq (initial_covers q.m f) ea
  have hb := walk_sound ys hq ha eb
  have hz := walk_sound zs hq hb ez
  simp only [fits, decide_eq_true_eq, hk, mul_one] at ok
  obtain ⟨ta,tb,tz,_⟩ := ok
  obtain ⟨c,d,A,hc,hd,lim,h⟩ := f.log_prediction one_pos le_rfl
  have good : (q.fit xs ys zs).Accurate c (-2*fx 1 c d*Real.log 2) A := by
    simp only [fit, end_eq ea, end_eq eb, end_eq ez]
    exact q.accurate hq ha hb hz ta tb tz h _
  obtain ⟨speed,step,bias⟩ := good.coefficients
  refine ⟨c,d,A,hc,hd,speed,?_,step,bias,lim,fun i => good.predict i ?_⟩
  · simp only [fit, end_eq ea, end_eq eb, end_eq ez]
    exact q.vertical hq hz tz hd
  · simpa only [Fit.S, fit, Nat.cast_add] using q.tail hq h (q.j+i) (by omega)

theorem verify_forecast (xs ys zs : List Cell) (hk : q.k = 1) (ok : q.check xs ys zs = true)
    (i : ℕ) (fits : ((q.fit xs ys zs).forecast i).fits q.p = true) :
    let out := (q.fit xs ys zs).forecast i
    let t := time (q.j+i)
    let lo := ((out.mid-out.rad:Int):ℝ)/out.den
    let hi := ((out.mid+out.rad:Int):ℝ)/out.den
    (∃ p v, Launch 1 (Ici 0) p v) ∧ hi-lo ≤ (2^q.p:ℝ)⁻¹ ∧
      ∀ p v, Launch 1 (Icc 0 t) p v → separation (p t 0) (p t 1) ∈ Icc lo hi := by
  obtain ⟨f⟩ := exists_flight one_pos le_rfl
  have hf : Launch 1 (Ici 0) f.position f.velocity :=
    ⟨f.solves one_pos, by simp [Flight.position, f.x0, f.y0], by simp [Flight.velocity, f.u0, f.v0]⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := q.recover xs ys zs hk ok f
  refine ⟨⟨_,_,hf⟩, Ball.width (h i) fits, fun p v hp => ?_⟩
  rw [base_unique hp hf (future _)]
  exact Ball.interval (h i)

/-- Even perfect input cells cannot remove the floor in this particular
remainder budget. Each extra doubling amplifies the uncertainty in c. -/
theorem forecast_limit (xs ys zs : List Cell) (ok : q.check xs ys zs = true)
    (i : ℕ) (fits : ((q.fit xs ys zs).forecast i).fits q.p = true) :
    i + q.p + 10 ≤ q.j := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hq,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i a ea
  obtain ⟨f⟩ := exists_flight one_pos le_rfl
  have ha := walk_sound xs hq (initial_covers q.m f) ea
  have pos : 0 ≤ a.pos := by exact_mod_cast (abs_nonneg _).trans ha.1
  let g := q.fit xs ys zs
  let u := q.Q/2^q.j+1
  have hu : 0 ≤ u := add_nonneg (Int.ediv_nonneg hq.le (by positivity)) zero_le_one
  have hu' : q.Q < u*2^q.j := Int.lt_ediv_add_one_mul_self _ (by positivity)
  have bound : 384*u ≤ g.err := by
    simp only [g, fit, end_eq ea]
    apply le_add_of_nonneg_of_le (mul_nonneg (by decide)
      (pos.trans (le_max_left _ _)))
    change 384*u ≤ 96*((q.j:ℤ)+4)*u
    exact mul_le_mul_of_nonneg_right (by linarith [Int.natCast_nonneg q.j]) hu
  have fac : (2:ℤ)^i ≤ 1+4*(2^i-1)+6*(i:ℤ) := by
    linarith [one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := i), Int.natCast_nonneg i]
  have rad : (2:ℤ)^i*(384*u) ≤ (g.forecast i).rad := by
    apply (mul_le_mul fac bound (by positivity) ((by positivity : (0:ℤ) ≤ 2^i).trans fac)).trans
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hu)
  rw [Ball.fits, decide_eq_true_eq] at fits
  have hw : 2*(g.forecast i).rad*2^q.p ≤ q.Q := fits
  have lt : (2:ℤ)^(i+q.p+9) < 2^q.j := by
    apply lt_of_mul_lt_mul_right _ hu
    rw [pow_add, pow_add]
    linarith only [hw,hu',mul_le_mul_of_nonneg_right rad (by positivity : (0:ℤ) ≤ 2^q.p),
      show 0 ≤ (2:ℤ)^i*2^q.p*u by positivity]
  exact (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp lt

end Request
end ThreeBody.Escape.Cells

namespace ThreeBody.Escape.Flight
open Filter Topology

/-- Even on a late tail, a bounded absolute error forces the two growing
terms to be exact. The constant may be wrong by a bounded amount. -/
theorem fixed_coefficients {μ : ℝ} (f : Flight μ) (hm : 0 < μ) (hμ : μ ≤ 1)
    {a b l C : ℝ}
    (h : ∀ᶠ t in atTop, |f.base t - (a+b*t+l*Real.log (1+t))| ≤ C) :
    ∃ c d, Tendsto f.u atTop (𝓝 c) ∧ Tendsto f.v atTop (𝓝 d) ∧
      b = 2*c ∧ l = -2*fx μ c d := by
  obtain ⟨c,d,A,hc,hd,lim,_⟩ := f.log_prediction hm hμ
  let e (t : ℝ) := a+b*t+l*Real.log (1+t) - (A+2*c*t-2*fx μ c d*Real.log (1+t))
  have small (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
      Tendsto (fun t => e t / g t) atTop (𝓝 0) := by
    have rem := lim.div_atTop hg
    have tol := (tendsto_const_nhds (x := C)).div_atTop hg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using rem.sub tol)
      (by simpa only [add_zero] using rem.add tol)
    all_goals
      filter_upwards [h, hg.eventually (eventually_gt_atTop 0)] with t ht hp
      simp only [e]
      first | rw [← sub_div, div_le_div_iff_of_pos_right hp]
            | rw [← add_div, div_le_div_iff_of_pos_right hp]
      linarith [abs_le.mp ht]
  have top : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  have speed : Tendsto (fun t => e t/(1+t)) atTop (𝓝 (b-2*c)) := by
    have r := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp top).const_mul
      (l+2*fx μ c d)
    have s := (tendsto_const_nhds (x := a-A-(b-2*c))).div_atTop top
    have u := (r.add s).const_add (b-2*c)
    rw [mul_zero, add_zero, add_zero] at u
    apply u.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [e, Function.comp_apply, id_eq]
    field_simp
    ring
  have hb := sub_eq_zero.mp (tendsto_nhds_unique speed (small _ top))
  have logtop : Tendsto (fun t : ℝ => Real.log (1+t)) atTop atTop :=
    Real.tendsto_log_atTop.comp top
  have coeff : Tendsto (fun t => e t/Real.log (1+t)) atTop (𝓝 (l+2*fx μ c d)) := by
    have u := ((tendsto_const_nhds (x := a-A)).div_atTop logtop).const_add (l+2*fx μ c d)
    rw [add_zero] at u
    apply u.congr'
    filter_upwards [logtop.eventually (eventually_gt_atTop 0)] with t ht
    simp only [e,hb]
    field_simp
    ring
  exact ⟨c,d,hc,hd,hb,by linarith [tendsto_nhds_unique coeff (small _ logtop)]⟩

end ThreeBody.Escape.Flight
