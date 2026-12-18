module

public import ThreeBody.EndpointFlight
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-113. Quantitative mixed derivatives on a two-parameter launch
patch. Only the static chart needs an extension in the input. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointReadout
open BlockArc EndpointFlight EndpointDisk Metric Set
open Chart (CZ embed)

abbrev Plane := ℂ × ℂ
def point (s t : ℝ) : Plane := (s,t)
def read (f : Plane → ℂ) (s t : ℝ) := (f (point s t)).re
def dir (f : Plane → ℂ) (v z : Plane) := fderiv ℂ f z v

variable {d B r : ℝ} {f : Plane → ℂ}

private theorem dir_hol {U : Set Plane} (hol : AnalyticOnNhd ℂ f U) (v : Plane) :
    AnalyticOnNhd ℂ (dir f v) U :=
  fun z hz => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hol.fderiv z hz)

private theorem dir_bound {R : ℝ} (hd : 0 < d) (hb : 0 ≤ B)
    (hol : AnalyticOnNhd ℂ f (closedBall 0 R)) (bd : ∀ z ∈ closedBall (0 : Plane) R, ‖f z‖ ≤ B)
    {z v : Plane} (room : d + ‖z‖ ≤ R) (unit : ‖v‖ = 1) : ‖dir f v z‖ ≤ B/d := by
  have sub : closedBall z d ⊆ closedBall (0 : Plane) R :=
    closedBall_subset_closedBall' (by rwa [dist_zero_right])
  have e : ‖fderiv ℂ f z‖ ≤ B/d := Recenter.transport hd hb
    ((hol _ (sub (mem_closedBall_self hd.le))).differentiableAt.hasFDerivAt)
    (fun w hw => Chart.line_hol (hol.mono sub) (by rw [hw,mul_one]))
    (fun y hy => bd y (sub (sphere_subset_closedBall hy)))
  simpa [unit,dir] using ((fderiv ℂ f z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right e (norm_nonneg _))

def variation (B d r : ℝ) := (2*(B/d/d)/(2*d))*r

private theorem norm_point (s t : ℝ) : ‖point s t‖ = max |s| |t| := by
  simp [point,Prod.norm_def]

private theorem first {s t : ℝ} (e : AnalyticAt ℂ f (point s t)) :
    HasDerivAt (fun u => read f u t) (read (dir f (1,0)) s t) s := by
  have line := (hasDerivAt_id' (s:ℂ)).prodMk (hasDerivAt_const (s:ℂ) (t:ℂ))
  exact (e.differentiableAt.hasFDerivAt.comp_hasDerivAt (s:ℂ) line).real_of_complex

private theorem second {s t : ℝ} (e : AnalyticAt ℂ f (point s t)) :
    HasDerivAt (read f s) (read (dir f (0,1)) s t) t := by
  have line := (hasDerivAt_const (t:ℂ) (s:ℂ)).prodMk (hasDerivAt_id' (t:ℂ))
  exact (e.differentiableAt.hasFDerivAt.comp_hasDerivAt (t:ℂ) line).real_of_complex

def delta (g : ℝ → ℝ → ℝ) (r : ℝ) :=
  (g r (r^2) - g r 0) - (g 0 (r^2) - g 0 0)

/-- The two derivatives exist on a neighbourhood, so neither occurrence
of `deriv` below uses the default value at a nondifferentiable point. -/
def Smooth (g : ℝ → ℝ → ℝ) (d : ℝ) :=
  ∀ s t, |s| < d → |t| < d →
    DifferentiableAt ℝ (fun u => g u t) s ∧
    DifferentiableAt ℝ (fun v => deriv (fun u => g u v) s) t

def mixed (g : ℝ → ℝ → ℝ) := deriv (fun v => deriv (fun u => g u v) 0) 0

theorem estimate {a ε : ℝ} (hd : 0 < d) (hr : 0 < r) (small : r ≤ 1) (short : r ≤ d)
    (hol : AnalyticOnNhd ℂ f (closedBall 0 (4*d)))
    (bd : ∀ z ∈ closedBall (0 : Plane) (4*d), ‖f z - f 0‖ ≤ B)
    (samples : |r^3*a - delta (read f) r| ≤ r^3*ε) :
    Smooth (read f) d ∧ |a - mixed (read f)| ≤ ε + variation B d r := by
  let p := dir f (1,0)
  let w := dir p (0,1)
  have hp := dir_hol hol (1,0)
  have hw := dir_hol hp (0,1)
  have hb := (norm_nonneg _).trans (bd _ (mem_closedBall_self (by positivity)))
  have db (z : Plane) (hz : z ∈ closedBall 0 (3*d)) : ‖p z‖ ≤ B/d := by
    have h := mem_closedBall_zero_iff.mp hz
    have e : AnalyticOnNhd ℂ (fun y => f y - f 0) (closedBall 0 (4*d)) :=
      fun y hy => (hol y hy).sub analyticAt_const
    have q := dir_bound hd hb e bd (z := z) (by linarith)
      (v := (1,0)) (by simp [Prod.norm_def])
    have df := (hol z (mem_closedBall_zero_iff.mpr (by linarith))).differentiableAt.hasFDerivAt
    unfold dir at q
    rw [(df.sub_const (f 0)).fderiv] at q
    exact q
  have wb (z : Plane) (hz : z ∈ closedBall 0 (2*d)) : ‖w z‖ ≤ B/d/d :=
    dir_bound hd (by positivity : 0 ≤ B/d)
      (hp.mono (closedBall_subset_closedBall (by linarith))) db
      (by linarith [mem_closedBall_zero_iff.mp hz]) (by simp [Prod.norm_def])
  have inside (s t : ℝ) (hs : |s| ≤ d) (ht : |t| ≤ d) :
      point s t ∈ closedBall 0 (4*d) := by
    rw [mem_closedBall_zero_iff,norm_point,max_le_iff]; constructor <;> linarith
  have ds (s t) (hs : |s| ≤ d) (ht : |t| ≤ d) :=
    first (s := s) (t := t) (hol _ (inside s t hs ht))
  have dt (s t) (hs : |s| ≤ d) (ht : |t| ≤ d) :
      HasDerivAt (read p s) (read w s t) t :=
    second (s := s) (t := t) (hp _ (inside s t hs ht))
  have trueD (s t) (hs : |s| < d) (ht : |t| < d) :
      HasDerivAt (fun v => deriv (fun u => read f u v) s) (read w s t) t := by
    apply (dt s t hs.le ht.le).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with y hy
    exact (ds s y hs.le (le_of_lt hy)).deriv
  refine ⟨fun s t hs ht => ⟨(ds s t hs.le ht.le).differentiableAt,
    (trueD s t hs ht).differentiableAt⟩,?_⟩
  have st (s t) (hs : s ∈ Icc 0 r) (ht : t ∈ Icc 0 (r^2)) :
      |s| ≤ r ∧ |t| ≤ r := by
    rw [abs_of_nonneg hs.1,abs_of_nonneg ht.1]
    exact ⟨hs.2,ht.2.trans (by nlinarith)⟩
  have bend (s) (hs : s ∈ Icc 0 r) (t) (ht : t ∈ Icc 0 (r^2)) :
      ‖read w s t - read w 0 0‖ ≤ variation B d r := by
    have b : ‖point s t‖ ≤ r := by rw [norm_point,max_le_iff]; exact st s t hs ht
    have maps : MapsTo w (ball 0 (2*d)) (closedBall (w 0) (2*(B/d/d))) := by
      intro y hy
      rw [mem_closedBall_iff_norm]
      have h0 := wb 0 (mem_closedBall_self (by positivity))
      exact (norm_sub_le ..).trans (by linarith [wb y (ball_subset_closedBall hy)])
    have diff : DifferentiableOn ℂ w (ball 0 (2*d)) :=
      hw.differentiableOn.mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)))
    have e := Complex.dist_le_div_mul_dist_of_mapsTo_ball diff maps
      (z := point s t) (mem_ball_zero_iff.mpr (by linarith))
    rw [dist_zero_right,dist_eq_norm] at e
    have z : point 0 0 = 0 := by simp [point]
    rw [read,read,z,Real.norm_eq_abs,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (e.trans (mul_le_mul_of_nonneg_left b (by positivity)))
  have b := EndpointArea.mixed (f := read f) (p := read p) (w := read w) hr
    (fun s hs t ht => ds s t ((st s t hs ht).1.trans short) ((st s t hs ht).2.trans short))
    (fun s hs t ht => dt s t ((st s t hs ht).1.trans short) ((st s t hs ht).2.trans short))
    bend (a := r^3*a) (ε := ε) samples
  rw [mixed,(trueD 0 0 (by simpa) (by simpa)).deriv]
  rwa [smul_eq_mul,inv_mul_cancel_left₀ (by positivity),Real.norm_eq_abs] at b

variable {n : ℕ} {c : Record n} {m : Body → ℚ} {T : ℚ}

/-- A static launch chart, not a chart of the dynamics. The complex
test concerns only the image near zero. The real sample rectangle
need not have a full ambient neighbourhood of the same radius. -/
structure Tests (c : Record n) (m : Body → ℚ) (T : ℚ) (k : ℝ → ℝ → Z)
    (K : Plane → CZ) (i : Physical) (r d ε : ℝ) (a : ℚ) (p : ℕ) : Prop where
  flight : Pass c m T
  pos : 0 < r
  small : r ≤ 1
  short : r ≤ d
  room : MapsTo K (closedBall 0 (4*d)) (closedBall (embed (k 0 0)) (c.scales.r n))
  real : ∀ s t, |s| ≤ r → |t| ≤ r^2 → K (point s t) = embed (k s t)
  patch : ∀ s t, |s| ≤ r → |t| ≤ r^2 →
    k s t ∈ c.outer n ∧ EndpointDomain.valid (k s t) ∧ MvPolynomial.eval (k s t) c.law = 0
  samples : ∀ x y z u, c.link n (k r (r^2)) x → c.link n (k r 0) y →
    c.link n (k 0 (r^2)) z → c.link n (k 0 0) u →
    |r^3*(a:ℝ) - ((x (.inl i)-y (.inl i)) - (z (.inl i)-u (.inl i)))| ≤ r^3*ε
  cost : ε + variation (c.scales.B n) d r ≤ 1/2^p

structure Check (c : Record n) (m : Body → ℚ) (T : ℚ) (k : ℝ → ℝ → Z)
    (K : Plane → CZ) (i : Physical) (r d ε : ℝ) (a : ℚ) (p : ℕ) : Prop
    extends Tests c m T k K i r d ε a p where
  hol : AnalyticOnNhd ℂ K (closedBall 0 (4*d))

variable {k : ℝ → ℝ → Z} {K : Plane → CZ} {i : Physical} {ε : ℝ} {a : ℚ} {p : ℕ}

/-- The map is identified on the whole real patch by unique physical
solutions, not by assigning arbitrary derivative values at four points. -/
theorem sound (ok : Check c m T k K i r d ε a p) :
    ∃ g : ℝ → ℝ → ℝ,
      (∀ s t, |s| ≤ r → |t| ≤ r^2 →
        ∃ x v, Spatial.Clip.Arc (input m (k s t)) x v T ∧
          (∀ y u, Spatial.Clip.Arc (input m (k s t)) y u T →
            ∀ τ ∈ uIcc 0 (T:ℝ), x τ = y τ ∧ v τ = u τ) ∧
          g s t = physical (x T) (v T) i) ∧
      Smooth g d ∧ |(a:ℝ) - mixed g| ≤ 1/2^p := by
  let F := block (c.F m T) n
  let f := fun z => F (K z) (.inl i)
  let result := fun s t => block (c.A m T) n (k s t)
  have real (s t) (hs : |s| ≤ r) (ht : |t| ≤ r^2) :
      c.link n (k s t) (result s t) ∧ read f s t = result s t (.inl i) := by
    obtain ⟨link,agree,_⟩ := ok.flight.blocks n le_rfl _ (ok.patch s t hs ht).1
    refine ⟨link,?_⟩
    simp only [read,f,F,ok.real s t hs ht,agree,Chart.embed_apply,Complex.ofReal_re,result]
  refine ⟨read f,?_,?_⟩
  · intro s t hs ht
    obtain ⟨outer,valid,pin⟩ := ok.patch s t hs ht
    obtain ⟨x,v,arc,last⟩ := ok.flight.flight outer valid pin
    refine ⟨x,v,arc,fun _ _ other _ h => arc.unique other h,?_⟩
    rw [(real s t hs ht).2]
    exact congrFun last.symm (.inl i)
  have hr := ok.pos
  have z₁ : |(0:ℝ)| ≤ r := by simpa using hr.le
  have z₂ : |(0:ℝ)| ≤ r^2 := by simp [sq_nonneg]
  have disk := (ok.flight.blocks n le_rfl _ (ok.patch 0 0 z₁ z₂).1).2.2
  have center : K 0 = embed (k 0 0) := by
    rw [← show point 0 0 = 0 by simp [point]]
    exact ok.real 0 0 z₁ z₂
  have hol : AnalyticOnNhd ℂ f (closedBall 0 (4*d)) := fun z hz =>
    analyticAt_pi_iff.mp ((disk.hol _ (ok.room hz)).comp (ok.hol _ hz)) (.inl i)
  have bd (z) (hz : z ∈ closedBall (0:Plane) (4*d)) : ‖f z - f 0‖ ≤ c.scales.B n := by
    unfold f
    rw [center]
    exact (norm_le_pi_norm (F (K z) - F (embed (k 0 0))) (.inl i)).trans (disk.size _ (ok.room hz))
  have rr := abs_of_pos hr
  have tt := abs_of_nonneg (sq_nonneg r)
  have X := real r (r^2) rr.le tt.le
  have Y := real r 0 rr.le z₂
  have Z' := real 0 (r^2) z₁ tt.le
  have U := real 0 0 z₁ z₂
  have samples : |r^3*(a:ℝ) - delta (read f) r| ≤ r^3*ε := by
    rw [delta,X.2,Y.2,Z'.2,U.2]
    exact ok.samples _ _ _ _ X.1 Y.1 Z'.1 U.1
  have e := estimate (hr.trans_le ok.short) hr ok.small ok.short hol bd samples
  exact ⟨e.1,e.2.trans ok.cost⟩

end ThreeBody.EndpointReadout
