module
public import WindowTail
public import ThreeBody.SpatialTidalWitness
public import ThreeBody.SpaceFlyoutMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed rational escape for which the six signs can be arbitrarily
late relative to last exit, as the prescribed rational radius varies. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Window.Delay
open Set Filter Topology Space.Burrau Space.Tidal Space.Tidal.Example
open Space hiding sample
open Seven (vector)

-- Keep the scalar tidal data of the pin's example, but place the
-- outgoing body on the perpendicular bisector of the pair.
def Q : Triple3 := (vector 0 3 0, (sites 3).2)
def V : Triple3 := (vector 0 5 0, (velocities (9/8)).2)

def shortest (P : Triple3) : ℝ :=
  min ‖P.1-P.2.1‖ (min ‖P.1-P.2.2‖ ‖pair P‖)

lemma start : size Q ^ 2 = 37/4 ∧ shortest Q = 1 := by
  have one : ‖pair Q‖ = 1 := (sizes 3 (by norm_num)).1
  have a : ‖Q.1-Q.2.1‖^2 = 37/4 := by norm_num [Space.norm3,Q,sites,vector]
  have b : ‖Q.1-Q.2.2‖^2 = 37/4 := by norm_num [Space.norm3,Q,sites,vector]
  have eq := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (a.trans b.symm)
  have le : 1 ≤ ‖Q.1-Q.2.2‖ :=
    le_of_sq_le_sq (by rw [b]; norm_num) (norm_nonneg _)
  simp [size,shortest,eq,one,max_eq_left le,min_eq_right le,b]

lemma distance : ‖Flyout.offset Example.equal Q‖ = 3 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  norm_num [Space.norm3,Flyout.offset,Flyout.right,Example.equal,Q,sites,pair,vector]

lemma passes : sample.Check Q V := by
  have gap : sample.gap Q = sample.gap (sites 3) := by
    rw [Bounds.gap,Bounds.gap,distance,(sizes 3 (by norm_num)).2]
  have speed : Flyout.speed Example.equal Q V =
      Flyout.speed Example.equal (sites 3) (velocities (9/8)) := by
    rw [speed_eq _ (by norm_num),Flyout.speed,Early.outward,distance]
    norm_num [Space.dot3,Flyout.offset,Flyout.right,Example.equal,Q,V,sites,velocities,pair,vector]
  have h := Example.passes
  refine ⟨gap.symm ▸ h.clear,speed.symm ▸ h.forward,?_,?_,?_⟩
  · rw [Bounds.surplus,speed,gap]; exact h.speed_bound
  · rw [Bounds.tail,gap]; exact h.binding
  · rw [Bounds.tail,gap]; exact h.rotating

lemma mean (P : Triple3) :
    ‖Flyout.offset Example.equal P‖^2 + ‖pair P‖^2/4 ≤ size P ^ 2 := by
  have a : ‖P.1-P.2.1‖ ≤ size P := le_max_left ..
  have b : ‖P.1-P.2.2‖ ≤ size P := (le_max_left ..).trans (le_max_right ..)
  have eq : ‖P.1-P.2.1‖^2 + ‖P.1-P.2.2‖^2 =
      2 * (‖Flyout.offset Example.equal P‖^2 + ‖pair P‖^2/4) := by
    simp [Space.norm3,Flyout.offset,Flyout.right,Example.equal,pair]
    ring
  linarith only [eq,pow_le_pow_left₀ (norm_nonneg _) a 2,pow_le_pow_left₀ (norm_nonneg _) b 2]

variable {D : Set ℝ} {f : ℝ → Triple3}

theorem growth (init : f 0 = Q) (h : sample.Future f D 0) {t : ℝ} (ht : 0 ≤ t) :
    size Q ^ 2 + 23*t ≤ size (f t) ^ 2 := by
  have low : ‖pair (f 0)‖^2 + 4*0 ≤ ‖pair (f t)‖^2 + 4*t := by
    apply increase (p₀ := fun s => ‖pair (f s)‖^2 + 4*s) ht
    intro s hs
    have d := (pair_deriv (h.motion s hs.1).1).norm_sq
    refine ⟨_,d.add ((hasDerivAt_id' s).const_mul 4),?_⟩
    have e := (le_add_of_nonneg_right
      (sample.cost_nonneg sample.work_pos.le (f s))).trans (h.energy s hs.1).le
    have cap : sample.cap ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      norm_num [sample,test,gm,Example.equal]
    have small := (abs_real_inner_le_norm _ _).trans
      ((Bounds.confine (b := sample) e).2.2.trans cap)
    linarith only [(abs_le.mp small).1]
  have far := h.distance t ht
  rw [init,distance,sub_zero,show sample.v = 4 from rfl] at far
  rw [init,show ‖pair Q‖ = 1 from (sizes 3 (by norm_num)).1] at low
  linarith only [start.1,low,mean (f t),sq_nonneg t,
    pow_le_pow_left₀ (by positivity : 0 ≤ 3+4*t) far 2]

private lemma force {P : Triple3} (a : Newton.Apart P (9/256)) :
    ‖Example.equal.accel P‖ ≤ 2048 := by
  have bound {x : E} (e : 9/256 ≤ ‖x‖) : ‖pull x‖ ≤ 1024 :=
    (Newton.Tight.pull_size (by norm_num) e).trans (by norm_num)
  simp only [Example.equal,Masses.accel,one_smul,Prod.norm_def,max_le_iff]
  refine ⟨(norm_add_le ..).trans ?_,(norm_sub_le ..).trans ?_,(norm_sub_le ..).trans ?_⟩
  all_goals linarith only [norm_neg (pull (P.2.2-P.1)),bound a.1,bound a.2.1,bound a.2.2]

private lemma travel {x v : ℝ → E} {t B : ℝ} (ht : 0 ≤ t)
    (dx : ∀ s ∈ Icc 0 t, HasDerivAt x (v s) s)
    (cap : ∀ s ∈ Icc 0 t, ‖v s‖ ≤ B) : ‖x t-x 0‖ ≤ B*t := by
  simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (dx s hs).hasDerivWithinAt)
    (fun s hs => cap s ⟨hs.1,hs.2.le⟩) t (right_mem_Icc.mpr ht)

lemma upper (H : MaximalFlight Example.equal Q V D f) (h : sample.Future f D 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/10000)) :
    size (f t) ^ 2 ≤ size Q ^ 2 + 44*t := by
  have gap : min (sample.gap (f 0)) sample.minimum = 9/256 := by
    rw [H.position,Bounds.gap,distance]
    norm_num [sample,test,Bounds.minimum,Flyout.floorRadius,Example.equal]
  have speed (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖(deriv f s).1‖ ≤ 6 ∧ ‖(deriv f s).2.1‖ ≤ 1 ∧ ‖(deriv f s).2.2‖ ≤ 1 := by
    have change : ‖deriv f s - deriv f 0‖ ≤ 2048*(s-0) := by
      apply norm_image_sub_le_of_norm_deriv_le_segment'
        (f' := fun u => Example.equal.accel (f u))
        (fun u hu => (h.motion u hu.1).2.hasDerivWithinAt) _ s (right_mem_Icc.mpr hs.1)
      intro u hu
      apply force
      rw [← gap]
      exact h.apart u hu.1
    have tiny : ‖deriv f s - V‖ ≤ 1/4 := by
      rw [← H.velocity.deriv]
      linarith only [change,hs.2,ht.2]
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at tiny
    have a : ‖V.1‖ ≤ 5 := le_of_sq_le_sq (by norm_num [Space.norm3,V,vector]) (by norm_num)
    have b : ‖V.2.1‖ ≤ 3/4 :=
      le_of_sq_le_sq (by norm_num [Space.norm3,V,velocities,vector]) (by norm_num)
    have c : ‖V.2.2‖ ≤ 3/4 :=
      le_of_sq_le_sq (by norm_num [Space.norm3,V,velocities,vector]) (by norm_num)
    exact ⟨(norm_le_norm_sub_add _ V.1).trans (by linarith only [tiny.1,a]),
      (norm_le_norm_sub_add _ V.2.1).trans (by linarith only [tiny.2.1,b]),
      (norm_le_norm_sub_add _ V.2.2).trans (by linarith only [tiny.2.2,c])⟩
  have da := travel ht.1 (fun s hs => (h.motion s hs.1).1.fst) (fun s hs => (speed s hs).1)
  have db := travel ht.1 (fun s hs => (h.motion s hs.1).1.snd.fst) (fun s hs => (speed s hs).2.1)
  have dc := travel ht.1 (fun s hs => (h.motion s hs.1).1.snd.snd) (fun s hs => (speed s hs).2.2)
  have edge {a b x y : E} (ax : ‖a-x‖ ≤ 6*t) (by' : ‖b-y‖ ≤ 1*t) (xy : ‖x-y‖ ≤ size (f 0)) :
      ‖a-b‖ ≤ size (f 0)+7*t := by
    have d := norm_le_norm_sub_add (a-b) (x-y)
    rw [sub_sub_sub_comm] at d
    linarith only [d,norm_sub_le_of_le ax by',xy]
  have d : size (f t) ≤ size (f 0)+7*t := by
    exact max_le (edge da db (le_max_left ..))
      (max_le (edge da dc ((le_max_left ..).trans (le_max_right ..)))
        (edge (dc.trans (by linarith only [ht.1])) db ((le_max_right ..).trans (le_max_right ..))))
  rw [H.position] at d
  have nn : 0 ≤ size (f t) := (norm_nonneg _).trans (le_max_left ..)
  have cap : size Q ≤ 31/10 := by nlinarith only [start.1]
  linarith only [pow_le_pow_left₀ nn d 2,mul_le_mul_of_nonneg_right cap ht.1,
    mul_le_mul_of_nonneg_right ht.2 ht.1,ht.1]

/-- Direct rational dates for the very inputs where observation can be
too late. Only the squared excess enters the formula. -/
theorem direct (H : MaximalFlight Example.equal Q V D f) (h : sample.Future f D 0)
    {R : ℝ} (hr : 0 < R) (small : R^2-37/4 ∈ Ioc (0:ℝ) (1/1000)) :
    ∃ τ ∈ Ico ((R^2-37/4)/44) ((R^2-37/4)/22), IsGreatest (visits f R) τ := by
  have hl : 0 < (R^2-37/4)/44 := by linarith only [small.1]
  refine last hl (by linarith only [small.1]) ?_ ?_ ?_
  · apply le_of_sq_le_sq _ hr.le
    have b := upper H h (t := (R^2-37/4)/44) ⟨hl.le,by linarith only [small.2]⟩
    linarith only [start.1,b]
  · exact fun s hs => (h.motion s hs.1).1.continuousAt.continuousWithinAt
  · intro s hs
    have nn : 0 ≤ size (f s) := (norm_nonneg _).trans (le_max_left ..)
    apply (sq_lt_sq₀ hr.le nn).mp
    have g := growth H.position h (t := s) (by linarith only [hs,small.1])
    linarith only [g,start.1,small.1,hs]

/-- Equal diameter and minimum gap cover every relabelling, and the
failure does not depend on knowing the velocities. -/
def Blind (A : Triple3) :=
  ∀ P Z, size P = size A → shortest P = shortest A → ¬ Detection.Test Example.equal P Z

lemma blind_near (init : f 0 = Q) (c : ContinuousAt f 0) :
    ∀ᶠ t in 𝓝 0, Blind (f t) := by
  have a := (c.fst.sub c.snd.fst).norm
  have b := (c.fst.sub c.snd.snd).norm
  have d := (c.snd.snd.sub c.snd.fst).norm
  have big : ContinuousAt (fun t => size (f t)) 0 := a.sup (b.sup d)
  have small : ContinuousAt (fun t => shortest (f t)) 0 := a.inf (b.inf d)
  have strict : size (f 0) < 8 * shortest (f 0) := by
    rw [init,start.2]; nlinarith only [start.1]
  filter_upwards [big.eventually_lt (continuousAt_const.mul small) strict] with t ht
  intro P Z eq eq' test
  have lo : shortest P ≤ Detection.innerRadius P :=
    (min_le_right ..).trans (min_le_right ..)
  have hi := (Detection.radius_obstruction test).trans_le (outer_le Example.equal P)
  change size (f t) < 8 * shortest (f t) at ht
  rw [← eq,← eq'] at ht
  linarith only [lo,hi,ht]

/-- A single rational launch, ordinary for the entire future, eventually
passes. For each factor K there is a rational radius fixed by the input
for which no upper date through K times the actual last visit can pass. -/
theorem delay :
    ∃ D f, MaximalFlight Example.equal Q V D f ∧ sample.Future f D 0 ∧
      (∀ᶠ s in atTop, Detection.Test Example.equal (f s) (deriv f s)) ∧
      ∀ K : ℝ, 0 < K → ∃ (R : ℚ) (τ : ℝ), size Q < R ∧ 0 < τ ∧
        τ ∈ Ico (((R:ℝ)^2-37/4)/44) (((R:ℝ)^2-37/4)/22) ∧
        IsGreatest (visits f R) τ ∧ ∀ s ∈ Icc 0 (K*τ), Blind (f s) := by
  obtain ⟨D,f,H,h⟩ := passes.exists
  have c (s : ℝ) (hs : 0 ≤ s) := (h.motion s hs).1.continuousAt
  obtain ⟨δ,hd,fail⟩ := Metric.eventually_nhds_iff.mp (blind_near H.position (c 0 le_rfl))
  refine ⟨D,f,H,h,((Detection.eventual_iff H).mp
    (Detection.future_hyperbolic h)).mono (fun _ e => e.2),?_⟩
  intro K hk
  let U := min (δ/K) (1/22000)
  have hu : 0 < U := lt_min (div_pos hd hk) (by norm_num)
  obtain ⟨R,hr,lt⟩ := exists_rat_btwn (show size Q < Real.sqrt (size Q^2+22*U) from
    lt_of_le_of_lt (Real.le_sqrt_of_sq_le le_rfl)
      (Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))))
  have nn : 0 ≤ size Q := (norm_nonneg _).trans (le_max_left ..)
  have pos := nn.trans_lt hr
  have lo := (sq_lt_sq₀ nn pos.le).mpr hr
  have hi := (Real.lt_sqrt pos.le).mp lt
  have small : (R:ℝ)^2-37/4 ∈ Ioc (0:ℝ) (1/1000) :=
    ⟨by linarith only [lo,start.1],by
      linarith only [hi,start.1,show U ≤ 1/22000 from min_le_right ..]⟩
  obtain ⟨τ,ht,lastVisit⟩ := direct H h pos small
  have before : τ < δ/K := by
    linarith only [ht.2,hi,start.1,show U ≤ δ/K from min_le_left ..]
  refine ⟨R,τ,hr,by linarith only [ht.1,small.1],ht,lastVisit,fun s hs => fail ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
  exact hs.2.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hk).mp before)

end ThreeBody.Window.Delay
