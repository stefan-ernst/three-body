module

public import ThreeBody.EndpointReadout
import ThreeBody.EndpointLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-113. Nonvacuity for every ordinary launch, precision and
doubling depth. The tests below use identity bands, not true maps. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointWitness
open BlockArc BlockLearn EndpointDisk EndpointFlight EndpointReadout
open PredictionTarget (step_arc realStep)
open Metric Set Filter Topology MvPolynomial
open Chart (CZ embed)

theorem fits {r M a : ℝ} (hm : 1 ≤ M) (ha : 0 < a) (le : 2*M*a ≤ r) :
    Fits r (M*r) a := by
  have half : 2*a ≤ r := by nlinarith
  have hr : 0 < r := by linarith
  refine ⟨ha,half,?_⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right le ha.le]

/-- The reserve loses a constant factor per level, not a square. -/
def scales (n : ℕ) (M : ℝ) (big : 81 ≤ M) : Scales n := by
  let b := 1/(18*M)
  have hm : 1 ≤ M := by linarith
  have hp : 0 < M := by linarith
  have hb : 0 < b := by unfold b; positivity
  have low : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have eq (j : ℕ) : 2*M*(9*b^(j+1)) = b^j := by
    rw [pow_succ]; unfold b; field_simp; norm_num
  refine ⟨3,b^(n+1),fun j => b^j,fun j => M*b^j,by norm_num,?_,?_,?_,?_⟩
  · intro j hj
    apply fits hm (by positivity)
    have le : b^(n+1) ≤ b^(j+1) := pow_le_pow_of_le_one hb.le low (Nat.succ_le_succ hj)
    exact (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 2*M)).trans
      (by nlinarith [eq j,show 0 < M*b^(j+1) by positivity])
  · intro j _
    exact fits hm (by positivity) (by nlinarith [eq j,show 0 < M*b^(j+1) by positivity])
  · intro j _
    rw [show gain 3 = 9 by norm_num [gain]]
    exact fits hm (by positivity) (eq j).le
  · intro j _
    rw [show gain 3 = 9 by norm_num [gain]]
    linarith [mul_le_mul_of_nonneg_right big (show 0 ≤ b^(j+1) by positivity)]

variable {n : ℕ} {s : Scales n} {R : ℚ} {η : ℝ} {z : Z}

def trial (s : Scales n) (z : Z) (η : ℝ) (R : ℚ) (o : ℕ) : Record n where
  scales := s
  R := R
  order := o
  outer j := closedBall z (3*((n:ℝ)-j)+2)
  inner j := closedBall z (3*((n:ℝ)-j)+1)
  link j x y := dist x y ≤ 2^j*η
  num := X
  den := 1
  law := 0
  K := 0

private theorem gates (hl : s.L = 3) (hh : s.h ≤ 1) (small : 2^n*η ≤ s.h)
    (he : 0 ≤ η) (o : ℕ) :
    let c := trial s z η R o
    Gates n s c.outer c.inner c.link := by
  have shift (j : ℕ) (hj : j ≤ n) : 2^j*η ≤ s.h :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) he).trans small
  have chord (x v : Z) (hv : ‖v‖ ≤ 1) : dist (x + s.h • v) x ≤ s.h := by
    have h := (s.probe 0 (Nat.zero_le _)).pos
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos h]
    exact mul_le_of_le_one_right h.le hv
  simp only [trial]
  constructor
  · intro j _; exact closedBall_subset_closedBall (by linarith)
  · intro j _; exact closedBall_subset_closedBall (by push_cast; linarith)
  · intro j hj x hx y hy
    rw [mem_closedBall] at hx ⊢
    push_cast at hx
    linarith [dist_triangle_left y z x,shift j hj.le,dist_comm x y,dist_comm x z]
  · intro j _ x _ y u h₁ h₂
    rw [pow_succ]
    linarith [dist_triangle x y u]
  · intro j _ x hx v hv
    rw [mem_closedBall] at hx ⊢
    linarith [dist_triangle (x+s.h • v) x z,chord x v hv]
  · intro j hj x _ v hv y u hy hu
    rw [← dist_eq_norm,hl]
    linarith [dist_triangle y (x+s.h • v) u,dist_comm y (x+s.h • v),
      dist_triangle (x+s.h • v) x u,chord x v hv,shift j hj]

theorem accepts {m : Body → ℚ} (mass : ∀ i, 0 < m i) (hl : s.L = 3)
    (hh : s.h ≤ 1) (hr : s.r 0 = 1) (big : 4*(R:ℝ) ≤ s.B 0)
    (size : ‖z‖ + 3*n + 4 ≤ (R:ℝ)) (he : 0 < η) (small : 2^n*η ≤ s.h) :
    ∃ o : ℕ, ∃ δ > (0:ℝ), ∀ T : ℚ, |(T:ℝ)| < δ → Pass (trial s z η R o) m T := by
  have one : 1 ≤ (R:ℝ) := by linarith [norm_nonneg z,Nat.cast_nonneg (α := ℝ) n]
  have rp := zero_lt_one.trans_le one
  obtain ⟨o,ho⟩ := exists_pow_lt_of_lt_one
    (by positivity : (0:ℝ) < η/4/(R:ℝ)) (by norm_num : (1:ℝ)/2 < 1)
  have tail : (R:ℝ)*(1/2^o) ≤ η/4 := by
    rw [← one_div_pow,mul_comm]; exact ((lt_div_iff₀ rp).mp ho).le
  let f (T : ℝ) := |T / 2^n| * Cell.scale m * (R:ℝ)^5
  have cont : Continuous f := by unfold f; fun_prop
  have good : ∀ᶠ T in 𝓝 (0:ℝ), f T < min (1/20) (η/2) :=
    cont.continuousAt.eventually (gt_mem_nhds (by simp [f,he]))
  obtain ⟨δ,hδ,close⟩ := Metric.eventually_nhds_iff.mp good
  refine ⟨o,δ,hδ,?_⟩
  intro T ht
  have bound : |(step n T:ℝ)| * Cell.scale m * (R:ℝ)^5 < min (1/20) (η/2) := by
    simpa [f,step] using close (y := (T:ℝ)) (by rwa [Real.dist_eq,sub_zero])
  have safe : Cell.Safe m (step n T) R := ⟨one,by linarith [(lt_min_iff.mp bound).1]⟩
  have room (x : Z) (hx : x ∈ (trial s z η R o).outer 0) : ‖x‖+2 ≤ (R:ℝ) := by
    simp only [trial,Nat.cast_zero,sub_zero,mem_closedBall_iff_norm] at hx
    linarith [norm_le_norm_sub_add x z]
  refine ⟨mass,safe,gates hl hh small he.le o,big,?_,?_,?_,?_⟩
  · intro x hx y hy
    simp only [trial,hr,mem_closedBall_iff_norm] at hy
    have eq : (trial s z η R o).extend y = y := by
      funext i; simp [Record.extend,trial,eval₂Hom_X']
    rw [eq]
    refine ⟨by simp [trial],?_⟩
    change ‖y‖+1 ≤ (R:ℝ)
    have d := norm_le_norm_sub_add y (embed x)
    rw [Chart.norm_embed] at d
    linarith [room x hx]
  · intro x hx y hy
    have fit : ‖x‖+1 ≤ (R:ℝ) := by linarith [room x hx]
    have move := EndpointDiscovery.lift_drift safe (lt_min_iff.mp bound).2.le fit
    have arc := step_arc safe fit
    let w := realStep m (step n T) x
    have e : dist w y ≤ η/2 := by
      refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
      have est := (safe.expansion arc).tail i o
      have fix : (trial s z η R o).correct x = x := by
        funext j; simp [Record.correct,trial]
      specialize hy i
      rw [Record.jet,fix] at hy
      simp only [trial,← Cell.coeff_poly] at hy
      rw [Real.dist_eq]
      unfold w
      simp only [ulp] at est
      rw [abs_le] at hy est ⊢
      constructor <;> linarith
    change dist x y ≤ 2^0*η
    rw [pow_zero,one_mul]
    exact (dist_triangle x w y).trans ((add_le_add move e).trans (by linarith))
  · intro x _ _; funext i; simp [Record.correct,trial]
  · intro x _; simp [trial]

def change {𝕜 : Type} [Ring 𝕜] (x : Coord → 𝕜) (s t : 𝕜) : Coord → 𝕜
  | .inl (.inr j) => x (.inl (.inr j)) + if j = (0,0) then s+s*t else t
  | i => x i

def surface (z : Z) (u : Plane) := change (embed z) u.1 u.2

theorem hol (z : Z) (u : Plane) : AnalyticAt ℂ (surface z) u := by
  apply analyticAt_pi_iff.mpr
  rintro ((i|j)|e)
  · exact analyticAt_const
  · simp only [surface,change]
    split
    · exact analyticAt_const.add (analyticAt_fst.add (analyticAt_fst.mul analyticAt_snd))
    · exact analyticAt_const.add analyticAt_snd
  · exact analyticAt_const

theorem real (z : Z) (s t : ℝ) : surface z (point s t) = embed (change z s t) := by
  funext i
  rcases i with (i|j)|e <;> simp [surface,point,change,apply_ite Complex.ofReal]

theorem zero (z : Z) : change z 0 0 = z := by
  funext i
  rcases i with (i|j)|e <;> simp [change]

theorem valid (hz : EndpointDomain.valid z) (s t : ℝ) :
    EndpointDomain.valid (change z s t) := by
  refine ⟨hz.1,?_⟩
  funext i
  rcases i with (⟨j,k⟩|⟨j,k⟩)|e
  · rfl
  · rfl
  · exact congrFun hz.2 (.inr e)

def velocity : Physical := .inr (0,0)

private theorem four {x y w u : Z} {r ε : ℝ}
    (hx : dist (change z r (r^2)) x ≤ 2^n*η)
    (hy : dist (change z r 0) y ≤ 2^n*η)
    (hw : dist (change z 0 (r^2)) w ≤ 2^n*η)
    (hu : dist (change z 0 0) u ≤ 2^n*η) (small : 4*(2^n*η) ≤ r^3*ε) :
    |r^3*((1:ℚ):ℝ) - ((x (.inl velocity)-y (.inl velocity)) -
      (w (.inl velocity)-u (.inl velocity)))| ≤ r^3*ε := by
  have e {s t : ℝ} {v : Z} (h : dist (change z s t) v ≤ 2^n*η) :=
    (dist_le_pi_dist (change z s t) v (.inl velocity)).trans h
  have a := e hx
  have b := e hy
  have c := e hw
  have d := e hu
  simp only [Real.dist_eq,velocity,change,ite_true,Rat.cast_one,abs_le] at a b c d ⊢
  constructor <;> linarith

/-- Any requested depth, arbitrarily high precision, both signs.
The same record and the same nonzero answer work on an interval. -/
theorem local_check {m : Body → ℚ} (mass : ∀ i, 0 < m i) (hz : EndpointDomain.valid z)
    (p n : ℕ) :
    ∃ (R r d ε η : ℚ) (o : ℕ) (large : 81 ≤ 81 + 4*(R:ℝ)) (δ : ℝ),
      0 < (η:ℝ) ∧ 0 < δ ∧ ∀ T : ℚ, |(T:ℝ)| < δ →
      Check (trial (scales n _ large) z η R o) m T (change z) (surface z) velocity r d ε 1 p := by
  obtain ⟨R,big⟩ := exists_rat_gt (‖z‖+3*n+4)
  have rp : 0 < (R:ℝ) := by linarith [norm_nonneg z,Nat.cast_nonneg (α := ℝ) n]
  let M := 81 + 4*(R:ℝ)
  have large : 81 ≤ M := by unfold M; linarith
  let s := scales n M large
  have unit : 1/(18*M) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hh : s.h ≤ 1 := by
    change (1/(18*M))^(n+1) ≤ 1
    exact pow_le_one₀ (by unfold M; positivity) unit
  have hb : 4*(R:ℝ) ≤ s.B 0 := by simp [s,scales,M]
  have small := (s.probe n le_rfl).radius
  obtain ⟨ρ,hρ,close⟩ := Metric.continuousAt_iff.mp (hol z 0).continuousAt
    (min (s.r n) 1) (by positivity)
  obtain ⟨D,hd,hD⟩ := exists_rat_btwn (by positivity : (0:ℝ) < ρ/4)
  let d := (D:ℝ)
  change 0 < d at hd
  have room (y : Plane) (hy : y ∈ closedBall 0 (4*d)) :
      dist (surface z y) (embed z) < min (s.r n) 1 := by
    have fix : surface z 0 = embed z := by
      simpa [show point 0 0 = 0 by simp [point],zero] using real z 0 0
    rw [← fix]
    exact close (by unfold d at hy; linarith [mem_closedBall.mp hy])
  let ε := 1/(2*2^p : ℝ)
  have ep : 0 < ε := by unfold ε; positivity
  let W := 2*(s.B n/d/d)/(2*d)
  obtain ⟨q,hq,tiny⟩ := exists_rat_btwn
    (show (0:ℝ) < min (min 1 d) (ε/(|W|+1)) by positivity)
  let r : ℝ := q
  have hr : 0 < r := hq
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show r < min 1 d from lt_of_lt_of_le tiny (min_le_left _ _))
  have cost : W*r ≤ ε := by
    have t : r*(|W|+1) < ε := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp tiny).2
    nlinarith [le_abs_self W]
  let η := min s.h (r^3*ε/4) / 2^n
  have sh := (s.probe n le_rfl).pos
  have he : 0 < η := by unfold η; positivity
  have e : 2^n*η = min s.h (r^3*ε/4) := mul_div_cancel₀ _ (by positivity)
  obtain ⟨width,hw,thin⟩ := exists_rat_btwn he
  have ew := (mul_le_mul_of_nonneg_left thin.le (by positivity : 0 ≤ (2:ℝ)^n)).trans e.le
  obtain ⟨o,δ,hδ,pass⟩ := accepts (s := s) mass rfl hh (by simp [s,scales]) hb big.le hw
    (ew.trans (min_le_left ..))
  refine ⟨R,q,D,1/(2*2^p),width,o,large,δ,hw,hδ,?_⟩
  push_cast
  refine fun T ht =>
    ⟨⟨pass T ht,hr,h₁.le,h₂.le,?_,fun u v _ _ => real z u v,?_,?_,?_⟩,fun u _ => hol z u⟩
  · intro y hy
    rw [zero]; exact (lt_min_iff.mp (room y hy)).1.le
  · intro u v hu hv
    have incl : point u v ∈ closedBall 0 (4*d) := by
      simp only [mem_closedBall_zero_iff,point,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs,
        max_le_iff]
      constructor <;> nlinarith
    have near := (lt_min_iff.mp (room _ incl)).2
    rw [real,dist_eq_norm,← Chart.embed_sub,Chart.norm_embed,← dist_eq_norm] at near
    refine ⟨?_,valid hz u v,by simp [trial]⟩
    simp only [trial,mem_closedBall,sub_self,mul_zero,zero_add]
    linarith
  · intro x y w u hx hy hw hu
    apply four (n := n) (η := (width:ℝ)) (z := z) hx hy hw hu
    linarith [ew.trans (min_le_right ..)]
  · change ε + W*r ≤ 1/2^p
    have eq : 1/(2:ℝ)^p = ε+ε := by unfold ε; ring
    rw [eq]; linarith

end ThreeBody.EndpointWitness
