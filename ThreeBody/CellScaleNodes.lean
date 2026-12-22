module
public import ThreeBody.CellScaleComplex
public import ThreeBody.CellScaleLearner
public import ThreeBody.BoxSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-156. Choose one signed training setup and one complex graph
before interpolation. Every node is trained on the same mesh. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockCheck BlockLearn Metric Filter Set Topology
open BoxCheck (direction)

def width : ℝ := 2^129
def domain (B : ℕ) (z : Space) := closedBall (Chart.embed z) (width/2^B)
def step (d : ℕ) (rev : Bool) : ℚ := direction rev / 2^d
def plan (n d k : ℕ) (Q : Polynomial ℕ) (t : ℕ) :=
  Cell.setup n (t^4) d k (Q.eval (n+4*t^4))

def Prepared (μ : ℚ) (b B : ℕ) (z : Space) :=
  ∃ d ≤ b, ∃ k ≤ b, ∃ Q : Polynomial ℕ, Q.natDegree ≤ 2 ∧
  let n := d+(B-b)
  (∃ g : CLaunch → Chart.CZ, AnalyticOnNhd ℂ g (domain B z) ∧
    (∀ y ∈ closedBall z (width/2^B), g (Chart.embed y) =
      inputPoint k (reference μ (flatten.symm y))) ∧
    ∀ rev, Disk μ (step d rev) k n g (domain B z) (2^b)) ∧
  (∃ m, ∀ rev, Cell.Safe (masses μ) (step d rev) (2^k+1) ∧
    ∀ y ∈ closedBall z (1/2^B), Regular (reference μ (flatten.symm y)) ∧
      Result μ (step d rev) k m n Q (flatten.symm y) ∧
      ∀ i ≤ 2^n, ‖samples (masses μ) (step d rev) i (reference μ (flatten.symm y))‖ ≤ 2^k) ∧
  ∀ t y, ‖z - embed y‖ ≤ 1/2^B → ∀ rev p,
    let q := query μ y (direction rev) p
    (Uniform.inputSize B q+4)^2 ≤ t →
      (∀ i j, i ≠ j → 0 < q.square i j) ∧ Trained (plan n d k Q t) q t

variable {μ : ℚ} {K : Five → Relative} {w : Five}

private theorem flatten_dist (x : Relative) (y : Space) :
    ‖flatten.symm y - x‖ ≤ ‖flatten x - y‖ := by
  rw [norm_sub_rev (flatten.symm y)]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun b =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  simpa [flatten] using norm_le_pi_norm (flatten x - y) (index ((b,i),j))

private theorem resize {b B n : ℕ} {δ : ℝ} (eq : B = b+n)
    (big : 1+width ≤ δ*2^b) : 1/2^B + width/2^B ≤ δ/2^n := by
  rw [← add_div,eq,pow_add,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr big) (by positivity)

private theorem normalized {b B d k : ℕ} {r : ℝ} {g : CLaunch → Chart.CZ} {x : Relative}
    (lift : LaunchGerm μ k 0 x r g)
    (ok : ∀ rev, ∃ δ > (0:ℝ), δ ≤ r ∧ 1+width ≤ δ*2^(b-d) ∧
      Disk μ (step d rev) k (d+(B-b)) g
        (closedBall (Chart.embed (flatten x)) (δ/2^(d+(B-b)))) (2^b))
    (db : d ≤ b) (hb : b ≤ B) {z : Space} (near : ‖flatten x-z‖ ≤ 1/2^B) :
    AnalyticOnNhd ℂ g (domain B z) ∧
    (∀ y ∈ closedBall z (width/2^B), g (Chart.embed y) =
      inputPoint k (reference μ (flatten.symm y))) ∧
    ∀ rev, Disk μ (step d rev) k (d+(B-b)) g (domain B z) (2^b) := by
  have inc (rev) : ∃ δ ≤ r, 0 < δ ∧ domain B z ⊆
      closedBall (Chart.embed (flatten x)) (δ/2^(d+(B-b))) ∧
      Disk μ (step d rev) k (d+(B-b)) g (domain B z) (2^b) := by
    obtain ⟨δ,hδ,hr,big,disk⟩ := ok rev
    have sub : domain B z ⊆ closedBall (Chart.embed (flatten x)) (δ/2^(d+(B-b))) := by
      apply closedBall_subset_closedBall'
      rw [dist_eq_norm,← Chart.embed_sub,Chart.norm_embed,norm_sub_rev,add_comm]
      exact (add_le_add_left near _).trans (resize (by omega) big)
    exact ⟨δ,hr,hδ,sub,disk.mono sub le_rfl⟩
  obtain ⟨δ,hr,hδ,sub,_⟩ := inc false
  have fits := sub.trans (closedBall_subset_closedBall
    ((div_le_self hδ.le (one_le_pow₀ (by norm_num))).trans hr))
  refine ⟨lift.hol.mono fits,?_,fun rev => (inc rev).choose_spec.2.2.2⟩
  intro y hy
  apply lift.real
  have mem : Chart.embed y ∈ domain B z := by
    rwa [domain,mem_closedBall_iff_norm,← Chart.embed_sub,Chart.norm_embed,← mem_closedBall_iff_norm]
  simpa only [mem_closedBall_iff_norm,← Chart.embed_sub,Chart.norm_embed] using fits mem

theorem prepare_after (lower : ℕ) (hm : 0 < μ) (turn : Turns μ K w)
    (hol : ∀ t, AnalyticAt ℝ K t) (rank : ∀ t, Function.Injective (fderiv ℝ K t))
    (period : PeriodOne K)
    (fibers : ∀ t u, K t = K u → ∃ j : Fin 5 → ℤ, u = t + fun i => (j i : ℝ))
    (geometry : StaticGeometry μ K) (θ : Five) :
    ∃ b ≥ lower, ∀ᶠ B : ℕ in atTop, ∀ z : Space, ‖flatten (K θ)-z‖ ≤ 1/2^B →
      Prepared μ b B z := by
  obtain ⟨k,all⟩ := controlledMargin hm turn hol rank period fibers geometry
  obtain ⟨d,_,m,large,Q,deg,ctrl,run⟩ := all 0
  have dm := (le_max_left d k).trans large
  have km := (le_max_right d k).trans large
  obtain ⟨C,N,learn⟩ := training μ k d m dm km Q deg
  have ordinary : Regular (reference μ (K θ)) := by
    simpa only [zero_smul,add_zero] using! (turn θ).apart 0 (mem_univ _)
  obtain ⟨r,g,lift⟩ := launch_germ (x := K θ) (μ := μ) ordinary k 0
  have signs (rev) : |direction rev| = 1 := by cases rev <;> norm_num [direction]
  have safe (rev) : Cell.Safe (masses μ) (step d rev) (2^k+1) := by
    obtain ⟨_,_,_,_,_,a⟩ := ctrl _ (signs rev)
    exact a.safe
  have scales : ∀ᶠ s : ℕ in atTop, ∀ rev, ∃ δ > (0:ℝ), δ ≤ r ∧ 1+width ≤ δ*2^s ∧
      ∀ n, Disk μ (step d rev) k n g
        (closedBall (Chart.embed (flatten (K θ))) (δ/2^n)) (2^(s+d)) := by
    refine eventually_all.mpr fun rev => ?_
    obtain ⟨_,_,_,_,_,a⟩ := ctrl _ (signs rev)
    obtain ⟨δ,hδ,hr,E,_,ok⟩ := a.disk lift
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (max E ((1+width)/δ)) (by norm_num : (1:ℝ) < 2)
    filter_upwards [eventually_ge_atTop j] with s hs
    have big := hj.le.trans (pow_le_pow_right₀ (by norm_num) hs)
    refine ⟨δ,hδ,hr,?_,fun n => (ok n).mono (Subset.refl _) ?_⟩
    · rw [mul_comm,← div_le_iff₀ hδ]
      exact (le_max_right ..).trans big
    · exact ((le_max_left ..).trans big).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨s,sm,good⟩ := ((eventually_ge_atTop (m+1+lower)).and scales).exists
  let b := s+d
  refine ⟨b,by unfold b; omega,?_⟩
  obtain ⟨onset,clear⟩ := eventually_atTop.1 (clear_grid ordinary)
  have continuous : ContinuousAt (reference μ) (K θ) := by
    have eq : (fun x => scaled 0 (reference μ (id x))) = reference μ := by
      funext x i; simp [scaled]
    rw [← eq]
    exact (reference_analytic 0 analyticAt_id ordinary).continuousAt
  obtain ⟨δ,hδ,reg⟩ := nhds_basis_closedBall.mem_iff.mp (continuous.eventually ordinary.near)
  have shrink := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨M,small⟩ := eventually_atTop.1 (shrink.eventually (gt_mem_nhds hδ))
  filter_upwards [eventually_ge_atTop (b+N+20*m+10+onset+M)] with B big
  intro z near
  let n := d+(B-b)
  have hn : 20*m+10 ≤ n := by unfold n; omega
  have db : d ≤ b := by unfold b; omega
  have eq : s+n = B := by unfold n; unfold b at *; omega
  have tight : 1/(2:ℝ)^B + 1/2^B ≤ 1/2^(m+n) := by
    rw [← add_div,show (1:ℝ)+1=2 by norm_num]
    have le := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show m+n+1 ≤ B by omega)
    rw [pow_succ] at le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have nearby (y : Space) (hy : ‖z-y‖ ≤ 1/2^B) :
      ‖flatten (K θ)-y‖ ≤ 1/2^(m+n) :=
    (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ((add_le_add near hy).trans tight)
  have get (y : Space) (hy : ‖z-y‖ ≤ 1/2^B) (rev) :=
    run n hn θ _ ((flatten_dist _ _).trans (nearby y hy)) _ (signs rev)
  refine ⟨d,db,k,by unfold b; omega,Q,deg,⟨g,normalized lift ?_ db (by omega) near⟩,
    ⟨m,fun rev => ⟨safe rev,?_⟩⟩,?_⟩
  · rw [show b-d = s by unfold b; omega]
    intro rev
    obtain ⟨δ,hδ,hr,wide,disks⟩ := good rev
    exact ⟨δ,hδ,hr,wide,disks n⟩
  · intro y hy
    have close : ‖z-y‖ ≤ 1/2^B := by rw [norm_sub_rev]; exact mem_closedBall_iff_norm.mp hy
    have runY := (get y close rev).1
    have small' := small (m+n) (by unfold n; omega)
    rw [one_div_pow] at small'
    refine ⟨reg (mem_closedBall_iff_norm.mpr ((flatten_dist _ _).trans
      ((nearby y close).trans small'.le))),runY,?_⟩
    intro i hi
    have tube := runY.2.1
    have bd := (tube 0 (Nat.zero_le _) i hi).2 _ (mem_closedBall_self (by unfold rad; positivity))
    rw [longMap_real,Chart.norm_embed] at bd
    exact bd
  · intro t y hy rev p q prec
    obtain ⟨⟨real,tube,_,fit⟩,inside⟩ := get (embed y) hy rev
    have sign : q.σ = direction rev := by cases rev <;> norm_num [q,query,Query.σ,direction]
    have date : |q.T| ≤ (2:ℚ)^n/2^d := by
      rw [show q.T = direction rev from rfl,signs,show n = d+(B-b) from rfl,pow_add,
        mul_comm,mul_div_cancel_right₀ _ (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have init : graph q.input.p q.input.v = reference μ (flatten.symm (embed y)) :=
      congrArg₂ graph (cast_center μ y 0) (cast_center μ y 1)
    have apart : ∀ i j, i ≠ j → 0 < q.square i j := by
      exact (graph_transfer hm (by positivity) (clear (m+n) (by unfold n; omega))
        (mul_le_mul_of_nonneg_left (nearby (embed y) hy) (by norm_num)) (direction rev) p).1
    exact ⟨apart,(learn n (by unfold n; omega) B (by omega) q rfl apart date
      (by rw [sign]; exact safe rev) _ _ _ _ _ (by unfold rad; positivity)
      (by rw [init,sign]; exact real) (tube.localTubes dm km hn inside) fit).2 t prec⟩

theorem prepare (hm : 0 < μ) (turn : Turns μ K w)
    (hol : ∀ t, AnalyticAt ℝ K t) (rank : ∀ t, Function.Injective (fderiv ℝ K t))
    (period : PeriodOne K)
    (fibers : ∀ t u, K t = K u → ∃ j : Fin 5 → ℤ, u = t + fun i => (j i : ℝ))
    (geometry : StaticGeometry μ K) (θ : Five) :
    ∃ b : ℕ, ∀ᶠ B : ℕ in atTop, ∀ z : Space, ‖flatten (K θ)-z‖ ≤ 1/2^B →
      Prepared μ b B z := by
  obtain ⟨b,_,ready⟩ := prepare_after 0 hm turn hol rank period fibers geometry θ
  exact ⟨b,ready⟩

open MeasureTheory PlanetaryBlocks in
theorem uniform_fraction (Ready : ℕ → ℕ → Space → Prop) {S : Set Relative} (pos : 0 < volume S)
    (localCover : ∀ x ∈ S, ∃ b : ℕ, ∀ᶠ B : ℕ in atTop, ∀ z : Space,
      ‖flatten x-z‖ ≤ 1/2^B → Ready b B z) :
    ∃ (a : Anchor) (b : ℕ) (η : ℝ), 0 < η ∧ ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset (Address B), η * ((2:ℝ)^B)^12 ≤ G.card ∧
        ∀ i ∈ G, Ready b B (embed (point a B i)) := by
  obtain ⟨f,onto⟩ := exists_surjective_nat (Anchor × ℕ × ℕ)
  let classes := fun j => box (f j).1 ∩
    {x | ∀ B ≥ (f j).2.2, ∀ z, ‖x-z‖ ≤ 1/2^B → Ready (f j).2.1 B z}
  have cover : flatten '' S ⊆ ⋃ j, classes j := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨b,h⟩ := localCover x hx
    obtain ⟨N,ready⟩ := eventually_atTop.1 h
    obtain ⟨j,hj⟩ := onto (fun i => ⌊flatten x i⌋,b,N)
    refine mem_iUnion.mpr ⟨j,?_⟩
    unfold classes
    rw [hj]
    exact ⟨fun i _ => ⟨Int.floor_le _,Int.lt_floor_add_one _⟩,ready⟩
  obtain ⟨j,hj⟩ := budget (flatten_positive pos) classes cover
  let a := (f j).1
  have h := hj.trans_le (measure_mono inter_subset_right)
  have sub : classes j ⊆ box a := inter_subset_left
  have finite : volume (box a) ≠ ⊤ := by simp [box,cube,Real.volume_pi_Ico]
  refine ⟨a,(f j).2.1,volume.real (classes j),
    ENNReal.toReal_pos h.ne' (measure_ne_top_of_subset sub finite),?_⟩
  filter_upwards [eventually_ge_atTop (f j).2.2] with B hB
  have side : ((2^B : ℕ):ℝ) * (1/2^B) = 1 := by push_cast; field_simp
  have fits : classes j ⊆ cube (origin a) (((2^B : ℕ):ℝ) * (1/2^B)) := by rwa [side]
  obtain ⟨G,works,count⟩ := fraction (2^B) (by positivity) fits (Ready (f j).2.1 B)
    (fun _ hx => hx.2 B hB)
  rw [side,one_pow,mul_one] at count
  exact ⟨G,by simpa using count,fun i hi => by rw [embed_point]; exact works i hi⟩

open MeasureTheory in
theorem prepared_fraction {S : Set Relative} (pos : 0 < volume S)
    (localCover : ∀ x ∈ S, ∃ b : ℕ, ∀ᶠ B : ℕ in atTop, ∀ z : Space,
      ‖flatten x-z‖ ≤ 1/2^B → Prepared μ b B z) :
    ∃ (a : Anchor) (b : ℕ) (η : ℝ), 0 < η ∧ ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset (Address B), η * ((2:ℝ)^B)^12 ≤ G.card ∧
        ∀ i ∈ G, Prepared μ b B (embed (point a B i)) :=
  uniform_fraction (Prepared μ) pos localCover

end ThreeBody.PredictionTarget.CellScale
