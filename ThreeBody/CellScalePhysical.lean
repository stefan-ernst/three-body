module
public import ThreeBody.CellScaleZones
public import ThreeBody.PredictionIntrinsic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-153. A single quadratic cost and one launch margin for both
signs, all phases, all large horizons and every larger precision. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockLearn Metric Filter Topology Set

variable {μ h : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → Chart.CZ} {P : Five → Chart.CZ → Frame} {ρ R : ℝ} {k : ℕ}

private theorem small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, 1/(2:ℝ)^m ≤ c := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds hc)] with m hm
  simpa only [one_div_pow] using le_of_lt hm

/-- Apply compactness to the *physical* lift, not a phase inverse.
The input radius is in the twelve relative Cartesian coordinates. -/
private theorem launch (hol : ∀ t, AnalyticAt ℝ K t) (period : PeriodOne K)
    (apart : ∀ t, ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (K t 0) i) (absolute μ (K t 0) j))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ t y, ∀ l : ℝ, 0 < l → l ≤ 1 →
      ‖y-K t‖ ≤ (1/2^m)*l → ‖reference μ y-reference μ (K t)‖ ≤ c*l := by
  let good := fun (m : ℕ) (x : Relative) => ∀ y, ∀ l : ℝ, 0 < l → l ≤ 1 →
    ‖y-x‖ ≤ (1/2^m)*l → ‖reference μ y-reference μ x‖ ≤ c*l
  have uniform : ∀ᶠ m in atTop, ∀ t ∈ Icc (0:Five) 1, good m (K t) := by
    apply isCompact_Icc.induction_on (p := fun S => ∀ᶠ m in atTop, ∀ t ∈ S, good m (K t))
    · simp
    · intro _ _ sub g
      exact g.mono fun _ h t ht => h t (sub ht)
    · intro _ _ u v
      filter_upwards [u,v] with m hm hn
      exact fun t ht => ht.elim (hm t) (hn t)
    · intro t _
      have an : AnalyticAt ℝ (reference μ) (K t) := by
        have eq : (fun x => scaled 0 (reference μ (id x))) = reference μ := by
          funext x i; simp [scaled]
        rw [← eq]
        exact reference_analytic 0 analyticAt_id (apart t)
      obtain ⟨A,U,hU,lip⟩ := (an.contDiffAt (n := 1)).exists_lipschitzOnWith
      obtain ⟨δ,hδ,sub⟩ := nhds_basis_closedBall.mem_iff.mp hU
      refine ⟨{s | K s ∈ closedBall (K t) (δ/2)},
        mem_nhdsWithin_of_mem_nhds ((hol t).continuousAt.eventually
          (closedBall_mem_nhds _ (by positivity : 0 < δ/2))),?_⟩
      filter_upwards [small (by positivity : 0 < δ/2),
        small (by positivity : 0 < c/((A:ℝ)+1))] with m hδ' cost
      intro s hs y l hl low near
      have h : ‖K s-K t‖ ≤ δ/2 := mem_closedBall_iff_norm.mp hs
      have mem : y ∈ U := by
        apply sub
        rw [mem_closedBall_iff_norm]
        linarith [norm_sub_le_norm_sub_add_norm_sub y (K s) (K t),
          mul_le_of_le_one_right (by positivity : 0 ≤ 1/(2:ℝ)^m) low]
      have le : (A:ℝ)*(1/2^m) ≤ c := by
        linarith [(le_div_iff₀ (by positivity)).mp cost,
          show 0 < 1/(2:ℝ)^m by positivity]
      apply (lip.norm_sub_le mem (sub (mem_closedBall_iff_norm.mpr (by linarith)))).trans
      exact (mul_le_mul_of_nonneg_left near (by positivity)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right le hl.le)
  filter_upwards [uniform] with m hm
  intro t
  let u : Five := fun i => Int.fract (t i)
  have eq : u + (fun i => (⌊t i⌋:ℝ)) = t := funext fun i => Int.fract_add_floor _
  have same : K t = K u := (congrArg K eq.symm).trans (period u _)
  rw [same]
  exact hm u ⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩

def Ready (μ h : ℚ) (K : Five → Relative) (k m : ℕ) :=
  ∃ r ≥ 1/(2:ℝ)^m, ∀ n ≥ 20*m+10, ∀ t y, ‖y-K t‖ ≤ 1/2^(m+n) →
    let z := fun i => samples (masses μ) h i (reference μ y)
    ∀ s ≥ (n+1)^2, Tubular μ h k m n z ∧
      Disks (masses μ) h k m n s r z (range (angles μ k K))

theorem Control.ready (a : Control μ h K w J D P k ρ R) (hm : 0 < μ)
    (hol : ∀ t, AnalyticAt ℝ K t) (period : PeriodOne K)
    (apart : ∀ t, ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (K t 0) i) (absolute μ (K t 0) j))
    (image : PeriodicImage (angles μ k K))
    (inside : ∀ u ∈ range (angles μ k K), ‖u‖ ≤ 1/2) :
    ∀ᶠ m in atTop, Ready μ h K k m := by
  obtain ⟨B,hb,room,η,hη,restart⟩ := a.restart
  obtain ⟨r,b⟩ := patches a.atlas image hb room a.large a.bound
  have hr := b.pos
  obtain ⟨τ,hτ,close,cost⟩ := (show ∀ᶠ τ in 𝓝[>] (0:ℝ),
      0 < τ ∧ 2*τ ≤ r/4 ∧ (1+r⁻¹)*(2*τ) ≤ η from
    eventually_mem_nhdsWithin.and ((chooseSmall (f := fun x => 2*x)
      (by fun_prop) (by simp) (by positivity)).and
      (chooseSmall (f := fun x => (1+r⁻¹)*(2*x)) (by fun_prop) (by simp) hη))).exists
  obtain ⟨c,hc,track⟩ := a.track hm b hτ
  filter_upwards [small hr,small hτ,eventually_ge_atTop 2,launch hol period apart hc]
    with m rms slack big lift
  refine ⟨r,rms,?_⟩
  intro n hn t y hy z s hs
  have low : 1/(2:ℝ)^n ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have near := lift t y _ (by positivity) low
    (by rw [one_div,one_div,← mul_inv,← pow_add,← one_div]; exact hy)
  apply disks a.atlas b hb restart a.safe inside hτ close cost big slack (by nlinarith)
  exact fun i hi => track _ (by positivity) low t _ (balanced_ref hm y)
    (funext (graph_bias _ _)) near i (ticks hi)

def Result (μ h : ℚ) (k m n : ℕ) (q : Polynomial ℕ) (y : Relative) : Prop :=
  let flow := samples (masses μ) h
  let z := fun i => flow i (reference μ y)
  RealFlow (masses μ) h (reference μ y) n z flow ∧
  Tubular μ h k m n z ∧ Zones μ h k m n z ∧
  ∀ s ≥ (n+1)^2, Promise z flow n s k (q.eval (n+s)) (q.eval (n+s))

/-- TB-158. Reserve a quarter box for the torus itself. The cover of
required starts then puts the exact mesh inside the half box required
by the local variation and jet estimates. -/
theorem controlledMargin (hm : 0 < μ) (turn : Turns μ K w) (hol : ∀ t, AnalyticAt ℝ K t)
    (rank : ∀ t, Function.Injective (fderiv ℝ K t)) (period : PeriodOne K)
    (fibers : ∀ t u, K t = K u → ∃ j : Fin 5 → ℤ, u = t + fun i => (j i : ℝ))
    (geometry : StaticGeometry μ K) :
    ∃ k : ℕ, ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ m ≥ max d k, ∃ q : Polynomial ℕ,
      q.natDegree ≤ 2 ∧
      (∀ σ : ℚ, |σ| = 1 → ∃ J D P ρ R, Control μ (σ/2^d) K w J D P k ρ R) ∧
      ∀ n ≥ 20*m+10, ∀ t y, ‖y-K t‖ ≤ 1/2^(m+n) →
      ∀ σ : ℚ, |σ| = 1 → Result μ (σ/2^d) k m n q y ∧
        ∀ i ≤ 2^n, ‖scaled k (samples (masses μ) (σ/2^d) i (reference μ y))‖ ≤ 1/2 := by
  have apart (t : Five) : ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (K t 0) i) (absolute μ (K t 0) j) := by
    simpa using (turn t).apart 0 (mem_univ _)
  have image (k) := angles_periodic k hol apart rank period fibers
  obtain ⟨J,D,P,ρ,a,ground,cal,test⟩ := geometry.geometry turn (image 0)
  obtain ⟨k₀,bd⟩ := angles_bound (image 0)
  let k := k₀+2
  have quarter (t) : ‖reference μ (K t)‖ ≤ 2^k/4 := by
    unfold k
    rw [pow_add]
    linarith [bd t]
  have bound (t) : ‖reference μ (K t)‖ ≤ 2^k/2 := by linarith [quarter t,norm_nonneg (reference μ (K t))]
  have inside : ∀ u ∈ range (angles μ k K), ‖u‖ ≤ 1/4 := by
    rintro _ ⟨t,rfl⟩
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [angles,scaled,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^k),
      div_le_iff₀ (by positivity),← Real.norm_eq_abs]
    linarith [norm_le_pi_norm (reference μ (K t)) i,quarter t]
  have hk : 2 ≤ k := by unfold k; omega
  refine ⟨k,fun d₀ => ?_⟩
  obtain ⟨b,safe⟩ := Cell.depth (masses μ)
    (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
  obtain ⟨d,hd,mid⟩ := test (max b d₀)
  have ok (σ : ℚ) (unit : |σ| = 1) := safe d (by omega) σ unit.le
  have ctrl (σ : ℚ) (unit : |σ| = 1) : ∃ R, Control μ (σ/2^d) K w J D P k ρ R := by
    obtain ⟨R,_,step⟩ := exactStep a turn cal ground (by omega) (ok σ unit) bound (mid σ unit)
    exact ⟨R,a,turn,ground,cal,step,ok σ unit,by omega,bound⟩
  have sign (σ : ℚ) (unit : |σ| = 1) : ∀ᶠ m in atTop, Ready μ (σ/2^d) K k m := by
    obtain ⟨R,c⟩ := ctrl σ unit
    exact c.ready hm hol period apart (image k) (fun u hu => (inside u hu).trans (by norm_num))
  obtain ⟨m,large,pos,neg⟩ := ((eventually_ge_atTop (max d k)).and
    ((sign 1 (by simp)).and (sign (-1) (by simp)))).exists
  obtain ⟨q,dq,fit⟩ := promise m
  refine ⟨d,by omega,m,large,q,dq,fun σ u => ⟨J,D,P,ρ,ctrl σ u⟩,?_⟩
  intro n hn t y hy σ unit
  have good : Ready μ (σ/2^d) K k m := by
    rcases (abs_eq zero_le_one).mp unit with rfl|rfl
    · exact pos
    · exact neg
  obtain ⟨r,hr,all⟩ := good
  have both := all n hn t y hy
  have tube := (both _ le_rfl).1
  have km := (le_max_right d k).trans large
  refine ⟨⟨tube.solve hn (ok σ unit) (fun _ _ => rfl),tube,tube.zones km hn,
    fun s hs => fit hr km (ok σ unit) (both s hs).2⟩,?_⟩
  intro i hi
  let v := samples (masses μ) (σ/2^d) i (reference μ y)
  have chart := (both _ le_rfl).2
  obtain ⟨u,hu,dist⟩ := chart.cover (scaled k v)
    ⟨i,hi,v,by change ‖v-v‖ ≤ _; rw [sub_self,norm_zero]; exact (ulp_pos _).le,rfl⟩
  exact (norm_le_norm_sub_add _ u).trans (by linarith [chart.small,inside _ hu])

theorem physicalMargin (hm : 0 < μ) (turn : Turns μ K w) (hol : ∀ t, AnalyticAt ℝ K t)
    (rank : ∀ t, Function.Injective (fderiv ℝ K t)) (period : PeriodOne K)
    (fibers : ∀ t u, K t = K u → ∃ j : Fin 5 → ℤ, u = t + fun i => (j i : ℝ))
    (geometry : StaticGeometry μ K) :
    ∃ k : ℕ, ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ m ≥ max d k, ∃ q : Polynomial ℕ,
      q.natDegree ≤ 2 ∧ ∀ n ≥ 20*m+10, ∀ t y, ‖y-K t‖ ≤ 1/2^(m+n) →
      ∀ σ : ℚ, |σ| = 1 → Result μ (σ/2^d) k m n q y ∧
        ∀ i ≤ 2^n, ‖scaled k (samples (masses μ) (σ/2^d) i (reference μ y))‖ ≤ 1/2 := by
  obtain ⟨k,h⟩ := controlledMargin hm turn hol rank period fibers geometry
  refine ⟨k,fun d₀ => ?_⟩
  obtain ⟨d,hd,m,hm',q,dq,_,run⟩ := h d₀
  exact ⟨d,hd,m,hm',q,dq,run⟩

theorem physical (hm : 0 < μ) (turn : Turns μ K w) (hol : ∀ t, AnalyticAt ℝ K t)
    (rank : ∀ t, Function.Injective (fderiv ℝ K t)) (period : PeriodOne K)
    (fibers : ∀ t u, K t = K u → ∃ j : Fin 5 → ℤ, u = t + fun i => (j i : ℝ))
    (nr : Nonresonant w) (spin : 0 < moment (masses μ) (reference μ (K 0)) 2) :
    ∃ k : ℕ, ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ m ≥ max d k, ∃ q : Polynomial ℕ,
      q.natDegree ≤ 2 ∧ ∀ n ≥ 20*m+10, ∀ t y, ‖y-K t‖ ≤ 1/2^(m+n) →
      ∀ σ : ℚ, |σ| = 1 → Result μ (σ/2^d) k m n q y := by
  have image := angles_periodic (μ := μ) 0 hol (fun t => by
    simpa using (turn t).apart 0 (mem_univ _)) rank period fibers
  obtain ⟨k,h⟩ := physicalMargin hm turn hol rank period fibers (turn.static hm image period nr spin)
  refine ⟨k,fun d₀ => ?_⟩
  obtain ⟨d,hd,m,hm',q,dq,run⟩ := h d₀
  exact ⟨d,hd,m,hm',q,dq,fun n hn t y hy σ unit => (run n hn t y hy σ unit).1⟩

/-- Identify the nominal mesh with an ordinary solution in physical
time. Off-graph probes instead solve the full polynomial lift. -/
theorem Result.bounded_orbit {m n : ℕ} {q : Polynomial ℕ} {y : Relative}
    (a : Result μ h k m n q y) (mass : ∀ i, 0 < (masses μ i:ℝ))
    (step : h ≠ 0) (regular : Regular (reference μ y)) :
    ∃ x v : Path 3, Solves (fun i => (masses μ i:ℝ))
      {t | t/(h:ℝ) ∈ Icc (0:ℝ) (2^n)} x v ∧
      (∀ i : ℕ, i ≤ 2^n → graph (x (i*(h:ℝ))) (v (i*(h:ℝ))) =
        samples (masses μ) h i (reference μ y)) ∧
      (Cell.Safe (masses μ) h (2^k+1) →
       (∀ i ≤ 2^n, ‖samples (masses μ) h i (reference μ y)‖ ≤ 2^k) →
       ∀ t : ℝ, t/(h:ℝ) ∈ Icc (0:ℝ) (2^n) → ‖graph (x t) (v t)‖ ≤ 2^k+1) := by
  let z := reference μ y
  obtain ⟨w,mesh,dw⟩ := a.1.solve 0 (Nat.zero_le _) z
    (by rw [a.1.initial,sub_self,norm_zero]; exact (ulp_pos _).le)
  let N := (2:ℝ)^n
  have hn : 0 < N := by unfold N; positivity
  have hh : (h:ℝ) ≠ 0 := by exact_mod_cast step
  have cont : ContinuousOn w (Icc 0 N) :=
    fun s hs => (dw s hs).continuousAt.continuousWithinAt
  obtain ⟨M,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have onGraph (s : ℝ) (hs : s ∈ Icc 0 N) : liftState (w s) = w s ∧ Regular (w s) := by
    let u := fun t : ℝ => w (t*N)
    have deriv (t) (ht : t ∈ Icc (0:ℝ) 1) :
        ‖u t‖ ≤ M ∧ HasDerivAt u (vector (masses μ) ((2:ℚ)^n*h) (u t)) t := by
      have mem : t*N ∈ Icc 0 N :=
        ⟨mul_nonneg ht.1 hn.le,mul_le_of_le_one_left hn.le ht.2⟩
      refine ⟨bound _ mem,?_⟩
      simpa [vector,u,N,smul_smul] using!
        (dw _ mem).scomp t ((hasDerivAt_id' t).mul_const N)
    have init : u 0 = liftState z := by
      have eq : w 0 = z := by simpa [samples] using mesh 0 (Nat.zero_le _)
      rw [show u 0 = w 0 by simp [u],eq]
      rfl
    have mem : s/N ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 hn.le,(div_le_one hn).mpr hs.2⟩
    simpa only [u,div_mul_cancel₀ _ hn.ne'] using path_graph regular init deriv mem
  let f := fun t : ℝ => w (t/(h:ℝ))
  have rate (t) (ht : t/(h:ℝ) ∈ Icc 0 N) :
      HasDerivAt f (field (fun i => (masses μ i:ℝ)) (f t)) t := by
    simpa [vector,f,smul_smul,hh] using!
      (dw _ ht).scomp t ((hasDerivAt_id' t).div_const (h:ℝ))
  refine ⟨pos ∘ f,vel ∘ f,⟨mass,fun t ht => (onGraph _ ht).2,
    fun t ht i j => hasDerivAt_pi.mp (rate t ht) (.inl (.inl (i,j))),?_⟩,?_,?_⟩
  · intro t ht i j
    apply (hasDerivAt_pi.mp (rate t ht) (.inl (.inr (i,j)))).congr_deriv
    simp only [field,accel,Function.comp_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    split
    · rfl
    rename_i ne
    have eq : f t (.inr (edgeId i l)) = (separation (pos (f t) i) (pos (f t) l))⁻¹ :=
      (congrFun (onGraph _ ht).1.symm _).trans (reciprocal _ _ _ _ ne)
    rw [eq,inv_pow,div_eq_mul_inv]
  · intro i hi
    have mem : (i:ℝ) ∈ Icc 0 N := ⟨by positivity,by unfold N; exact_mod_cast hi⟩
    simpa only [Function.comp_apply,f,mul_div_cancel_right₀ _ hh] using!
      (onGraph _ mem).1.trans (mesh i hi)
  · intro safe small t ht
    let s := t/(h:ℝ)
    change ‖liftState (w s)‖ ≤ _
    rw [(onGraph s ht).1]
    let i := BlockMesh.idx (2^n) s
    have hi : i < 2^n := BlockMesh.index (by positivity) _
    have le : (i:ℝ)+1 ≤ N := by unfold N; exact_mod_cast hi
    have unit := BlockMesh.unit (N := 2^n) (s := s) (by simpa [s] using ht)
    have bound := unit_bound (w := fun u => w (i+u)) safe
      (by rw [add_zero,mesh i hi.le]; exact add_le_add_left (small i hi.le) 1)
      (fun u hu => by
        simpa using! (dw (i+u) ⟨by linarith [hu.1,Nat.cast_nonneg (α := ℝ) i],
          by linarith [hu.2]⟩).scomp u ((hasDerivAt_id' u).const_add (i:ℝ))) _ unit
    simpa [BlockMesh.frac,i] using bound

theorem Result.orbit {m n : ℕ} {q : Polynomial ℕ} {y : Relative}
    (a : Result μ h k m n q y) (mass : ∀ i, 0 < (masses μ i:ℝ))
    (step : h ≠ 0) (regular : Regular (reference μ y)) :
    ∃ x v : Path 3, Solves (fun i => (masses μ i:ℝ))
      {t | t/(h:ℝ) ∈ Icc (0:ℝ) (2^n)} x v ∧
      ∀ i : ℕ, i ≤ 2^n → graph (x (i*(h:ℝ))) (v (i*(h:ℝ))) =
        samples (masses μ) h i (reference μ y) := by
  obtain ⟨x,v,sol,hit,_⟩ := a.bounded_orbit mass step regular
  exact ⟨x,v,sol,hit⟩

/-- With `L = 2^n` cells and signed depth `d`, the duration is
`2^(B-b₀)`. The launch prefactor can be arbitrary but fixed. -/
theorem inverseMesh (hm : 0 < μ) (turn : Turns μ K w) (hol : ∀ t, AnalyticAt ℝ K t)
    (rank : ∀ t, Function.Injective (fderiv ℝ K t)) (period : PeriodOne K)
    (fibers : ∀ t u, K t = K u → ∃ j : Fin 5 → ℤ, u = t + fun i => (j i : ℝ))
    (nr : Nonresonant w) (spin : 0 < moment (masses μ) (reference μ (K 0)) 2) :
    ∃ k : ℕ, ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ m ≥ max d k, ∃ q : Polynomial ℕ,
      q.natDegree ≤ 2 ∧ ∀ C : ℝ, ∃ b₀ : ℕ, ∀ᶠ B : ℕ in atTop,
      ∀ t y, ‖y-K t‖ ≤ C/2^B → ∀ σ : ℚ, |σ| = 1 →
        Result μ (σ/2^d) k m (d+(B-b₀)) q y := by
  obtain ⟨k,all⟩ := physical hm turn hol rank period fibers nr spin
  refine ⟨k,fun d₀ => ?_⟩
  obtain ⟨d,hd,m,hm',q,dq,h⟩ := all d₀
  refine ⟨d,hd,m,hm',q,dq,fun C => ?_⟩
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  let b₀ := j+m+d
  refine ⟨b₀,?_⟩
  filter_upwards [eventually_ge_atTop (b₀+20*m+10)] with B hB
  intro t y near
  apply h _ (by omega) t y
  apply near.trans
  apply (div_le_div_of_nonneg_right hj.le (by positivity : 0 ≤ (2:ℝ)^B)).trans
  have eq : (2:ℝ)^B = 2^j * 2^(m+(d+(B-b₀))) := by
    rw [← pow_add]; congr 1; unfold b₀ at *; omega
  rw [eq]
  exact le_of_eq (by field_simp)

end ThreeBody.PredictionTarget.CellScale
