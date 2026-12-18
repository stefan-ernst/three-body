import ThreeBody.ReturnColumns
import ThreeBody.ReturnNoPaths
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Review
open ThreeBody BlockArc BlockLearn BlockCheck ReturnCell Spatial.Clip Set Module Metric Filter
open scoped Topology

-- Only evaluation of a small real displacement is tested. The
-- increment inequality concerns one step and contains no iterate.
theorem local_input {M : Set Z} (S : M → M) (m : Body → ℚ) (h : ℚ) (k : ℕ)
    (inside : ∀ y : M, ‖scaled k y‖ ≤ 1/2)
    (r A : ℝ) (hr : 0 < r) (ha : 1 ≤ A)
    (charts : ∀ a : M, ∃ (K : M → Chart.CZ → Chart.CZ) (P : Z → M),
      P 0 = a ∧ ContinuousAt P 0 ∧
      (∀ y, AnalyticOnNhd ℂ (K y) (ball 0 r)) ∧
      (∀ y, ∀ u ∈ ball (0:Chart.CZ) r, ‖(2:ℂ)^k • K y u‖ + 1 ≤ 2^k) ∧
      (∀ y : M, let v := Chart.embed (scaled k y) - Chart.embed (scaled k a)
        ‖v‖ < r → K a v = Chart.embed (scaled k y)) ∧
      (∀ y, ∀ᶠ u in 𝓝 0, ∀ f : M → M, Continuous f → Function.Commute f S → f a = P u →
        K y (Chart.embed u) = Chart.embed (scaled k (f y))) ∧
      ∀ u ∈ ball (0:Chart.CZ) r, ∀ l : ℝ, 0 < l → 4*A*l ≤ 1 →
        ∃ W : M → Chart.CZ → ℝ, ∀ y e, ‖e‖ ≤ W y e ∧
          (‖e‖ ≤ l → l^2 * W y e ≤ A * ‖e‖) ∧
          (W y e ≤ l → let z := (2:ℂ)^k • K y u
            W (S y) (PredictionTarget.complexStep m h (z+e) -
              PredictionTarget.complexStep m h z) ≤ W y e + A*l^2)) :
    Local m h S k := by
  refine ⟨inside,r,A,hr,ha,fun a => ?_⟩
  obtain ⟨K,P,zero,cont,hol,cap,fix,test,w⟩ := charts a
  exact ⟨K,⟨hr,hol,cap,fix,P,zero,cont,test⟩,w⟩

-- Only forward orbit bounds on the undamped lift. In particular
-- surjectivity, differentiability of iterates and vanishing away
-- from the launch must not be required.
theorem fixed_geometry (q : Query) (σ : ℚ) (d k : ℕ) {M : Set Z} [CompactSpace M]
    (x : M) (start : x.val = graph q.input.p q.input.v) (S : M → M)
    (step : ∀ y : M, PredictionTarget.realStep q.m (σ/2^d) y = (S y).val)
    (safe : Cell.Safe q.m (σ/2^d) (2^k+1)) (loc : Local q.m (σ/2^d) S k)
    (L : ℝ) (hl : 1 ≤ L) (paths : ReturnGroup.Paths M L)
    {m : ℕ} (g : Z → Fin m → ℝ) (dg : ContDiff ℝ 1 g) (zero : g x = 0)
    (U : Z → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (cu : Continuous U)
    (law : ∀ z : Z, fderiv ℝ g z (field q.input.m z) = U z (g z))
    (rank : ∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range)
    (N : ℕ) (C b : ℝ) (hc : 1 ≤ C) (hb : 0 ≤ b)
    (growth : ∀ j i : ℕ, ∀ u : Z, fderiv ℝ g (S^[j] x) u = 0 →
      ‖fderiv ℝ (PredictionTarget.samples q.m (σ/2^d) i) (S^[j] x) u‖ ≤
        C*(1+i*(1/(2:ℝ)^d))^b * ‖u‖)
    (visits : ∀ n ≥ N, ∀ y : M, ∃ i ≤ 2^n,
      3*(C*(1+(2:ℝ)^(n+1)*(1/2^d))^b*L)*(n+2:ℝ)^2 * dist (S^[i] x) y ≤ 1) :
    Geometry q σ := by
  let B (n : ℕ) := C*(1+(2:ℝ)^(n+1)*(1/2^d))^b
  refine ⟨M,inferInstance,x,S,d,k,start,safe,⟨step,m,g,U,L,N,B,paths,hl,zero,dg,cu,
    law,rank,?_,?_,visits⟩,loc⟩
  · exact fun _ _ => one_le_mul_of_one_le_of_one_le hc
      (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hb)
  · intro n _ i hi j u ker
    apply (growth j i u ker).trans
    have c := zero_le_one.trans hc
    have cap : (i:ℝ) ≤ 2^(n+1) := by exact_mod_cast hi
    unfold B
    gcongr

-- The polynomial must precede the mesh index and all real ball
-- perturbations. The real flow must use the very same samples.
def CommonFit (q : Query) (σ : ℚ) : Prop :=
    ∃ d k N : ℕ, ∃ Q : Polynomial ℕ, Q.natDegree ≤ 2 ∧
      ∀ n ≥ N, ∀ s ≥ (n+1)^2, let f := PredictionTarget.samples q.m (σ/2^d)
        let z := fun j => f j (graph q.input.p q.input.v)
        PredictionTarget.RealFlow q.m (σ/2^d) (graph q.input.p q.input.v) n z f ∧
        ∀ j ≤ 2^n, ∃ P : Coord → Polynomial21,
          (∀ u, (P u).totalDegree ≤ Q.eval (n+s) ∧ ∀ e, |(P u).coeff e| ≤ 2^Q.eval (n+s)) ∧
          ∀ i, i+j ≤ 2^n → ∀ y, ‖y-z i‖ ≤ 1/2^s →
            ‖(fun u => MvPolynomial.eval (scaled k y) (P u)) - f j y‖ ≤ 1/2^(4*s)

theorem common_fit (q : Query) (σ : ℚ) (h : Geometry q σ) : CommonFit q σ :=
  h.common

-- The input and the arc use the unmodified launch, even for
-- nonzero center velocity. The same bits that are timed supply
-- all 18 entries inside the joint error bound.
def Inertial (H : Query → ℚ → Prop) : Prop :=
    ∃ e : Binary.Engine, ∀ (m : Body → ℚ) (x v : Points) (σ : ℚ),
      let q : Query := ⟨m,x,v,0,0⟩
      (∀ i, 0 < m i) → (∀ i j, i ≠ j → 0 < q.square i j) →
      H (center q) σ →
      ∃ Q : Polynomial ℕ, ∀ (T : ℚ) (p : ℕ), let u : Query := ⟨m,x,v,T,p⟩
        (if T < 0 then -1 else 1 : ℚ) = σ → ∃ c : Candidate,
          check (center u) c = some c.answer ∧
          Nonempty (Turing.TM2OutputsInTime e.machine (Binary.query.put u)
            (some (Binary.answers.put (restore u c.answer) ++ Binary.candidate.put c))
            (Q.eval (T.num.natAbs.size + T.den.size + 1 + p + 1))) ∧
          ∃ y w, Arc u.input y w T ∧
            (∀ z a, Arc u.input z a T → ∀ s ∈ uIcc 0 (T:ℝ), y s = z s ∧ w s = a s) ∧
            Real.sqrt (∑ i, (physical (y T) (w T) i - (restore u c.answer i:ℝ))^2) ≤
              1/2^p

theorem inertial_prediction : Inertial Geometry :=
  ReturnCell.predict

namespace VisitFree
open ReturnRows PredictionTarget

-- No orbit closure, coverage, derivative of a long map, or
-- assumed stability for perturbed trajectories. Test either
-- the two real rows or only sheet values and static chart data.
theorem local_choices (q : Query) (σ : ℚ) (hn : σ ≠ 0) (d k s m : ℕ) (hk : 1 ≤ k)
    (M : Set Z) (S : M → M) (start : graph q.input.p q.input.v ∈ M)
    (safe : Cell.Safe q.m (σ/2^d) (2^k+1))
    (step : ∀ y : M, realStep q.m (σ/2^d) y = (S y).val)
    (bd : ∀ y : M, ‖y.val‖ ≤ 2^k/2) (ne : ∀ y : M, ∀ e, y.val (.inr e) ≠ 0)
    (D : M → Box s m → Chart.CZ) (P : M → Chart.CZ → Box s m) (ρ : ℝ) (hp : 0 < ρ)
    (zero : ∀ y, D y 0 = Chart.embed y.val)
    (hol : ∀ y, AnalyticOnNhd ℂ (D y) (closedBall 0 (2*ρ)))
    (small : ∀ y x, ‖x‖ ≤ 2*ρ → ‖D y x - Chart.embed y.val‖ ≤ 1)
    (inv : ∀ y, AnalyticOnNhd ℂ (P y) (closedBall (Chart.embed y.val) (2*ρ)))
    (cap : ∀ y z, ‖z - Chart.embed y.val‖ ≤ 2*ρ → ‖P y z‖ ≤ 1)
    (left : ∀ y x, ‖x‖ ≤ ρ → P y (D y x) = x)
    (right : ∀ y z, ‖z - Chart.embed y.val‖ ≤ ρ → D y (P y z) = z)
    (layer : ∀ y z : M, ‖z.val - y.val‖ ≤ ρ → (P y (Chart.embed z.val)).2 = 0)
    (cal : ∀ y : M, ∀ᶠ z in 𝓝 y.val, (P y (Chart.embed z)).2.2 = Chart.embed (bias z))
    (test :
      (∀ y, ∃ (A : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) (B : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)),
        ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
        ∀ᶠ a : Fin s → ℝ in 𝓝 0,
          let f := P (S y) ∘ complexStep q.m (σ/2^d) ∘ D y
          f (Chart.embed a,0) = (A (Chart.embed a),0) ∧
          ∀ b : Fin m → ℝ, (fderiv ℂ f (Chart.embed a,0) (0,Chart.embed b,0)).2.1 =
            B (Chart.embed b)) ∨
      (∃ (G : M → (Fin s → ℝ) → Z) (read : (((Fin s → ℝ) → ℝ) × Vec 3) → Fin m → ℂ),
        ∀ y, ∀ᶠ a in 𝓝 0, D y (Chart.embed a,0) = Chart.embed (G y a) ∧
          DifferentiableAt ℝ (G y) a ∧ Regular (G y a) ∧ liftState (G y a) = G y a ∧
          realStep q.m (σ/2^d) (G y a) = G (S y) a ∧
          ∀ v : Z, (fderiv ℂ (P y) (Chart.embed (G y a)) (launchD (G y a) v)).2.1 =
            read (fun b => omega q.m (fderiv ℝ (G y) a b) v,
              fderiv ℝ (moment q.m) (G y a) v))) :
    Criterion q σ := by
  have c : Charts q.m (σ/2^d) S k D P ρ :=
    ⟨hp,step,bd,ne,zero,hol,small,inv,cap,left,right,layer,cal⟩
  rcases test with rows | ⟨G,read,law⟩
  · exact ⟨M,S,d,k,s,m,D,P,ρ,start,hk,safe,c,rows⟩
  apply Static.criterion
  refine ⟨M,S,d,k,s,m,D,P,ρ,G,start,hk,hn,safe,c,fun y => (law y).mono fun _ e => e.1,
    fun y => (law y).mono fun _ e => ⟨e.2.1,e.2.2.1,e.2.2.2.1⟩,?_,
    read,fun y => (law y).mono fun _ e => e.2.2.2.2.2⟩
  intro y
  filter_upwards [law y] with a e
  rw [Function.comp_apply,graphStep,Function.comp_apply,e.2.2.2.1,e.2.2.2.2.1]

theorem shared (q : Query) (σ : ℚ) (h : Criterion q σ) : CommonFit q σ :=
  h.patched.common

theorem binary : Inertial Criterion := ReturnRows.predict
theorem from_sheets : Inertial Static := ReturnRows.static_predict

end VisitFree

namespace RealInput
open ReturnRows PredictionTarget

-- Real germs only. No rank away from launch, common radius,
-- recurrence rate, uniform complex extension, or static readout.
theorem from_launch (q : Query) (σ : ℚ) (hn : σ ≠ 0) (d k : ℕ) (hk : 1 ≤ k)
    {M : Set Z} [CompactSpace M] (S : M → M) (x : M)
    (start : x.val = graph q.input.p q.input.v)
    (safe : Cell.Safe q.m (σ/2^d) (2^k+1))
    (dense : DenseRange (fun i : ℕ => S^[i] x))
    (bd : ∀ y : M, ‖y.val‖ ≤ 2^k/2) (reg : ∀ y : M, Regular y.val)
    (G : M → (Fin 8 → ℝ) → Z) (atZero : ∀ y : M, G y 0 = y.val)
    (hol : ∀ y, AnalyticAt ℝ (G y) 0)
    (physical : ∀ y, ∀ᶠ u in 𝓝 0, liftState (G y u) = G y u)
    (shift : ∀ y, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 y,
      ∃ a, ‖a‖ < ε ∧ ∀ᶠ u in 𝓝 0, G z u = G y (a+u))
    (move : ∀ y, ∀ᶠ u in 𝓝 0, realStep q.m (σ/2^d) (G y u) = G (S y) u)
    (rank : Function.Injective (fderiv ℝ (G x) 0)) (spin : moment q.m x.val 2 ≠ 0)
    (flat : ∀ᶠ a in 𝓝 0, moment q.m (G x a) = moment q.m x.val ∧
      ∀ u v, omega q.m (fderiv ℝ (G x) a u) (fderiv ℝ (G x) a v) = 0) :
    RealSheets q σ := by
  refine ⟨M,inferInstance,S,x,d,k,G,start,hk,hn,safe,dense,
    ⟨atZero,bd,reg,hol,physical,?_,?_⟩,rank,spin,flat⟩
  · intro y V hv
    obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp hv
    filter_upwards [shift y ε he] with z hz
    obtain ⟨a,ha,same⟩ := hz
    exact ⟨a,sub (mem_ball_zero_iff.mpr ha),same⟩
  · intro y
    filter_upwards [physical y,move y] with u fix step
    rw [Function.comp_apply,graphStep,Function.comp_apply,fix,step]

theorem shared (q : Query) (σ : ℚ) (pos : ∀ i, 0 < q.m i)
    (h : RealSheets q σ) : CommonFit q σ :=
  (h.static pos).criterion.patched.common

theorem binary : Inertial RealSheets := ReturnRows.real_predict

end RealInput

namespace OneDisk
open ReturnRows PredictionTarget

-- A compact forward enclosure suffices. No density, return sequence,
-- offset reader, second disk, or assertion about unbounded iterates.
theorem from_rules (q : Query) (σ : ℚ) (hn : σ ≠ 0) (d k : ℕ) (hk : 1 ≤ k)
    {M : Set Z} [CompactSpace M] (S : M → M) (x : M)
    (start : x.val = graph q.input.p q.input.v)
    (safe : Cell.Safe q.m (σ/2^d) (2^k+1))
    (bd : ∀ y : M, ‖y.val‖ ≤ 2^k/2) (reg : ∀ y : M, Regular y.val)
    (step : ∀ y : M, realStep q.m (σ/2^d) y.val = (S y).val)
    (U : Set M) (ho : IsOpen U) (hx : x ∈ U)
    (N : ℕ) (hit : ∀ y, ∃ i ≤ N, S^[i] y ∈ U)
    (g : (Fin 8 → ℝ) → Z) (r : ℝ) (hr : 0 < r) (zero : g 0 = x.val)
    (hol : ∀ u, ‖u‖ ≤ r → AnalyticAt ℝ g u)
    (graphEq : ∀ u, ‖u‖ ≤ r → liftState (g u) = g u)
    (inj : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → g u = g v → u = v)
    (image : ∀ y ∈ U, ∃ u, ‖u‖ < r ∧ g u = y.val)
    (rules : ∀ j : ℕ, 0 < j → j ≤ N+1 → ∃ B : Finset Branch,
      (∀ b ∈ B, ∀ u, ‖u-b.center‖ < b.radius → ‖u‖ ≤ r ∧ ‖u+b.shift‖ ≤ r ∧
        (realStep q.m (σ/2^d))^[j] (g u) = g (u+b.shift)) ∧
      ∀ y ∈ U, S^[j] y ∈ U → ∀ u, ‖u‖ < r → g u = y.val →
        ∃ b ∈ B, ‖u-b.center‖ < b.radius)
    (rank : Function.Injective (fderiv ℝ g 0)) (spin : moment q.m x.val 2 ≠ 0)
    (flat : ∀ᶠ a in 𝓝 0, moment q.m (g a) = moment q.m x.val ∧
      ∀ u v, omega q.m (fderiv ℝ g a u) (fderiv ℝ g a v) = 0) :
    FiniteRules q σ := by
  refine ⟨M,inferInstance,S,x,d,k,U,N,g,r,start,hk,hn,⟨safe,bd,reg,step⟩,
    ⟨ho,hx,hit,hr,zero,fun u hu => hol u (mem_closedBall_zero_iff.mp hu),
      fun u hu => graphEq u (mem_closedBall_zero_iff.mp hu),
      fun _ hu _ hv => inj _ _ (mem_closedBall_zero_iff.mp hu) (mem_closedBall_zero_iff.mp hv),
      ?_,?_⟩,rank,spin,flat⟩
  · intro y hy
    obtain ⟨u,hu,e⟩ := image y hy
    exact ⟨u,mem_ball_zero_iff.mpr hu,e⟩
  intro j hj le
  obtain ⟨B,law,cover⟩ := rules j hj le
  refine ⟨B,?_,?_⟩
  · intro b hb u hu
    obtain ⟨l,r,e⟩ := law b hb u (mem_ball_iff_norm.mp hu)
    exact ⟨mem_closedBall_zero_iff.mpr l,mem_closedBall_zero_iff.mpr r,e⟩
  intro y hy hz u hu e
  obtain ⟨b,hb,inside⟩ := cover y hy hz u (mem_ball_zero_iff.mp hu) e
  exact ⟨b,hb,mem_ball_iff_norm.mpr inside⟩

theorem necessary (q : Query) (σ : ℚ) (h : RealSheets q σ) : FiniteRules q σ :=
  finite_iff.mpr h

theorem visits (q : Query) (σ : ℚ) : Single q σ ↔ RealSheets q σ := single_iff

theorem shared (q : Query) (σ : ℚ) (pos : ∀ i, 0 < q.m i)
    (h : FiniteRules q σ) : CommonFit q σ :=
  RealInput.shared q σ pos (finite_iff.mp h)

theorem binary : Inertial FiniteRules := ReturnRows.finite_predict

end OneDisk

namespace VariationInput
open ReturnRows PredictionTarget

-- All matrices are evaluated at parameter zero of the same chart.
-- Even countability is tested only on limits, not the step derivatives
-- at other points of the chart.
def Cluster {M : Set Z} (S : M → M) (x : M) (K : Five → M) (Q : Z → Five)
    (y : M) (A : Five →L[ℝ] Five) : Prop :=
  ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun j => S^[n j] x) atTop (𝓝 y) ∧
    Tendsto (fun j => fderiv ℝ (fun u => Q (S^[n j] (K u)).val) 0) atTop (𝓝 A)

theorem from_transport (q : Query) (σ : ℚ) (hn : σ ≠ 0) (d k : ℕ) (hk : 1 ≤ k)
    {M : Set Z} [CompactSpace M] (S : M → M) (x : M)
    (start : x.val = graph q.input.p q.input.v)
    (safe : Cell.Safe q.m (σ/2^d) (2^k+1))
    (bd : ∀ y : M, ‖y.val‖ ≤ 2^k/2) (reg : ∀ y : M, Regular y.val)
    (step : ∀ y : M, realStep q.m (σ/2^d) y.val = (S y).val)
    (spin : moment q.m x.val 2 ≠ 0)
    (K : Five → M) (Q : Z → Five) (zero : K 0 = x)
    (hol : AnalyticAt ℝ (fun u => (K u).val) 0) (read : AnalyticAt ℝ Q x.val)
    (left : ∀ᶠ u in 𝓝 0, Q (K u).val = u) (right : ∀ᶠ y : M in 𝓝 x, K (Q y.val) = y)
    (D : Set (Five →L[ℝ] Five)) (count : D.Countable)
    (thin : ∀ᶠ y in 𝓝 x, ∀ A, Cluster S x K Q y A → A ∈ D)
    (L : ℝ) (hl : 1 ≤ L) (paths : ReturnGroup.Paths M L)
    {m : ℕ} (g : Z → Fin m → ℝ) (dg : ContDiff ℝ 1 g) (fixed : g x = 0)
    (U : Z → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (cu : Continuous U)
    (law : ∀ z : Z, fderiv ℝ g z (field q.input.m z) = U z (g z))
    (rank : ∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range)
    (C : ℝ) (hc : 1 ≤ C)
    (test :
      (DenseRange (fun i : ℕ => S^[i] x) ∧
        ∀ i j : ℕ, ∀ v : Z, fderiv ℝ g (S^[j] x) v = 0 →
          ‖fderiv ℝ (samples q.m (σ/2^d) i) (S^[j] x) v‖ ≤ C * ‖v‖) ∨
      (∃ (N : ℕ) (b : ℝ), 0 ≤ b ∧
        (∀ i j : ℕ, ∀ v : Z, fderiv ℝ g (S^[j] x) v = 0 →
          ‖fderiv ℝ (samples q.m (σ/2^d) i) (S^[j] x) v‖ ≤ C*(1+i*(1/(2:ℝ)^d))^b * ‖v‖) ∧
        (∀ n ≥ N, ∀ y : M, ∃ i ≤ 2^n,
          3*(C*(1+(2:ℝ)^(n+1)*(1/2^d))^b*L)*(n+2:ℝ)^2 * dist (S^[i] x) y ≤ 1) ∧
        ∀ᶠ y in 𝓝 x, ∃ A, Cluster S x K Q y A ∧ Function.Surjective A)) :
    Variations q σ := by
  refine ⟨M,inferInstance,S,x,d,k,K,Q,start,hk,hn,⟨safe,bd,reg,step⟩,spin,
    ⟨zero,hol,read,left,right⟩,?_⟩
  rcases test with ⟨dense,growth⟩ | ⟨N,b,hb,growth,visits,existsLimit⟩
  · exact Or.inr ⟨⟨dense,m,g,U,L,C,paths,hl,hc,fixed,dg,cu,law,rank,growth⟩,D,count,thin⟩
  let B (n : ℕ) := C*(1+(2:ℝ)^(n+1)*(1/2^d))^b
  refine Or.inl ⟨⟨step,m,g,U,L,N,B,paths,hl,fixed,dg,cu,law,rank,?_,?_,visits⟩,
    D,count,thin.and existsLimit⟩
  · exact fun _ _ => one_le_mul_of_one_le_of_one_le hc
      (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hb)
  intro n _ i hi j v ker
  apply (growth i j v ker).trans
  have c := zero_le_one.trans hc
  have cap : (i:ℝ) ≤ 2^(n+1) := by exact_mod_cast hi
  unfold B
  gcongr

theorem rules (q : Query) (σ : ℚ) (pos : ∀ i, 0 < q.m i)
    (h : Variations q σ) : FiniteRules q σ := h.finite pos

theorem shared (q : Query) (σ : ℚ) (pos : ∀ i, 0 < q.m i)
    (h : Variations q σ) : CommonFit q σ :=
  RealInput.shared q σ pos (h.real pos)

theorem binary : Inertial Variations := ReturnRows.variations_predict

end VariationInput

namespace StateInput
open ReturnRows PredictionTarget

-- Observe displacements of actual mesh states. No chart, inverse,
-- return matrix, derivative of the interpolant or visit rate for
-- the rays is part of the input.
def Along {M : Set Z} (S : M → M) (x : M) (P : Z →L[ℝ] Five)
    (i : ℕ → ℕ) (u : Five) : Prop :=
  Tendsto (fun n => S^[i n] x) atTop (𝓝 x) ∧
  Tendsto (fun n => (2:ℝ)^n • P ((S^[i n] x).val - x.val)) atTop (𝓝 u)

theorem from_transport (q : Query) (σ : ℚ) (hn : σ ≠ 0) (d k : ℕ) (hk : 1 ≤ k)
    {M : Set Z} [CompactSpace M] (S : M → M) (x : M)
    (start : x.val = graph q.input.p q.input.v)
    (safe : Cell.Safe q.m (σ/2^d) (2^k+1))
    (bd : ∀ y : M, ‖y.val‖ ≤ 2^k/2) (reg : ∀ y : M, Regular y.val)
    (step : ∀ y : M, realStep q.m (σ/2^d) y.val = (S y).val)
    (spin : moment q.m x.val 2 ≠ 0)
    (P : Z →L[ℝ] Five) (D : Five → Five) (hol : AnalyticAt ℝ D 0)
    (double : ∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y →
      D (P ((S^[i+i] x).val - x.val)) = P (y.val - x.val))
    (pairs : ∀ u v : Five, ∃ i j, Along S x P i u ∧ Along S x P j v ∧
      Along S x P (fun n => i n + j n) (u+v) ∧ Along S x P (fun n => i n + i n) (u+u))
    (L : ℝ) (hl : 1 ≤ L) (paths : ReturnGroup.Paths M L)
    {m : ℕ} (g : Z → Fin m → ℝ) (dg : ContDiff ℝ 1 g) (fixed : g x = 0)
    (U : Z → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (cu : Continuous U)
    (law : ∀ z : Z, fderiv ℝ g z (field q.input.m z) = U z (g z))
    (rank : ∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range)
    (cut : (AnalyticAt ℝ g x.val ∧ (∀ v, P v = 0 → fderiv ℝ g x.val v = 0 → v = 0)) ∨
      ∃ (a : ℕ) (c : Z → Fin a → ℝ), AnalyticAt ℝ c x.val ∧
        (∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y → c y.val = 0) ∧
        (∀ v, P v = 0 → fderiv ℝ c x.val v = 0 → v = 0))
    (C : ℝ) (hc : 1 ≤ C)
    (test :
      (DenseRange (fun i : ℕ => S^[i] x) ∧
        ∀ i j : ℕ, ∀ v : Z, fderiv ℝ g (S^[j] x) v = 0 →
          ‖fderiv ℝ (samples q.m (σ/2^d) i) (S^[j] x) v‖ ≤ C * ‖v‖) ∨
      (∃ (N : ℕ) (b : ℝ), 0 ≤ b ∧
        (∀ i j : ℕ, ∀ v : Z, fderiv ℝ g (S^[j] x) v = 0 →
          ‖fderiv ℝ (samples q.m (σ/2^d) i) (S^[j] x) v‖ ≤ C*(1+i*(1/(2:ℝ)^d))^b * ‖v‖) ∧
        ∀ n ≥ N, ∀ y : M, ∃ i ≤ 2^n,
          3*(C*(1+(2:ℝ)^(n+1)*(1/2^d))^b*L)*(n+2:ℝ)^2 * dist (S^[i] x) y ≤ 1)) :
    StateReturns q σ := by
  have mesh : Mesh q.m (σ/2^d) S k := ⟨safe,bd,reg,step⟩
  have eq : Cut S x P := cut.elim
    (fun h => mesh.cut (dg.differentiable (by norm_num)) h.1 fixed cu law h.2) id
  refine ⟨M,inferInstance,S,x,d,k,start,hk,hn,mesh,spin,?_,P,D,eq,⟨hol,double⟩,pairs⟩
  rcases test with ⟨dense,growth⟩ | ⟨N,b,hb,growth,visits⟩
  · exact Or.inr ⟨dense,m,g,U,L,C,paths,hl,hc,fixed,dg,cu,law,rank,growth⟩
  let B (n : ℕ) := C*(1+(2:ℝ)^(n+1)*(1/2^d))^b
  refine Or.inl ⟨step,m,g,U,L,N,B,paths,hl,fixed,dg,cu,law,rank,?_,?_,visits⟩
  · exact fun _ _ => one_le_mul_of_one_le_of_one_le hc
      (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hb)
  intro n _ i hi j v ker
  apply (growth i j v ker).trans
  have c := zero_le_one.trans hc
  have cap : (i:ℝ) ≤ 2^(n+1) := by exact_mod_cast hi
  unfold B
  gcongr

theorem equivalent (q : Query) (σ : ℚ) : StateReturns q σ ↔ Variations q σ := states_iff

theorem rules (q : Query) (σ : ℚ) (pos : ∀ i, 0 < q.m i)
    (h : StateReturns q σ) : FiniteRules q σ := h.finite pos

theorem shared (q : Query) (σ : ℚ) (pos : ∀ i, 0 < q.m i)
    (h : StateReturns q σ) : CommonFit q σ :=
  VariationInput.shared q σ pos (states_iff.mp h)

theorem binary : Inertial StateReturns := ReturnRows.states_predict

end StateInput

namespace RowInput
open ReturnRows PredictionTarget

-- One signed cell at actual visits, qualitative density and a rank
-- hit. No long transport bound, filling rate or return interpolation.
theorem from_visits (q : Query) (σ : ℚ) (hn : σ ≠ 0) (d k : ℕ) (hk : 1 ≤ k)
    {M : Set Z} [CompactSpace M] (S : M → M) (x : M)
    (start : x.val = graph q.input.p q.input.v)
    (safe : Cell.Safe q.m (σ/2^d) (2^k+1))
    (bd : ∀ y : M, ‖y.val‖ ≤ 2^k/2) (reg : ∀ y : M, Regular y.val)
    (step : ∀ y : M, realStep q.m (σ/2^d) y.val = (S y).val)
    (spin : moment q.m x.val 2 ≠ 0)
    (dense : DenseRange (fun i : ℕ => S^[i] x))
    (L : ℝ) (hl : 1 ≤ L) (paths : ReturnGroup.Paths M L)
    {m : ℕ} (g : Z → Fin m → ℝ) (dg : ContDiff ℝ 1 g) (fixed : g x = 0)
    (U : Z → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (cu : Continuous U)
    (law : ∀ z : Z, fderiv ℝ g z (field q.input.m z) = U z (g z))
    (rank : ∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range)
    (hg : AnalyticAt ℝ g x.val) (A : Z → Z →L[ℝ] Five)
    (cont : Continuous (fun y : M => A y.val)) (hol : AnalyticAt ℝ A x.val)
    (closed : ∀ᶠ z in 𝓝 x.val, ∀ u v, fderiv ℝ A z u v = fderiv ℝ A z v u)
    (carry : ∀ i : ℕ, ∀ v : Z, fderiv ℝ g (S^[i] x) v = 0 →
      A (S (S^[i] x)) (fderiv ℝ (realStep q.m (σ/2^d)) (S^[i] x) v) = A (S^[i] x) v)
    (span : Submodule.span ℝ {u : Five | ∃ (γ : ℝ → M) (v : Z),
      HasDerivAt (fun t => (γ t).val) v 0 ∧ A (γ 0) v = u} = ⊤)
    (joint : ∀ v, A x v = 0 → fderiv ℝ g x v = 0 → v = 0)
    (reach : ∀ y : M, ∃ i : ℕ, ∀ v, A (S^[i] y) v = 0 → fderiv ℝ g (S^[i] y) v = 0 → v = 0) :
    RowReturns q σ ∧ StateTest S x ∧ (∀ y : M, DenseRange (fun i : ℕ => S^[i] y)) := by
  have mesh : Mesh q.m (σ/2^d) S k := ⟨safe,bd,reg,step⟩
  have rows : OrbitRows q.m (σ/2^d) S x A g :=
    ⟨dense,cont,dg,fixed,⟨U,cu,law⟩,rank,carry⟩
  have a := rows.coframe mesh hg hol closed span hl paths joint reach
  exact ⟨⟨M,inferInstance,S,x,d,k,A,start,hk,hn,mesh,spin,a⟩,
    a.stateTest mesh,(rows.reach_iff mesh paths joint).mp reach⟩

-- Under either previous transport alternative the rows away from
-- launch need only act correctly on velocities of carrier curves.
theorem from_transport (q : Query) (σ : ℚ) (hn : σ ≠ 0) (d k : ℕ) (hk : 1 ≤ k)
    {M : Set Z} [CompactSpace M] (S : M → M) (x : M)
    (start : x.val = graph q.input.p q.input.v) (mesh : Mesh q.m (σ/2^d) S k)
    (spin : moment q.m x.val 2 ≠ 0)
    (transport : Constrained q.m (σ/2^d) S x ∨ BoundedKernel q.m (σ/2^d) S x)
    (A : Z → Z →L[ℝ] Five) (hol : AnalyticAt ℝ A x.val)
    (closed : ∀ᶠ z in 𝓝 x.val, ∀ u v, fderiv ℝ A z u v = fderiv ℝ A z v u)
    (carry : ∀ (γ : ℝ → M) (t : ℝ) (v : Z), t ∈ Icc 0 1 →
      HasDerivWithinAt (fun s => (γ s).val) v (Icc 0 1) t →
      A (S (γ t)) (fderiv ℝ (realStep q.m (σ/2^d)) (γ t) v) = A (γ t) v)
    (span : RowSpan M A) (cut : Cut S x (A x)) : RowReturns q σ := by
  refine ⟨M,inferInstance,S,x,d,k,A,start,hk,hn,mesh,spin,hol,closed,cut,span,?_,Or.inl transport⟩
  rintro _ v ⟨γ,t,ht,rfl,dv⟩
  exact carry γ t v ht dv

theorem rules (q : Query) (σ : ℚ) (pos : ∀ i, 0 < q.m i)
    (h : RowReturns q σ) : FiniteRules q σ := h.finite pos

theorem shared (q : Query) (σ : ℚ) (pos : ∀ i, 0 < q.m i)
    (h : RowReturns q σ) : CommonFit q σ := RealInput.shared q σ pos (h.real pos)

theorem binary : Inertial RowReturns := ReturnRows.rows_predict

end RowInput

namespace ShiftInput
open ReturnRows PredictionTarget

-- A separate limit for each fixed nearby visit. No simultaneous
-- moving-base limit or finite-scale doubling identity is given.
def Pointwise {M : Set Z} (S : M → M) (x : M) : Prop :=
  ∃ (P : Z →L[ℝ] Five) (B : Five → Five →L[ℝ] Five) (i : Five → ℕ → ℕ),
    Cut S x P ∧ AnalyticAt ℝ B 0 ∧ B 0 = 1 ∧
    (∀ u, Tendsto (fun n => S^[i u n] x) atTop (𝓝 x)) ∧
    ∀ᶠ y in 𝓝 x, ∀ j : ℕ, S^[j] x = y → ∀ u, Tendsto
      (fun n => (2:ℝ)^n • (P ((S^[i u n] y).val - x.val) - P (y.val - x.val)))
      atTop (𝓝 (B (P (y.val - x.val)) u))

variable (q : Query) (σ : ℚ) (hn : σ ≠ 0) (d k : ℕ) (hk : 1 ≤ k)
  {M : Set Z} [CompactSpace M] (S : M → M) (x : M)
  (start : x.val = graph q.input.p q.input.v) (mesh : Mesh q.m (σ/2^d) S k)
  (spin : moment q.m x.val 2 ≠ 0)

theorem equivalent (R : ReturnGroup.Rotation S x) (L : ℝ) (hl : 1 ≤ L)
    (paths : ReturnGroup.Paths M L) (m : Mesh q.m (σ/2^d) S k) :
    Pointwise S x ↔ StateTest S x := by
  rw [← shiftTest_iff m R paths hl]
  constructor
  · rintro ⟨P,B,i,h⟩
    exact ⟨P,B,i,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  rintro ⟨P,B,i,a⟩
  exact ⟨P,B,i,a.cut,a.hol,a.base,a.small,a.shifts⟩

include hn hk start mesh spin

theorem from_limits (transport : Constrained q.m (σ/2^d) S x ∨ BoundedKernel q.m (σ/2^d) S x)
    (limits : Pointwise S x) : ShiftReturns q σ := by
  obtain ⟨P,B,i,cut,hol,base,small,inc⟩ := limits
  have t : ShiftTest S x P B i := ⟨cut,hol,base,small,inc⟩
  exact ⟨M,inferInstance,S,x,d,k,start,hk,hn,mesh,spin,t.geometry mesh transport⟩

-- Neither route has a symmetry assumption on the given readings.
theorem from_visits (dense : DenseRange (fun i : ℕ => S^[i] x))
    (L : ℝ) (hl : 1 ≤ L) (paths : ReturnGroup.Paths M L)
    {m : ℕ} (g : Z → Fin m → ℝ) (dg : ContDiff ℝ 1 g) (fixed : g x = 0)
    (U : Z → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (cu : Continuous U)
    (law : ∀ z : Z, fderiv ℝ g z (field q.input.m z) = U z (g z))
    (rank : ∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range)
    (hg : AnalyticAt ℝ g x.val) (A : Z → Z →L[ℝ] Five)
    (cont : Continuous (fun y : M => A y.val)) (hol : AnalyticAt ℝ A x.val)
    (carry : ∀ i : ℕ, ∀ v : Z, fderiv ℝ g (S^[i] x) v = 0 →
      A (S (S^[i] x)) (fderiv ℝ (realStep q.m (σ/2^d)) (S^[i] x) v) = A (S^[i] x) v)
    (span : Submodule.span ℝ {u : Five | ∃ (γ : ℝ → M) (v : Z),
      HasDerivAt (fun t => (γ t).val) v 0 ∧ A (γ 0) v = u} = ⊤)
    (joint : ∀ v, A x v = 0 → fderiv ℝ g x v = 0 → v = 0)
    (reach : ∀ y : M, ∃ i : ℕ, ∀ v, A (S^[i] y) v = 0 → fderiv ℝ g (S^[i] y) v = 0 → v = 0) :
    ShiftReturns q σ ∧ Pointwise S x := by
  have rows : OrbitRows q.m (σ/2^d) S x A g := ⟨dense,cont,dg,fixed,⟨U,cu,law⟩,rank,carry⟩
  have h := (rows.readings mesh hg hol span hl paths joint reach).shifts mesh
  obtain ⟨P,B,i,t⟩ := h.2.2
  exact ⟨⟨M,inferInstance,S,x,d,k,start,hk,hn,mesh,spin,h⟩,
    P,B,i,t.cut,t.hol,t.base,t.small,t.shifts⟩

theorem from_transport (transport : Constrained q.m (σ/2^d) S x ∨ BoundedKernel q.m (σ/2^d) S x)
    (A : Z → Z →L[ℝ] Five) (hol : AnalyticAt ℝ A x.val)
    (carry : ∀ (γ : ℝ → M) (t : ℝ) (v : Z), t ∈ Icc 0 1 →
      HasDerivWithinAt (fun s => (γ s).val) v (Icc 0 1) t →
      A (S (γ t)) (fderiv ℝ (realStep q.m (σ/2^d)) (γ t) v) = A (γ t) v)
    (span : RowSpan M A) (cut : Cut S x (A x)) : ShiftReturns q σ := by
  have a : Readings q.m (σ/2^d) S x A := by
    refine ⟨hol,cut,span,?_,Or.inl transport⟩
    rintro _ v ⟨γ,t,ht,rfl,dv⟩
    exact carry γ t v ht dv
  exact ⟨M,inferInstance,S,x,d,k,start,hk,hn,mesh,spin,a.shifts mesh⟩

omit hn hk start mesh spin

theorem rules (pos : ∀ i, 0 < q.m i) (h : ShiftReturns q σ) : FiniteRules q σ :=
  h.finite pos

theorem shared (pos : ∀ i, 0 < q.m i) (h : ShiftReturns q σ) : CommonFit q σ :=
  RealInput.shared q σ pos (h.real pos)

theorem binary : Inertial ShiftReturns := ReturnRows.shifts_predict

end ShiftInput

namespace WindowInput
open ReturnRows PredictionTarget

-- Only finitely many launch visits enter each interpolation test.
-- The functions need not be coherent as the prefix grows.
def Test {M : Set Z} (S : M → M) (x : M) (P : Z →L[ℝ] Five) : Prop :=
  ∃ (V : Set M) (C : ℝ), V ∈ 𝓝 x ∧ 0 ≤ C ∧ ∀ l j : ℕ,
    ∃ f : (Fin 5 → ℂ) → Coord → ℂ,
      AnalyticOnNhd ℂ f (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ C) ∧
      ∀ i ≤ l, S^[i] x ∈ V →
        dist (fun b => (f (fun a => (P ((S^[i] x).val - x.val) a : ℂ)) b).re)
          (S^[j] (S^[i] x)).val ≤ 1/(l+1:ℝ)

def Axes {M : Set Z} (S : M → M) (x : M) (P : Z →L[ℝ] Five) : Prop :=
  ∀ b : Fin 5, ∃ (i : ℕ → ℕ) (s : ℕ → ℝ), (∀ n, 0 ≤ s n) ∧
    Tendsto (fun n => S^[i n] x) atTop (𝓝 x) ∧
    Tendsto (fun n => s n • P ((S^[i n] x).val - x.val)) atTop (𝓝 (Pi.single b 1))

variable (q : Query) (σ : ℚ) (hn : σ ≠ 0) (d k : ℕ) (hk : 1 ≤ k)
  {M : Set Z} [CompactSpace M] (S : M → M) (x : M)
  (start : x.val = graph q.input.p q.input.v) (mesh : Mesh q.m (σ/2^d) S k)
  (spin : moment q.m x.val 2 ≠ 0) (P : Z →L[ℝ] Five)

omit [CompactSpace M] in
theorem exact_states (h : Test S x P) :
    ∃ F : Five → BoundedContinuousFunction ℕ Z, AnalyticAt ℝ F 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y → ∀ j : ℕ, F (P (y.val-x.val)) j = (S^[j] y).val := by
  obtain ⟨F,f⟩ := (show Series.Windows S x P from h).states
  exact ⟨F,f.hol,f.matchAt⟩

include mesh in
theorem geometry (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y))
    (a : Axes S x P) (h : Test S x P) :
    ShiftInput.Pointwise S x ∧ ∃ R : ReturnGroup.Rotation S x, ∃ K Q r, LocalLaw R K Q r := by
  obtain ⟨F,f⟩ := (show Series.Windows S x P from h).states
  obtain ⟨R⟩ := f.rotation mesh.cont minimal
  obtain ⟨K,l⟩ := f.landing R a
  obtain ⟨B,i,t⟩ := f.shifts mesh.cont (l.rays R)
  exact ⟨⟨P,B,i,t.cut,t.hol,t.base,t.small,t.shifts⟩,R,f.localLaw mesh R a⟩

include hn hk start mesh spin

theorem from_prefixes (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y))
    (a : Axes S x P) (h : Test S x P) : WindowReturns q σ :=
  ⟨M,inferInstance,S,x,d,k,start,hk,hn,mesh,spin,minimal,P,h,a⟩

theorem from_transport (transport : Constrained q.m (σ/2^d) S x ∨ BoundedKernel q.m (σ/2^d) S x)
    (a : Axes S x P) (h : Test S x P) : WindowReturns q σ := by
  obtain ⟨R⟩ := mesh.rotation transport
  exact ⟨M,inferInstance,S,x,d,k,start,hk,hn,mesh,spin,denseFrom R,P,h,a⟩

omit hn hk start mesh spin

theorem rules (pos : ∀ i, 0 < q.m i) (h : WindowReturns q σ) : FiniteRules q σ :=
  h.series.finite pos

theorem shared (pos : ∀ i, 0 < q.m i) (h : WindowReturns q σ) : CommonFit q σ :=
  RealInput.shared q σ pos (h.series.real pos)

theorem binary : Inertial WindowReturns := ReturnRows.windows_predict

end WindowInput

namespace MomentInput
open ReturnRows PredictionTarget

variable {M : Set Z} (S : M → M) (x : M) (P : Z →L[ℝ] Five)

-- Only scalar inequalities on one trajectory. At each k even the
-- latest target is before mesh index 2k.
def Test : Prop :=
  ∃ (V : Set M) (C : ℝ), V ∈ 𝓝 x ∧ 0 ≤ C ∧ ∀ (k : ℕ) (i : Fin k → Fin k),
    (∀ a, S^[(i a).val] x ∈ V) → ∀ j ≤ k, ∀ (c : Fin k → ℝ) (ε : ℝ),
    0 ≤ ε → (∀ a, |c a| ≤ 2^k * ε) →
    (∀ n ≤ k, ∀ b : Fin n → Fin 5,
      |∑ a, c a * ∏ t, P ((S^[(i a).val] x).val - x.val) (b t)| ≤ ε) →
    ‖∑ a, c a • (S^[j] (S^[(i a).val] x)).val‖ ≤ C * ε

theorem interpolates (t : Test S x P) : WindowInput.Test S x P :=
  (show Series.Moments S x P from t).windows

theorem exact_iff : (∃ s : ℝ, 0 < s ∧ Test S x (s⁻¹ • P)) ↔
    ∃ F : Five → BoundedContinuousFunction ℕ Z, AnalyticAt ℝ F 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y → ∀ j : ℕ,
        F (P (y.val-x.val)) j = (S^[j] y).val := by
  rw [show (∃ s : ℝ, 0 < s ∧ Test S x (s⁻¹ • P)) ↔ ∃ F, Series.States S x P F from
    Series.moments_iff]
  exact exists_congr fun _ => ⟨fun f => ⟨f.hol,f.matchAt⟩,fun h => ⟨h.1,h.2⟩⟩

variable (q : Query) (σ : ℚ)

theorem from_sums [CompactSpace M] (hn : σ ≠ 0) (d k : ℕ) (hk : 1 ≤ k)
    (start : x.val = graph q.input.p q.input.v) (mesh : Mesh q.m (σ/2^d) S k)
    (spin : moment q.m x.val 2 ≠ 0) (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y))
    (a : WindowInput.Axes S x P) (h : Test S x P) : MomentReturns q σ :=
  ⟨M,inferInstance,S,x,d,k,start,hk,hn,mesh,spin,minimal,P,h,a⟩

theorem equivalent : MomentReturns q σ ↔ WindowReturns q σ :=
  ⟨fun h => h.windows,fun h => h.series.moments⟩

theorem shared (pos : ∀ i, 0 < q.m i) (h : MomentReturns q σ) : CommonFit q σ :=
  WindowInput.shared q σ pos h.windows

theorem binary : Inertial MomentReturns := ReturnRows.moments_predict

end MomentInput

namespace ProbeInput
open ReturnRows PredictionTarget

variable {M : Set Z} (S : M → M) (x : M) (P : Z →L[ℝ] Five)
  (p : Body → ℚ) (h : ℚ) (U : Fin 5 → Z)

-- Three projected launch variations, no lag and no tests away from launch.
def Test : Prop :=
  ∀ b : Fin 5, b ≠ 0 → b ≠ 1 → ∃ (r : ℝ) (V : Set M) (C : ℝ),
    0 < r ∧ V ∈ 𝓝 x ∧ 0 ≤ C ∧ ∀ (l : ℕ) (i : Fin l → Fin l),
    (∀ a, S^[(i a).val] x ∈ V) → ∀ (c : Fin l → ℝ) (ε : ℝ), 0 ≤ ε →
    (∀ a, |c a| ≤ 2^l * ε) →
    (∀ n ≤ l, ∀ w : Fin n → Fin 5,
      |∑ a, c a * ∏ t, (r • P ((S^[(i a).val] x).val - x.val)) (w t)| ≤ ε) →
    ‖∑ a, c a • P (fderiv ℝ (samples p h (i a).val) x.val (U b))‖ ≤ C * ε

theorem from_three {k : ℕ} (m : Mesh p h S k) (cut : Cut S x P)
    (axes : ∀ b, P (U b) = Pi.single b 1)
    (tangent : ∀ b, ∃ (j : ℕ → ℕ) (s : ℕ → ℝ), (∀ n, 0 ≤ s n) ∧
      Tendsto (fun n => S^[j n] x) atTop (𝓝 x) ∧
      Tendsto (fun n => s n • ((S^[j n] x).val-x.val)) atTop (𝓝 (U b)))
    (time : U 0 = field (fun i => (p i:ℝ)) x.val)
    (spin : ∃ e : V3, U 1 = rotation e x.val)
    (test : Test S x P p h U) (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) :
    Probes p h S x P U ∧ ∃ B : Five → Five →L[ℝ] Five, AnalyticAt ℝ B 0 ∧ B 0 = 1 ∧
      ∀ᶠ y in 𝓝 x, ∀ j : ℕ, S^[j] x = y → ∀ b,
        B (P (y.val-x.val)) (Pi.single b 1) = P (fderiv ℝ (samples p h j) x.val (U b)) := by
  have a : Probes p h S x P U := ⟨cut,axes,tangent,time,spin,test⟩
  exact ⟨a,a.frame m (minimal x)⟩

theorem bound [CompactSpace M] {k : ℕ} (m : Mesh p h S k) (a : Probes p h S x P U)
    (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ y in 𝓝 x, ∀ j : ℕ, ∀ v, Velocity y v →
      ‖fderiv ℝ (samples p h j) y v‖ ≤ D * ‖v‖ := by
  obtain ⟨B,G,V,f⟩ := a.patch m (minimal x)
  exact f.velocity m minimal

variable (q : Query) (σ : ℚ)

theorem from_launch [CompactSpace M] (hn : σ ≠ 0) (d k : ℕ) (hk : 1 ≤ k)
    (start : x.val = graph q.input.p q.input.v) (mesh : Mesh q.m (σ/2^d) S k)
    (spin : moment q.m x.val 2 ≠ 0) (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y))
    (L : ℝ) (hl : 1 ≤ L)
    (links : ∀ᶠ y in 𝓝 x, ∃ (γ : ℝ → M) (u : ℝ → Z), γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => (γ s).val) (u t) (Icc 0 1) t ∧
        ‖u t‖ ≤ L * dist y x)
    (a : Probes q.m (σ/2^d) S x P U) : ProbeReturns q σ :=
  ⟨M,inferInstance,S,x,d,k,start,hk,hn,mesh,spin,minimal,⟨L,hl,links⟩,P,U,a⟩

theorem shared (pos : ∀ i, 0 < q.m i) (a : ProbeReturns q σ) : CommonFit q σ :=
  RealInput.shared q σ pos (a.real pos)

theorem binary : Inertial ProbeReturns := ReturnRows.probes_predict

end ProbeInput

namespace ThreeInput
open ReturnRows PredictionTarget

variable {M : Set Z} [CompactSpace M] (S : M → M) (x : M) (P : Z →L[ℝ] Five)
  {p : Body → ℚ} {h : ℚ} {k : ℕ} (U : Fin 5 → Z) (mesh : Mesh p h S k)
  (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y))

include mesh minimal

theorem exact (axes : ∀ b, P (U b) = Pi.single b 1)
    (tan : ∀ b, Tangent S x (U b)) (time : U 0 = field (fun i => (p i:ℝ)) x.val)
    (spin : ∃ e : V3, U 1 = rotation e x.val) :
    (Cut S x P ∧ ProbeInput.Test S x P p h U) ↔
    ∃ F : Five → BoundedContinuousFunction ℕ Z, AnalyticAt ℝ F 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y → ∀ j : ℕ, F (P (y.val-x.val)) j = (S^[j] y).val := by
  have iff := probes_iff mesh minimal axes tan time spin
  constructor
  · rintro ⟨cut,t⟩
    obtain ⟨F,f⟩ := iff.mp ⟨cut,axes,tan,time,spin,t⟩
    exact ⟨F,f.hol,f.matchAt⟩
  rintro ⟨F,hol,hit⟩
  have a := iff.mpr ⟨F,hol,hit⟩
  exact ⟨a.cut,a.test⟩

theorem disk (a : Probes p h S x P U) :
    ∃ (g : (Fin 5 → ℂ) → Coord → ℂ) (r : ℝ), 0 < r ∧
      (∀ᶠ y in 𝓝 x, g (Chart.embed (P (y.val-x.val))) = Chart.embed y.val) ∧
      ∀ j : ℕ, AnalyticOnNhd ℂ ((complexStep p h)^[j] ∘ g) (ball 0 r) ∧
        ∀ w ∈ ball 0 r, ‖(complexStep p h)^[j] (g w)‖ ≤ 2^k := by
  obtain ⟨B,G,V,f⟩ := a.patch mesh (minimal x)
  exact f.width mesh minimal

theorem paths (a : Probes p h S x P U) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
      ∃ (γ : ℝ → M) (u : ℝ → Z), γ 0 = y ∧ γ 1 = z ∧
        ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => (γ s).val) (u t) (Icc 0 1) t ∧
          ‖u t‖ ≤ L * dist z y := a.links mesh minimal

omit mesh minimal
variable (q : Query) (σ : ℚ)

include minimal in
theorem from_launch (d : ℕ) (hk : 1 ≤ k) (hn : σ ≠ 0)
    (start : x.val = graph q.input.p q.input.v) (m : Mesh q.m (σ/2^d) S k)
    (spin : moment q.m x.val 2 ≠ 0) (a : Probes q.m (σ/2^d) S x P U) : ThreeReturns q σ :=
  ⟨M,inferInstance,S,x,d,k,start,hk,hn,m,spin,minimal,P,U,a⟩

theorem shared (pos : ∀ i, 0 < q.m i) (a : ThreeReturns q σ) : CommonFit q σ :=
  RealInput.shared q σ pos (a.series.real pos)

theorem binary : Inertial ThreeReturns := ReturnRows.three_predict

end ThreeInput
end Review
