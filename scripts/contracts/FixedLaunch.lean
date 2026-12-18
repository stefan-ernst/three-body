import ThreeBody.ReturnPredict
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
theorem common_fit (q : Query) (σ : ℚ) (h : Geometry q σ) :
    ∃ d k N : ℕ, ∃ Q : Polynomial ℕ, Q.natDegree ≤ 2 ∧
      ∀ n ≥ N, ∀ s ≥ (n+1)^2, let f := PredictionTarget.samples q.m (σ/2^d)
        let z := fun j => f j (graph q.input.p q.input.v)
        PredictionTarget.RealFlow q.m (σ/2^d) (graph q.input.p q.input.v) n z f ∧
        ∀ j ≤ 2^n, ∃ P : Coord → Polynomial21,
          (∀ u, (P u).totalDegree ≤ Q.eval (n+s) ∧ ∀ e, |(P u).coeff e| ≤ 2^Q.eval (n+s)) ∧
          ∀ i, i+j ≤ 2^n → ∀ y, ‖y-z i‖ ≤ 1/2^s →
            ‖(fun u => MvPolynomial.eval (scaled k y) (P u)) - f j y‖ ≤ 1/2^(4*s) :=
  h.common

-- The input and the arc use the unmodified launch, even for
-- nonzero center velocity. The same bits that are timed supply
-- all 18 entries inside the joint error bound.
theorem inertial_prediction :
    ∃ e : Binary.Engine, ∀ (m : Body → ℚ) (x v : Points) (σ : ℚ),
      let q : Query := ⟨m,x,v,0,0⟩
      (∀ i, 0 < m i) → (∀ i j, i ≠ j → 0 < q.square i j) →
      Geometry (center q) σ →
      ∃ Q : Polynomial ℕ, ∀ (T : ℚ) (p : ℕ), let u : Query := ⟨m,x,v,T,p⟩
        (if T < 0 then -1 else 1 : ℚ) = σ → ∃ c : Candidate,
          check (center u) c = some c.answer ∧
          Nonempty (Turing.TM2OutputsInTime e.machine (Binary.query.put u)
            (some (Binary.answers.put (restore u c.answer) ++ Binary.candidate.put c))
            (Q.eval (T.num.natAbs.size + T.den.size + 1 + p + 1))) ∧
          ∃ y w, Arc u.input y w T ∧
            (∀ z a, Arc u.input z a T → ∀ s ∈ uIcc 0 (T:ℝ), y s = z s ∧ w s = a s) ∧
            Real.sqrt (∑ i, (physical (y T) (w T) i - (restore u c.answer i:ℝ))^2) ≤
              1/2^p :=
  ReturnCell.predict

end Review
