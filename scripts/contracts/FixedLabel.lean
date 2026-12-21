import ThreeBody.FixedLabel
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

noncomputable section
namespace Review.FixedLabel
open Set

-- On a compact pair domain, evaluate the successive two-copy Lie
-- differences. The order and mesh bound must work before choosing paths.
theorem readJet {X R : Type} [TopologicalSpace X] [CommRing R] [IsNoetherianRing R]
    {K : Set X} (compact : IsCompact K) (ev : X → R →+* ℝ)
    (cont : ∀ p, ContinuousOn (fun x => ev x p) K) (b : ℕ → R) :
    ∃ n : ℕ, ∃ L : ℝ, 1 ≤ L ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → L*(n*h) ≤ 1/4 →
      ∀ (path : ℝ → X) (u v : ℕ → ℝ → ℝ) (ε : ℝ),
      (∀ t ∈ Icc 0 (n*h), path t ∈ K) →
      (∀ i, ∀ t ∈ Icc 0 (n*h), u i t - v i t = ev (path t) (b i)) →
      (∀ i ≤ n, ∀ t ∈ Icc 0 (n*h), HasDerivAt (u i) (u (i+1) t) t) →
      (∀ i ≤ n, ∀ t ∈ Icc 0 (n*h), HasDerivAt (v i) (v (i+1) t) t) →
      (∀ j : ℕ, j ≤ n → |u 0 (j*h) - v 0 (j*h)| ≤ ε) →
      ∀ i ≤ n, |u i 0 - v i 0| ≤ 2*((2/h)^n * ε) := by
  have bd (p : R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : K, |ev x.val p| ≤ C := by
    obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn (cont p)
    refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC _ x.property).trans (le_max_left _ _)
  obtain ⟨n,L,hL,close⟩ := ThreeBody.FixedLabel.closure b (fun x : K => ev x.val) bd
  refine ⟨n,L,hL,?_⟩
  intro h hh mesh short path u v ε inside eq du dv samples
  refine ThreeBody.FixedLabel.stencil (fun i t => u i t - v i t) hh mesh hL short
    (fun i hi t ht => (du i hi t ht).sub (dv i hi t ht)) ?_ samples
  intro t ht M hm small
  rw [eq _ _ ht]
  exact close ⟨_,inside t ht⟩ M hm fun i hi => (eq i t ht) ▸ small i hi

-- Fresh representative at every step; charge the output error after N lifts.
theorem output {n : ℕ} (N : ℕ) (ε budget : ℝ) (he : 0 ≤ ε)
    (guard : 5^N*ε ≤ budget) (truth approx src dst : ℕ → Fin (n+1) → ℝ)
    (start : ‖approx 0 - truth 0‖ ≤ ε)
    (fit : ∀ k < N, ‖src k - approx k‖ ≤ 5^k*ε)
    (flow : ∀ k < N, ‖dst k - truth (k+1)‖ ≤ 2*‖src k - truth k‖)
    (round : ∀ k < N, ‖approx (k+1) - dst k‖ ≤ ε) :
    |approx N 0 - truth N 0| ≤ budget := by
  have b := ThreeBody.FixedLabel.restart he N truth approx src dst start fit flow round
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (approx N - truth N) 0).trans (b.trans guard)

-- Start with unrestricted affine perturbations; killing the measured
-- position and velocity eliminates the first two coefficients.
def force (x y z a b c : ℝ) :=
  (x^2+y^2+z^2)*a - 3*x*(x*a+y*b+z*c)

theorem kernel (p t a b c d u v w x y z : ℝ) (pos : p = 0) (vel : t = 0)
    (first : ∀ s, force 1 1 s (p+t*s) (a+b*s) (c+d*s) = 0)
    (second : ∀ s, force s 0 2 (u+v*s) (w+x*s) (y+z*s) = 0)
    (third : ∀ s, force (s-1) (-1) (2-s) (u+v*s-(p+t*s))
      (w+x*s-(a+b*s)) (y+z*s-(c+d*s)) = 0) :
    ∃ θ : ℝ, ∀ s : ℝ,
      (p+t*s,a+b*s,c+d*s) = (0,-θ*s,θ) ∧
      (u+v*s,w+x*s,y+z*s) = (0,-2*θ,0) := by
  subst p t
  simp only [zero_mul,add_zero,sub_zero] at first third
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    ThreeBody.FixedLabel.axial a b c d u v w x y z first second third
  exact ⟨c,by simp⟩

end Review.FixedLabel
