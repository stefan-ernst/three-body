module

public import ThreeBody.ReturnKernel
public import ThreeBody.BlockArc

/-! TB-98. A signed, ordinary flight on the reciprocal graph.
The time group law is on the carrier, not on the vector space `Z`. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnGroup
open Spatial Spatial.Clip BlockArc Set Module

theorem flight {M : Set Z} [CompactSpace M] (φ : Flow ℝ M) (x : M)
    (a : Input) (rev : Bool) (p v : Path 3)
    (sol : ∀ T ≥ 0, Flight (launch a rev) p v T)
    (track : ∀ t ≥ 0, (φ t x).val = trace rev p v t)
    (h : ℝ) (hh : 0 < h) {L : ℝ} (paths : Paths M L) (hl : 1 ≤ L)
    {m : ℕ} (g : Z → Fin m → ℝ) (zero : g (graph a.p a.v) = 0)
    (dg : ∀ y : M, DifferentiableAt ℝ g y) (cg : Continuous (fun y : M => fderiv ℝ g y))
    (rank : ∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range)
    (U : M → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (cu : Continuous U)
    (law : ∀ y : M, fderiv ℝ g y (field a.m y) = U y (g y))
    (f : ℕ → Z → Z) (agree : ∀ k (y : M), f k y = (φ (k*h) y).val)
    (df : ∀ k (y : M), DifferentiableAt ℝ (f k) y)
    (cf : ∀ k, Continuous (fun y : M => fderiv ℝ (f k) y))
    (N : ℕ) (B : ℕ → ℝ) (hb : ∀ n ≥ N, 1 ≤ B n)
    (along : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ i : ℕ, ∀ u : Z,
      fderiv ℝ g (trace rev p v (i*h)) u = 0 →
      ‖fderiv ℝ (f k) (trace rev p v (i*h)) u‖ ≤ B n * ‖u‖)
    (visits : ∀ n ≥ N, ∀ y : M, ∃ i : ℕ, i ≤ 2^n ∧
      3*(B n*L)*(n+2:ℝ)^2 * dist (trace rev p v (i*h)) y.val ≤ 1) :
    ∃ _g : AddCommGroup M, IsTopologicalAddGroup M ∧ x = 0 ∧
      ∃ w : ContinuousAddMonoidHom ℝ M, DenseRange (fun i : ℕ => w (i*h)) ∧
        (∀ t ≥ 0, (w t).val = trace rev p v t) ∧ ∀ t y, φ t y = w t + y := by
  let V (z : Z) := sign rev • field a.m z
  have ode (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => (φ s x).val) (V (φ t x)) (Ici 0) t := by
    rw [track t ht]
    exact (trace_deriv (sol t ht) (rev := rev) ⟨ht,le_rfl⟩).hasDerivWithinAt.congr
      (fun s hs => track s hs) (track _ ht)
  have start : x.val = graph a.p a.v := by
    have hz := track 0 le_rfl
    rw [φ.map_zero_apply] at hz
    exact hz.trans (trace_start (sol 0 le_rfl))
  have co (y : M) : fderiv ℝ g y (V y) = (sign rev • U y) (g y) := by
    rw [show V y = sign rev • field a.m y from rfl,map_smul,law]
    rfl
  have transport : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ i : ℕ, ∀ u : Z,
      fderiv ℝ g (φ (i*h) x) u = 0 → ‖fderiv ℝ (f k) (φ (i*h) x) u‖ ≤ B n * ‖u‖ := by
    intro n hn k hk i
    rw [track _ (by positivity)]
    exact along n hn k hk i
  have net : ∀ n ≥ N, ∀ y : M, ∃ i : ℕ, i ≤ 2^n ∧
      3*(B n*L)*(n+2:ℝ)^2 * dist (φ (i*h) x) y ≤ 1 := by
    intro n hn y
    obtain ⟨i,hi,hiy⟩ := visits n hn y
    refine ⟨i,hi,?_⟩
    rwa [Subtype.dist_eq,track _ (by positivity)]
  obtain ⟨grp,top,z,w,dense,at_x,act⟩ := from_launch φ x h hh paths hl V ode g
    (by rwa [start]) dg cg rank (fun y => sign rev • U y)
    (cu.const_smul (sign rev)) co f agree df cf N B hb transport net
  exact ⟨grp,top,z,w,dense,fun t ht => by rw [at_x,track t ht],act⟩

end ThreeBody.ReturnGroup
