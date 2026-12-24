module

public import ThreeBody.PointResponse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! TB-241. A filtered algebra of time functions, applied to actual
derivatives in the correction parameter. Weight counts a single
expanded product, so addition never spends weight. -/
@[expose] public noncomputable section
namespace ThreeBody.Correction
open Filter Finset Topology

abbrev Row := ℝ → ℂ
abbrev Family := ℝ → ℂ → ℂ

structure Budget (H : ℝ) where
  fits : ℕ → Row → Prop
  widen : ∀ {a b f}, fits a f → a ≤ b → fits b f
  congr : ∀ {a f g}, fits a f → (∀ t, |t| ≤ H → f t = g t) → fits a g
  const : ∀ c, fits 0 (fun _ => c)
  add : ∀ {a f g}, fits a f → fits a g → fits a (fun t => f t + g t)
  mul : ∀ {a b f g}, fits a f → fits b g → fits (a+b) (fun t => f t * g t)
  prim : ∀ {a f}, fits a f → fits (a+1) (fun t => ∫ s in (0:ℝ)..t, f s)

variable {H : ℝ} {W : Budget H} {a b : ℕ}

theorem Budget.scale (W : Budget H) {f} (c : ℂ) (h : W.fits a f) :
    W.fits a (fun t => c * f t) :=
  W.widen (W.mul (W.const c) h) (by omega)

theorem Budget.sum (W : Budget H) {ι : Type} {f : ι → Row} (s : Finset ι)
    (h : ∀ i ∈ s, W.fits a (f i)) : W.fits a (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W.widen (W.const 0) (Nat.zero_le a)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact W.add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

def jet (f : Family) (n : ℕ) (t : ℝ) := iteratedDeriv n (f t) 0

structure Jet (W : Budget H) (a : ℕ) (f : Family) : Prop where
  hol : ∀ t, |t| ≤ H → AnalyticAt ℂ (f t) 0
  row : ∀ n, W.fits (14*n+a) (jet f n)

namespace Jet
variable {f g : Family}

theorem congr (h : Jet W a f) (e : ∀ t, |t| ≤ H → f t =ᶠ[𝓝 0] g t) : Jet W a g :=
  ⟨fun t ht => (h.hol t ht).congr (e t ht),
   fun n => W.congr (h.row n) fun t ht => (e t ht).iteratedDeriv_eq n⟩

theorem widen (h : Jet W a f) (le : a ≤ b) : Jet W b f :=
  ⟨h.hol,fun n => W.widen (h.row n) (by omega)⟩

theorem fixed {u : Row} (h : W.fits a u) : Jet W a (fun t _ => u t) := by
  refine ⟨fun _ _ => analyticAt_const,fun n => ?_⟩
  cases n with
  | zero => exact W.congr (W.widen h (by omega)) fun t _ => by simp [jet]
  | succ n =>
    exact W.congr (W.widen (W.const 0) (Nat.zero_le _)) fun t _ => by
      simp [jet,iteratedDeriv_const]

theorem add (h : Jet W a f) (k : Jet W a g) : Jet W a (fun t z => f t z + g t z) := by
  refine ⟨fun t ht => (h.hol t ht).add (k.hol t ht),fun n =>
    W.congr (W.add (h.row n) (k.row n)) fun t ht => ?_⟩
  exact (iteratedDeriv_fun_add (h.hol t ht).contDiffAt (k.hol t ht).contDiffAt).symm

theorem sum {ι : Type} {u : ι → Family} (s : Finset ι)
    (h : ∀ i, Jet W a (u i)) : Jet W a (fun t z => ∑ i ∈ s, u i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fixed (W.widen (W.const 0) (Nat.zero_le a))
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem mul (h : Jet W a f) (k : Jet W b g) : Jet W (a+b) (fun t z => f t z * g t z) := by
  refine ⟨fun t ht => (h.hol t ht).mul (k.hol t ht),fun n => ?_⟩
  let p := fun i t => (n.choose i : ℂ) * jet f i t * jet g (n-i) t
  have r (i : ℕ) (hi : i ∈ range (n+1)) : W.fits (14*n+(a+b)) (p i) := by
    have := mem_range.mp hi
    exact W.widen (W.mul (W.scale _ (h.row i)) (k.row (n-i))) (by omega)
  refine W.congr (W.sum _ r) fun t ht => ?_
  exact (iteratedDeriv_fun_mul (h.hol t ht).contDiffAt (k.hol t ht).contDiffAt).symm

/-- The outer parameter pays for the entire bracket. -/
theorem shift (h : Jet W a f) (le : a ≤ 14) : Jet W 0 (fun t z => z * f t z) := by
  refine ⟨fun t ht => analyticAt_id.mul (h.hol t ht),fun n => ?_⟩
  cases n with
  | zero => exact W.congr (W.const 0) fun t _ => by simp [jet]
  | succ n =>
    refine W.congr (W.widen (W.scale (n+1) (h.row n)) (by omega)) fun t ht => ?_
    change _ = iteratedDeriv (n+1) (fun z => id z * f t z) 0
    rw [iteratedDeriv_fun_mul (f:=id) analyticAt_id.contDiffAt
      (h.hol t ht).contDiffAt,sum_range_succ',sum_range_succ']
    have e : ∀ k : ℕ, iteratedDeriv (k+1+1) (id : ℂ → ℂ) 0 = 0 := by
      intro k; simp [iteratedDeriv_id]
    simp [e,jet]

/-- No enumeration of binomial powers. In the chain rule the derivative
of the argument spends the one extra order available on the left. -/
theorem subst (h : Jet W 0 f) (zero : ∀ t, |t| ≤ H → f t 0 = 0)
    {φ : ℂ → ℂ} (d : AnalyticAt ℂ φ 0) : Jet W 0 (fun t z => φ (f t z)) := by
  have hol (ψ : ℂ → ℂ) (hd : AnalyticAt ℂ ψ 0) (t : ℝ) (ht : |t| ≤ H) :
      AnalyticAt ℂ (fun z => ψ (f t z)) 0 :=
    (show AnalyticAt ℂ ψ (f t 0) by rw [zero t ht]; exact hd).comp (h.hol t ht)
  refine ⟨hol φ d,fun n => ?_⟩
  induction n using Nat.strong_induction_on generalizing φ with
  | ind n ih =>
    cases n with
    | zero =>
      refine W.congr (W.widen (W.const (φ 0)) (Nat.zero_le _)) fun t ht => ?_
      simp [jet,zero t ht]
    | succ n =>
      let p := fun i t => (n.choose i : ℂ) * jet (fun s z => deriv φ (f s z)) i t *
        jet f (n-i+1) t
      have r (i : ℕ) (hi : i ∈ range (n+1)) : W.fits (14*(n+1)+0) (p i) := by
        have hi' := mem_range.mp hi
        exact W.widen (W.mul (W.scale _ (ih i hi' d.deriv)) (h.row (n-i+1))) (by omega)
      refine W.congr (W.sum _ r) fun t ht => ?_
      have eq : deriv (fun z => φ (f t z)) =ᶠ[𝓝 0]
          fun z => deriv φ (f t z) * deriv (f t) z := by
        have a : AnalyticAt ℂ φ (f t 0) := by rw [zero t ht]; exact d
        filter_upwards [(h.hol t ht).eventually_analyticAt,
          (h.hol t ht).continuousAt.eventually a.eventually_analyticAt] with z hz dz
        exact (dz.differentiableAt.hasDerivAt.comp z hz.differentiableAt.hasDerivAt).deriv
      unfold jet
      rw [iteratedDeriv_succ',eq.iteratedDeriv_eq,iteratedDeriv_fun_mul
        (hol _ d.deriv t ht).contDiffAt (h.hol t ht).deriv.contDiffAt]
      simp only [p,jet,iteratedDeriv_succ']

end Jet
end ThreeBody.Correction
