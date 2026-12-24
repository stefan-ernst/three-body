import Newton
import ThreeBody.EndpointSign
import Mathlib.Tactic.Ring

noncomputable section
namespace Review.EndpointSign
open Set ThreeBody

variable {m : Fin 3 → ℝ} {x v : History} {T S : ℝ}

theorem size (h : newton m (Icc (min 0 T) (max 0 T)) x v) :
    (∑ i, m i * ∑ k, (x T i k - T*v T i k)^2) ≤
      (∑ i, m i * ∑ k, x 0 i k ^ 2) + 2*T^2 *
        (m 0*m 1 / distance (x T 0) (x T 1) +
         m 0*m 2 / distance (x T 0) (x T 2) +
         m 1*m 2 / distance (x T 1) (x T 2)) := by
  simpa only [LaunchVariation.pair,dot,VirialClock.potential,binding,
    distance,separation,div_eq_mul_inv,sq] using
    ThreeBody.EndpointSign.endpoint ((equations ..).mpr h)

/-- Start the queried body at the origin, unconditionally.
The boost sets a threshold at the other end of the segment. -/
theorem probe (h : newton m (Icc (min 0 T) (max 0 T)) x v) (ht : T ≠ 0)
    (hs : 0 < S) (i k : Fin 3) (c : ℝ) :
    let π := Equiv.swap 0 i
    let σ := Equiv.swap 0 k
    ∃ y u, newton (fun j => S^3*T^2*m (π j)) (Icc 0 1) y u ∧
      (∀ j l, y 0 j l = S*(x 0 (π j) (σ l) - x 0 i (σ l))) ∧
      (∀ j l, u 0 j l = S*(T*v 0 (π j) (σ l) + x 0 i (σ l) - c)) ∧
      y 1 0 0 = S*(x T i k - c) := by
  intro π σ
  have sol := ThreeBody.EndpointSign.transform ((equations ..).mpr h) ht hs π σ
    (fun l => -S*x 0 i (σ l)) (fun l => S*(x 0 i (σ l)-c))
  refine ⟨_,_,(equations ..).mp sol,?_,?_,?_⟩
  all_goals
    simp [π,σ]
    intros
    ring

theorem strip {x c δ : ℝ} (hs : 0 < S) (hd : 1 ≤ S*δ) (b : Bool)
    (low : S*(x-c) ≤ -1 → b = false) (high : 1 ≤ S*(x-c) → b = true) :
    if b then c-δ ≤ x else x ≤ c+δ :=
  ThreeBody.EndpointSign.compare hs hd b low high

theorem two_shifts (z : ℝ) :
    (1 ≤ |z-1| ∨ 1 ≤ |z+1|) ∧
    ∀ r : ℝ, |r| ≤ 1 → (z ≤ -2 → z+r ≤ -1) ∧ (2 ≤ z → 1 ≤ z+r) :=
  ThreeBody.EndpointSign.race

theorem terminal {g d : Fin 3 → ℝ → ℝ} {b M : ℝ} (hb : 0 < b) (hm : M < b/2)
    (start : ∀ i, b ≤ g i 0)
    (der : ∀ i s, s ∈ Icc (0:ℝ) 1 → HasDerivAt (g i) (d i s) s)
    (rate : ∀ s ∈ Icc (0:ℝ) 1, (∀ j, b/2 < g j s) → ∀ i, -M ≤ d i s) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ i, b/2 < g i s :=
  ThreeBody.EndpointSign.terminal hb hm start der rate

theorem inward {f v a : ℝ → ℝ} {u w h A ε : ℝ} (hh : h ≠ 0)
    (d : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (h*v s) s)
    (dv : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt v (h*a s) s)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, |a s| ≤ A)
    (hu : |u-f 0| ≤ ε) (hw : |w-f 1| ≤ ε) :
    |(w-u)/h-v 0| ≤ 2*ε/|h| + |h| * A :=
  ThreeBody.EndpointSign.secant hh d dv ha hu hw

end Review.EndpointSign
