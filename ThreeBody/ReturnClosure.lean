module

public import ThreeBody.EndpointPrice
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! TB-215. Recurrence of absolute orientation and a price obstruction
using two segments from a common closed set, at the same date. -/
@[expose] public section
namespace ThreeBody.ReturnClosure
open Set

section Rotation
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G]

/-- A forward translation into a closed fiber cannot omit a preimage. -/
theorem back {A : Set G} (closed : IsClosed A) (g : G)
    (into : ∀ u ∈ A, u + g ∈ A) {u : G} (hu : u ∈ A) : u - g ∈ A := by
  have sub : range (fun n : ℕ => n • g) ⊆ (fun v => u + v) ⁻¹' A := by
    rintro _ ⟨n,rfl⟩
    change u + n • g ∈ A
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul,← add_assoc]; exact into _ ih
  have h := closure_minimal sub (closed.preimage (continuous_const.add continuous_id))
  rw [← closure_range_zsmul_eq_nsmul] at h
  have mem := h (subset_closure (mem_range_self (-1 : ℤ)))
  simpa [sub_eq_add_neg] using mem

/-- `h` takes the launch fiber to the comparison fiber. Pulling
back along a common negative return gives increments `g` and `g+e`.
Only the *difference* of those increments is paid at launch. -/
theorem align {A B : Set G} (closed : IsClosed A) (zero : (0:G) ∈ A)
    (g h e : G) (fromA : ∀ u ∈ A, u + g ∈ A)
    (fromB : ∀ u ∈ B, u + (g + e) ∈ A)
    (visit : ∀ u ∈ A, u + h ∈ B) : -e ∈ B := by
  have loop (u) (hu : u ∈ A) : u + (h + (g + e)) ∈ A := by
    rw [← add_assoc]
    exact fromB _ (visit u hu)
  have hit := visit _ (back closed _ loop (fromA _ zero))
  rwa [show (0:G) + g - (h + (g + e)) + h = -e by abel] at hit

open Filter Topology in
/-- The inputs are convergent subsequences of the return map and
its two backward orbits. The comparison angle is a conclusion. -/
theorem lift {S : Type*} [TopologicalSpace S] {Z : Set (S × G)}
    (closed : IsClosed Z) {x y : S} (base : (x, (0:G)) ∈ Z)
    {p q r : ℕ → S} {u v w : ℕ → G} {g h e : G}
    (px : Tendsto p atTop (𝓝 x)) (qx : Tendsto q atTop (𝓝 x))
    (ry : Tendsto r atTop (𝓝 y)) (ug : Tendsto u atTop (𝓝 g))
    (vg : Tendsto v atTop (𝓝 (g+e))) (wh : Tendsto w atTop (𝓝 h))
    (negX : ∀ a, (x,a) ∈ Z → ∀ i, (p i,a+u i) ∈ Z)
    (negY : ∀ a, (y,a) ∈ Z → ∀ i, (q i,a+v i) ∈ Z)
    (posX : ∀ a, (x,a) ∈ Z → ∀ i, (r i,a+w i) ∈ Z) :
    (y,-e) ∈ Z := by
  apply align (A := {a | (x,a) ∈ Z}) (B := {a | (y,a) ∈ Z})
    (closed.preimage (continuous_const.prodMk continuous_id)) base g h e
  · intro a ha
    exact closed.mem_of_tendsto (px.prodMk_nhds (tendsto_const_nhds.add ug))
      (Eventually.of_forall (negX a ha))
  · intro a ha
    exact closed.mem_of_tendsto (qx.prodMk_nhds (tendsto_const_nhds.add vg))
      (Eventually.of_forall (negY a ha))
  · intro a ha
    exact closed.mem_of_tendsto (ry.prodMk_nhds (tendsto_const_nhds.add wh))
      (Eventually.of_forall (posX a ha))

end Rotation

/-- Contraction on a shrinking cone of sites. A first-row error at
each iteration may include both local evaluation and dyadic rounding. -/
theorem cone (d : ℕ → ℤ → ℝ) (r n : ℕ) {C ε : ℝ}
    (he : 0 ≤ ε)
    (init : ∀ i : ℤ, |i| ≤ (n:ℤ)*r → d 0 i ≤ C)
    (step : ∀ k < n, ∀ i : ℤ, |i| ≤ ((n:ℤ)-k-1)*r →
      ∀ b : ℝ, (∀ j : ℤ, |j-i| ≤ r → d k j ≤ b) → d (k+1) i ≤ b/2+ε) :
    d n 0 ≤ C / 2^n + 2*ε := by
  have bound (k : ℕ) (hk : k ≤ n) (i : ℤ) (hi : |i| ≤ ((n:ℤ)-k)*r) :
      d k i ≤ C / 2^k + 2*ε := by
    induction k generalizing i with
    | zero =>
      simp at hi ⊢
      linarith [init i hi]
    | succ k ih =>
      rw [Nat.cast_succ, ← sub_sub] at hi
      have localBound (j : ℤ) (hj : |j-i| ≤ r) : d k j ≤ C / 2^k + 2*ε := by
        apply ih (by omega)
        rw [sub_mul,one_mul] at hi
        have tri := abs_add_le (j-i) i
        rw [sub_add_cancel] at tri
        omega
      refine (step k hk i hi _ localBound).trans ?_
      rw [pow_succ, ← div_div]
      linarith
  exact bound n le_rfl 0 (by simp)

/-- Pick a block by the first crossing of an *estimated* trigger.
Every continuation whose entrance changes by at most C then places
the requested physical date strictly inside the protected window. -/
theorem calendar (s e : ℕ → ℝ) (T A C U : ℝ)
    (estimate : ∀ i, |e i - s i| ≤ 1)
    (duration : ∀ i, s (i+1) ≤ s i + U)
    (early : e 0 < T - (A+C+U+3))
    (late : ∃ i, T - (A+C+U+3) ≤ e i) :
    ∃ j, (∀ i < j, e i < T - (A+C+U+3)) ∧ T - (A+C+U+3) ≤ e j ∧
      ∀ u, |u - s j| ≤ C → A < T-u ∧ T-u < A+2*C+U+5 := by
  classical
  refine ⟨Nat.find late, fun i hi => lt_of_not_ge (Nat.find_min late hi),
    Nat.find_spec late, ?_⟩
  have hit := Nat.find_spec late
  have prior := fun i (hi : i < Nat.find late) => lt_of_not_ge (Nat.find_min late hi)
  generalize Nat.find late = j at *
  cases j with
  | zero => exact (early.not_ge hit).elim
  | succ i =>
    intro u hu
    have pre := prior i (Nat.lt_succ_self i)
    have lo := (abs_le.mp (estimate i)).1
    have hi := (abs_le.mp (estimate (i+1))).2
    obtain ⟨h₁,h₂⟩ := abs_le.mp hu
    constructor <;> linarith [duration i]

/-- Until a detectable error, the next return remains in the same
flow box. Small clock offsets cannot silently become a return slip. -/
theorem clock {n : ℕ} (offset gap : ℕ → ℝ) {a δ : ℝ}
    (start : |offset 0| ≤ a)
    (localize : ∀ j ≤ n, |offset j| ≤ 2*a → gap j < δ →
      |offset j| ≤ a ∧ (j < n → |offset (j+1) - offset j| ≤ a))
    (distinct : |offset n| ≤ 2*a → δ ≤ gap n) :
    ∃ j ≤ n, δ ≤ gap j := by
  by_contra! fail
  have track (j) (hj : j ≤ n) : |offset j| ≤ 2*a := by
    induction j with
    | zero => linarith [abs_nonneg (offset 0)]
    | succ j ih =>
      have h := localize j (by omega) (ih (by omega)) (fail j (by omega))
      have b := h.2 hj
      rw [abs_le] at b ⊢
      obtain ⟨l,r⟩ := abs_le.mp h.1
      constructor <;> linarith
  exact (fail n le_rfl).not_ge (distinct (track n le_rfl))

section Chain
variable {X : Type*} {K : X → Prop} {U : ℕ → X → X → ℝ} {m : ℕ}

/-- A global join row is tested even if prefix prices are negative
at the other start. No domain predicate for that start is assumed. -/
theorem chain (join : ∀ j < m, ∀ x y z, K x → K y → K z →
    U (j+1) x z ≤ U j x y + U j y z)
    (x : ℕ → X) (inside : ∀ i ≤ 2^m, K (x i))
    (cell : ∀ i < 2^m, U 0 (x i) (x (i+1)) ≤ 0) :
    U m (x 0) (x (2^m)) ≤ 0 := by
  have block (j : ℕ) (hj : j ≤ m) (i : ℕ) (endpt : i+2^j ≤ 2^m) :
      U j (x i) (x (i+2^j)) ≤ 0 := by
    induction j generalizing i with
    | zero => rw [pow_zero] at endpt ⊢; exact cell i endpt
    | succ j ih =>
      rw [pow_succ, Nat.mul_two, ← Nat.add_assoc] at endpt ⊢
      have mid := (Nat.le_add_right (i+2^j) (2^j)).trans endpt
      have left := (Nat.le_add_right i (2^j)).trans mid
      exact (join j hj _ _ _ (inside i left) (inside _ mid) (inside _ endpt)).trans
        (add_nonpos (ih (by omega) i mid) (ih (by omega) _ endpt))
  simpa using block m le_rfl 0 (by simp)

theorem cost (join : ∀ j < m, ∀ x y z, K x → K y → K z →
    U (j+1) x z ≤ U j x y + U j y z)
    (x y : ℕ → X) (hx : ∀ i ≤ 2^m, K (x i)) (hy : ∀ i ≤ 2^m, K (y i))
    (cx : ∀ i < 2^m, U 0 (x i) (x (i+1)) ≤ 0)
    (cy : ∀ i < 2^m, U 0 (y i) (y (i+1)) ≤ 0)
    (f : X → ℝ) {a τ L ε : ℝ}
    (read : ∀ z, K z → |f z - a| ≤ τ + U m (x 0) z)
    (change : U m (x 0) (y (2^m)) - U m (y 0) (y (2^m)) ≤ L*ε) :
    |f (x (2^m)) - f (y (2^m))| ≤ 2*τ + L*ε :=
  EndpointPrice.separation (chain join x hx cx) (chain join y hy cy)
    (read _ (hx _ le_rfl)) (read _ (hy _ le_rfl)) change

/-- Swapping the first end is enough. This bound needs no continuity
or degree hypothesis on the price. -/
theorem swap (join : ∀ j < m, ∀ x y z, K x → K y → K z →
    U (j+1) x z ≤ U j x y + U j y z)
    (x y : ℕ → X) (hx : ∀ i ≤ 2^m, K (x i)) (hy : ∀ i ≤ 2^m, K (y i))
    (cx : ∀ i < 2^m, U 0 (x i) (x (i+1)) ≤ 0)
    (cy : ∀ i < 2^m, U 0 (y i) (y (i+1)) ≤ 0)
    (f : X → ℝ) {a τ : ℝ}
    (read : ∀ z, K z → |f z - a| ≤ τ + U m (x 0) z)
    (switch : U 0 (x 0) (y 1) ≤ 0) :
    |f (x (2^m)) - f (y (2^m))| ≤ 2*τ := by
  let z := fun i => if i = 0 then x 0 else y i
  have hz (i) (hi : i ≤ 2^m) : K (z i) := by
    cases i with
    | zero => exact hx 0 hi
    | succ i => exact hy _ hi
  have cz (i) (hi : i < 2^m) : U 0 (z i) (z (i+1)) ≤ 0 := by
    cases i with
    | zero => exact switch
    | succ i => exact cy _ hi
  have out := cost join x z hx hz cx cz f (L := 0) (ε := 0) read (by simp [z])
  simpa [z] using out

end Chain
end ThreeBody.ReturnClosure
