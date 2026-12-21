import ThreeBody.HistorySecant

namespace Review.HistorySecant
open ThreeBody

-- Physical relative coordinates. No center or named probes in the set.
theorem pairs {m : ℕ} (S : Finset (Fin 12 → Fin m)) (many : m^11 < S.card) :
    ∀ i : Fin 12, ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j :=
  ThreeBody.HistorySecant.axis (d := 11) S many

def profiles {I V : Type} (f : I → V → ℝ) (r : ℕ) (e : ℝ) : Prop :=
  ∃ (a : I → Fin r → ℝ) (b : Fin r → V → ℝ),
    ∀ i v, |(∑ j, a i j * b j v) - f i v| ≤ e

-- From two position records to an integrated response. The physical
-- comparison with the secant and accuracy of quadrature are hypotheses.
theorem transfer {I V : Type} {n r : ℕ} {h e δ D t : ℝ}
    (x y u g : I → V → ℝ) (hp : 0 < h) (he : 0 ≤ e) (err : 0 ≤ δ)
    (hx : profiles x r e) (hy : profiles y r e)
    (approx : ∀ i v, |(x i v-y i v)/h - u i v| ≤ δ)
    (a : I → ℝ) (z : V → Fin n → V) (w : V → Fin n → ℝ)
    (bound : ∀ v, ∑ k, |w v k| ≤ D)
    (quad : ∀ i v, |a i + (∑ k, w v k * u i (z v k)) - g i v| ≤ t) :
    profiles u (r+r) (2*e/h + δ) ∧
    profiles g (r+r+1) (D*(2*e/h + δ) + t) := by
  have p := ThreeBody.HistorySecant.secant hp hx hy approx
  exact ⟨p, ThreeBody.HistorySecant.primitive p a z w
    (add_nonneg (div_nonneg (mul_nonneg (by norm_num) he) hp.le) err) bound quad⟩

-- One layer of a dyadic witness with independent weight and child errors.
theorem witness {r : ℕ} (w c x y : Fin r → ℝ) (B e δ a t : ℝ)
    (fit : |(∑ j, w j * x j) - t| ≤ a)
    (size : ∀ j, |x j| ≤ B) (rounded : ∀ j, |c j-w j| ≤ δ)
    (cap : ∀ j, |c j| ≤ 1) (child : ∀ j, |y j-x j| ≤ e) :
    |(∑ j, c j * y j) - t| ≤ r * (e + δ*B) + a :=
  ThreeBody.HistorySecant.layer w c x y fit size rounded cap child

end Review.HistorySecant
