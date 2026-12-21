import ThreeBody.DelayFit

namespace Review.DelayFit
open ThreeBody.DelayFit

-- A triangle, not a rectangle of data past the prediction horizon.
theorem extend {r N n : ℕ} (f : ℕ → ℝ) (a : Fin r → ℝ) {B e δ : ℝ}
    (he : 0 ≤ e) (hd : 0 ≤ δ) (large : r ≤ n)
    (cap : ∑ i, |a i| ≤ B)
    (early : ∀ i : Fin r, |(∑ j, a j * f (j.val+i.val)) - f (n+i.val)| ≤ e)
    (visible : ∀ t ≤ N, ∃ b : Fin r → ℝ, (∑ i, |b i|) ≤ B ∧
      ∀ k, k+t ≤ N → |(∑ j, b j * f (j.val+k)) - f (k+t)| ≤ δ) :
    ∀ t, n+t ≤ N → |(∑ j, a j * f (j.val+t)) - f (n+t)| ≤ B*e+(B+1)*δ := by
  intro t ht
  obtain ⟨b,cb,h⟩ := visible t (by omega)
  exact transfer f n t a b he hd cap cb early
    (fun i => h i.val (by omega)) (h n ht)

theorem doubled {r n t : ℕ} (f g : ℕ → ℝ) (a : Fin r → ℝ) {B e δ : ℝ}
    (he : 0 ≤ e) (hd : 0 ≤ δ) (cap : ∑ i, |a i| ≤ B) (large : r ≤ n)
    (fit : ∀ k ≤ n+t, |(∑ i, a i * f (i.val+k)) - f (n+k)| ≤ e)
    (seed : ∀ k < 2*r+t, |g k - f k| ≤ δ) :
    |(∑ i, a i * ∑ j, a j * g (j.val+(i.val+t))) - f (2*n+t)| ≤ (B+1)*e+B^2*δ :=
  twice f g n t a he hd cap (fit _ le_rfl)
    (fun i => fit _ (by omega)) (fun i j => seed _ (by omega))

theorem fitCost {r n : ℕ} (f g : ℕ → ℝ) (a w z : Fin r → ℝ) {B e δ : ℝ}
    (hb : 1 ≤ B) (hd : 0 ≤ δ) (small : δ ≤ e)
    (ca : ∑ i, |a i| ≤ B) (cw : ∑ i, |w i| ≤ B)
    (seed : ∀ k < 2*r, |g k - f k| ≤ δ)
    (old : ∀ i : Fin r, |z i - f (n+i.val)| ≤ e)
    (witness : ∀ i : Fin r, |(∑ j, w j * f (j.val+i.val)) - f (n+i.val)| ≤ δ)
    (lp : ∀ l : ℝ, (∀ i : Fin r, |(∑ j, w j * g (j.val+i.val)) - z i| ≤ l) →
      ∀ i : Fin r, |(∑ j, a j * g (j.val+i.val)) - z i| ≤ l) :
    ∀ i : Fin r, |(∑ j, a j * f (j.val+i.val)) - f (n+i.val)| ≤ 5*B*e :=
  refit f g z n a w hb hd small ca cw (fun i j => seed _ (by omega)) old witness lp

theorem obstruction {r u v d N : ℕ} (f : ℕ → ℝ) (rule : (Fin r → ℝ) → ℝ) (e : ℝ)
    (hu : u+d ≤ N) (hv : v+d ≤ N)
    (same : ∀ i < r, f (u+i) = f (v+i))
    (later : 2*e < |f (u+d)-f (v+d)|) :
    ¬ ∀ t, t+d ≤ N → |rule (fun i => f (t+i.val)) - f (t+d)| ≤ e := by
  intro h
  exact later.not_ge (fork f u v d rule (fun i => same i.val i.isLt) (h u hu) (h v hv))

end Review.DelayFit
