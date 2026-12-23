import ThreeBody.DelayTransport

namespace Review.DelayTransport
open ThreeBody.EncounterWord ThreeBody.EncounterBlock ThreeBody.DelayTransport
open MvPolynomial

theorem cost {r d n : ℕ} (s : (Fin r → Bool) → ℝ) (l : Fin r → ℝ)
    (D : ℝ → ℝ) (b e : ℝ)
    (read : ∀ w j, if w j then b + e < D (s w + l j) else D (s w + l j) < b - e)
    (x : (Fin r → Bool) → Fin d → ℝ) (p : Fin r → MvPolynomial (Fin d) ℝ)
    (deg : ∀ j, (p j).totalDegree ≤ n)
    (fit : ∀ w j, |eval (x w) (p j) - D (s w + l j)| ≤ e) :
    2^r ≤ (3 + 2 * (r*n))^d := by
  apply (capacity s l D b e read x p fit).trans
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => deg j)

theorem copies (σ : Env) (i : ℕ) (x y : Formula) (a : List (ℕ × Bool)) :
    let X := program x a
    let Y := program y a
    let E := bits (compile (Function.update σ i false) Y) false
    let H := bits (compile (Function.update σ i true) X) false
    ∃ p q s, bits (compile σ (.and (.all i X) (.all i Y))) false =
      p ++ E ++ q ++ H ++ s ∧ run p = ⟨1,0,-3/6,1⟩ ∧
      run (p ++ E ++ q) = ⟨1,0,-3/6,1⟩ :=
  balanced σ i x y a

theorem between {a b l u scale t : ℝ} (ha : a ≤ 3/4) (hb : b ≤ 3/4)
    (lo : |l - (a-1)| ≤ 1/64) (hi : |u - (1-b)| ≤ 1/64)
    (size : 32 ≤ scale) (localDate : |t| ≤ scale/16) :
    scale*l+1 < t ∧ t < scale*u-1 :=
  window ha hb lo hi size localDate

theorem phase (ω v t h turns e δ : ℝ) (n : ℕ)
    (rate : |ω-v| ≤ e) (turn : |v*h-turns| ≤ δ) :
    |ω*(t+n*h) - ω*t - n*turns| ≤ n*(e*|h|+δ) :=
  drift ω v t h turns e δ n rate turn

theorem threshold {t B S z : ℝ} (ht : 1 < t) (hu : t < 11/10) (hs : 0 < S)
    (k : ℕ) (v : Bool)
    (err : |z - (B - S * (1 + contrast t (mul (ThreeBody.EncounterWord.code v)
      (lower k)) / (t+1)))| ≤ S/256) :
    let m := B - S * (1 + (-t-(1+t*k/6) + 1/12)/(t+1))
    if v then z < m - S/32 else m + S/32 < z := by
  have base : -t-(1+t*k/6) = contrast t (lower k) := by
    simp [contrast,lower]
    ring
  rw [base]
  exact readout ht hu hs k v err

theorem paired {α : Type} (f : α → Bool) :
    Function.Bijective (fun w : α × Bool => (w.1, xor w.2 (f w.1))) ∧
    ∀ w : α × Bool, xor w.2 (xor w.2 (f w.1)) = f w.1 :=
  ⟨(transport f).1.bijective, (transport f).2⟩

theorem basis {r : ℕ} (G : (Fin r → Bool) → Bool)
    (same : ∀ (x : Fin r → Bool) i,
      xor (G x) (G (Function.update x i (!x i))) =
      xor (G (fun _ => false)) (G (Function.update (fun _ => false) i true)))
    (l : List (Fin r)) :
    let o : Fin r → Bool := fun _ => false
    G (l.foldl (fun x i => Function.update x i (!x i)) o) =
      l.foldl (fun b i => xor b (xor (G o) (G (Function.update o i true)))) (G o) :=
  reuse G (fun x i => Function.update x i (!x i)) (fun _ => false) same l _

end Review.DelayTransport
