import Newton
import ThreeBody.EndpointTurn

noncomputable section
namespace Review.EndpointTurn
open Set ThreeBody

variable {m : Fin 3 → ℝ} {x v : History} {a t b A K : ℝ}

def U (m : Fin 3 → ℝ) (p : State) :=
  m 0*m 1 / distance (p 0) (p 1) + m 0*m 2 / distance (p 0) (p 2) +
    m 1*m 2 / distance (p 1) (p 2)

def E (m : Fin 3 → ℝ) (p w : State) := (∑ i, m i / 2 * ∑ k, w i k * w i k) - U m p

def D (m : Fin 3 → ℝ) (p w : State) := ∑ i, m i * ∑ k, p i k * w i k

theorem sample (h : newton m (Icc a t) x v) (ha : a < t) :
    ∃ s ∈ Ioo a t, U m (x s) * (t-a) =
      (D m (x t) (v t) - 2*t*E m (x t) (v t)) -
      (D m (x a) (v a) - 2*a*E m (x a) (v a)) := by
  simpa only [U,E,D,distance,energy,VirialClock.potential,LaunchVariation.pair,dot,
    binding,separation,div_eq_mul_inv] using
    ThreeBody.EndpointTurn.sample ((equations ..).mpr h) ha

abbrev Vector := Fin 3 → ℝ

theorem speed (y w J l : Vector) (ν d u : ℝ)
    (hd : d = u + ν * ∑ k, y k*w k)
    (hj : J = l + ν • ![y 1*w 2-y 2*w 1, y 2*w 0-y 0*w 2, y 0*w 1-y 1*w 0]) :
    ν^2 * (∑ k, y k^2) * (∑ k, w k^2) = (d-u)^2 + ∑ k, (J k-l k)^2 := by
  have e := ThreeBody.EndpointTurn.exterior y w ν d J u l hd hj
  rw [mul_pow,length_sq,length_sq,length_sq] at e
  simpa only [dot,Pi.sub_apply,sq] using e

def gap (x : History) (i j : Fin 3) (s : ℝ) :=
  distance (x s i) (x s j)^2 / 2

def pull (m : Fin 3 → ℝ) (p : State) (i k : Fin 3) :=
  ∑ j ∈ Finset.univ.erase i, m j * (p j k - p i k) / distance (p i) (p j)^3

theorem isolated {i j : Fin 3} (ij : i ≠ j) (h : newton m (Icc a b) x v)
    (ha : a < t) (ht : t < b) (hi : gap x i j t < gap x i j a)
    (force : (∀ s ∈ Icc t b, gap x i j s ≤ gap x i j t) → ∀ s ∈ Icc t b,
      K ≤ (∑ k, (v s j k-v s i k)^2) +
        ∑ k, (x s j k-x s i k)*(pull m (x s) j k-pull m (x s) i k))
    (small : 8*gap x i j t < K*(b-t)^2) :
    ∃ s ∈ Ioo a b, gap x i j s ≤ gap x i j t ∧ IsLocalMin (gap x i j) s := by
  apply ThreeBody.EndpointTurn.isolated ij ((equations ..).mpr h) ha ht hi _ small
  simpa only [gap,halfSquare,bend,dot,pull,← Finset.filter_ne,Finset.sum_filter,
    distance,separation,accel,Pi.sub_apply,ne_eq,ite_not,sq] using force

theorem crowded {f g : ℝ → ℝ} (h : newton m (Icc a b) x v) (ha : a < t) (ht : t < b)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (hf : f t < f a) (hg : g t < g a)
    (bounds : ∀ s ∈ Icc t b, f s ≤ f t → g s ≤ g t →
      D m (x s) (x s) ≤ A ∧ K ≤ 4*E m (x s) (v s) + 2*U m (x s))
    (small : 8*A < K*(b-t)^2) :
    ∃ s ∈ Ioo a b, (f s ≤ f t ∧ IsLocalMin f s) ∨ (g s ≤ g t ∧ IsLocalMin g s) := by
  apply ThreeBody.EndpointTurn.crowded ((equations ..).mpr h) ha ht cf cg hf hg _ small
  simpa only [U,E,D,distance,energy,VirialClock.potential,LaunchVariation.pair,dot,
    binding,separation,div_eq_mul_inv] using bounds

end Review.EndpointTurn
