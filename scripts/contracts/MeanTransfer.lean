import ThreeBody.MeanTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Review.MeanTransfer
open Set Finset

/-- A coordinate, mean, or signed clock comparison from cell samples.
Only the elementary time differences are supplied, not block averages. -/
theorem readout {X : Type*} (x : ℕ → X) (t : ℕ → ℝ) (m : ℕ)
    {h : ℝ} (pos : 0 < h) (start : t 0 = 0)
    (U : ℕ → X → X → ℝ → ℝ) (e : ℝ) (δ : ℕ → ℝ) (F : X → ℝ → ℝ)
    (base : ∀ i < 2^m, let a := (t (i+1)-t i)/h;
      a ∈ Icc (0:ℝ) 1 ∧ U 0 (x i) (x (i+1)) a ≤ e)
    (join : ∀ j < m, ∀ x y z : X, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      U (j+1) x z ((a+b)/2) ≤ U j x y a + U j y z b + δ j)
    (last : ∀ y, ∀ a ∈ Icc (0:ℝ) 1, F y a ≤ U m (x 0) y a) :
    F (x (2^m)) (t (2^m)/(2^m*h)) ≤
      2^m*e + ∑ k ∈ range m, 2^(m-1-k) * δ k := by
  obtain ⟨ha,hu⟩ := ThreeBody.MeanTransfer.telescope x t pos m U e δ
    (fun i hi => by simpa [ThreeBody.MeanTransfer.rate] using base i hi)
    join m le_rfl 0 (by simp)
  simpa [ThreeBody.MeanTransfer.rate, ThreeBody.MeanTransfer.loss,start] using
    (last _ _ ha).trans hu

/-- Arbitrary sequences of successful comparisons can be merged: a
third distinct surviving interval of the same scale is impossible. -/
theorem two {w s : ℝ} (hw : 0 < w) (i j k : ℕ) (ij : i < j) (jk : j < k)
    (inside : ∀ a ∈ ({i,j,k} : Set ℕ), a*w/2 < s ∧ s < a*w/2+w) : False := by
  have := ThreeBody.MeanTransfer.frontier hw (inside k (by simp)).1 (inside i (by simp)).2
  omega

/-- At each of three tests hold the competitor's end and rate fixed.
The second trajectory may reach the requested date at a different time. -/
theorem neighbor {X : Type*} (s r : X) (P Q U : X → ℝ)
    (t f : ℝ → ℝ) (l h S ans τ M : ℝ)
    (mono : Monotone t) (target : t S = 1) (hm : 0 ≤ M)
    (speed : ∀ a b, a ≤ b → |f b-f a| ≤ M*(b-a))
    (links : P r ≤ 0 ∧ Q r ≤ 0 ∧ U r ≤ 0)
    (close : P s-P r < τ ∧ Q s-Q r < τ ∧ U s-U r < τ)
    (below : t l-1+τ ≤ P s) (above : 1-t h+τ ≤ Q s)
    (read : |f l-ans| ≤ τ+U s) :
    l < S ∧ S < h ∧ |f S-ans| ≤ M*(h-l)+2*τ := by
  rcases links with ⟨a,b,c⟩
  rcases close with ⟨d,e,g⟩
  exact ThreeBody.MeanTransfer.trap t mono target hm below above read
    (by linarith) (by linarith) (by linarith) (fun h _ => speed _ _ h)

/-- The three tests can use different grids and equations. Only
at launch does the competitor have to satisfy the enlarged kernel. -/
theorem grids {X : Type*} (flow : X → ℝ → X) (s r : X)
    (deg : ℕ → (X → ℝ) → Prop) (jet : ℕ → (X → ℝ) → X → ℝ)
    (D N δ : ℕ)
    (grow : ∀ f, deg D f → ∀ i ≤ N, deg (D+N*δ) (jet i f))
    (along : ∀ f, (∀ t, f (flow s t) = 0) →
      ∀ i ≤ N, ∀ t, jet i f (flow s t) = 0)
    (order : ∀ f, deg D f → (∀ i ≤ N, jet i f r = 0) →
      ∀ t, f (flow r t) = 0)
    (pin : ∀ f, deg (D+N*δ) f → (∀ t, f (flow s t) = 0) → f r = 0)
    (K : Fin 3 → X → Prop)
    (cover : ∀ i x, (∀ f, deg D f → (∀ t, f (flow s t) = 0) → f x = 0) → K i x)
    (dates : Fin 3 → ℕ → ℝ) :
    ∀ i j, K i (flow r (dates i j)) :=
  fun i j => cover i _ (ThreeBody.MeanTransfer.propagate flow deg jet s r D
    (D+N*δ) N grow along order pin (dates i j))

end Review.MeanTransfer
