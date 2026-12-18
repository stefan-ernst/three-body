module
public import ThreeBody.BlockSites

/-! TB-70. Execute the six network tests and the complete shared
checker, including the rejecting branch, on the original binary input. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire BlockArc BlockColumns BlockTrain BlockCheck
namespace Sites
namespace Built

theorem three {f : (x : Case) → Body → Poly x.2.n}
    (h : ∀ i, Built (fun x => f x i)) : Built (fun x => sum3 (f x)) :=
  ((h 0).add (h 1)).add (h 2)
theorem coords {f : (x : Case) → Coord → Poly x.2.n}
    (h : ∀ i, Built (fun x => f x i)) : Built (fun x => sumZ (f x)) := by
  unfold sumZ
  apply add; apply add
  · apply three; intro i; apply three; intro k; exact h _
  · apply three; intro i; apply three; intro k; exact h _
  · apply three; intro e; exact h _

theorem cubed {p : Spec} (a : Built p) : Built (fun x => cube (p x)) := (a.mul a).mul a

theorem trial (i : Coord) : Built (fun x => x.2.cores.trial x.2.r i) :=
  (Y i).add ((var i).scale radius)

theorem field (i : Coord) : Built (fun x => rhs x.1.m (x.2.cores.trial x.2.r) i) := by
  rcases i with ((⟨i,k⟩|⟨i,k⟩)|e)
  · exact trial (.inl (.inr (i,k)))
  · simp only [rhs]
    apply three
    intro j
    by_cases h : i = j
    · simp only [h,↓reduceIte]; exact const _
    · simp only [h,↓reduceIte]
      exact (((trial (.inl (.inl (j,k)))).sub (trial (.inl (.inl (i,k))))).scale
        (input.map (Input.massAt j))).mul (trial (.inr (edgeId i j))).cubed
  · simp only [rhs]
    refine ((trial (.inr e)).cubed.scale (src.constant rat (-1))).mul ?_
    apply three
    intro k
    exact ((trial (.inl (.inl (right e,k)))).sub (trial (.inl (.inl (left e,k))))).mul
      ((trial (.inl (.inr (right e,k)))).sub (trial (.inl (.inr (left e,k)))))

theorem residual (i : Coord) :
    Built (fun x => x.2.cores.defect x.1.m x.1.σ x.2.rate x.2.r i) := by
  unfold Arrays.defect
  refine (((field i).scale (input.map Input.direction)).sub ((Y i).deriv.scale rate)).sub ?_
  apply coords
  intro j; exact (A i j).mul ((var j).scale radius)

theorem backward (i j : Coord) : Built (fun x => x.2.cores.backward x.2.rate i j) := by
  unfold Arrays.backward
  refine ((K i j).deriv.scale rate).add ?_
  apply coords
  intro k; exact (K i k).mul (A k j)

theorem diagonal (i j : Coord) : Built (fun x => x.2.cores.diagonal i j) :=
  (const (if i = j then 1 else 0)).sub (K i j).diag

end Built

theorem passes : src.Checks (fun x =>
    x.2.cores.passes x.1.m x.1.σ x.2.rate x.2.r x.2.M x.2.ε x.2.B) := by
  unfold Arrays.passes
  refine Scope.Checks.and ?_ (Scope.Checks.and ?_ (Scope.Checks.and ?_
    (Scope.Checks.and ?_ (Scope.Checks.and ?_ ?_))))
  · apply Scope.Checks.all; intro i; exact (Built.Y i).joinTest
  · apply Scope.Checks.all; intro i; apply Scope.Checks.all; intro j
    exact (Built.K i j).joinTest
  · apply Scope.Checks.all; intro i
    exact (Built.residual i).orderTest defect
  · apply Scope.Checks.all; intro i; apply Scope.Checks.all; intro j
    exact (Built.K i j).orderTest (bound.qdiv (src.constant rat 21))
  · apply Scope.Checks.all; intro i; apply Scope.Checks.all; intro j
    exact (Built.backward i j).orderTest (epsilon.qdiv (src.constant rat 21))
  · apply Scope.Checks.all; intro i; apply Scope.Checks.all; intro j
    exact (Built.diagonal i j).orderTest (src.constant rat (1/2/21))

theorem tests : Trial.Tests := by
  have a := Pass.pull passes (fun x : Trial.Data => (x.2,Trial.build x))
  apply a.congr
  · intro x; simp only [Scope.word,src,fields,Trial.unpack,Trial.facts,Report.ofCandidate]
  · intro x; simp only [Trial.facts,Report.ofCandidate]

end Sites

namespace Trial
theorem checked_program : Verifier := verifier Sites.tests
theorem from_columns (c : Columns) : ∃ (e : Engine) (p : Polynomial ℕ), e.Trial p :=
  remaining c Sites.tests
end Trial
end ThreeBody.BlockLearn.Binary
