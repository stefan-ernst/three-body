module
public import ThreeBody.BlockFeatureRun

/-! TB-70. Evaluate a requested coefficient of the quintic RHS
from the available prefix. Every inner summation stays in the prefix. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Scope
open Wire BlockArc
variable {ι : Type} {s : Scope ι} {n : ι → ℕ} {a b : ι → Cell.Seq}

def SeqAt (s : Scope ι) (n : ι → ℕ) (a : ι → Cell.Seq) :=
  ∀ (κ : Type) (t : Scope κ) (f : κ → ι) (k : κ → ℕ),
    t.Has s.wire (fun j => s.input (f j)) → t.Has unary k → (∀ j, k j ≤ n (f j)) →
    t.Has rat (fun j => a (f j) (k j))

namespace SeqAt
theorem sub (h : s.SeqAt n a) (g : s.SeqAt n b) :
    s.SeqAt n (fun i => a i - b i) := by
  intro κ t f k u v e
  exact (h κ t f k u v e).qsub (g κ t f k u v e)

theorem conv (h : s.SeqAt n a) (g : s.SeqAt n b) :
    s.SeqAt n (fun i => Cell.conv (a i) (b i)) := by
  intro κ t f k u v e
  let d (i : κ) := k i + 1
  have j := t.counter d
  have l := h _ (t.each d) (fun p => f p.1) (fun p => p.2.val) (u.up d) j
    (fun p => (Nat.le_of_lt_succ p.2.isLt).trans (e p.1))
  have r := g _ (t.each d) (fun p => f p.1) (fun p => k p.1 - p.2.val) (u.up d)
    ((v.up d).sub j) (fun p => (Nat.sub_le ..).trans (e p.1))
  refine (Has.sum (n := d) (a := fun i j => a (f i) j.val * b (f i) (k i - j.val))
    (v.map Fast.succ) (l.qmul r)).congr ?_
  intro i
  simp only [Cell.conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Fin.sum_univ_eq_sum_range (fun j => a (f i) j * b (f i) (k i-j)) _

theorem cube (h : s.SeqAt n a) : s.SeqAt n (fun i => Cell.cube (a i)) := (h.conv h).conv h
theorem top (h : s.SeqAt n a) (k : s.Has unary n) : s.Has rat (fun i => a i (n i)) :=
  h _ s id n s.start k (fun _ => le_rfl)
end SeqAt

theorem Has.sumFixed {κ : Type} (t : Finset κ) {a : ι → κ → ℚ}
    (h : ∀ j, s.Has rat (fun i => a i j)) : s.Has rat (fun i => ∑ j ∈ t, a i j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.constant rat 0
  | @insert i t hi ih => exact ((h i).qadd ih).congr fun _ => (Finset.sum_insert hi).symm

theorem rhs {z : ι → ℕ → Start} {x : ι → Trial.Data}
    (u : s.Has Trial.data x) (k : s.Has unary n)
    (v : s.Has state.list (fun i => List.ofFn fun j : Fin (n i+1) => z i j.val))
    (c : Coord) : s.Has rat (fun i => Cell.rhs (x i).2.m (fun j l => z i l j) c (n i)) := by
  have h (j : Coord) : s.SeqAt n (fun i l => z i l j) := by
    intro κ t f l ctx b e
    exact ((v.pull (a := f) ctx).atFn state_scan
      (j := fun p => ⟨l p,Nat.lt_succ_of_le (e p)⟩) b).coord j
  rcases c with ((⟨i,r⟩|⟨i,r⟩)|e)
  · exact (h (.inl (.inr (i,r)))).top k
  · simp only [Cell.rhs]
    apply Has.sumFixed; intro j
    by_cases eq : i = j
    · simp only [eq,↓reduceIte]; exact s.constant rat 0
    · simp only [eq,↓reduceIte]
      have d := (h (.inl (.inl (j,r)))).sub (h (.inl (.inl (i,r))))
      exact (u.map ((Input.massAt j).comp Trial.input)).qmul
        ((d.conv (h (.inr (edgeId i j))).cube).top k)
  · simp only [Cell.rhs]
    apply Has.map (k := Fraction.neg)
    apply Has.sumFixed; intro r
    have p := (h (.inl (.inl (right e,r)))).sub (h (.inl (.inl (left e,r))))
    have d := (h (.inl (.inr (right e,r)))).sub (h (.inl (.inr (left e,r))))
    exact ((h (.inr e)).cube.conv (p.conv d)).top k

end ThreeBody.BlockLearn.Binary.Scope
