module
public import EulerSwitch
public import WindowLocal.BlockMargin
import Mathlib.Tactic.Linarith

/-! TB-240. Apply the launch margin obstruction to the actual two-branch
machine. The real comparison start is never an input to the machine. -/
@[expose] public noncomputable section
namespace ThreeBody.Foundation.EulerTail.Precision
open Local Local.BlockArc Local.BlockCheck Local.BlockLearn Local.BlockLearn.Binary
open Local.BlockMargin Local.EndpointTensor.Machine Local.EndpointDiscovery Set

theorem required_header {n : ℕ} (hn : 1 ≤ n) (c : Candidate) (h : ℕ) (y : Answer)
    (pass : check (circle n) c = some y) (bits : Header c h) : 3*n ≤ 9*h+5 := by
  let q := circle n
  let x := fun t => unpack (orbit t)
  let v := fun t => unpack (spin t)
  let u := fun t => unpack (revX (turnDate n) t)
  let w := fun t => unpack (revV (turnDate n) t)
  let b : Local.Spatial.Input := ⟨q.input.m,u 0,w 0⟩
  have ref : Switch.PathBox q x v := box (circular_ok n)
  have alt : Switch.PathBox q u w := box (reverse_ok (window n).1)
  have pos : 0 ≤ (q.T:ℝ) := by simp [q,circle]
  have first : Local.Spatial.Clip.Flight
      (BlockArc.launch q.input (decide ((q.T:ℝ) < 0))) x v |(q.T:ℝ)| := by
    rw [abs_of_nonneg pos,decide_eq_false (not_lt.mpr pos)]
    exact ⟨ref.sol,(launch n).2.1,(launch n).2.2⟩
  have second : Local.Spatial.Clip.Flight
      (BlockArc.launch b (decide ((q.T:ℝ) < 0))) u w |(q.T:ℝ)| := by
    rw [abs_of_nonneg pos,decide_eq_false (not_lt.mpr pos)]
    exact ⟨alt.sol,rfl,rfl⟩
  refine separation_cost first second rfl ?_ ?_ pass bits
  · have zero := left_mem_Icc.mpr pos
    have close := early hn 0 zero_le_one
    have d := Switch.close (ulp_pos (3*n)).le (ref.bound _ zero) (alt.bound _ zero)
      (fun i j => (coordinate _ _ i j).trans close.1)
      (fun i j => (coordinate _ _ i j).trans close.2)
      (ref.sol.apart _ zero) (alt.sol.apart _ zero)
    rw [← show x 0 = q.input.p from (launch n).2.1,
      ← show v 0 = q.input.v from (launch n).2.2]
    exact d
  · rw [abs_of_nonneg pos]
    simp only [x,u,q,circle,Rat.cast_natCast,gap_eq,constant,ulp]
    linarith only [separated n]

theorem every_block {n : ℕ} (hn : 1 ≤ n) (c : Candidate) (y : Answer)
    (pass : check (circle n) c = some y) : 3*n ≤ 9*candidate.len c+5 :=
  required_header hn c _ y pass (serialized c)

theorem paid_date {e : Engine} {P : Polynomial ℕ} (run : BodyRuns (race fallback) e P)
    {n t : ℕ} {y : Answer} (out : Outputs e (circle n) y t) :
    n ≤ 18*t.sqrt+13 := by
  by_cases hn : 1 ≤ n
  · rcases runtime run out (required_header hn) with h|h
    · have le : n ≤ t.sqrt := by simpa [circle] using h
      omega
    · omega
  · omega

open Filter Polynomial

theorem no_uniform_bound {e : Engine} {P : ℕ[X]} (run : BodyRuns (race fallback) e P)
    (Q : ℕ[X]) :
    ∀ᶠ j : ℕ in atTop, ∀ y t, Outputs e (circle (2^j)) y t →
      Q.eval (query.len (circle (2^j))) < t := by
  filter_upwards [Switch.superpolynomial (circle 0) (18*Q+13)] with j small
  intro y t out
  have le := paid_date run out
  have lim : 18*Q.eval (query.len (circle (2^j)))+13 < 2^j := by
    simpa only [eval_add,eval_mul,eval_ofNat,circle,Nat.cast_pow,Nat.cast_ofNat] using small
  have := Nat.sqrt_le_self t
  omega

end ThreeBody.Foundation.EulerTail.Precision
