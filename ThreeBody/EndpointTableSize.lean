module

public import ThreeBody.EndpointTableBits
public import ThreeBody.EndpointTableSearch
public import ThreeBody.EndpointWordCount
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-117. One polynomial per fixed ordinary input. Sum actual wire
lengths through every level and attempt up to the uniform stop. -/
@[expose] public section
namespace ThreeBody.EndpointTensor
open BlockArc BlockLearn BlockCheck Spatial.Clip Polynomial Finset
open EndpointSquare (decode)

private def Poly (f : ℕ → ℕ) := ∃ P : ℕ[X], ∀ p, f p ≤ P.eval p

namespace Poly
variable {f g : ℕ → ℕ}

private theorem fixed (n : ℕ) : Poly (fun _ => n) := ⟨C n,by simp⟩
private theorem arg : Poly (fun p => p) := ⟨X,by simp⟩

private theorem add (a : Poly f) (b : Poly g) : Poly (fun p => f p + g p) := by
  obtain ⟨P,h⟩ := a
  obtain ⟨Q,k⟩ := b
  exact ⟨P+Q,fun p => by rw [eval_add]; exact Nat.add_le_add (h p) (k p)⟩

private theorem mul (a : Poly f) (b : Poly g) : Poly (fun p => f p * g p) := by
  obtain ⟨P,h⟩ := a
  obtain ⟨Q,k⟩ := b
  exact ⟨P*Q,fun p => by rw [eval_mul]; exact Nat.mul_le_mul (h p) (k p)⟩

private theorem many (n : ℕ) {F : ℕ → ℕ → ℕ} (a : ∀ i, Poly (F i)) :
    Poly (fun p => ∑ i ∈ range n, F i p) := by
  induction n with
  | zero => simpa using fixed 0
  | succ n ih => simp_rw [sum_range_succ]; exact ih.add (a n)

private theorem wide (a : Poly f) : Poly (fun p => width (f p)) := by
  obtain ⟨P,h⟩ := a.add (fixed 1)
  exact ⟨P^21,fun p => by rw [eval_pow]; exact Nat.pow_le_pow_left (h p) _⟩

private theorem price {k : ℕ → ℕ} (a : Poly f) (b : Poly g) (c : Poly k) :
    Poly (fun p => cost (f p) (g p) (k p)) := by
  have u := a.add (fixed 1)
  have v := ((u.add u).add (fixed 1)).add ((c.add u).add (fixed 1))
  exact a.wide.mul ((b.add ((fixed 21).mul (a.mul v))).add (fixed 1))

private theorem deg (e n : ℕ) (a : Poly f) : Poly (fun p => order (f p) e n) := by
  induction n with
  | zero => exact (((fixed 5).mul a).add (fixed 1)).add (fixed e)
  | succ n ih => exact ih.mul ih

private theorem bits (L e n : ℕ) (a : Poly f) : Poly (fun p => height L (f p) e n) := by
  induction n with
  | zero =>
    have k := (deg e 0 a).add (fixed 1)
    have m := (fixed L).add k
    have u := a.add (fixed 1)
    have r := (((fixed 7).mul m).add ((fixed 5).mul u)).add (fixed 10)
    have y := (a.mul a).add ((fixed L).mul (((fixed 7).mul a).add (fixed 1)))
    exact ((u.add ((r.mul a).add m)).add y).add (k.mul (fixed e))
  | succ n ih =>
    have d := deg e n a
    have y := d.price ih ((deg e (n+1) a).add (fixed 1))
    exact (y.add (d.price ih y)).add (fixed 1)

private theorem size (L e n : ℕ) (a : Poly f) : Poly (fun p => space L (f p) e n) := by
  have row := (fixed 21).mul (((fixed 4).mul (bits L e n a)).add (fixed 7))
  exact (deg e n a).wide.mul (row.add row)

end Poly

def volume (q : Query) (i p : ℕ) :=
  let a := plan i p
  if |a.h q| ≤ 1 then
    ∑ n ∈ range (a.n+1), (wire _).len (compile q.m (a.h q) a.d a.exponent n)
  else 0

theorem volume_poly (q : Query) (s : ℕ) :
    ∃ P : ℕ[X], ∀ p, ∑ i ∈ range (s+1), volume q i p ≤ P.eval p := by
  apply Poly.many (F := volume q)
  intro i
  let a := decode i
  let f := fun n p => space (scale q.m (a.h q)) (a.d+p) a.exponent n
  have b : Poly (fun p => ∑ n ∈ range (a.n+1), f n p) :=
    Poly.many _ (F := f) fun n => Poly.size _ _ _ ((Poly.fixed a.d).add Poly.arg)
  obtain ⟨P,h⟩ := b
  refine ⟨P,fun p => ?_⟩
  unfold volume
  dsimp only
  split
  · rename_i unit
    exact le_trans (sum_le_sum fun n _ => serialized q.m (a.h q) (a.d+p) a.exponent unit n) (h p)
  · exact Nat.zero_le _

theorem compressed (q : Query) (ordinary : (q.T:ℝ) ∈ domain q.input) :
    ∃ s, ∃ P : ℕ[X], ∀ p,
      First {q with p := p} s ∧ ∑ i ∈ range (s+1), volume q i p ≤ P.eval p := by
  obtain ⟨s,h⟩ := uniform q ordinary
  obtain ⟨P,size⟩ := volume_poly q s
  exact ⟨s,P,fun p => ⟨h p,size p⟩⟩

open Filter Topology

private theorem slower (P : ℕ[X]) :
    Tendsto (fun p : ℕ => ((P.eval p : ℕ):ℝ) / 12^p) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add _ _ a b =>
    simpa only [eval_add,Nat.cast_add,add_div,add_zero] using a.add b
  | monomial n c =>
    simpa only [eval_monomial,Nat.cast_mul,Nat.cast_pow,mul_div_assoc,mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1:ℝ) < 12)).const_mul (c:ℝ)

private theorem required {q : Query} {a : EndpointSquare.Plan} (h : a.Test q) : q.p ≤ a.d := by
  obtain ⟨_,_,box,_,fine,_⟩ := h
  have big : 1 ≤ 11*a.R := by rw [EndpointSquare.Plan.R]; linarith
  have le : (1:ℚ)/2^a.d ≤ 1/(10*2^q.p) :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ big)).trans fine
  have b := (one_div_le_one_div (by positivity) (by positivity)).mp le
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℚ) ≤ 10)).trans b)

/-- Eventually all encoded tables through the common stop take fewer
bits than there are list entries in just one original reciprocal jet.
This compares two concrete representations, not evaluation times. -/
theorem smaller (q : Query) (ordinary : (q.T:ℝ) ∈ domain q.input) :
    ∃ s, (∀ p, First {q with p := p} s) ∧
      ∀ᶠ p in atTop, ∀ a : EndpointSquare.Plan, a.Test {q with p := p} → ∀ e : Body,
        ∑ i ∈ range (s+1), volume q i p < (a.short q (.inr e)).length := by
  obtain ⟨s,P,h⟩ := compressed q ordinary
  refine ⟨s,fun p => (h p).1,?_⟩
  filter_upwards [(slower P).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with p hp
  intro a test e
  have small : ((P.eval p : ℕ):ℝ) < 12^p := by
    simpa using (div_lt_iff₀ (by positivity : (0:ℝ) < 12^p)).mp hp
  exact ((h p).2.trans_lt (by exact_mod_cast small : P.eval p < 12^p)).trans_le
    ((Nat.pow_le_pow_right (by decide) (required test)).trans
      (EndpointPolynomial.reciprocal_length e q.m (a.h q) a.d))

theorem representation (q : Query) {x v : Path 3} (sol : Arc q.input x v q.T) :
    ∃ s, ∃ P : ℕ[X], ∃ z : ℕ → Answer,
      (∀ p, First {q with p := p} s ∧ run {q with p := p} = some (z p) ∧
        ∑ i ∈ range (s+1), volume q i p ≤ P.eval p ∧
        BlockArc.distance (x q.T) (v q.T) (fun i => (z p i:ℝ)) ≤ 1/2^p) ∧
      Tendsto (fun p => BlockArc.distance (x q.T) (v q.T) (fun i => (z p i:ℝ)))
        atTop (𝓝 0) := by
  obtain ⟨s,P,h⟩ := compressed q ⟨x,v,sol⟩
  have answers (p : ℕ) := (exact_domain {q with p := p}).mp ⟨x,v,sol⟩
  choose z hz using answers
  have err (p : ℕ) : BlockArc.distance (x q.T) (v q.T) (fun i => (z p i:ℝ)) ≤ 1/2^p := by
    obtain ⟨y,u,other,_,bd⟩ := sound (hz p)
    obtain ⟨ex,ev⟩ := sol.unique other Set.right_mem_uIcc
    rw [ex,ev]
    exact bd
  refine ⟨s,P,z,fun p => ⟨(h p).1,hz p,(h p).2,err p⟩,?_⟩
  apply squeeze_zero (fun _ => Real.sqrt_nonneg _) err
  simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

end ThreeBody.EndpointTensor
