module

public import ThreeBody.EndpointPolynomial
public import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-114. Simultaneous substitution for the endpoint and the
additive safety observables. Only `result` and `guard` see a launch.
The individual iterates in the proofs are not program inputs. -/
@[expose] public section
namespace ThreeBody.EndpointSquare
open BlockArc BlockLearn BlockCheck EndpointPolynomial

structure Packet where
  out : Map
  cost : Map

def square (p : Packet) : Packet where
  out i := replace p.out (p.out i)
  cost i := p.cost i ++ replace p.out (p.cost i)

def build (f : Map) (e : ℕ) : ℕ → Packet
  | 0 => ⟨f,fun i => power (var i) e⟩
  | j+1 => square (build f e j)

def applyMap (f : Map) (x : Start) : Start := fun i => atQ x (f i)

theorem output (f : Map) (e j : ℕ) (x : Start) :
    applyMap (build f e j).out x = (applyMap f)^[2^j] x := by
  induction j generalizing x with
  | zero => simp [build]
  | succ j ih =>
    rw [pow_succ,mul_two,Function.iterate_add_apply,← ih,← ih]
    funext i
    simp [applyMap,atQ,build,square]
    rfl

theorem charge (f : Map) (e j : ℕ) (x : Start) (i : Coord) :
    atQ x ((build f e j).cost i) =
      ∑ k ∈ Finset.range (2^j), ((applyMap f)^[k] x i)^e := by
  induction j generalizing x with
  | zero => simp [build,atQ]
  | succ j ih =>
    let p := build f e j
    have split : atQ x ((build f e (j+1)).cost i) =
        atQ x (p.cost i) + atQ (applyMap p.out x) (p.cost i) := by
      simp [build,square,atQ,p]
      rfl
    rw [split,pow_succ,mul_two,Finset.sum_range_add]
    unfold p
    rw [ih,output,ih]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_comm,Function.iterate_add_apply]

structure Plan where
  box : ℕ
  n : ℕ
  d : ℕ

namespace Plan
variable (a : Plan) (q : Query)

def B : ℚ := a.box
def R : ℚ := 4*a.B
def N : ℕ := 2^a.n
def h : ℚ := q.T / 2^a.n
def exponent := 2*(a.n+1)
def err (k : ℕ) : ℚ := (11*a.R)^k * (1/2^a.d)
def short := jet q.m (a.h q) a.d
def packet := build (a.short q) a.exponent a.n
def result : Answer :=
  fun i => atQ (BlockLearn.launch q a.d) ((a.packet q).out (.inl i))
def guard (i : Coord) : ℚ :=
  atQ (BlockLearn.launch q a.d) ((a.packet q).cost i)

def Test : Prop :=
  (∀ i, 0 < q.m i) ∧ (∀ i j, i ≠ j → 0 < q.square i j) ∧
  1 ≤ a.B ∧ 5*(|a.h q| * size q.m)*a.R^5 ≤ 1/4 ∧
  a.err a.N ≤ q.tolerance ∧
  ∀ i, a.guard q i ≤ (2*a.B)^a.exponent

instance : Decidable (a.Test q) := by unfold Test; infer_instance

/- The following sequence is for reasoning about substitution. -/
noncomputable def point (k : ℕ) : Z :=
  lift ((applyMap (a.short q))^[k] (BlockLearn.launch q a.d))

theorem initial (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    ‖a.point q 0 - EndpointRelation.start q‖ ≤ (a.err 0 : ℝ) := by
  have eq : (a.err 0 : ℝ) = ulp a.d := by simp [err,ulp]
  rw [eq]
  exact (pi_norm_le_iff_of_nonneg (ulp_pos _).le).mpr (launch_error q a.d apart)

theorem next (k : ℕ) (i : Coord) :
    a.point q (k+1) i =
      ∑ j ∈ Finset.range (a.d+1), MvPolynomial.eval (a.point q k) (Cell.poly q.m (a.h q) j i) := by
  unfold point
  rw [Function.iterate_succ_apply']
  simp only [applyMap,lift,short,atQ_real,denote_jet,map_sum]

theorem result_eq (i : Physical) : (a.result q i : ℝ) = a.point q a.N (.inl i) := by
  change (applyMap (build _ _ _).out _ (.inl i) : ℝ) = _
  rw [output]
  rfl

theorem guard_eq (i : Coord) :
    (a.guard q i : ℝ) = ∑ k ∈ Finset.range a.N, |a.point q k i|^a.exponent := by
  rw [guard,packet,charge,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Rat.cast_pow,exponent,pow_mul,pow_mul,sq_abs]
  rfl

theorem guarded (test : a.Test q) {k : ℕ} (hk : k < a.N) :
    ‖a.point q k‖ ≤ 2*(a.B:ℝ) := by
  have hb : (1:ℝ) ≤ a.B := by exact_mod_cast test.2.2.1
  apply (pi_norm_le_iff_of_nonneg (by linarith : (0:ℝ) ≤ 2*a.B)).mpr
  intro i
  have h : (a.guard q i : ℝ) ≤ (2*(a.B:ℝ))^a.exponent := by
    exact_mod_cast test.2.2.2.2.2 i
  rw [guard_eq] at h
  rw [Real.norm_eq_abs]
  by_contra! high
  have bad := pow_lt_pow_left₀ high (by linarith : (0:ℝ) ≤ 2*a.B)
    (show a.exponent ≠ 0 by unfold exponent; omega)
  exact bad.not_ge ((Finset.single_le_sum
    (f := fun j => |a.point q j i|^a.exponent) (fun _ _ => by positivity)
    (Finset.mem_range.mpr hk)).trans h)

theorem affordable (inside : ∀ k < a.N, ‖a.point q k‖ ≤ (a.B:ℝ)) (i : Coord) :
    a.guard q i ≤ (2*a.B)^a.exponent := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [guard_eq,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,mul_pow]
  have nn : 0 ≤ (a.B:ℝ) := by unfold B; positivity
  calc
    _ ≤ ∑ _k ∈ Finset.range a.N, (a.B:ℝ)^a.exponent := by
      apply Finset.sum_le_sum
      intro k hk
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((norm_le_pi_norm _ _).trans (inside k (Finset.mem_range.mp hk))) _
    _ = (2:ℝ)^a.n * (a.B:ℝ)^a.exponent := by simp [N]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by unfold exponent; omega)) (by positivity)

end Plan
end ThreeBody.EndpointSquare
