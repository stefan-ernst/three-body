module

public import ThreeBody.EndpointMeshDelay
import ThreeBody.SpatialNewton
import ThreeBody.BlockWireSize
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! TB-108. Keep the date and precision fixed, and shrink the launch.
The dynamics commute with this change of units, whereas the first
passing index in the completeness enumeration grows exponentially. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Mesh
open BlockCheck BlockLearn.Binary Spatial Spatial.Clip Polynomial Filter Topology
open BlockLearn (Bits)

def shrink (q : Query) (n : ℕ) : Query :=
  {q with m := fun i => q.m i / (2^n)^3
          x := fun i k => q.x i k / 2^n
          v := fun i k => q.v i k / 2^n}

theorem linear (q : Query) (n : ℕ) :
    query.len (shrink q n) ≤ 22*(4*(query.len q+n*3)+7)+(q.p+1) := by
  have bits := (BlockLearn.Binary.Trial.fields q).1
  apply query_len (q := shrink q n) (h := query.len q+n*3)
  exact ⟨fun i => (bits.mass i).div ((Bits.two n).pow 3),
    fun i k => ((bits.pos i k).div (Bits.two n)).mono (by omega),
    fun i k => ((bits.vel i k).div (Bits.two n)).mono (by omega),
    bits.date.mono (Nat.le_add_right ..)⟩

private theorem positions (q : Query) (n : ℕ) :
    (shrink q n).input.p = ((2:ℝ)^n)⁻¹ • q.input.p := by
  funext i k
  simp [Query.input,shrink,div_eq_inv_mul]

private theorem force (m : Body → ℝ) (x : Triple) {s : ℝ} (hs : 0 < s) (i k : Body) :
    accel (fun j => m j / s^3) (s⁻¹ • x) i k = s⁻¹ * accel m x i k := by
  rw [accel,accel,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rw [mul_zero]
  · rw [scaled _ hs]
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    field_simp

theorem ordinary {q : Query} (h : (q.T:ℝ) ∈ domain q.input) (n : ℕ) :
    (q.T:ℝ) ∈ domain (shrink q n).input := by
  obtain ⟨x,v,arc⟩ := h
  let s := (2:ℝ)^n
  have hs : 0 < s := by unfold s; positivity
  have mass : (shrink q n).input.m = fun i => q.input.m i / s^3 := by
    funext i
    simp [Query.input,shrink,s]
  refine ⟨fun t => s⁻¹ • x t,fun t => s⁻¹ • v t,?_,?_,?_⟩
  · rw [mass]
    refine ⟨fun i => div_pos (arc.sol.positive i) (pow_pos hs _),?_,?_,?_⟩
    · intro t ht i j ne
      rw [scaled _ hs]
      exact div_pos (arc.sol.apart t ht i j ne) hs
    · intro t ht i k
      exact (arc.sol.velocity t ht i k).const_mul s⁻¹
    · intro t ht i k
      rw [force _ _ hs]
      exact (arc.sol.gravity t ht i k).const_mul s⁻¹
  · rw [arc.pos,positions]
  · rw [arc.speed]
    funext i k
    simp [Query.input,shrink,s,div_eq_inv_mul]

theorem exponential {q : Query} {n i : ℕ} {oracle : Request.Solver} {d : EndpointDomain.Data}
    (ok : Signs.Answers oracle) (hit : Signs.run (shrink q n) i oracle = some d)
    (a b : Body) (ne : a ≠ b) :
    (2:ℝ)^n / separation (q.input.p a) (q.input.p b) + 1 < (i:ℝ) ∧
      i ≤ Storage.recordWire.list.list.len (Request.log (shrink q n) i (Signs.ask oracle)) := by
  have bound := scan_delay (Signs.checker ok) hit a b ne
  rwa [positions,scaled _ (by positivity),inv_div] at bound

private theorem slower (P : ℕ[X]) :
    Tendsto (fun n : ℕ => ((P.eval n : ℕ):ℝ) / 2^n) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add _ _ a b =>
    simpa only [eval_add,Nat.cast_add,add_div,add_zero] using a.add b
  | monomial n c =>
    simpa only [eval_monomial,Nat.cast_mul,Nat.cast_pow,mul_div_assoc,mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1:ℝ) < 2)).const_mul (c:ℝ)

theorem gap_cost (q : Query) (h : (q.T:ℝ) ∈ domain q.input) (P : ℕ[X]) :
    ∀ᶠ n : ℕ in atTop, let u := shrink q n
      ((P.eval (query.len u) : ℕ):ℝ) < (separation (u.input.p 0) (u.input.p 1))⁻¹ := by
  let r := separation (q.input.p 0) (q.input.p 1)
  have pos : 0 < r := by
    obtain ⟨x,v,a⟩ := h
    unfold r
    rw [← a.pos]
    exact a.sol.apart 0 Set.left_mem_uIcc 0 1 (by decide)
  let B : ℕ[X] := 22*(4*(C (query.len q)+X*3)+7)+(C q.p+1)
  filter_upwards [(slower (P.comp B)).eventually (gt_mem_nhds (inv_pos.mpr pos))] with n small
  have bound : query.len (shrink q n) ≤ B.eval n := by
    simpa only [B,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat] using linear q n
  rw [eval_comp] at small
  have lt : ((P.eval (B.eval n) : ℕ):ℝ) < (2:ℝ)^n / r := by
    rw [div_eq_inv_mul]
    exact (div_lt_iff₀ (by positivity)).mp small
  dsimp only
  rw [positions,scaled _ (by positivity),inv_div]
  exact lt_of_le_of_lt (by exact_mod_cast Engine.monotone P bound) lt

/-- Every truthful oracle eventually succeeds, but every successful
prefix exceeds any given polynomial in the original query length. -/
theorem obstruction (q : Query) (h : (q.T:ℝ) ∈ domain q.input) (P : ℕ[X]) :
    ∀ᶠ n : ℕ in atTop, ∀ oracle, Signs.Answers oracle →
      (∃ i d, Signs.run (shrink q n) i oracle = some d) ∧
      ∀ i d, Signs.run (shrink q n) i oracle = some d →
        P.eval (query.len (shrink q n)) < i ∧
        i ≤ Storage.recordWire.list.list.len (Request.log (shrink q n) i (Signs.ask oracle)) := by
  filter_upwards [gap_cost q h P] with n small
  intro oracle ok
  refine ⟨(Signs.exists_iff _ ok).mpr (ordinary h n),?_⟩
  intro i d hit
  obtain ⟨late,history⟩ := scan_delay (Signs.checker ok) hit 0 1 (by decide)
  exact ⟨by exact_mod_cast (small.trans (lt_add_one _)).trans late,history⟩

end ThreeBody.EndpointDiscovery.Mesh
