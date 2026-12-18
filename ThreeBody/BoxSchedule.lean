module

public import ThreeBody.BoxBuild
public import ThreeBody.PredictionNodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! TB-67. Locate a common *trial*, including its polynomial index,
and quantify compatibility of the actual paired network at its nodes. -/
@[expose] public noncomputable section
namespace ThreeBody.BoxCheck.Build
open BlockLearn BlockArc BlockColumns PredictionTarget BoxInterpolation

theorem node_near (q : Cell) {i : Key} (hi : i ∈ grid (order q)) :
    let y := fun j => q.corner j + 1/2^q.B * ((i j:ℚ)/order q)
    ‖embed q.corner - embed y‖ ≤ 1/2^q.B := by
  intro y
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have bound : i j ≤ order q :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hi j))
  have pos : 0 < order q := by unfold order; positivity
  simp only [Real.norm_eq_abs,Pi.sub_apply,embed,y,Rat.cast_add,Rat.cast_mul,Rat.cast_one,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow,sub_add_cancel_left,
    abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1/(2:ℝ)^q.B * (i j / (order q:ℝ)))]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast bound))

theorem scheduled (q : Cell) (nodes : Nodes q.μ q.B (embed q.corner)) (b : ℕ)
    (hb : b ≤ order q) :
    ∃ j < (Uniform.width 9 (order q)+1)^16,
      let (c,k) := Search.decode j
      k = b ∧ c.n = c.depth + q.B/5 ∧
      ∀ rev i, i ∈ grid (order q) → Trained c (nodeQuery q rev (order q) i) (order q) := by
  obtain ⟨d,k,Q,_,get⟩ := nodes
  let L := order q
  let n := d+q.B/5
  let c := BlockLearn.Cell.setup n (L^4) d k (Q.eval (n+4*L^4))
  have all (rev i) (hi : i ∈ grid L) : Trained c (nodeQuery q rev L i) L := by
    apply get L _ (node_near q hi) (direction rev) _ q.p
    · unfold L order Uniform.inputSize Uniform.dateBits
      change (q.B + ((direction rev).num.natAbs.size + (direction rev).den.size + 1) +
        q.p + 1 + 4)^2 ≤ _
      apply Nat.pow_le_pow_left
      have bits : (direction rev).num.natAbs.size + (direction rev).den.size + 1 ≤ 4 := by
        cases rev <;> decide
      omega
    · have eq : |direction rev| = 1 := by cases rev <;> norm_num [direction]
      rw [eq]
      exact one_le_pow₀ (by norm_num)
  obtain ⟨F,H,a,_⟩ := all false 0 (by simp [grid,Fintype.mem_piFinset])
  have within := Uniform.within a
  have hb' : b ≤ Uniform.width 9 L := hb.trans
    ((Nat.le_pow (by decide : 0 < 4)).trans (Nat.le_add_right ..))
  obtain ⟨hn,hu,hd,hk,h₁,h₂,h₃,h₄,_⟩ := within
  refine ⟨Search.index c b,Search.index_lt ⟨hn,hu,hd,hk,h₁,h₂,h₃,h₄,hb'⟩,?_⟩
  rw [Search.roundtrip]
  exact ⟨rfl,rfl,all⟩

open Form in
/-- The kernel being interpolated is the actual cofactor product.
The comparison uses the true mesh Taylor jets and their launch
derivatives, not the success of any individual residual test. -/
theorem kernel_accuracy :
    ∃ T : ℕ, ∀ t ≥ T, ∀ c : Setup, ∀ q, Trained c q t →
      ∃ F : c.Data, F.Bounds q ∧ F.Variation (BlockLearn.Cell.slope F) ∧
        ∀ i < 2^c.n, ∀ j < 2^c.n, ∀ l b,
        jet (form dst (BlockTrain.word c.n i j 0) (pair ((c.arrays q).K l b)) -
          (Form.reference F (BlockLearn.Cell.slope F)).K dst i j l b) ≤
          1 / (Uniform.S t)^31 := by
  obtain ⟨T,fit⟩ := (Uniform.Modest.kernel
    ((Uniform.Modest.H (r := 9)).add Uniform.Modest.E)).fit
  refine ⟨T,?_⟩
  rintro t ht c q ⟨F,H,a,bounds,var,_,small,close⟩
  refine ⟨F,bounds,var,?_⟩
  intro i hi j hj l b
  have pos : 0 < Uniform.S t := by unfold Uniform.S; positivity
  have unit : Form.error F H ≤ 1 := by
    apply small.trans
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  have cost := (fit ⟨t,c,F,H,a,_,close.nn,unit⟩ ht).2
  rw [learned_K]
  apply (close.kernel hi hj dst l b).close.trans
  refine (mul_le_mul cost small close.nn pos.le).trans_eq ?_
  change Uniform.S t * (1 / Uniform.S t ^ 32) = _
  field_simp

end ThreeBody.BoxCheck.Build
