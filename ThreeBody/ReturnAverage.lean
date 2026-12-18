module

public import ThreeBody.ReturnReadings
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Positivity

/-! TB-98. Average along a finite progression, then take one common
limit for the average and the endpoint. The progression step may
change with its length. No invariance of the limit is needed. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Series
open BlockArc PredictionTarget Filter Topology Mixed

abbrev Record := BoundedContinuousFunction ℕ Z
abbrev Read := Record →L[ℝ] Z

def atTime (j : ℕ) : Read := BoundedContinuousFunction.evalCLM ℝ j

def mean (j n : ℕ) : Read :=
  (scale n)⁻¹ • ∑ k ∈ Finset.range (2^n), atTime (k*j)

theorem mean_apply (j n : ℕ) (f : Record) :
    mean j n f = (scale n)⁻¹ • ∑ k ∈ Finset.range (2^n), f (k*j) := by
  simp [mean,atTime,sum_apply]

theorem average_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℕ → E) (z : E) (C : ℝ) (bd : ∀ k < 2^n, ‖f k - z‖ ≤ C) :
    ‖(scale n)⁻¹ • (∑ k ∈ Finset.range (2^n), f k) - z‖ ≤ C := by
  have e : (scale n)⁻¹ • (∑ k ∈ Finset.range (2^n), (f k - z)) =
      (scale n)⁻¹ • (∑ k ∈ Finset.range (2^n), f k) - z := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [Nat.cast_pow,Nat.cast_ofNat,scale,inv_smul_smul₀ (pow_ne_zero n (two_ne_zero (α := ℝ)))]
  rw [← e,norm_smul,Real.norm_of_nonneg (by unfold scale; positivity)]
  apply (inv_mul_le_iff₀ (by unfold scale; positivity : 0 < scale n)).mpr
  apply (norm_sum_le _ _).trans
  simpa [scale] using Finset.sum_le_sum (s := Finset.range (2^n))
    (g := fun _ => C) (fun k hk => bd k (Finset.mem_range.mp hk))

theorem mean_norm (j n : ℕ) (f : Record) : ‖mean j n f‖ ≤ ‖f‖ := by
  rw [mean_apply]
  simpa only [sub_zero] using average_bound n (fun k => f (k*j)) 0 ‖f‖
    (fun k _ => by rw [sub_zero]; exact f.norm_coe_le_norm _)

abbrev tailFilter := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

theorem tail_le : tailFilter ≤ atTop := Ultrafilter.of_le _

theorem limitRead (T : ℕ → Read) (bd : ∀ n f, ‖T n f‖ ≤ ‖f‖) :
    ∃ A : Read, ∀ f, Tendsto (fun n => T n f) tailFilter (𝓝 (A f)) := by
  let a (f : Record) := limUnder tailFilter (fun n => T n f)
  have lim (f : Record) : Tendsto (fun n => T n f) tailFilter (𝓝 (a f)) := by
    obtain ⟨x,_,h⟩ := (isCompact_closedBall (0:Z) ‖f‖).ultrafilter_le_nhds'
      ((Ultrafilter.of (atTop : Filter ℕ)).map (fun n => T n f))
      (mem_map.mpr (Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (bd n f)))
    exact tendsto_nhds_limUnder ⟨x,h⟩
  let l : Record →ₗ[ℝ] Z := {
    toFun := a
    map_add' := fun f g => tendsto_nhds_unique_of_eventuallyEq (lim (f+g))
      ((lim f).add (lim g)) (Eventually.of_forall fun n => map_add (T n) f g)
    map_smul' := fun r f => tendsto_nhds_unique_of_eventuallyEq (lim (r • f))
      (tendsto_const_nhds.smul (lim f)) (Eventually.of_forall fun n => map_smul (T n) r f) }
  exact ⟨l.mkContinuous 1 (fun f => by
    rw [one_mul]; exact le_of_tendsto (lim f).norm (Eventually.of_forall fun n => bd n f)),lim⟩

theorem moving {T : ℕ → Read} {A : Read} (bd : ∀ n f, ‖T n f‖ ≤ ‖f‖)
    (lim : ∀ f, Tendsto (fun n => T n f) tailFilter (𝓝 (A f)))
    {f : ℕ → Record} {g : Record} (t : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => T n (f n)) tailFilter (𝓝 (A g)) := by
  apply (lim g).congr_dist
  have c := (tendsto_const_nhds (x := g)).dist (t.mono_left tail_le)
  rw [dist_self] at c
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) c
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact bd n _

theorem telescope (j n : ℕ) (f g : Record) (e : ∀ k, g k = f (k+j)) :
    mean j n (scale n • (g - f)) = f (2^n*j) - f 0 := by
  rw [mean_apply]
  have step (k : ℕ) : (scale n • (g - f)) (k*j) =
      scale n • (f ((k+1)*j) - f (k*j)) := by
    change scale n • (g (k*j) - f (k*j)) = _
    rw [e,add_mul,one_mul]
  simp_rw [step]
  rw [← Finset.smul_sum,inv_smul_smul₀ (by unfold scale; positivity),
    Finset.sum_range_sub (fun k => f (k*j)),zero_mul]

end ThreeBody.ReturnRows.Series
