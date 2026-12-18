module

public import ThreeBody.ReturnPack
import Mathlib.Tactic.Positivity

/-! TB-98. Test each lag on finite prefixes of the launch orbit.
The witnesses can change with both indices. No compatibility at
off-orbit points, or even exact interpolation on visits, is assumed. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup BlockLearn BlockCheck Filter Topology Metric Set
open Chart (CZ)

namespace Series

def slice : Five →L[ℝ] CTrack :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i)

def part : CZ →L[ℝ] Z :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord => ℂ) i)

theorem part_bound (z : CZ) : ‖part z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact (Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)

def coeff (f : CTrack → CZ) : FormalMultilinearSeries ℝ Five Z := fun n =>
  part.compContinuousMultilinearMap
    ((((n.factorial:ℂ)⁻¹ • iteratedFDeriv ℂ n f 0).restrictScalars ℝ).compContinuousLinearMap
      (fun _ => slice))

theorem coeff_bound {f : CTrack → CZ} {C : ℝ} (hc : 0 ≤ C)
    (hol : AnalyticOnNhd ℂ f (closedBall 0 1)) (bd : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ C)
    (n : ℕ) : ‖coeff f n‖ ≤ C * Real.exp 1 * Real.exp 1 ^ n := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  let A := (n.factorial:ℂ)⁻¹ • iteratedFDeriv ℂ n f 0
  apply (part_bound (A (fun i => Chart.embed (u i)))).trans
  apply (A.le_opNorm _).trans
  simp only [Chart.norm_embed]
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_right (mixed_bound hc hol bd n) (by positivity)

theorem expand {f : CTrack → CZ} (hol : AnalyticOnNhd ℂ f (closedBall 0 1))
    {u : Five} (small : ‖u‖ ≤ 1/2) :
    (∑' n, coeff f n (fun _ => u)) = part (f (Chart.embed u)) := by
  have line := Chart.line_hol hol (v := Chart.embed u)
    (show 2 * ‖Chart.embed u‖ ≤ 1 by rw [Chart.norm_embed]; linarith)
  have h : HasSum (PlanetaryBlocks.coeff (fun t : ℂ => f (0 + t • Chart.embed u)))
      (f (0 + (1:ℂ) • Chart.embed u)) := by
    simpa [PlanetaryBlocks.coeff] using! Complex.hasSum_taylorSeries_on_ball
      line.differentiableOn (show (1:ℂ) ∈ ball 0 2 by simp [mem_ball])
  have eq := (h.map part part.continuous).tsum_eq
  simp only [Function.comp_def,Chart.radial_coeff (hol 0 (mem_closedBall_self zero_le_one))] at eq
  simp only [one_smul,zero_add] at eq
  exact eq

variable {M : Set Z} {S : M → M} {x : M} {P : Rows5}

def Fits (S : M → M) (x : M) (P : Rows5) (data : ℕ → ℕ → Z) : Prop :=
  ∃ (V : Set M) (C : ℝ), V ∈ 𝓝 x ∧ 0 ≤ C ∧ ∀ l j : ℕ, ∃ f : CTrack → CZ,
    AnalyticOnNhd ℂ f (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ C) ∧
    ∀ i ≤ l, S^[i] x ∈ V →
      dist (part (f (Chart.embed (obs P x (S^[i] x))))) (data i j) ≤ 1/(l+1:ℝ)

def Windows (S : M → M) (x : M) (P : Rows5) : Prop :=
  Fits S x P (fun i j => (S^[j] (S^[i] x)).val)

theorem Fits.germ {data : ℕ → ℕ → Z} (a : Fits S x P data) :
    ∃ F : Five → Record, AnalyticAt ℝ F 0 ∧ ∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y →
      ∀ j, F (obs P x y) j = data i j := by
  obtain ⟨V,C,hv,hc,h⟩ := a
  choose f hol bd hit using h
  obtain ⟨F,analytic,lim⟩ := series_limit (by positivity : 0 ≤ C * Real.exp 1) (Real.exp_pos 1)
    (fun l j => coeff (f l j)) (fun l j => coeff_bound hc (hol l j) (bd l j))
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  refine ⟨F,analytic,?_⟩
  filter_upwards [hv,t.eventually lim,t.eventually
    (closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))] with y hy e small
  rintro i rfl j
  apply tendsto_nhds_unique (e j)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left tail_le)
  filter_upwards [(eventually_ge_atTop i).filter_mono tail_le] with l hl
  rw [expand (hol l j) (mem_closedBall_zero_iff.mp small)]
  exact hit l j i hl hy

theorem Windows.states (a : Windows S x P) : ∃ F, States S x P F := by
  obtain ⟨F,h,e⟩ := Fits.germ a
  refine ⟨F,h,?_⟩
  filter_upwards [e] with y hy
  rintro i rfl
  exact hy i rfl

end Series

open Series

def WindowReturns (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ),
    x.val = graph q.input.p q.input.v ∧ 1 ≤ k ∧ σ ≠ 0 ∧ Mesh q.m (σ/2^d) S k ∧
    moment q.m x.val 2 ≠ 0 ∧ (∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) ∧
    ∃ P, Windows S x P ∧ ∀ b, Secant S x P (axis b)

theorem WindowReturns.series {q : Query} {σ : ℚ} (a : WindowReturns q σ) : SeriesReturns q σ := by
  obtain ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,minimal,P,w,axes⟩ := a
  obtain ⟨F,h⟩ := w.states
  exact ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,minimal,P,F,h,axes⟩

theorem windows_predict : ReturnCell.Prediction WindowReturns := by
  obtain ⟨e,run⟩ := series_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart geom.series

end ThreeBody.ReturnRows
