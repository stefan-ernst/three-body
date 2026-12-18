module

public import ThreeBody.ReturnInterpolation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Positivity

/-! TB-98. From bounds on signed sums to scalar readouts of norm
independent of the list size. The small diagonal in the moment map
allows unresolved inputs and costs only a vanishing error per visit. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Series
open BlockArc PredictionTarget Filter Topology Metric Finset

def Cancels {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Fin k → Five) (v : Fin k → E) (C : ℝ) : Prop :=
  ∀ (c : Fin k → ℝ) (ε : ℝ), 0 ≤ ε → (∀ i, |c i| ≤ 2^k * ε) →
    (∀ n ≤ k, ∀ b : Fin n → Fin 5, |∑ i, c i * ∏ t, u i (b t)| ≤ ε) →
    ‖∑ i, c i • v i‖ ≤ C * ε

namespace Moment

variable {k : ℕ} {C : ℝ}
abbrev Word (k : ℕ) := Σ n : Fin (k+1), Fin n.val → Fin 5
abbrev Space (k : ℕ) := (Word k → ℝ) × (Fin k → ℝ)

def values (k : ℕ) (x : Five) (w : Word k) : ℝ := ∏ t, x (w.2 t)

def rows (u : Fin k → Five) : (Fin k → ℝ) →ₗ[ℝ] Space k where
  toFun c := (∑ i, c i • values k (u i), (2^k:ℝ)⁻¹ • c)
  map_add' c d := by simp [add_smul,sum_add_distrib,smul_add]
  map_smul' r c := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_smul,← smul_sum]
    exact Prod.ext rfl (smul_comm _ _ _)

theorem readout {u : Fin k → Five} {v : Fin k → Z} (hc : 0 ≤ C)
    (test : Cancels u v C) (a : Coord) :
    ∃ L : Space k →L[ℝ] ℝ, ‖L‖ ≤ C ∧ ∀ i,
      |L (values k (u i),0) - v i a| ≤ C * (2^k:ℝ)⁻¹ := by
  classical
  let f : Space k →ₗ[ℝ] ℝ := {
    toFun := fun z => ∑ i, (2^k * z.2 i) * v i a
    map_add' := by intros; simp [mul_add,add_mul,sum_add_distrib]
    map_smul' := by intros; simp [mul_sum,mul_left_comm,mul_assoc] }
  have eval (c) : f (rows u c) = (∑ i, c i • v i) a := by
    simp [f,rows]
  have bound (z : (rows u).range) : ‖f z‖ ≤ C * ‖z‖ := by
    obtain ⟨_,c,rfl⟩ := z
    rw [eval]
    apply (norm_le_pi_norm _ a).trans
    apply test _ _ (norm_nonneg _)
    · intro i
      have h := (norm_le_pi_norm (rows u c).2 i).trans (norm_snd_le (rows u c))
      change ‖(2^k:ℝ)⁻¹ * c i‖ ≤ _ at h
      rw [norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs] at h
      exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2^k)).mp h
    intro n hn b
    have h := (norm_le_pi_norm (rows u c).1 (⟨⟨n,Nat.lt_succ_of_le hn⟩,b⟩ : Word k)).trans
      (norm_fst_le (rows u c))
    change _ ≤ ‖rows u c‖
    simpa [rows,values] using h
  let g := (f.comp (rows u).range.subtype).mkContinuous C bound
  obtain ⟨L,hL,e⟩ := exists_extension_norm_eq (rows u).range g
  have cap : ‖L‖ ≤ C := e.trans_le (g.opNorm_le_bound hc bound)
  refine ⟨L,cap,fun i => ?_⟩
  let c : Fin k → ℝ := Pi.single i 1
  have eq : L (values k (u i),(2^k:ℝ)⁻¹ • c) = v i a := by
    have h : L (rows u c) = (∑ j, c j • v j) a :=
      (hL ((rows u).rangeRestrict c)).trans (eval c)
    simpa [rows,c,Pi.single_apply,ite_smul,ite_apply] using h
  rw [← eq,← map_sub,← Real.norm_eq_abs]
  apply (L.le_opNorm _).trans
  apply mul_le_mul cap _ (norm_nonneg _) hc
  simp [Prod.norm_def,norm_smul,c,Pi.norm_single,Real.norm_of_nonneg (by positivity :
    0 ≤ (2^k:ℝ)⁻¹)]

def weight (L : Space k →L[ℝ] ℝ) (w : Word k) : ℝ := L (Pi.single w 1,0)

theorem combine (L : Space k →L[ℝ] ℝ) (y : Word k → ℝ) :
    ∑ w, y w * weight L w = L (y,0) := by
  have e : ∑ w, y w • ((Pi.single w 1,0) : Space k) = (y,0) := by
    ext i <;> simp [Prod.fst_sum,Prod.snd_sum,Pi.single_apply]
  simp only [weight,← smul_eq_mul,← map_smul,← map_sum,e]

theorem mass (L : Space k →L[ℝ] ℝ) : ∑ w, |weight L w| ≤ ‖L‖ := by
  let y (w : Word k) : ℝ := if 0 ≤ weight L w then 1 else -1
  have cap : ‖y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro w
    unfold y
    split <;> simp
  have e (w) : |weight L w| = y w * weight L w := by
    by_cases h : 0 ≤ weight L w
    · simp [y,h,abs_of_nonneg]
    simp [y,h,abs_of_neg (not_le.mp h)]
  simp_rw [e]
  rw [combine]
  exact (le_abs_self _).trans ((L.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (by simpa using cap)))

def poly (L : Space k →L[ℝ] ℝ) (z : CTrack) : ℂ :=
  ∑ w : Word k, (∏ t, z (w.2 t)) * (weight L w : ℂ)

theorem poly_hol (L : Space k →L[ℝ] ℝ) (z : CTrack) : AnalyticAt ℂ (poly L) z := by
  refine univ.analyticAt_fun_sum fun w _ => AnalyticAt.mul ?_ analyticAt_const
  exact univ.analyticAt_fun_prod fun t _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (w.2 t)).analyticAt z

theorem poly_bound (L : Space k →L[ℝ] ℝ) {z : CTrack} (hz : ‖z‖ ≤ 1) :
    ‖poly L z‖ ≤ ‖L‖ := by
  apply (norm_sum_le ..).trans
  apply le_trans _ (mass L)
  refine sum_le_sum fun w _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_prod]
  exact mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun t _ => (norm_le_pi_norm _ _).trans hz))

theorem poly_real (L : Space k →L[ℝ] ℝ) (x : Five) :
    (poly L (Chart.embed x)).re = L (values k x,0) := by
  rw [← combine]
  simp [poly,values,Chart.embed,← Complex.ofReal_prod]

end Moment

variable {M : Set Z} {S : M → M} {x : M} {P : Rows5}

/-- At level k use only the first k starts, lags through k, and moments
through degree k. Lists may repeat indices. -/
def Tests (S : M → M) (x : M) (P : Rows5) (data : ℕ → ℕ → Z) : Prop :=
  ∃ (V : Set M) (C : ℝ), V ∈ 𝓝 x ∧ 0 ≤ C ∧ ∀ (k : ℕ) (i : Fin k → Fin k),
    (∀ a, S^[(i a).val] x ∈ V) → ∀ j ≤ k,
    Cancels (fun a => obs P x (S^[(i a).val] x)) (fun a => data (i a).val j) C

def Moments (S : M → M) (x : M) (P : Rows5) : Prop :=
  Tests S x P (fun i j => (S^[j] (S^[i] x)).val)

open Moment in
theorem Tests.fits {data : ℕ → ℕ → Z} (h : Tests S x P data) : Fits S x P data := by
  classical
  obtain ⟨V,C,hv,hc,test⟩ := h
  refine ⟨V,C,hv,hc,fun l j => ?_⟩
  have t : Tendsto (fun k : ℕ => C * (2^k:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow,mul_zero] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul C
  obtain ⟨k,small,hl,hj⟩ := ((t.eventually (gt_mem_nhds (by positivity : 0 < 1/(l+1:ℝ)))).and
    ((eventually_gt_atTop l).and (eventually_ge_atTop j))).exists
  let i (a : Fin k) := if S^[a.val] x ∈ V then a else (⟨0,by omega⟩ : Fin k)
  have inside (a) : S^[(i a).val] x ∈ V := by
    unfold i
    split
    · assumption
    exact mem_of_mem_nhds hv
  choose L cap fits using fun b => readout hc (test k i inside j hj) b
  refine ⟨fun z b => poly (L b) z,fun z _ => analyticAt_pi_iff.mpr (fun b => poly_hol _ z),
    fun z hz => (pi_norm_le_iff_of_nonneg hc).mpr fun b =>
      (poly_bound _ (mem_closedBall_zero_iff.mp hz)).trans (cap b),?_⟩
  intro a ha mem
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  change ‖(poly (L b) (Chart.embed _)).re - _‖ ≤ _
  rw [Real.norm_eq_abs,poly_real]
  have e := fits b ⟨a,by omega⟩
  simp only [i,ite_eq_left mem] at e
  exact e.trans small.le

theorem Moments.windows (h : Moments S x P) : Windows S x P := Tests.fits h

end ThreeBody.ReturnRows.Series
