module

public import ThreeBody.CellSpectrum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-225. Time functions at fixed real rates. A label box bounds
support even if the frequency map has a kernel. -/
@[expose] public noncomputable section
namespace ThreeBody.LagBand
open Complex Set Filter Topology

abbrev Label := Fin 5 → ℤ
abbrev Rates := Fin 5 → ℝ
def rate (g : Rates) (k : Label) := ∑ i, (k i : ℝ) * g i
def tone (g : Rates) (k : Label) (j : ℕ) (t : ℝ) :=
  (t:ℂ)^j * exp (I * rate g k * t)

inductive Band (g : Rates) (L d : ℕ) : (ℝ → ℂ) → Prop
  | atom {k : Label} {j : ℕ} (hk : ∀ i, |k i| ≤ L) (hj : j ≤ d) : Band g L d (tone g k j)
  | add {f h} (a : Band g L d f) (b : Band g L d h) : Band g L d (fun t => f t + h t)
  | scale {f} (a : Band g L d f) (c : ℂ) : Band g L d (fun t => c * f t)

variable {g : Rates} {L d M n : ℕ} {f h : ℝ → ℂ}

theorem Band.mono (a : Band g L d f) (hl : L ≤ M) (hd : d ≤ n) : Band g M n f := by
  induction a with
  | atom hk hj => exact .atom (fun i => (hk i).trans (by exact_mod_cast hl)) (hj.trans hd)
  | add _ _ p q => exact p.add q
  | scale _ c p => exact p.scale c

theorem Band.const (c : ℂ) : Band g L d (fun _ => c) := by
  have a : Band g L d (tone g 0 0) := .atom (by simp) (Nat.zero_le _)
  simpa [tone,rate] using a.scale c

private theorem atom_mul {k : Label} {j : ℕ} (hk : ∀ i, |k i| ≤ L) (hj : j ≤ d)
    (b : Band g M n h) : Band g (L+M) (d+n) (fun t => tone g k j t * h t) := by
  induction b with
  | @atom l r hl hr =>
    have box (i) : |(k+l) i| ≤ (↑(L+M:ℕ) : ℤ) := by
      rw [Pi.add_apply,Nat.cast_add]
      exact (abs_add_le ..).trans (add_le_add (hk i) (hl i))
    have eq : (fun t => tone g k j t * tone g l r t) = tone g (k+l) (j+r) := by
      funext t
      simp only [tone,rate,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib,
        ofReal_add,mul_add,exp_add,pow_add]
      ring
    rw [eq]
    exact .atom box (Nat.add_le_add hj hr)
  | add _ _ x y => simpa only [mul_add] using x.add y
  | scale _ c x => simpa only [mul_left_comm] using x.scale c

theorem Band.mul (a : Band g L d f) (b : Band g M n h) :
    Band g (L+M) (d+n) (fun t => f t * h t) := by
  induction a with
  | atom hk hj => exact atom_mul hk hj b
  | add _ _ x y => simpa only [add_mul] using x.add y
  | scale _ c x => simpa only [mul_assoc] using x.scale c

theorem Band.cont (a : Band g L d f) : Continuous f := by
  induction a with
  | atom => unfold tone; fun_prop
  | add _ _ x y => exact x.add y
  | scale _ c x => exact continuous_const.mul x

private theorem integrated {k : Label} (hk : ∀ i, |k i| ≤ L) (j : ℕ) :
    Band g L (j+1) (CellSpectrum.primitive (rate g k) j) := by
  induction j with
  | zero =>
    by_cases hw : rate g k = 0
    · have a : Band g L 1 (tone g 0 1) := .atom (by simp) le_rfl
      convert a using 1
      funext t
      rw [CellSpectrum.primitive,ite_eq_left hw]
      simp [tone,rate]
    · have a : Band g L 1 (tone g k 0) := .atom hk (by decide)
      convert ((a.add (.const (-1))).scale (I * rate g k)⁻¹) using 1
      funext t
      simp [CellSpectrum.primitive,hw,tone,div_eq_mul_inv,sub_eq_add_neg,mul_comm]
  | succ j ih =>
    by_cases hw : rate g k = 0
    · have a : Band g L (j+2) (tone g 0 (j+2)) := .atom (by simp) le_rfl
      convert a.scale ((j:ℂ)+2)⁻¹ using 1
      funext t
      rw [CellSpectrum.primitive,ite_eq_left hw]
      simp [tone,rate,div_eq_mul_inv,mul_comm]
    · have a : Band g L (j+2) (tone g k (j+1)) := .atom hk (by omega)
      have b := (ih.mono le_rfl (Nat.le_succ _)).scale (-((j:ℂ)+1))
      convert (a.add b).scale (I * rate g k)⁻¹ using 1
      funext t
      rw [CellSpectrum.primitive,ite_eq_right hw,tone]
      ring

theorem Band.integral (a : Band g L d f) :
    Band g L (d+1) (fun t => ∫ x in (0:ℝ)..t, f x) := by
  induction a with
  | @atom k j hk hj =>
    convert (integrated (g := g) hk j).mono le_rfl (Nat.succ_le_succ hj) using 1
    funext t
    exact (CellSpectrum.primitive_eq _ _ _).symm
  | add a b x y =>
    convert x.add y using 1
    funext t
    exact intervalIntegral.integral_add (a.cont.intervalIntegrable _ _) (b.cont.intervalIntegrable _ _)
  | scale _ c x => simpa only [intervalIntegral.integral_const_mul] using x.scale c

private theorem moved {k : Label} (hk : ∀ i, |k i| ≤ L) (j : ℕ) (s : ℝ) :
    Band g L j (fun t => tone g k j (s+t)) := by
  induction j with
  | zero =>
    have a : Band g L 0 (tone g k 0) := .atom hk le_rfl
    simpa only [tone,pow_zero,one_mul,ofReal_add,mul_add,exp_add] using
      a.scale (exp (I * rate g k * s))
  | succ j ih =>
    have x : Band g 0 1 (tone g 0 1) := .atom (by simp) le_rfl
    have p : Band g 0 1 (fun t => ((s+t:ℝ):ℂ)) := by
      simpa [tone,rate] using (Band.const (s:ℂ)).add x
    convert ih.mul p using 1
    funext t
    rw [tone,tone,pow_succ]
    ring

theorem Band.shift (a : Band g L d f) (s : ℝ) : Band g L d (fun t => f (s+t)) := by
  induction a with
  | @atom k j hk hj => exact (moved hk j s).mono le_rfl hj
  | add _ _ x y => exact x.add y
  | scale _ c x => exact x.scale c

private def box (L : ℕ) : Finset Label :=
  Fintype.piFinset fun _ => Finset.Icc (-(L:ℤ)) L

private abbrev Idx (L d : ℕ) := Fin (d+1) × ↥(box L)
private def basis (g : Rates) (i : Idx L d) := tone g i.2.val i.1.val

private theorem Band.in_span (a : Band g L d f) {ι : Type} (t : ι → ℝ) :
    (fun i => f (t i)) ∈ Submodule.span ℂ
      (Set.range (fun k : Idx L d => fun i => basis g k (t i))) := by
  induction a with
  | @atom k j hk hj =>
    have mem : k ∈ box L := Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr (abs_le.mp (hk i))
    exact Submodule.subset_span ⟨(⟨j,Nat.lt_succ_of_le hj⟩,⟨k,mem⟩),rfl⟩
  | add _ _ x y => exact Submodule.add_mem _ x y
  | scale _ c x => exact Submodule.smul_mem _ c x

/-- Arbitrary finite sums can be collected without assigning unique
coordinates to a dependent dictionary. -/
private theorem collected {ι : Type} (t : ι → ℝ) {y : ι → ℂ}
    (h : y ∈ Submodule.span ℂ (Set.range (fun k : Idx L d => fun i => basis g k (t i)))) :
    ∃ f, Band g L d f ∧ ∀ i, f (t i) = y i := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  have sums (S : Finset (Idx L d)) : Band g L d (fun x => ∑ i ∈ S, c i * basis g i x) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using (Band.const (g := g) (L := L) (d := d) 0)
    | @insert i S hi ih =>
      have b : Band g L d (basis g i) := .atom (fun j => abs_le.mpr
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp i.2.property j))) (Nat.le_of_lt_succ i.1.isLt)
      simpa only [Finset.sum_insert hi] using (b.scale (c i)).add ih
  exact ⟨_,sums Finset.univ,fun i => by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc i⟩

/-- Even on a restricted set of dates, a pointwise launch derivative
stays in the same band. No regularity of spectral coefficients is needed. -/
theorem derivative {ι : Type} (t : ι → ℝ) (F : ℂ → ι → ℂ) (y : ι → ℂ)
    (diff : ∀ i, HasDerivAt (fun ξ => F ξ i) (y i) 0)
    (fit : ∀ᶠ ξ in 𝓝 (0:ℂ), ∃ f, Band g L d f ∧ ∀ i, f (t i) = F ξ i) :
    ∃ f, Band g L d f ∧ ∀ i, f (t i) = y i := by
  let S := Submodule.span ℂ (Set.range (fun k : Idx L d => fun i => basis g k (t i)))
  have : FiniteDimensional ℂ S := Module.Finite.span_of_finite _ (Set.finite_range _)
  have mem : ∀ᶠ ξ in 𝓝 (0:ℂ), F ξ ∈ S := by
    filter_upwards [fit] with ξ hξ
    obtain ⟨f,a,eq⟩ := hξ
    rw [← funext eq]
    exact a.in_span t
  have lim : Tendsto (fun ξ : ℂ => ξ⁻¹ • (F (0+ξ) - F 0)) (𝓝[≠] 0) (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i => (diff i).tendsto_slope_zero
  apply collected t
  apply S.isClosed_of_finiteDimensional.mem_of_tendsto lim
  filter_upwards [mem.filter_mono nhdsWithin_le_nhds] with ξ hx
  rw [zero_add]
  exact S.smul_mem _ (S.sub_mem hx mem.self_of_nhds)

/-- One real dictionary for every row start and every member of the
same band. `σ` can be either time direction. -/
theorem profiles (g : Rates) (L d : ℕ) (σ : ℝ) :
    ∃ a : Fin (2*(d+1)*(2*L+1)^5) → ℝ → ℝ, ∀ f, Band g L d f → ∀ s : ℝ,
      ∃ w : Fin (2*(d+1)*(2*L+1)^5) → ℝ, ∀ v : ℝ,
        (f (s+σ*v)).re = ∑ i, w i * a i v := by
  let J := Idx L d × Bool
  have size : Fintype.card J = 2*(d+1)*(2*L+1)^5 := by
    unfold J Idx
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
    simp only [box,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,Int.card_Icc]
    have h : ((L:ℤ)+1 - -(L:ℤ)).toNat = 2*L+1 := by omega
    rw [h]
    ring
  let e := (Fintype.equivFinOfCardEq size).symm
  let a := fun i : J => fun v : ℝ =>
    if i.2 then (basis g i.1 (σ*v)).re else (basis g i.1 (σ*v)).im
  refine ⟨a ∘ e,fun f hf s => ?_⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    ((hf.shift s).in_span (fun v => σ*v))
  let w := fun i : J => if i.2 then (c i.1).re else -(c i.1).im
  refine ⟨w ∘ e,fun v => ?_⟩
  refine Eq.trans ?_ (Fintype.sum_equiv e _ (fun i => w i * a i v) (fun _ => rfl)).symm
  have eq := congrArg Complex.re (congrFun hc v)
  rw [← eq]
  simp only [Finset.sum_apply,Complex.re_sum,Pi.smul_apply,smul_eq_mul,Complex.mul_re,
    J,Fintype.sum_prod_type,Fintype.sum_bool,w,a,ite_true,Bool.false_eq_true,ite_false,
    neg_mul,sub_eq_add_neg]

/-- The dictionary is fixed before the cut. Only row weights depend
on where a block starts. -/
theorem aligned (g : Rates) (L d : ℕ) {H σ : ℝ} (hH : 0 ≤ H) (hs : |σ| ≤ 1) :
    ∃ a : Fin (2*(d+1)*(2*L+1)^5) → ℝ → ℝ, ∀ f, Band g L d f →
      ∀ (y : ℝ → ℝ) (ε : ℝ), (∀ t, |t| ≤ H → |y t - (f t).re| ≤ ε) →
      ∀ j : ℕ, ∃ w : Fin (2^j) → Fin (2*(d+1)*(2*L+1)^5) → ℝ,
        let D := H/2^j
        ∀ i v, v ∈ Icc 0 D →
          |y (σ*(i.val*D+v)) - ∑ l, w i l * a l v| ≤ ε := by
  obtain ⟨a,fit⟩ := profiles g L d σ
  refine ⟨a,fun f hf y ε err j => ?_⟩
  let D := H/2^j
  choose w hw using fit f hf
  refine ⟨fun i => w (σ*(i.val*D)),fun i v hv => ?_⟩
  change |y (σ*(i.val*D+v)) - ∑ l, w (σ*(i.val*D)) l * a l v| ≤ ε
  rw [← hw,← mul_add]
  apply err
  have hd : 0 ≤ D := by unfold D; positivity
  have hi : (i.val:ℝ) + 1 ≤ 2^j := by exact_mod_cast i.isLt
  rw [abs_mul,abs_of_nonneg (add_nonneg (by positivity) hv.1)]
  calc
    _ ≤ (i.val:ℝ)*D+v := mul_le_of_le_one_left (add_nonneg (by positivity) hv.1) hs
    _ ≤ (i.val+1:ℝ)*D := by rw [add_mul,one_mul]; exact add_le_add le_rfl hv.2
    _ ≤ (2:ℝ)^j*D := mul_le_mul_of_nonneg_right hi hd
    _ = H := mul_div_cancel₀ _ (by positivity)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A finite approximant in path space need only have a band on
the physical interval. The two error bounds are supplied by the
analytic correction theorem. The lag dictionary depends on neither
the observation, the cut, nor which of the two errors is used. -/
theorem transfer (g : Rates) (L d : ℕ) {H σ : ℝ} (hH : 0 ≤ H) (hs : |σ| ≤ 1) :
    ∃ a : Fin (2*(d+1)*(2*L+1)^5) → ℝ → ℝ,
      ∀ (obs : ℝ → E →L[ℂ] ℂ), (∀ t, |t| ≤ H → ‖obs t‖ ≤ 1) →
      ∀ F : ℂ → E, DifferentiableAt ℂ F 0 →
      (∀ᶠ ξ in 𝓝 (0:ℂ), ∃ f, Band g L d f ∧ ∀ t, |t| ≤ H → f t = obs t (F ξ)) →
      ∀ (x : E) (ε : ℝ), (‖F 0 - x‖ ≤ ε ∨ ‖deriv F 0 - x‖ ≤ ε) →
      ∀ j : ℕ, ∃ w : Fin (2^j) → Fin (2*(d+1)*(2*L+1)^5) → ℝ,
        let D := H/2^j
        ∀ i v, v ∈ Icc 0 D →
          |(obs (σ*(i.val*D+v)) x).re - ∑ l, w i l * a l v| ≤ ε := by
  obtain ⟨a,ha⟩ := aligned g L d hH hs
  refine ⟨a,fun obs bound F diff fit x ε err => ?_⟩
  have read (z : E) (near : ‖z-x‖ ≤ ε) {f} (hf : Band g L d f)
      (eq : ∀ t, |t| ≤ H → f t = obs t z) :=
    ha f hf (fun t => (obs t x).re) ε (by
      intro t ht
      rw [eq t ht,abs_sub_comm,← Complex.sub_re,← map_sub]
      exact (Complex.abs_re_le_norm _).trans (((obs t).le_of_opNorm_le (bound t ht) _).trans
        (by rw [one_mul]; exact near)))
  rcases err with h|h
  · obtain ⟨f,hf,eq⟩ := fit.self_of_nhds
    exact read _ h hf eq
  · let S := {t : ℝ | |t| ≤ H}
    obtain ⟨f,hf,eq⟩ := derivative (g := g) (L := L) (d := d)
      (fun i : S => i.val) (fun ξ i => obs i.val (F ξ))
      (fun i => obs i.val (deriv F 0))
      (fun i => (obs i.val).hasFDerivAt.comp_hasDerivAt 0 diff.hasDerivAt)
      (by
        filter_upwards [fit] with ξ hξ
        obtain ⟨u,hu,eq⟩ := hξ
        exact ⟨u,hu,fun i => eq i.val i.property⟩)
    exact read _ h hf (fun t ht => eq ⟨t,ht⟩)

end ThreeBody.LagBand
