module

public import ThreeBody.CellVariation
public import ThreeBody.BlockReference
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-75. The infinite state and launch variation agree across a cell seam.
The derivative is taken at the original launch, before truncation. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.JetSeam
open BlockArc BlockCheck Chart Set Metric Filter
open scoped Topology

def z (c : Setup) (q : Query) (mesh : ℕ → Z) (i : ℕ) : Cell.Field :=
  Cell.formal q.m (c.step q) (mesh i)

def U (c : Setup) (q : Query) (mesh : ℕ → Z) (flow : ℕ → Z → Z) (i : ℕ) :
    Matrix Coord Coord (PowerSeries ℝ) :=
  Matrix.of fun l b => PowerSeries.mk fun j =>
    deriv (fun s : ℝ => MvPolynomial.eval (flow i (mesh 0 + Pi.single b s))
      (Cell.poly q.m (c.step q) j l)) 0

variable {c : Setup} {q : Query} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
  {R : ℝ} {m : ℕ} {r ρ : ℝ} {G : Set Z} {φ : ℕ → CZ → CZ}

private theorem majorant (B : ℝ) : Summable fun j : ℕ => B * (1/4:ℝ)^j :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left B

private theorem arc_bound (safe : Cell.Safe q.m (c.step q) R) {x y : Z}
    (arc : Cell.Arc q.m (c.step q) R x y) (l : Coord) (j : ℕ) :
    |PowerSeries.coeff j (Cell.formal q.m (c.step q) x l)| ≤ R * (1/4)^j := by
  obtain ⟨p,rfl,_,hp⟩ := arc
  rw [Cell.coeff_poly]
  exact safe.small.value (hp 0 (by simp)).1 l j

private theorem arc_sum (safe : Cell.Safe q.m (c.step q) R) {x y : Z}
    (arc : Cell.Arc q.m (c.step q) R x y) (l : Coord) :
    HasSum (fun j => PowerSeries.coeff j (Cell.formal q.m (c.step q) x l)) (y l) := by
  have hs : Summable fun j => PowerSeries.coeff j (Cell.formal q.m (c.step q) x l) :=
    .of_norm_bounded (majorant R) fun j => by
      rw [Real.norm_eq_abs]; exact arc_bound safe arc l j
  rw [hs.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1,
    tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun j => R * ulp j) atTop (𝓝 0) := by
    simpa only [ulp, one_div_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul R
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) fun j => by
      rw [Real.norm_eq_abs]; exact (safe.expansion arc).tail l j

theorem z_bound (safe : Cell.Safe q.m (c.step q) R) (motion : Cell.Motion c q mesh flow R)
    (i : ℕ) (hi : i < 2^c.n) (l : Coord) (j : ℕ) :
    |PowerSeries.coeff j (z c q mesh i l)| ≤ R * (1/4)^j :=
  arc_bound safe (motion.at_mesh i hi) l j

theorem z_sum (safe : Cell.Safe q.m (c.step q) R) (motion : Cell.Motion c q mesh flow R)
    (i : ℕ) (hi : i < 2^c.n) (l : Coord) :
    HasSum (fun j => PowerSeries.coeff j (z c q mesh i l)) (mesh (i+1) l) :=
  arc_sum safe (motion.at_mesh i hi) l

private theorem slope {δ B : ℝ} {f : ℝ → ℝ} (disk : Cell.Disk δ B f)
    (hd : 0 < δ) {t : ℝ} (ht : t ∈ Ioo (-δ) δ) :
    HasDerivAt f (deriv f t) t ∧ |deriv f t| ≤ B / δ := by
  obtain ⟨F,hol,bd,eq⟩ := disk
  have small : |t| < δ := abs_lt.mpr ht
  have sub : closedBall (t:ℂ) δ ⊆ closedBall 0 (4*δ) := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have real : HasDerivAt f (deriv F t).re t := by
    have mem := sub (mem_closedBall_self hd.le)
    apply (hol _ mem).differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds small)] with s hs
    simp only [eq s ((le_of_lt hs).trans (by linarith)), Complex.ofReal_re]
  rw [real.deriv]
  exact ⟨real, (Complex.abs_re_le_norm _).trans
    (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
      ((hol.mono sub).differentiableOn.diffContOnCl_ball (Subset.refl _))
      (fun _ hu => bd _ (sub (sphere_subset_closedBall hu))))⟩

private def term (c : Setup) (q : Query) (mesh : ℕ → Z) (flow : ℕ → Z → Z)
    (i : ℕ) (l b : Coord) (j : ℕ) (s : ℝ) :=
  MvPolynomial.eval (flow i (mesh 0 + Pi.single b s)) (Cell.poly q.m (c.step q) j l)

variable (a : Tubes m c.depth c.box c.n r ρ mesh flow G φ)
  (hr : 0 ≤ r) (hρ : ρ ≤ clearance m c.depth c.n) (hd : c.depth ≤ m)
  (hn : 20*m+10 ≤ c.n) (hR : 2^c.box+1 ≤ R)
  (safe : Cell.Safe q.m (c.step q) R) (motion : Cell.Motion c q mesh flow R)

include a hr hρ hd hn hR safe motion

private theorem term_slope (i : ℕ) (hi : i < 2^c.n) (l b : Coord) (j : ℕ) (s : ℝ)
    (hs : s ∈ Ioo (-ulp (Cell.bits m c.n)) (ulp (Cell.bits m c.n))) :
    let f := term c q mesh flow i l b j
    HasDerivAt f (deriv f s) s ∧ |deriv f s| ≤ R / ulp (Cell.bits m c.n) * (1/4)^j := by
  have along : flow i (mesh 0) = mesh i := by simpa using motion.along 0 i (by omega)
  have disk := Cell.line_disk a hr hρ hd hn hR hi.le along b (Cell.poly q.m (c.step q) j l)
  obtain ⟨d,bound⟩ := slope disk (ulp_pos _) hs
  refine ⟨d,bound.trans ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (safe.small.weighted l j) (ulp_pos _).le

theorem U_bound (i : ℕ) (hi : i < 2^c.n) (l b : Coord) (j : ℕ) :
    |PowerSeries.coeff j (U c q mesh flow i l b)| ≤ R / ulp (Cell.bits m c.n) * (1/4)^j := by
  rw [U, Matrix.of_apply, PowerSeries.coeff_mk]
  exact (term_slope a hr hρ hd hn hR safe motion i hi l b j 0
    ⟨neg_lt_zero.mpr (ulp_pos _),ulp_pos _⟩).2

omit hR in
private theorem nearby (i : ℕ) (hi : i < 2^c.n) (l b : Coord) :
    ∀ᶠ s : ℝ in 𝓝 0, HasSum (fun j => term c q mesh flow i l b j s)
      (term c q mesh flow (i+1) l b 0 s) := by
  let L : ℝ := 2^(3*c.n+2*m+1)
  have pos : 0 < L := by unfold L; positivity
  have small (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ s : ℝ in 𝓝 0, |s| < δ :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [small _ (ulp_pos ((c.n+1)^2)), small _ (ulp_pos (4*c.u)),
    small _ (div_pos (ulp_pos (4*c.u)) pos)] with s hs ht hu
  let x := mesh 0 + Pi.single b s
  have e : ‖x-mesh 0‖ = |s| := by
    simp only [x, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs]
  have lip := a.flow_lip hr hρ hd hn le_rfl (i := 0) (k := i) (by omega)
    (x := x) (y := mesh 0) (e.le.trans hs.le)
    (by rw [sub_self, norm_zero]; exact (ulp_pos _).le)
  rw [motion.along 0 i (by omega), zero_add, e] at lip
  have tube : ‖flow i x - mesh i‖ ≤ ulp (4*c.u) :=
    lip.trans ((lt_div_iff₀' pos).mp hu).le
  have sum := arc_sum safe (motion.cell i hi _ tube) l
  rw [← motion.semi 0 i 1 (by omega) x (e.le.trans ht.le)] at sum
  simp only [Cell.coeff_poly] at sum
  simpa only [term, Cell.poly, CellLie.term_zero, MvPolynomial.eval_X] using sum

/-- Differentiate the cell expansion on the launch line. Only the germ of
the endpoint identity needs the real flow law and the small real tubes. -/
theorem U_sum (i : ℕ) (hi : i+1 < 2^c.n) (l b : Coord) :
    HasSum (fun j => PowerSeries.coeff j (U c q mesh flow i l b))
      (PowerSeries.constantCoeff (U c q mesh flow (i+1) l b)) := by
  let f := term c q mesh flow i l b
  let δ := ulp (Cell.bits m c.n)
  have zero : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr (ulp_pos _),ulp_pos _⟩
  have d := term_slope a hr hρ hd hn hR safe motion i (by omega) l b
  have near := nearby a hr hρ hd hn safe motion i (by omega) l b
  have bound (j : ℕ) (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
      ‖deriv (f j) s‖ ≤ R / δ * (1/4)^j := by
    rw [Real.norm_eq_abs]; exact (d j s hs).2
  have der := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := fun j => deriv (f j))
    (majorant (R / δ)) isOpen_Ioo isPreconnected_Ioo (fun j s hs => (d j s hs).1)
    bound zero near.self_of_nhds.summable zero
  have eq : term c q mesh flow (i+1) l b 0 =ᶠ[𝓝 0] fun s => ∑' j, f j s :=
    near.mono fun _ sum => sum.tsum_eq.symm
  have hs : Summable (fun j => deriv (f j) 0) :=
    .of_norm_bounded (majorant (R / δ)) fun j => bound j 0 zero
  simp only [U, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.constantCoeff_mk]
  exact (der.congr_of_eventuallyEq eq).deriv.symm ▸ hs.hasSum

theorem U_tail (i : ℕ) (hi : i+1 < 2^c.n) (l b : Coord) :
    |(∑ j ∈ Finset.range (c.D+1), PowerSeries.coeff j (U c q mesh flow i l b)) -
      PowerSeries.constantCoeff (U c q mesh flow (i+1) l b)| ≤
        2 * (R / ulp (Cell.bits m c.n)) * ulp c.D := by
  let B := R / ulp (Cell.bits m c.n)
  have nn : 0 ≤ B := div_nonneg (zero_le_one.trans safe.1) (ulp_pos _).le
  have sum := (hasSum_nat_add_iff' (c.D+1)).mpr (U_sum a hr hρ hd hn hR safe motion i hi l b)
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (B * ulp c.D)
  rw [abs_sub_comm, ← Real.norm_eq_abs]
  refine (sum.norm_le_of_bounded geom ?_).trans_eq (by change _ = 2 * B * ulp c.D; ring)
  intro j
  rw [Real.norm_eq_abs]
  apply (U_bound a hr hρ hd hn hR safe motion i (by omega) l b _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ nn
  rw [ulp, ← one_div_pow, ← pow_add]
  apply (pow_le_pow_left₀ (by norm_num) (by norm_num : (1:ℝ)/4 ≤ 1/2) _).trans
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

end ThreeBody.BlockLearn.JetSeam
