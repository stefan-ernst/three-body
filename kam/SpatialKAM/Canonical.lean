module

public import SpatialKAM.Primitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differentiate the planar input, the mutual tilt and the common tilt
in separate slots. Only the diagonal value of each mixed coefficient
survives, since `wedge u u = 0`. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open ThreeBody KAM.Planetary
open scoped ContDiff Topology

private def a (x : Flat) := momentum x.1.1
private def b (x : Flat) := momentum x.1.2
private def g (x : Flat) := a x + b x - action x.2.1
private def C (x : Flat) := coeff (a x) (b x) (action x.2.1)
private def D (x : Flat) := coeff (b x) (a x) (action x.2.1)
private def S (x : Flat) := -(transverse (a x) (b x) (action x.2.1) / a x)
private def T (x : Flat) := transverse (a x) (b x) (action x.2.1) / b x
private def F (x : Flat) := 1 / (2 * g x)
private def H (x : Flat) := outer (g x) (action x.2.2) / g x

private def innerWeight (x y : Flat) :=
  a x * mixed x.2.1 (C x) (S x) y.2.1 (C y) (S y) +
  b x * mixed x.2.1 (D x) (T x) y.2.1 (D y) (T y)
private def outerWeight (x y : Flat) :=
  g x * mixed x.2.2 (F x) (H x) y.2.2 (F y) (H y)

private def stage (x y z : Flat) : Canonical :=
  let R := common (g z) z.2.2 1
  pack (pairUp x.1.1 (R ∘ tilt (a y) (b y) y.2.1 (-1)))
    (pairUp x.1.2 (R ∘ tilt (b y) (a y) y.2.1 1))

private def firstB (x : Flat) : Flat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun y => KAM.symplecticForm x.1.1 y.1.1 + KAM.symplecticForm x.1.2 y.1.2
      map_add' := by intros; simp [KAM.symplecticForm, Fin.sum_univ_two]; ring
      map_smul' := by intros; simp [KAM.symplecticForm, Fin.sum_univ_two]; ring }

private def nodeB (u : Node) : Node →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := wedge u
      map_add' := by intros; simp [wedge]; ring
      map_smul' := by intros; simp [wedge]; ring }

private theorem wedge_derivative {x : Flat} {w : Flat → ℝ}
    (hw : DifferentiableAt ℝ w x) (he : w x = 1) (L : Flat →L[ℝ] Node) (v : Flat) :
    fderiv ℝ (fun y => w y * wedge (L x) (L y)) x v = wedge (L x) (L v) := by
  let M := (nodeB (L x)).comp L
  have h0 : M x = 0 := by change wedge (L x) (L x) = 0; unfold wedge; ring
  change fderiv ℝ (fun y => w y * M y) x v = M v
  rw [fderiv_fun_mul hw M.differentiableAt, he, h0, M.hasFDerivAt.fderiv,
    one_smul, zero_smul, add_zero]

private theorem diagonal {x : Flat} {f : Flat × Flat × Flat → ℝ}
    (hf : DifferentiableAt ℝ f (x, x, x)) (v : Flat) :
    fderiv ℝ (fun y => f (y, y, y)) x v =
    fderiv ℝ (fun y => f (y, x, x)) x v + fderiv ℝ (fun y => f (x, y, x)) x v +
    fderiv ℝ (fun y => f (x, x, y)) x v := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have hc := hasFDerivAt_const (𝕜 := ℝ) x x
  have hd := hf.hasFDerivAt
  rw [show fderiv ℝ (fun y => f (y, y, y)) x = _ from
        (hd.comp x (hi.prodMk (hi.prodMk hi))).fderiv,
      show fderiv ℝ (fun y => f (y, x, x)) x = _ from
        (hd.comp x (hi.prodMk (hc.prodMk hc))).fderiv,
      show fderiv ℝ (fun y => f (x, y, x)) x = _ from
        (hd.comp x (hc.prodMk (hi.prodMk hc))).fderiv,
      show fderiv ℝ (fun y => f (x, x, y)) x = _ from
        (hd.comp x (hc.prodMk (hc.prodMk hi))).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ← map_add]
  congr 1
  simp

namespace regular
variable {x : Flat} (h : regular x)
include h

private theorem weights :
    (DifferentiableAt ℝ (innerWeight x) x ∧ innerWeight x x = 1) ∧
    (DifferentiableAt ℝ (outerWeight x) x ∧ outerWeight x x = 1) := by
  have ha : ContDiffAt ℝ ω a x := by unfold a momentum planeCross; fun_prop
  have hb : ContDiffAt ℝ ω b x := by unfold b momentum planeCross; fun_prop
  have hr : ContDiffAt ℝ ω (fun y : Flat => action y.2.1) x := by unfold action sq; fun_prop
  have hg : ContDiffAt ℝ ω g x := (ha.add hb).sub hr
  have ht := transverse_diff ha hb hr (Valid.hg h) (Valid.rad h)
  have pa : 0 < a x := Valid.ha h
  have pb : 0 < b x := Valid.hb h
  have pg : 0 < g x := Valid.hg h
  have pd : 0 < b x + a x - action x.2.1 := (Valid.swap h).hg
  have po : 0 < g x - action x.2.2 / 2 := by
    have : action x.2.2 < 2 * g x := Valid.top h
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hc : ContDiffAt ℝ ω C x := by
      unfold C coeff
      change ContDiffAt ℝ ω (fun y => (2 * b y - action y.2.1) / (4 * g y * a y)) x
      fun_prop (disch := positivity)
    have hd : ContDiffAt ℝ ω D x := by
      unfold D coeff
      fun_prop (disch := positivity)
    have hs : ContDiffAt ℝ ω S x := (ht.div ha pa.ne').neg
    have hu : ContDiffAt ℝ ω T x := ht.div hb pb.ne'
    apply ContDiffAt.differentiableAt (n := ω) _ (by simp)
    unfold innerWeight mixed; fun_prop
  · have h1 : Rotation x.2.1 (C x) (S x) := Valid.first h
    have h2 : Rotation x.2.1 (D x) (T x) := Valid.second h
    rw [innerWeight, h1.diag, h2.diag, C, D, coeff, coeff, add_comm (b x)]
    unfold g at pg
    field_simp
    ring
  · have hf : ContDiffAt ℝ ω F x := by unfold F; fun_prop (disch := positivity)
    have hh : ContDiffAt ℝ ω H x := by
      unfold H outer
      refine ContDiffAt.div (ContDiffAt.sqrt ?_ po.ne') hg pg.ne'
      unfold action sq; fun_prop
    apply ContDiffAt.differentiableAt (n := ω) _ (by simp)
    unfold outerWeight mixed; fun_prop
  · have he : Rotation x.2.2 (F x) (H x) := Valid.passive h
    rw [outerWeight, he.diag, F]
    field_simp

private theorem stage_diff : DifferentiableAt ℝ
    (fun y : Flat × Flat × Flat => stage y.1 y.2.1 y.2.2) (x, x, x) := by
  let p := (x, x, x)
  have ha : ContDiffAt ℝ ω (fun y : Flat × Flat × Flat => a y.2.1) p := by
    unfold a momentum planeCross; fun_prop
  have hb : ContDiffAt ℝ ω (fun y : Flat × Flat × Flat => b y.2.1) p := by
    unfold b momentum planeCross; fun_prop
  have hu : ContDiffAt ℝ ω (fun y : Flat × Flat × Flat => y.2.1.2.1) p := by fun_prop
  have hg : ContDiffAt ℝ ω (fun y : Flat × Flat × Flat => g y.2.2) p := by
    unfold g a b momentum planeCross action sq; fun_prop
  have hv : ContDiffAt ℝ ω (fun y : Flat × Flat × Flat => y.2.2.2.2) p := by fun_prop
  apply ContDiffAt.differentiableAt (n := ω) _ (by simp)
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [stage, pack, pairUp, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
    apply common_diff hg hv (Valid.hg h) (Valid.top h) 1
  · exact tilt_diff ha hb hu h (-1) (up_diff (by fun_prop))
  · exact tilt_diff hb ha hu (Valid.swap h) 1 (up_diff (by fun_prop))
  · exact tilt_diff ha hb hu h (-1) (up_diff (by fun_prop))
  · exact tilt_diff hb ha hu (Valid.swap h) 1 (up_diff (by fun_prop))

private theorem planar_slot (y : Flat) :
    spatial (mount x) (stage y x x) = firstB x y := by
  have h1 : Rotation x.2.1 (C x) (S x) := Valid.first h
  have h2 : Rotation x.2.1 (D x) (T x) := Valid.second h
  have h3 : Rotation x.2.2 (F x) (H x) := Valid.passive h
  have he (z : Flat) : stage z x x =
      pack (pairUp z.1.1 (turn x.2.2 (F x) (H x) ∘ turn x.2.1 (C x) (S x)))
        (pairUp z.1.2 (turn x.2.2 (F x) (H x) ∘ turn x.2.1 (D x) (T x))) := by
    simp only [stage, tilt, common, one_mul, neg_one_mul, neg_div, transverse_comm (a x) (b x),
      C, D, S, T, F, H]
  change spatial (stage x x x) _ = KAM.symplecticForm x.1.1 y.1.1 + KAM.symplecticForm x.1.2 y.1.2
  rw [he, he]
  simp only [spatial, pack, pairUp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, h3.inner, h1.inner, h2.inner]
  simp [dot, Fin.sum_univ_three, up, KAM.symplecticForm, Fin.sum_univ_two]

private theorem mutual_slot (y : Flat) :
    spatial (mount x) (stage x y x) = innerWeight x y * wedge x.2.1 y.2.1 := by
  have h3 : Rotation x.2.2 (F x) (H x) := Valid.passive h
  unfold F H at h3
  change spatial (stage x x x) _ = _
  simp only [stage, spatial, pack, pairUp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, common, one_mul, h3.inner]
  have hq := twist_vertical x.2.1 (C x) (S x) y.2.1 (C y) (S y) _ _ (cross_up x.1.1)
  have hp := twist_vertical x.2.1 (D x) (T x) y.2.1 (D y) (T y) _ _ (cross_up x.1.2)
  rw [innerWeight, add_mul, mul_assoc, mul_assoc (b x)]
  simpa only [twist, tilt, C, S, D, T, one_mul, neg_one_mul, neg_div,
    transverse_comm (a x) (b x), transverse_comm (a y) (b y)] using! congrArg₂ (· + ·) hq hp

private theorem common_slot (y : Flat) :
    spatial (mount x) (stage x x y) = outerWeight x y * wedge x.2.2 y.2.2 := by
  let A := tilt (a x) (b x) x.2.1 (-1)
  let B := tilt (b x) (a x) x.2.1 1
  have ht : cross (A (up x.1.1.1)) (A (up x.1.1.2)) +
      cross (B (up x.1.2.1)) (B (up x.1.2.2)) = vertical (g x) := by
    unfold regular at h
    simp only [A, B, a, b, g, tilt, one_mul, neg_one_mul, neg_div,
      transverse_comm (momentum x.1.1) (momentum x.1.2), h.first.oriented,
      h.second.oriented, cross_up, h.balance]
  have he := twist_pair x.2.2 (F x) (H x) y.2.2 (F y) (H y) _ _ _ _ ht
  change spatial (stage x x x) _ = _
  simpa only [stage, spatial, pack, pairUp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, common, one_mul, A, B, twist, F, H, outerWeight, mul_assoc] using he

theorem primitive (v : Flat) : spatial (mount x) (fderiv ℝ mount x v) = flat x v := by
  let f := fun y : Flat × Flat × Flat => spatialB (mount x) (stage y.1 y.2.1 y.2.2)
  have hd : DifferentiableAt ℝ f (x, x, x) :=
    (spatialB (mount x)).differentiableAt.comp _ h.stage_diff
  have he := diagonal hd v
  have h0 : (fun y => f (y, y, y)) = (spatialB (mount x)) ∘ mount := rfl
  have h1 : (fun y => f (y, x, x)) = firstB x := funext h.planar_slot
  have h2 : (fun y => f (x, y, x)) = fun y => innerWeight x y * wedge x.2.1 y.2.1 :=
    funext h.mutual_slot
  have h3 : (fun y => f (x, x, y)) = fun y => outerWeight x y * wedge x.2.2 y.2.2 :=
    funext h.common_slot
  rw [h0, h1, h2, h3, fderiv_comp x (spatialB (mount x)).differentiableAt
    h.analytic.differentiableAt, (spatialB (mount x)).hasFDerivAt.fderiv,
    (firstB x).hasFDerivAt.fderiv] at he
  let L := ContinuousLinearMap.snd ℝ (Phase 2 × Phase 2) (Node × Node)
  obtain ⟨⟨di, ei⟩, do', eo⟩ := h.weights
  exact he.trans (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) rfl (wedge_derivative di ei ((ContinuousLinearMap.fst ℝ Node Node).comp L) v))
    (wedge_derivative do' eo ((ContinuousLinearMap.snd ℝ Node Node).comp L) v))

theorem symplectic (u v : Flat) :
    spatial (fderiv ℝ mount x u) (fderiv ℝ mount x v) = flat u v := by
  refine symplectic_of_primitive flatB spatialB ?_ ?_ h.analytic
    ((open_regular.eventually_mem h).mono fun _ hy => regular.primitive hy) u v
  · intro y z
    change flat z y = -flat y z
    simp [flat, wedge, KAM.symplecticForm, Fin.sum_univ_two]
    ring
  · intro y z
    change spatial z y = -spatial y z
    simp [spatial, dot, Fin.sum_univ_three]
    ring

end regular

theorem admissible.symplectic {x : Input} (h : admissible x) (u v : Input) :
    spatial (fderiv ℝ raw x u) (fderiv ℝ raw x v) =
      KAM.symplecticForm u.1 v.1 + wedge u.2 v.2 := by
  have ha := (planes_regular h.1 h.2.1).1
  have ht := regular.analytic h.2.2
  unfold raw
  rw [fderiv_comp x ht.differentiableAt (ha.comp (split.analyticAt x)).differentiableAt,
    fderiv_comp x ha.differentiableAt split.differentiableAt, split.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, regular.symplectic h.2.2,
    planes_derivative h.1 h.2.1, flat, poincare_symplectic one_pos one_pos _ h.1,
    poincare_symplectic one_pos one_pos _ h.2.1, one_mul]
  change KAM.symplecticForm (![u.1.1 0, u.1.1 2], ![u.1.2 0, u.1.2 2])
      (![v.1.1 0, v.1.1 2], ![v.1.2 0, v.1.2 2]) +
    KAM.symplecticForm (![u.1.1 1, u.1.1 3], ![u.1.2 1, u.1.2 3])
      (![v.1.1 1, v.1.1 3], ![v.1.2 1, v.1.2 3]) +
    wedge (u.1.1 4, u.1.2 4) (v.1.1 4, v.1.2 4) + wedge u.2 v.2 = _
  simp [KAM.symplecticForm, Fin.sum_univ_succ, wedge]
  ring

end SpatialKAM.RPS
