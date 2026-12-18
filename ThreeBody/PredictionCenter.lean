module

public import ThreeBody.PredictionIsotropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. Add the three common translations to the five angles.
The centered velocity and its variations have zero total momentum. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn LaunchVariation

def phaseL : Slide →L[ℝ] Five := LinearMap.toContinuousLinearMap {
  toFun := phasePart
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

def driftL : Slide →L[ℝ] Z := LinearMap.toContinuousLinearMap {
  toFun := fun y i => match i with
    | .inl (.inl (_,j)) => originPart y j
    | _ => 0
  map_add' := by
    intro x y; funext i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;> simp [originPart]
  map_smul' := by
    intro c x; funext i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;> simp [originPart] }

def totalL (μ : ℚ) (b : Bool) : Z →L[ℝ] V3 := LinearMap.toContinuousLinearMap {
  toFun := fun z => weighted (fun i => (masses μ i:ℝ)) (if b then vel z else pos z)
  map_add' := by
    intro x y; funext k
    cases b <;> simp [weighted,pos,vel,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c x; funext k
    cases b <;> simp [weighted,pos,vel,Finset.mul_sum,mul_left_comm c] }

variable {μ : ℚ} {K : Five → Relative}

theorem sheet_sum (μ : ℚ) (K : Five → Relative) (t : Five) :
    sheet μ K t = fun y => angles μ 0 K (t+phaseL y) + driftL y := by
  funext y i
  rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;>
    simp [sheet,translated,angles,phaseL,driftL,reference,scaled,graph,physical,separation]

theorem sheet_hol (image : PeriodicImage (angles μ 0 K)) (t : Five) (y : Slide) :
    AnalyticAt ℝ (sheet μ K t) y := by
  rw [sheet_sum]
  exact ((image.analytic _).comp (f := fun z => t+phaseL z)
    (analyticAt_const.add (phaseL.analyticAt y))).add (driftL.analyticAt y)

theorem sheet_D (image : PeriodicImage (angles μ 0 K)) (t : Five) (y u : Slide) :
    fderiv ℝ (sheet μ K t) y u =
      fderiv ℝ (angles μ 0 K) (t+phaseL y) (phaseL u) + driftL u := by
  have d := ((image.analytic _).differentiableAt.hasFDerivAt.comp y
    (phaseL.hasFDerivAt.const_add t)).add driftL.hasFDerivAt
  rw [sheet_sum]
  exact DFunLike.congr_fun d.fderiv u

theorem center_angles (hm : 0 < μ) (K : Five → Relative) (b : Bool) (t : Five) :
    totalL μ b (angles μ 0 K t) = 0 := by
  have hp : (0:ℝ) < μ := by exact_mod_cast hm
  funext k
  cases b <;> simp [totalL,angles,scaled,weighted,pos,vel,reference,graph,physical,
    masses,absolute,Fin.sum_univ_three] <;> field_simp <;> ring

theorem center_D (hm : 0 < μ) (image : PeriodicImage (angles μ 0 K)) (b : Bool)
    (t u : Five) : totalL μ b (fderiv ℝ (angles μ 0 K) t u) = 0 := by
  have e : totalL μ b ∘ angles μ 0 K = fun _ => 0 := funext (center_angles hm K b)
  have d := (totalL μ b).hasFDerivAt.comp t (image.analytic t).differentiableAt.hasFDerivAt
  rw [e] at d
  exact DFunLike.congr_fun (d.unique (hasFDerivAt_const (𝕜 := ℝ) _ _)) u

theorem sheet_rank (hm : 0 < μ) (image : PeriodicImage (angles μ 0 K)) (t : Five) :
    Function.Injective (fderiv ℝ (sheet μ K t) 0) := by
  have hp : (0:ℝ) < μ := by exact_mod_cast hm
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  rw [sheet_D image] at hu
  have e := congrArg (totalL μ false) hu
  rw [map_add,center_D hm image,zero_add,map_zero] at e
  have o (j) : originPart u j = 0 := by
    have v : (1+2*(μ:ℝ)) * originPart u j = 0 := by
      rw [← show totalL μ false (driftL u) j = (1+2*(μ:ℝ))*originPart u j by
        simp [totalL,driftL,weighted,pos,masses,Fin.sum_univ_three]; ring,e]; rfl
    exact (mul_eq_zero.mp v).resolve_left (by positivity)
  have z : driftL u = 0 := by
    funext i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;> simp [driftL,o]
  rw [z,add_zero] at hu
  have p : phaseL u = 0 := image.rank _ (hu.trans (map_zero _).symm)
  funext i
  exact Fin.addCases (m := 5) (n := 3) (fun j => congrFun p j) (fun j => o j) i

theorem mass_drift (μ : ℚ) (u : Slide) (z : Z) :
    massForm (masses μ) (driftL u) z = dot (originPart u) (totalL μ true z) := by
  change omega (masses μ) (driftL u) z = _
  simp [omega,pair,dot,pos,vel,driftL,totalL,weighted,Fin.sum_univ_three]
  ring

theorem sheet_iso (hm : 0 < μ) (image : PeriodicImage (angles μ 0 K))
    (iso : Isotropic (masses μ) (angles μ 0 K)) (t : Five) :
    Isotropic (masses μ) (sheet μ K t) := by
  intro y u v
  have d (p q : Slide) :
      massForm (masses μ) (driftL p) (fderiv ℝ (angles μ 0 K) (t+phaseL y) (phaseL q)) = 0 := by
    rw [mass_drift,center_D hm image]; simp [dot]
  have z : massForm (masses μ) (driftL u) (driftL v) = 0 := by
    rw [mass_drift]; simp [dot,totalL,weighted,vel,driftL]
  rw [sheet_D image,sheet_D image,map_add (massForm _),add_apply,map_add,map_add,
    iso _ _ _,d,z,mass_skew _ _ (driftL v),d]
  simp

theorem sheet_moment (hm : 0 < μ) (K : Five → Relative) (t : Five) (y : Slide) :
    moment (masses μ) (sheet μ K t y) = moment (masses μ) (angles μ 0 K (t+phaseL y)) := by
  simp only [sheet_sum]
  generalize eq : angles μ 0 K (t+phaseL y) = z
  have h (j) := congrFun (center_angles hm K true (t+phaseL y)) j
  rw [eq] at h
  have zero (j) : vel z 0 j = -((μ:ℝ)*vel z 1 j+(μ:ℝ)*vel z 2 j) := by
    have a := h j
    simp [totalL,weighted,masses,Fin.sum_univ_three] at a
    linarith
  funext j
  fin_cases j <;> simp [moment,angular,cross,weighted,Fin.sum_univ_three,masses,
    show vel (z+driftL y) = vel z by funext i k; simp [vel,driftL],zero,
    show ∀ i k, pos (z+driftL y) i k = pos z i k + originPart y k from fun _ _ => rfl] <;> ring

end ThreeBody.PredictionTarget
