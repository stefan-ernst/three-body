module

public import ThreeBody.PredictionChord
public import ThreeBody.PredictionPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Build the long maps from the exact signed series. The only
complex dynamics required here are value bounds on discrete iterates. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Set Metric
open Chart (CZ radius)

def samples (p : Body → ℚ) (h : ℚ) (i : ℕ) : Z → Z := (realStep p h)^[i]

def longMap (p : Body → ℚ) (h : ℚ) (k i : ℕ) (u : CZ) : CZ :=
  (complexStep p h)^[i] ((2:ℂ)^k • u)

variable {p : Body → ℚ} {h : ℚ} {k i n d a m : ℕ} {G : Set Z}

theorem longMap_real (x : Z) :
    longMap p h k i (inputPoint k x) = Chart.embed (samples p h i x) := by
  have eq : (2:ℂ)^k • inputPoint k x = Chart.embed x := by
    funext j
    simp [inputPoint,scaled]
    field_simp
  rw [longMap,eq,iterate_real]
  rfl

theorem longMap_hol (safe : Cell.Safe p h (2^k+1)) {V : Set CZ}
    (bd : ∀ j ≤ i, ∀ u ∈ V, ‖longMap p h k j u‖ ≤ 2^k) :
    AnalyticOnNhd ℂ (longMap p h k i) V := by
  intro u hu
  have hol := iterate_analytic (x := (2:ℂ)^k • u) (j := i) safe
    (fun j hj => add_le_add_left (bd j hj.le u hu) _)
  exact hol.comp (show AnalyticAt ℂ (fun z : CZ => (2:ℂ)^k • z) u by fun_prop)

/-- `G` is in scaled coordinates. The output cap is fixed before
choosing the step. A doubled patch allows Cauchy bounds on `P`. -/
structure Patches (p : Body → ℚ) (h : ℚ) (k d n a : ℕ) (G : Set Z) : Prop where
  inside : ∀ z ∈ G, ‖z‖ ≤ 1/2
  patch : ∀ z ∈ G, ∃ P : CZ → CZ,
    let B := closedBall (Chart.embed z) (4*(1/(2:ℝ)^a))
    AnalyticOnNhd ℂ P B ∧
    (∀ w ∈ G, Chart.embed w ∈ B → P (Chart.embed w) = Chart.embed w) ∧
    ∀ i ≤ 2^n, ∀ u ∈ B, ∀ v ∈ closedBall (P u) (radius a d n),
      ‖longMap p h k i v‖ ≤ 2^k

theorem Patches.center (b : Patches p h k d n a G) {z : Z} (hz : z ∈ G)
    (hi : i ≤ 2^n) : ∀ v ∈ closedBall (Chart.embed z) (radius a d n),
      ‖longMap p h k i v‖ ≤ 2^k := by
  obtain ⟨P,_,fix,bd⟩ := b.patch z hz
  have here := mem_closedBall_self (x := Chart.embed z) (by positivity : 0 ≤ 4*(1/(2:ℝ)^a))
  simpa only [fix z hz here] using bd i hi _ here

private theorem shrink (am : a ≤ m) : radius m d n ≤ radius a d n :=
  div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) am)) (pow_pos (Chart.horizon_pos d n) _).le

private theorem patch_lip {P : CZ → CZ} {z : CZ} {r : ℝ} (hr : 0 < r)
    (hol : AnalyticOnNhd ℂ P (closedBall z (4*r)))
    (bd : ∀ u ∈ closedBall z (4*r), ‖P u‖ ≤ 1) :
    ∀ u ∈ closedBall z (2*r), ∀ v ∈ closedBall z (2*r), ‖P u - P v‖ ≤ r⁻¹ * ‖u-v‖ := by
  have sub : closedBall z (2*r) ⊆ closedBall z (4*r) :=
    closedBall_subset_closedBall (by linarith)
  intro u hu v hv
  apply (convex_closedBall z (2*r)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hol y (sub hy)).differentiableAt) _ hv hu
  intro y hy
  have inc : closedBall y r ⊆ closedBall z (4*r) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hy])
  simpa only [norm_iteratedFDeriv_one,pow_one,one_mul] using
    Chart.derivative_bound zero_le_one hr 1 (by simp : (1:ℕ)*r ≤ r)
      (hol.mono inc) (fun w hw => bd w (inc hw))

theorem Patches.tube (b : Patches p h k d n a G)
    (safe : Cell.Safe p h (2^k+1)) (am : a ≤ m) (km : k ≤ m) (big : 2 ≤ m)
    {y : Z} {ρ : ℝ} (track : ∀ j ≤ 2^n, ∃ z ∈ G, ‖scaled k (samples p h j y)-z‖ ≤ ρ) :
    Chart.Tubes m d k n (1/2^a) ρ (fun j => samples p h j y) (samples p h) G
      (longMap p h k) := by
  refine ⟨b.inside,track,fun _ _ _ _ x _ => longMap_real x,?_⟩
  intro z hz
  obtain ⟨P,hol,fix,bd⟩ := b.patch z hz
  let r := 1/(2:ℝ)^a
  have hr : 0 < r := by unfold r; positivity
  have small : r ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have sub : closedBall (Chart.embed z) (2*r) ⊆ closedBall (Chart.embed z) (4*r) :=
    closedBall_subset_closedBall (by linarith)
  have cap (u) (hu : u ∈ closedBall (Chart.embed z) (4*r)) : ‖P u‖ ≤ 1 := by
    have h0 := bd 0 (Nat.zero_le _) u hu _ (mem_closedBall_self (Chart.radius_pos _ _ _).le)
    change ‖(2:ℂ)^k • P u‖ ≤ (2:ℝ)^k at h0
    rw [norm_smul,norm_pow,Complex.norm_ofNat] at h0
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^k)).mp (by simpa using h0)
  refine ⟨P,hol.mono sub,?_,fun w hw h => fix w hw (sub h),?_,?_⟩
  · intro u hu
    have m4 : (2:ℝ)^2 ≤ 2^m := pow_le_pow_right₀ (by norm_num) big
    have z2 := b.inside z hz
    have near := mem_closedBall_iff_norm.mp hu
    have triangle := norm_le_norm_sub_add u (Chart.embed z)
    rw [Chart.norm_embed] at triangle
    change ‖u - Chart.embed z‖ ≤ 2*r at near
    linarith [norm_sub_le u (P u),cap u (sub hu)]
  · intro u hu v hv
    apply (patch_lip hr hol cap u hu v hv).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [r] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) am
  · intro j hj u hu
    have bound (l) (hl : l ≤ j) (v) (hv : v ∈ closedBall (P u) (radius m d n)) :=
      bd l (hl.trans hj) u (sub hu) v (closedBall_subset_closedBall (shrink am) hv)
    exact ⟨longMap_hol safe bound,fun v hv =>
      (bound j le_rfl v hv).trans (pow_le_pow_right₀ (by norm_num) km)⟩

theorem Patches.real (b : Patches p h k d n a G) (safe : Cell.Safe p h (2^k+1))
    {y : Z} {ρ : ℝ} (am : a ≤ m) (dm : d ≤ m) (hn : 20*m+10 ≤ n)
    (hρ : ρ ≤ Chart.clearance m d n)
    (tube : Chart.Tubes m d k n (1/2^a) ρ (fun j => samples p h j y) (samples p h) G
      (longMap p h k)) :
    RealFlow p h y n (fun j => samples p h j y) (samples p h) := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,?_⟩
  intro j hj x hx
  obtain ⟨z,hz,near⟩ := tube.inner hρ dm hn le_rfl hj
  have sub : Chart.radius m d n / 4 ≤ Chart.radius a d n :=
    (div_le_self (Chart.radius_pos _ _ _).le (by norm_num)).trans (shrink am)
  have bound (l) (hl : l ≤ 2^n) : ‖samples p h l x‖ ≤ 2^k := by
    have e := b.center hz hl (inputPoint k x) (closedBall_subset_closedBall sub (near x hx))
    rwa [longMap_real,Chart.norm_embed] at e
  simpa only [Nat.cast_pow,Nat.cast_ofNat,samples] using
    path_of_iterates (N := 2^n) (x := x) safe (fun l hl => add_le_add_left (bound l hl) _)

end ThreeBody.PredictionTarget
