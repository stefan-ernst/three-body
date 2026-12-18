module

public import ThreeBody.ReturnLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. Build the fixed-width projection used by every horizon. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget ReturnCell BlockArc BlockLearn BlockCheck Metric Set
open Chart (CZ)

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {s m k : ℕ}
  {D : M → Box s m → CZ} {P : M → CZ → Box s m} {ρ R : ℝ}

private theorem distance (u v : CZ) :
    ‖raw k u - raw k v‖ = 2^k * ‖u-v‖ := by
  rw [raw,raw,← smul_sub,norm_smul,norm_pow,Complex.norm_ofNat]

namespace Coordinates
variable (a : Coordinates p h S k D P ρ)
include a

theorem projection (room : 2*R ≤ ρ) (y : M) :
    let B := closedBall (inputPoint k y) (min ρ (ρ*(R/2)) / 2^k)
    ∃ L : CZ → CZ, AnalyticOnNhd ℂ L B ∧
      (∀ z : M, inputPoint k z ∈ B → L (inputPoint k z) = inputPoint k z) ∧
      ∀ u ∈ B, ∃ b : Row s, ‖b‖ ≤ R/2 ∧ raw k (L u) = D y (slide s m b) := by
  intro B
  have hp := a.pos
  let b := fun u => (P y (raw k u)).1
  let L := fun u => ((2:ℂ)^k)⁻¹ • D y (slide s m (b u))
  have eq (u) : raw k (L u) = D y (slide s m (b u)) := by
    simp [raw,L,smul_smul]
  have sub (u) (hu : u ∈ B) :
      ‖raw k u - Chart.embed y.val‖ ≤ ρ ∧ ‖b u‖ ≤ R/2 := by
    have bound := (le_div_iff₀' (by positivity : 0 < (2:ℝ)^k)).mp
      (mem_closedBall_iff_norm.mp hu)
    rw [← distance,raw_input] at bound
    obtain ⟨near,small⟩ := le_min_iff.mp bound
    have est := a.lip y near (v := Chart.embed y.val) (by simpa using hp.le)
    rw [a.centered,sub_zero] at est
    exact ⟨near,(norm_fst_le _).trans (est.trans ((inv_mul_le_iff₀ hp).mpr small))⟩
  refine ⟨L,?_,?_,fun u hu => ⟨b u,(sub u hu).2,eq u⟩⟩
  · intro u hu
    obtain ⟨near,small⟩ := sub u hu
    have rawHol : AnalyticAt ℂ (raw k) u := by unfold raw; fun_prop
    have bh : AnalyticAt ℂ b u := analyticAt_fst.comp
      ((a.inverse y _ (mem_closedBall_iff_norm.mpr (near.trans (by linarith)))).comp rawHol)
    have dh := a.chart y (slide s m (b u))
      (mem_closedBall_zero_iff.mpr (by rw [slide_norm]; linarith))
    exact (analyticAt_const (v := ((2:ℂ)^k)⁻¹)).smul (dh.comp (f := slide s m ∘ b)
      (((slide s m).analyticAt _).comp bh))
  · intro z hz
    have near := (sub _ hz).1
    rw [raw_input] at near
    have layer := a.layer y z (by rwa [← Chart.embed_sub,Chart.norm_embed] at near)
    have fix : slide s m (b (inputPoint k z)) = P y (Chart.embed z.val) := by
      unfold b
      rw [raw_input]
      exact Prod.ext rfl layer.symm
    unfold L
    rw [fix,a.right _ _ near,← raw_input k z.val,raw,inv_smul_smul₀ (pow_ne_zero k two_ne_zero)]

theorem patches (hk : 1 ≤ k) (safe : Cell.Safe p h (2^k+1)) (d : ℕ) :
    ∃ b, ∀ n, Patches p h k d n b (scaled k '' M) := by
  obtain ⟨R,hr,room,thin,push⟩ := a.uniform safe hk
  let A := 1 + ρ⁻¹ + (R⁻¹ + 2*R⁻¹^2)
  have hp := a.pos
  have ha : 1 ≤ A := by unfold A; linarith [inv_pos.mpr hp,inv_pos.mpr hr,sq_nonneg R⁻¹]
  have cost : R⁻¹ + 2*R⁻¹^2 ≤ A := le_add_of_nonneg_left (by positivity)
  have large : ρ⁻¹ ≤ A := by unfold A; linarith [inv_pos.mpr hr,sq_nonneg R⁻¹]
  obtain ⟨b,hb,width⟩ := cubic_budget
    (by positivity : 0 < min ρ (ρ*(R/2)) / (2:ℝ)^k) ha k d
  refine ⟨b,fun n => ⟨?_,?_⟩⟩
  · rintro _ ⟨y,hy,rfl⟩
    have bd := a.inside ⟨y,hy⟩
    change ‖y‖ ≤ _ at bd
    rw [← Chart.norm_embed,← raw_input k y,raw,norm_smul,norm_pow,Complex.norm_ofNat,
      inputPoint,Chart.norm_embed] at bd
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^k)).mp (by linarith)
  rintro _ ⟨z,hz,rfl⟩
  let y : M := ⟨z,hz⟩
  obtain ⟨L,hol,fix,values⟩ := a.projection room y
  have sub := closedBall_subset_closedBall (x := inputPoint k y) hb.le
  refine ⟨L,hol.mono sub,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩ hw'
    exact fix ⟨w,hw⟩ (sub hw')
  intro i hi u hu v hv
  obtain ⟨t,ht,eq⟩ := values u (sub hu)
  obtain ⟨l,hl,small,cap,time,init⟩ := width n
  have fit : l ≤ R/2 := by
    have lim : R⁻¹*l ≤ A*l :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans cost) hl.le
    have : R⁻¹*l ≤ 1/2 := by linarith
    linarith [(inv_mul_le_iff₀ hr).mp this]
  refine a.transport hk room thin push cost large ha hl small fit (i := i) ?_
    y ht (v := raw k v) ?_
  · have pos := zero_lt_one.trans_le ha
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ 2^n)
      (by positivity)).trans time
  · rw [← eq,distance]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.mp hv) (by positivity)) (zero_le_one.trans ha)).trans init

end Coordinates

def Criterion (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (S : M → M) (d k s m : ℕ) (D : M → Box s m → CZ)
    (P : M → CZ → Box s m) (ρ : ℝ), graph q.input.p q.input.v ∈ M ∧ 1 ≤ k ∧
    Cell.Safe q.m (σ/2^d) (2^k+1) ∧ Coordinates q.m (σ/2^d) S k D P ρ

theorem Criterion.patched {q : Query} {σ : ℚ} (c : Criterion q σ) : Patched q σ := by
  obtain ⟨M,S,d,k,s,m,D,P,ρ,start,hk,safe,a⟩ := c
  obtain ⟨b,patches⟩ := a.patches hk safe d
  refine ⟨M,d,k,b,start,safe,?_,patches⟩
  intro y hy
  rw [show realStep q.m (σ/2^d) y = _ from a.step ⟨y,hy⟩]
  exact (S ⟨y,hy⟩).property

theorem predict : Prediction Criterion := predict_of fun _ _ => Criterion.patched

end ThreeBody.ReturnRows
