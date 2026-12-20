module
public import ThreeBody.CellScaleRun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-153. One uniform chord budget including independent errors.
Use an exact rephased layer for coefficient disks, and a nearby
zero-offset point (the true mesh sample) for the accuracy disks. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockLearn Filter Topology Metric Set
open Chart (CZ)

variable {μ h : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ R r B : ℝ} {k : ℕ}

def expand (k : ℕ) (z : CZ) := (2:ℂ)^k • z

theorem expand_dist (k : ℕ) (x y : CZ) :
    ‖expand k x-expand k y‖ = 2^k*‖x-y‖ := by
  rw [expand,expand,← smul_sub,norm_smul,norm_pow,Complex.norm_ofNat]

def Restart (μ h : ℚ) (D : Five → Frame → CZ) (k : ℕ) (B η : ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ p, Sheet D k B p →
    bias (expand k p) = 0 ∧
    ∀ x z, ‖x-p‖ ≤ η*l → ‖x-z‖ ≤ η*l^2 → bias (expand k z) = 0 →
    ∀ c : ℂ, ‖c‖ ≤ 2 → cap μ h k l (expand k (p+c • (x-p)))

namespace Control
variable (a : Control μ h K w J D P k ρ R)
include a

theorem restart : ∃ B > (0:ℝ), B ≤ ρ ∧ ∃ η > (0:ℝ), Restart μ h D k B η := by
  obtain ⟨δ,hd,dr,dp,box⟩ := a.margin
  obtain ⟨e,he,go⟩ := (Filter.Eventually.and
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin)
    (a.enter hd dr dp box)).exists
  have hp := a.atlas.pos
  let A := (2:ℝ)^k
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨η,hη,small,room,err⟩ := (show ∀ᶠ η in 𝓝[>] (0:ℝ),
      0 < η ∧ 4*(A*η) ≤ ρ/2 ∧ 2*(A*η) ≤ ρ*e ∧
      12*(A*η/(ρ/2))^2+2*(ρ⁻¹*(A*η)) ≤ e^2 from
    eventually_mem_nhdsWithin.and ((chooseSmall (f := fun u => 4*(A*u))
      (by fun_prop) (by simp) (by positivity)).and
      ((chooseSmall (f := fun u => 2*(A*u)) (by fun_prop) (by simp) (by positivity)).and
        (chooseSmall (f := fun u => 12*(A*u/(ρ/2))^2+2*(ρ⁻¹*(A*u)))
          (by fun_prop) (by simp) (by positivity))))).exists
  refine ⟨δ/2,by positivity,by linarith,η,hη,?_⟩
  rintro l hl low p ⟨t,b,hb,hp'⟩
  let y := expand k p
  change y = _ at hp'
  have bl : ‖layer b‖ ≤ ρ := by rw [layer_norm]; linarith
  have atY : ‖y-base μ K t‖ ≤ ρ/2 := by
    rw [hp']
    exact (a.atlas.near t bl).trans ((mul_le_mul_of_nonneg_left
      (show ‖layer b‖ ≤ δ by rw [layer_norm]; linarith) (by positivity)).trans box)
  have zero : bias y = 0 := by
    rw [← (calibration a.atlas a.turns a.cal t (x := y) (by linarith)).2,hp',
      a.atlas.left t _ bl]
    rfl
  have localBox (u : CZ) (hu : ‖u-y‖ ≤ ρ/2) : ‖u-base μ K t‖ ≤ ρ :=
    (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (by linarith)
  refine ⟨zero,?_⟩
  intro x z hx hz bz c hc i hi
  let v := expand k x-y
  have dv : ‖v‖ ≤ A*η*l := by
    unfold v y
    rw [expand_dist,mul_assoc]
    exact mul_le_mul_of_nonneg_left hx ha.le
  have dx : ‖v‖ ≤ A*η := dv.trans (mul_le_of_le_one_right (by positivity) low)
  have dz : ‖expand k x-expand k z‖ ≤ A*η*l^2 := by
    rw [expand_dist,mul_assoc]
    exact mul_le_mul_of_nonneg_left hz ha.le
  have atX : ‖expand k x-y‖ ≤ ρ/2 := dx.trans (by linarith [mul_pos ha hη])
  have atZ : ‖expand k z-y‖ ≤ ρ/2 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (expand k x) _).trans
    rw [norm_sub_rev (expand k z)]
    change _ + ‖v‖ ≤ _
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ A*η)
      (show l^2 ≤ 1 by nlinarith),mul_pos ha hη]
  have first := bias_lip a.atlas a.turns a.cal (localBox _ atX) (localBox _ atZ)
  rw [bz,sub_zero] at first
  have first' := first.trans (mul_le_mul_of_nonneg_left dz (by positivity))
  have bent := chord (by positivity : 0 < ρ/2)
    (fun u hu => (calibration a.atlas a.turns a.cal t
      ((localBox u (mem_closedBall_iff_norm.mp hu)).trans (by linarith))).1)
    (fun u hu => by
      have hu' := (localBox u (mem_closedBall_iff_norm.mp hu)).trans
        (by linarith : ρ ≤ 2*ρ)
      rw [← (calibration a.atlas a.turns a.cal t hu').2]
      exact (norm_snd_le _).trans ((norm_snd_le _).trans (a.atlas.cap t u hu')))
    zero (v := v) (by linarith) hc
  have endpt : y+v = expand k x := add_sub_cancel ..
  rw [endpt] at bent
  have last : ‖bias (y+c • v)‖ ≤ (e*l)^2 := by
    apply (norm_le_norm_sub_add _ (c • bias (expand k x))).trans
    rw [norm_smul]
    apply (add_le_add (bent.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (div_le_div_of_nonneg_right dv (by positivity : 0 ≤ ρ/2)) 2)
        (by norm_num))) (mul_le_mul hc first' (norm_nonneg _) (by norm_num))).trans
    apply le_trans _ (show e^2*l^2 = (e*l)^2 from (mul_pow ..).symm).le
    apply le_trans _ (mul_le_mul_of_nonneg_right err (sq_nonneg l))
    exact le_of_eq (by ring)
  have near : ‖y+c • v-D t (layer b)‖ ≤ ρ*(e*l) := by
    rw [← hp',add_sub_cancel_left,norm_smul]
    apply (mul_le_mul hc dv (norm_nonneg _) (by norm_num)).trans
    linarith [mul_le_mul_of_nonneg_right room hl.le]
  have eq : expand k (p+c • (x-p)) = y+c • v := by
    unfold v y expand
    rw [smul_add,smul_comm,smul_sub]
  rw [eq]
  exact (go l hl low t b hb _ near last i hi).1

theorem track (hm : 0 < μ) (b : Patches μ K D k B r) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ t x, Balanced μ x → bias x = 0 →
      ‖x-reference μ (K t)‖ ≤ d*l → ∀ i : ℕ, i*l ≤ 1 →
      let z := samples (masses μ) h i x
      bias (Chart.embed z) = 0 ∧ ∃ u ∈ range (angles μ k K), ‖scaled k z-u‖ ≤ τ*l := by
  obtain ⟨d,hd,pro⟩ := b.rephase a.atlas a.ground hm
  obtain ⟨δ,hδ,dr,dp,box⟩ := a.margin
  let m := min δ d
  have md : m ≤ δ := min_le_left ..
  have hp := a.atlas.pos
  have go := a.enter (lt_min hδ hd) (md.trans dr) (md.trans dp)
    ((mul_le_mul_of_nonneg_left md (by positivity : 0 ≤ ρ⁻¹)).trans box)
  obtain ⟨e,he,run,price⟩ := (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ _ ∧ _ from
    eventually_mem_nhdsWithin.and (go.and (chooseSmall
      (f := fun e => (1+r⁻¹)*(‖center μ k‖*(ρ⁻¹*(2*e)))) (by fun_prop) (by simp) hτ))).exists
  refine ⟨ρ*e,by positivity,?_⟩
  intro l hl low t x bal zero near i hi z
  have start : ‖Chart.embed x - D t (layer 0)‖ ≤ ρ*(e*l) := by
    rw [map_zero,a.atlas.origin,base,← Chart.embed_sub,Chart.norm_embed,← mul_assoc]
    exact near
  have init : bias (Chart.embed x) = 0 := by rw [embed_bias,zero]; funext j; simp
  have step := run l hl low t 0 (by simp; positivity) _ start
    (by rw [init,norm_zero]; positivity)
  have all (j : ℕ) (hj : j ≤ i) : ‖samples (masses μ) h j x‖ ≤ 2^k := by
    have s := (step j ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hl.le).trans hi)).1
    rwa [iterate_real,Chart.norm_embed] at s
  have valid (j : ℕ) (hj : j ≤ i) : Balanced μ (samples (masses μ) h j x) := by
    induction j with
    | zero => exact bal
    | succ j ih =>
      unfold samples
      rw [Function.iterate_succ_apply']
      exact balanced_step (ih (by omega)) a.safe (all j (by omega))
  obtain ⟨y,eq,size,normal,last⟩ := (step i hi).2
  rw [iterate_real] at eq
  obtain ⟨u,hu,dist⟩ := pro _ y z (size.trans (min_le_right ..)) (valid i le_rfl) eq
  have hr := b.pos
  have sz := size.trans (md.trans dp)
  have loc := (a.atlas.near (advanceBy w h t i) sz).trans
    ((mul_le_mul_of_nonneg_left (size.trans md) (by positivity)).trans box)
  refine ⟨?_,u,hu,dist.trans ?_⟩
  · change bias (Chart.embed ((realStep (masses μ) h)^[i] x)) = _
    rw [eq,← (calibration a.atlas a.turns a.cal _
      (loc.trans (by linarith : ρ/2 ≤ 2*ρ))).2,a.atlas.left _ _ sz,last,init]
  apply le_trans _ (mul_le_mul_of_nonneg_right price hl.le)
  simp only [mul_assoc]
  gcongr

end Control
end ThreeBody.PredictionTarget.CellScale
