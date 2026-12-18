module

public import ThreeBody.EndpointRestrictedRules
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-125. Two phase coordinates at each end. The polynomial features
need only approximate the clock, and the rotation is not a search input. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Phase
open BlockArc BlockCheck EndpointDomain Hull Restricted Complex

def channel (i j : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℂ where
  toFun v := ⟨v i,v j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := by apply Complex.ext <;> simp

def residual (u : ℂ) : (Fin 4 → ℝ) →ₗ[ℝ] ℂ :=
  channel 2 3 - u • channel 0 1

theorem control {f : Family 4} {a : ℕ} {x y : Z} {U : Target} {s : ℝ} {u : ℂ}
    (unit : ‖u‖ = 1) (pos : 0 < s) (size : 4 ≤ 2^a*s)
    (fit : ∀ x y, U x y → ‖residual u (φ f x y)‖ ≤ s)
    (mem : Hull.outer f a U x y) : ‖residual u (φ f x y)‖ ≤ 50*s := by
  have small (i j k : Fin 4) : ‖channel i j (Pi.single k 1)‖ ≤ 2 := by
    apply (norm_le_abs_re_add_abs_im _).trans
    simp only [channel,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply]
    split_ifs <;> norm_num
  have row (k : Fin 4) : ‖residual u (Pi.single k 1)‖ ≤ 4 := by
    simp only [residual,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    apply (norm_sub_le ..).trans
    rw [norm_mul,unit,one_mul]
    linarith [small 2 3 k,small 0 1 k]
  have part (p : ℂ →ₗ[ℝ] ℝ) (le : ∀ z, |p z| ≤ ‖z‖) :
      |p (residual u (φ f x y))| ≤ 25*s := by
    let L : Functional 4 := s⁻¹ • p.comp (residual u)
    have eq (v) : |L v| = |p (residual u v)| / s := by
      simp [L,abs_mul,abs_of_pos pos,div_eq_inv_mul]
    have good : TestOn f a U L := by
      constructor
      · intro i
        rw [eq,div_le_iff₀ pos]
        exact (le _).trans ((row _).trans size)
      · intro b c h
        rw [eq,div_le_iff₀ pos,one_mul]
        exact (le _).trans (fit b c h)
    have h := mem L good
    rw [eq,div_le_iff₀ pos] at h
    norm_num at h
    exact h
  apply (norm_le_abs_re_add_abs_im _).trans
  exact (add_le_add (part reCLM.toLinearMap abs_re_le_norm)
    (part imCLM.toLinearMap abs_im_le_norm)).trans_eq (by ring)

variable {K : Z → Prop} {F : Z → ℂ} {δ : ℝ} {f : Family 4}

structure Model (K : Z → Prop) (F : Z → ℂ) (δ : ℝ) (f : Family 4) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/2
  unit : ∀ x, onSet K x → ‖F x‖ = 1
  inputs : ∀ x y, onSet K x → onSet K y →
    ‖channel 0 1 (φ f x y) - F x / 2‖ ≤ δ
  outputs : ∀ x y, onSet K x → onSet K y →
    ‖channel 2 3 (φ f x y) - F y / 2‖ ≤ δ

def tube (K : Z → Prop) (F : Z → ℂ) (u : ℂ) (s : ℝ) : Target := fun x y =>
  onSet K x ∧ onSet K y ∧ ‖F y - u * F x‖ ≤ s

theorem Model.box (g : Model K F δ f) {x y} (hx : onSet K x) (hy : onSet K y) :
    ∀ i, |φ f x y i| ≤ 1 := by
  have bound {v w : ℂ} (hw : ‖w‖ = 1) (e : ‖v - w/2‖ ≤ δ) : ‖v‖ ≤ 1 := by
    have d := norm_le_norm_sub_add v (w/2)
    rw [norm_div,hw,norm_ofNat] at d
    linarith [g.small]
  have h := bound (g.unit x hx) (g.inputs x y hx hy)
  have k := bound (g.unit y hy) (g.outputs x y hx hy)
  intro i
  fin_cases i
  · exact (abs_re_le_norm _).trans h
  · exact (abs_im_le_norm _).trans h
  · exact (abs_re_le_norm _).trans k
  · exact (abs_im_le_norm _).trans k

theorem Model.inside (g : Model K F δ f) {a : ℕ} {s : ℝ} {u : ℂ} {x y : Z}
    (unit : ‖u‖ = 1) (room : 4*δ ≤ s) (size : 4 ≤ 2^a*s)
    (hx : onSet K x) (hy : onSet K y) (mem : Hull.outer f a (tube K F u s) x y) :
    ‖F y - u * F x‖ ≤ 128*s := by
  have err (x y) (h : onSet K x) (k : onSet K y) :
      ‖residual u (φ f x y) - (F y - u * F x)/2‖ ≤ 2*δ := by
    rw [show residual u (φ f x y) - (F y - u * F x)/2 =
      (channel 2 3 (φ f x y) - F y / 2) - u * (channel 0 1 (φ f x y) - F x / 2) by
        simp only [residual,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]; ring]
    apply (norm_sub_le ..).trans
    rw [norm_mul,unit,one_mul,two_mul]
    exact add_le_add (g.outputs x y h k) (g.inputs x y h k)
  have fit : ∀ x y, tube K F u s x y → ‖residual u (φ f x y)‖ ≤ s := by
    rintro b c ⟨h,k,le⟩
    apply (norm_le_norm_sub_add _ ((F c - u * F b)/2)).trans
    rw [norm_div,norm_ofNat]
    linarith [err b c h k]
  have out := control unit (by linarith [g.pos]) size fit mem
  have d := norm_le_norm_sub_add ((F y - u * F x)/2) (residual u (φ f x y))
  rw [norm_sub_rev,norm_div,norm_ofNat] at d
  linarith [err x y hx hy,g.pos]

end ThreeBody.EndpointDiscovery.Phase
