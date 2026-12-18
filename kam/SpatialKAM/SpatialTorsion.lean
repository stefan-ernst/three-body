module

public import SpatialKAM.MixedTrace
public import SpatialKAM.FrameLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-73 / TB-79. The actual spatial Newtonian torsion along the
hierarchical path, in the same canonical eigenframe as the quartic. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Hierarchy
open KAM.Planetary Gram Projected Real Filter Topology

def off (a : ℝ) := B a (vec true + vec false) - B a (vec true) - B a (vec false)

theorem B_split (a : ℝ) (v : Fast) :
    B a v = B a (vec true) * v 0 ^ 2 + B a (vec false) * v 1 ^ 2 + off a * (v 0 * v 1) := by
  let V := fun v : Fast => ((0:ℝ),v)
  have he : V v = v 0 • V (vec true) + v 1 • V (vec false) := by
    apply Prod.ext
    · simp [V]
    · funext i; fin_cases i <;> simp [V,vec]
  have hp : V (vec true + vec false) = V (vec true) + V (vec false) := by simp [V]
  unfold V at he hp
  simp only [off,B,he,hp,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

def inner (r C S L A D E M : ℝ) :=
  (r+1)/2 * (C*A + r^2*S*D + r*L*E) + (C + r^3*S)*M/2

def outer (r C S L A D E M : ℝ) :=
  (r+1)/2 * (S*A + C*D - L*E) + (S + r*C)*M/2

def scaled (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r : ℝ) :=
  f r (c r ^ 2) (s r ^ 2 / r) (c r * s r / √r)
    (B (r^2) (vec true)) (B (r^2) (vec false)) (off (r^2)) (mode r)

theorem scaled_eq {r : ℝ} (hr : 0 < r) (ha : |r^2| < 1/4) :
    lastColumn (Projected.tilt (path r)) 0 / r^2 = scaled inner r ∧
    lastColumn (Projected.tilt (path r)) 1 / r^3 = scaled outer r := by
  have h₀ : Ray.scale (path r) = (r+1)/(2*r) := by
    simp [Ray.scale,path,relativeCoeff,action,sq]
    field_simp
    <;> ring
  have h₁ : Ray.firstMode (path r) = r^4 * mode r := by
    simp [Ray.firstMode,path,mode]
    field_simp
  have e₀ := last_trace hr ha 0
  have e₁ := last_trace hr ha 1
  simp only [Fin.castSucc_zero] at e₀
  simp only [show (1 : Fin 2).castSucc = 1 from rfl] at e₁
  constructor
  · rw [e₀,h₀,h₁,B_split]
    simp only [normal,Matrix.cons_val_zero,Matrix.cons_val_one,
      show col (path r) 0 0 = c r from rfl,show col (path r) 0 1 = s r from rfl,
      div_pow,sq_sqrt hr.le,scaled,inner]
    field_simp
  · rw [e₁,h₀,h₁,B_split]
    simp only [normal,Matrix.cons_val_zero,Matrix.cons_val_one,(second r).1,(second r).2,
      div_pow,sq_sqrt hr.le,scaled,outer]
    field_simp
    ring

theorem mixed_limits : MixedLimits := by
  obtain ⟨hc,hs,hl⟩ := frame_limits
  have hb (v : Fast) : Tendsto (fun r => B (r^2) v) (𝓝[>] 0) (𝓝 (B 0 v)) :=
    (continuous_B v).tendsto.comp (square.mono_right nhdsWithin_le_nhds)
  have he : Tendsto (fun r => off (r^2)) (𝓝[>] 0) (𝓝 (off 0)) :=
    ((hb _).sub (hb _)).sub (hb _)
  have ha := hb (vec true)
  have hd := hb (vec false)
  rw [diagonal] at ha hd
  have hm := mode_limit
  have h := right
  have hi : Tendsto (scaled inner) (𝓝[>] 0)
      (𝓝 (inner 0 1 0 0 (9/2) (9/2) (off 0) (3/2))) := by
    exact (((h.add_const 1).div_const 2).mul
      (((hc.mul ha).add (((h.pow 2).mul hs).mul hd)).add ((h.mul hl).mul he))).add
        (((hc.add ((h.pow 3).mul hs)).mul hm).div_const 2)
  have ho : Tendsto (scaled outer) (𝓝[>] 0)
      (𝓝 (outer 0 1 0 0 (9/2) (9/2) (off 0) (3/2))) := by
    exact (((h.add_const 1).div_const 2).mul
      (((hs.mul ha).add (hc.mul hd)).sub (hl.mul he))).add
        (((hs.add (h.mul hc)).mul hm).div_const 2)
  norm_num [inner,outer] at hi ho
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ |r^2| < 1/4 := by
    filter_upwards [small] with r hr
    rw [abs_of_nonneg (sq_nonneg _)]
    exact ⟨hr.1,by nlinarith [hr.1,hr.2.1]⟩
  exact ⟨hi.congr' (hev.mono fun _ hr => (scaled_eq hr.1 hr.2).1.symm),
    ho.congr' (hev.mono fun _ hr => (scaled_eq hr.1 hr.2).2.symm)⟩

theorem determinant :
    Tendsto (fun t => (Gram.matrix (Gram.planar (path t)) (Projected.tilt (path t))).det / t^8)
      (𝓝[>] 0) (𝓝 (-27/16)) :=
  (show Limits Projected.tilt from ⟨mixed_limits.1,mixed_limits.2,Projected.vertical⟩).determinant

theorem spatial_quartic : Nonempty QuarticStep := Projected.quarticStep mixed_limits

theorem spatial_normalization : Nonempty Normalization := Projected.normalization mixed_limits

theorem five_tori {cap : ℝ} (hc : 0 < cap) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < cap ∧ ∃ S : Set Relative, MeasurableSet S ∧
      0 < MeasureTheory.volume S ∧ ∀ x ∈ S, ∃ w K, Physical q w K ∧ x ∈ Set.range K ∧
        Set.range K ⊆ S := by
  obtain ⟨q⟩ := spatial_quartic
  exact q.five_tori hc

end SpatialKAM.RPS.Hierarchy
