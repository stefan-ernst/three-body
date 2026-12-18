module
public import ThreeBody.BlockArc
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-70. A division-free source inverse for the **undamped** lift.
Abel's identity cancels the three reciprocal factors on the graph.
Hence the two-time kernel is a fixed polynomial in two one-time labels. -/
@[expose] public section
namespace ThreeBody.BlockVolume
open BlockArc Matrix Set

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type) := Matrix ι ι ℝ

theorem jacobi {t : ℝ} {U : ℝ → Mat ι} {D : Mat ι}
    (h : ∀ i j, HasDerivAt (fun s => U s i j) (D i j) t) :
    HasDerivAt (fun s => (U s).det)
      (∑ j, ((U t).updateCol j (fun i => D i j)).det) t := by
  simp_rw [det_apply']
  have d (σ : Equiv.Perm ι) := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun j s => U s (σ j) j) (f' := fun j => D (σ j) j) (fun j _ => h (σ j) j)
  have ds (σ : Equiv.Perm ι) := (d σ).const_mul (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ)
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => ds σ)).congr_deriv
  simp only [Finset.mul_sum,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),updateCol_self]
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [updateCol_ne (Finset.mem_erase.mp hi).1]

theorem abel {t : ℝ} {U : ℝ → Mat ι} {A : Mat ι}
    (h : ∀ i j, HasDerivAt (fun s => U s i j) ((A * U t) i j) t) :
    HasDerivAt (fun s => (U s).det) ((∑ j, A j j) * (U t).det) t := by
  have d := jacobi (U := fun s => (U s)ᵀ) (D := (A * U t)ᵀ) (fun i j => h j i)
  simp only [det_transpose] at d
  apply d.congr_deriv
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [transpose_apply,Matrix.mul_apply]
  simpa only [transpose_apply,smul_eq_mul,det_transpose] using
    (det_updateCol_sum (U t)ᵀ j (A j))
end

abbrev Tangent := Mat Coord

def gaps {R : Type} [CommRing R] (z : Coord → R) (e : Body) :=
  ∑ j, (pos z (right e) j - pos z (left e) j)^2

def weight {R : Type} [CommRing R] (z : Coord → R) := ∏ e : Body, z (.inr e)^3

def multiplier {R : Type} [CommRing R] (a z : Coord → R) :=
  ∏ e : Body, (a (.inr e) * z (.inr e) * gaps z e)^3

def onGraph (z : Z) := ∀ e, z (.inr e)^2 * gaps z e = 1

theorem graph_eq (x v : Triple) (apart : ∀ i j, i ≠ j → 0 < separation (x i) (x j)) :
    onGraph (graph x v) := by
  intro e
  have ij : left e ≠ right e := by fin_cases e <;> decide
  have h := apart _ _ ij
  have eq : gaps (graph x v) e = (separation (x (left e)) (x (right e)))^2 := by
    simp [gaps,pos,graph,physical,separation,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [eq,graph,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ h.ne')]

theorem nz {z : Z} (g : onGraph z) (e : Body) : z (.inr e) ≠ 0 := by
  intro h
  have := g e
  simp [h] at this

theorem weight_ne {z : Z} (g : onGraph z) : weight z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun e _ => pow_ne_zero _ (nz g e)

theorem cancellation {z : Z} (a : Z) (g : onGraph z) :
    multiplier a z * weight z = weight a := by
  rw [multiplier,weight,weight,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← mul_pow,show a (.inr e)*z (.inr e)*gaps z e*z (.inr e) =
    a (.inr e)*(z (.inr e)^2*gaps z e) by ring,g e,mul_one]

noncomputable section
def diagonal (m : Body → ℝ) (σ : ℝ) (z : Z) (A : Tangent) :=
  ∀ i, HasDerivAt (fun r : ℝ => σ * field m (z + Pi.single i r) i) (A i i) 0

theorem trace_formula {m : Body → ℝ} {σ : ℝ} {z : Z} {A : Tangent}
    (h : diagonal m σ z A) (g : onGraph z) :
    ∑ i, A i i = ∑ e : Body, 3 * (σ * field m z (.inr e)) / z (.inr e) := by
  have fixed (i : Physical) : A (.inl i) (.inl i) = 0 := by
    apply (h (.inl i)).unique
    rcases i with ⟨i,k⟩|⟨i,k⟩ <;>
      simp [field,pos,vel] <;> exact hasDerivAt_const _ _
  rw [Fintype.sum_sum_type]
  simp only [fixed,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun e _ => (h (.inr e)).unique ?_
  simp only [field,pos,vel,Pi.add_apply,Pi.single_eq_same,Pi.single_apply,
    reduceCtorEq,ite_false,add_zero]
  have d := (((hasDerivAt_id' (0:ℝ)).const_add (z (.inr e))).pow 3).neg
  apply ((d.mul_const _).const_mul σ).congr_deriv
  have := nz g e
  field_simp
  ring

theorem weight_deriv {m : Body → ℝ} {σ t : ℝ} {z : ℝ → Z} {A : Tangent}
    (h : diagonal m σ (z t) A) (g : onGraph (z t))
    (motion : HasDerivAt z (σ • field m (z t)) t) :
    HasDerivAt (fun s => weight (z s)) ((∑ i, A i i) * weight (z t)) t := by
  have d (e : Body) := (hasDerivAt_pi.mp motion (.inr e)).pow 3
  apply (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun e s => z s (.inr e)^3) (fun e _ => d e)).congr_deriv
  rw [trace_formula h g,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [weight,← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
  simp only [Pi.smul_apply,smul_eq_mul]
  have := nz g e
  field_simp
  ring

structure Along (m : Body → ℝ) (σ T : ℝ) (z : ℝ → Z) (U A : ℝ → Tangent) : Prop where
  identity : U 0 = 1
  graph : ∀ t ∈ Icc 0 T, onGraph (z t)
  motion : ∀ t ∈ Icc 0 T, HasDerivAt z (σ • field m (z t)) t
  partials : ∀ t ∈ Icc 0 T, diagonal m σ (z t) (A t)
  variation : ∀ t ∈ Icc 0 T, ∀ i j, HasDerivAt (fun s => U s i j) ((A t * U t) i j) t

variable {m : Body → ℝ} {σ T : ℝ} {z : ℝ → Z} {U A : ℝ → Tangent}

theorem volume (h : Along m σ T z U A) (ht : 0 ≤ T) :
    (U T).det * weight (z 0) = weight (z T) := by
  let f := fun t => (U t).det / weight (z t)
  have d (t) (atT : t ∈ Icc 0 T) : HasDerivAt f 0 t := by
    have hd := abel (U := U) (A := A t) (h.variation t atT)
    have hw := weight_deriv (h.partials t atT) (h.graph t atT) (h.motion t atT)
    exact (hd.div hw (weight_ne (h.graph t atT))).congr_deriv (by ring)
  have bd := norm_image_sub_le_of_norm_deriv_right_le_segment (f := f) (f' := fun _ => 0)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) T (right_mem_Icc.mpr ht)
  have eq : f T = f 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using bd))
  unfold f at eq
  rw [h.identity,det_one,div_eq_div_iff (weight_ne (h.graph T (right_mem_Icc.mpr ht)))
    (weight_ne (h.graph 0 (left_mem_Icc.mpr ht))),one_mul] at eq
  exact eq

theorem source_inverse (h : Along m σ T z U A) (ht : 0 ≤ T) :
    (multiplier (z 0) (z T) • (U T).adjugate) * U T = 1 := by
  have g := h.graph T (right_mem_Icc.mpr ht)
  have eq : multiplier (z 0) (z T) * (U T).det = 1 := by
    apply mul_right_cancel₀ (weight_ne (h.graph 0 (left_mem_Icc.mpr ht)))
    rw [mul_assoc,volume h ht,one_mul,cancellation _ g]
  rw [Matrix.smul_mul,adjugate_mul,smul_smul,eq,one_smul]

end
end ThreeBody.BlockVolume
