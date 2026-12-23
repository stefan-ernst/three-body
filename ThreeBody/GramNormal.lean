module

public import ThreeBody.RadialTransport
public import ThreeBody.VirialClock
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! TB-238. Control of Gram errors which are not Cartesian variations.
F contains physical phase columns, N the annihilating adjoint columns.
The normal coordinates stay constant even for a perturbed force matrix. -/
@[expose] public noncomputable section
namespace ThreeBody.GramNormal
open Matrix

-- In the centre frame the quantity differentiated here is also the
-- mass-weighted sum of the three squared distances divided by total mass.
open LaunchVariation in
theorem moment {m : Body → ℝ} {I : Set ℝ} {x v : Path 3}
    (h : Solves m I x v) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun r => pair m (x r) (x r)) (2 * pair m (x s) (v s)) s ∧
    HasDerivAt (fun r => 2 * pair m (x r) (v r))
      (4 * energy m (x s) (v s) + 2 * VirialClock.potential m (x s)) s := by
  constructor
  · rw [show 2 * pair m (x s) (v s) = pair m (v s) (x s) + pair m (x s) (v s)
        by rw [pair_comm m (v s),two_mul]]
    unfold pair
    rw [← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum (A := fun i r => m i * dot (x r i) (x r i))
    intro i _
    rw [← mul_add]
    exact (dot_deriv (p := fun r => x r i) (q := fun r => x r i)
      (h.velocity s hs i) (h.velocity s hs i)).const_mul _
  · apply ((VirialClock.virial h hs).const_mul 2).congr_deriv
    ring

abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ
variable {a b c d k : ℕ} {t : ℝ}

def Rate (F : ℝ → Mat a b) (V : Mat a b) (t : ℝ) :=
  ∀ i j, HasDerivAt (fun s => F s i j) (V i j) t

private theorem Rate.mul {F : ℝ → Mat a b} {G : ℝ → Mat b c} {V W}
    (f : Rate F V t) (g : Rate G W t) :
    Rate (fun s => F s * G s) (V * G t + F t * W) t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun h _ => (f i h).fun_mul (g h j))

private theorem Rate.tr {F : ℝ → Mat a b} {V} (f : Rate F V t) :
    Rate (fun s => (F s)ᵀ) Vᵀ t := fun i j => f j i

private theorem Rate.add {F G : ℝ → Mat a b} {V W} (f : Rate F V t) (g : Rate G W t) :
    Rate (fun s => F s + G s) (V + W) t :=
  fun i j => (f i j).fun_add (g i j)

private theorem fixed (A : Mat a b) : Rate (fun _ => A) 0 t :=
  fun i j => hasDerivAt_const t (A i j)

theorem adjoint (J L : Mat 4 4) (F : ℝ → Mat 4 d) (Z : Mat d k)
    (ham : J * L = -(Lᵀ * J)) (ker : (F t)ᵀ * J * F t * Z = 0)
    (f : Rate F (L * F t) t) :
    let N := fun s => J * F s * Z
    (F t)ᵀ * N t = 0 ∧ Rate N (-(Lᵀ * N t)) t := by
  constructor
  · simpa only [Matrix.mul_assoc] using ker
  · have h := ((fixed J).mul f).mul (fixed Z)
    simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
      ← Matrix.mul_assoc,ham,Matrix.neg_mul] at h
    simpa only [Matrix.mul_assoc] using h

theorem invariant (L A : Mat 4 4) (F : Mat 4 d) (N : ℝ → Mat 4 k) (E : ℝ → Mat 4 4)
    (ann : Fᵀ * N t = 0) (n : Rate N (-(Lᵀ * N t)) t)
    (e : Rate E (L * E t + E t * Lᵀ + A * (F * Fᵀ) + F * Fᵀ * Aᵀ) t) :
    Rate (fun s => (N s)ᵀ * E s * N s) 0 t := by
  have other : (N t)ᵀ * F = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using
      congrArg Matrix.transpose ann
  have h := (n.tr.mul e).mul n
  have cancel : (N t)ᵀ * (F * (Fᵀ * (Aᵀ * N t))) = 0 := by
    rw [← Matrix.mul_assoc,other,Matrix.zero_mul]
  simp only [transpose_neg,transpose_mul,transpose_transpose,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_assoc,Matrix.neg_mul,Matrix.mul_neg,ann,Matrix.mul_zero,cancel,
    add_zero,← add_assoc,neg_add_cancel,add_neg_cancel,zero_add] at h
  simpa only [Matrix.mul_assoc] using h

-- D is the dual to F and M the dual to N. No inverse in this formula
-- is required to have a compressed history.
theorem split (F : Mat 4 d) (D : Mat d 4) (N M : Mat 4 k) (E : Mat 4 4)
    (complete : M * Nᵀ = 1 - F * D) (sym : Eᵀ = E) :
    let Y := E * Dᵀ - (1/2 : ℝ) • (F * D * E * Dᵀ)
    E = Y * Fᵀ + F * Yᵀ + M * (Nᵀ * E * N) * Mᵀ := by
  have h : M * (Nᵀ * E * N) * Mᵀ = (1 - F * D) * E * (1 - F * D)ᵀ := by
    rw [← complete,transpose_mul,transpose_transpose]
    simp only [Matrix.mul_assoc]
  dsimp only
  rw [h]
  simp only [transpose_sub,transpose_smul,transpose_mul,transpose_transpose,transpose_one,
    sym, Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,Matrix.one_mul,Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

-- The frame defect L M - M' lies in the physical span by duality.
theorem defect (F : Mat 4 d) (D : Mat d 4) (N M : Mat 4 k) (L : Mat 4 4)
    (V : Mat 4 k) (complete : M * Nᵀ = 1 - F * D)
    (dual : (-(Lᵀ * N))ᵀ * M + Nᵀ * V = 0) :
    V = L * M - F * (D * (L * M - V)) := by
  simp only [transpose_neg,transpose_mul,transpose_transpose,Matrix.neg_mul,
    Matrix.mul_assoc,neg_add_eq_zero] at dual
  have h := congrArg (fun P => P * (L * M - V)) complete
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] at h
  rw [Matrix.mul_sub Nᵀ,dual,sub_self,Matrix.mul_zero] at h
  rw [eq_comm,sub_eq_iff_eq_add,add_comm,← sub_eq_iff_eq_add]
  exact sub_eq_zero.mp h.symm

-- Product rule for the proposed lift. The last summand of Y' is a
-- known forcing from the normal coordinates, not another feedback.
theorem lift (F Y : Mat 4 d) (M : Mat 4 k) (B : Mat d k)
    (C : Mat k k) (L A : Mat 4 4) (sym : Cᵀ = C) :
    let E := Y * Fᵀ + F * Yᵀ + M * C * Mᵀ
    let V := L * M - F * B
    let U := L * Y + A * F + M * C * Bᵀ
    U * Fᵀ + Y * (L * F)ᵀ + (L * F) * Yᵀ + F * Uᵀ +
      V * C * Mᵀ + M * C * Vᵀ =
      L * E + E * Lᵀ + A * (F * Fᵀ) + F * Fᵀ * Aᵀ := by
  simp only [transpose_add,transpose_sub,transpose_mul,transpose_transpose,sym,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  abel

theorem reconstitute (F Y : ℝ → Mat 4 d) (M : ℝ → Mat 4 k) (B : Mat d k)
    (C : Mat k k) (L A : Mat 4 4) (sym : Cᵀ = C)
    (f : Rate F (L * F t) t) (m : Rate M (L * M t - F t * B) t)
    (y : Rate Y (L * Y t + A * F t + M t * C * Bᵀ) t) :
    let E := fun s => Y s * (F s)ᵀ + F s * (Y s)ᵀ + M s * C * (M s)ᵀ
    Rate E (L * E t + E t * Lᵀ + A * (F t * (F t)ᵀ) + F t * (F t)ᵀ * Aᵀ) t := by
  have h := ((y.mul f.tr).add (f.mul y.tr)).add ((m.mul (fixed C)).mul m.tr)
  dsimp only
  rw [← lift (F t) (Y t) (M t) B C L A sym]
  simpa only [Matrix.mul_zero,add_zero,← add_assoc] using h

end ThreeBody.GramNormal
