module

public import KeplerRate
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Descent through a finite Liouvillian tower, by exchange and the
next-to-leading and constant coefficients of a minimal polynomial. -/
@[expose] public section
noncomputable section
namespace ThreeBody.KeplerForms
open Polynomial IntermediateField Differential
open scoped Differential
variable {E : Type*} [Field E] [Differential E] {F : Subfield E} {z x : E}

@[instance_reducible] def Closed.diff (fc : Closed F) : Differential F where
  deriv := {
    toFun := fun x => ⟨(x:E)′,fc _ x.property⟩
    map_add' := fun x y => Subtype.ext (map_add deriv (x:E) (y:E))
    map_smul' := fun m x => Subtype.ext (map_zsmul deriv m (x:E))
    map_one_eq_zero' := Subtype.ext deriv.map_one_eq_zero
    leibniz' := fun x y => Subtype.ext (deriv.leibniz (x:E) (y:E)) }

theorem Closed.extend (fc : Closed F) (hz : z′ ∈ F⟮z⟯) : Closed (F⟮z⟯).toSubfield := by
  intro x hx
  change x ∈ F⟮z⟯ at hx
  change x′ ∈ F⟮z⟯
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact hz
  | algebraMap r => exact (F⟮z⟯).algebraMap_mem ⟨_,fc _ r.property⟩
  | add _ _ _ _ i j => rw [map_add]; exact add_mem i j
  | mul _ _ p q i j =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem p j) (mul_mem q i)
  | inv _ p i =>
    rw [Derivation.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem p) _)) i

/-- Differentiate the monic equation for x, subtract its leading
multiple, and compare coefficients at any index. -/
theorem relation [CharZero E] (fc : Closed F) (hx : IsIntegral F x) {b c : E}
    (hb : b ∈ F) (hc : c ∈ F) (dx : x′ = b + c*x) (i : ℕ) :
    let p := minpoly F x
    ((p.coeff i : F) : E)′ + b * ((p.coeff (i+1) : F) : E) * (i+1) +
      c * (p.coeff i : E) * i = c * p.natDegree * (p.coeff i : E) := by
  let _ := fc.diff
  let _ : DifferentialAlgebra F E := ⟨fun _ => rfl⟩
  let p := minpoly F x
  let u : F := ⟨b,hb⟩
  let v : F := ⟨c,hc⟩
  let q := mapCoeffs p + C u * derivative p + C v * (X * derivative p) -
    C (v*p.natDegree) * p
  have root : aeval x p = 0 := minpoly.aeval F x
  have zero : aeval x q = 0 := by
    have d := deriv_aeval_eq x p
    rw [root,map_zero,dx] at d
    simp only [q,map_sub,map_add,map_mul,aeval_C,aeval_X,root,mul_zero,sub_zero]
    change _ + b * _ + c * _ = 0
    rw [eq_neg_of_add_eq_zero_left d.symm]
    ring
  have coeff (k : ℕ) : q.coeff k = (p.coeff k)′ + u * (p.coeff (k+1) * (k+1)) +
      v * (p.coeff k * k) - v * p.natDegree * p.coeff k := by
    simp only [q,coeff_sub,coeff_add,coeff_C_mul,coeff_mapCoeffs,coeff_derivative,euler_coeff]
  have eq : q = 0 := by
    by_contra n
    have le : p.natDegree ≤ q.natDegree := natDegree_le_of_dvd (minpoly.dvd F x zero) n
    apply leadingCoeff_ne_zero.mpr n
    rw [← coeff_natDegree,coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < q.natDegree+1)]
    rcases le.eq_or_lt with e|e
    · rw [← e,show p.coeff p.natDegree = 1 from (minpoly.monic hx).coeff_natDegree,
        Derivation.map_one_eq_zero]
      ring
    · simp [coeff_eq_zero_of_natDegree_lt e]
  have r := coeff i
  rw [eq,coeff_zero] at r
  have t := congrArg (algebraMap F E) (sub_eq_zero.mp r.symm)
  simp only [map_add,map_mul,map_natCast,map_one] at t
  simpa only [mul_assoc] using! t

variable [CharZero E]

theorem primitive_step (fc : Closed F) (hx : IsIntegral F x)
    (hd : x′ ∈ F) : ∃ y ∈ F, y′ = x′ := by
  let p := minpoly F x
  let n := p.natDegree
  have hn : 0 < n := minpoly.natDegree_pos hx
  have h := relation fc hx hd F.zero_mem (by simp) (n-1)
  change (p.coeff (n-1) : E)′ + x′ * (p.coeff (n-1+1) : E) * (↑(n-1:ℕ)+1) +
    0 * _ * _ = 0 * _ * _ at h
  rw [Nat.sub_add_cancel hn,show p.coeff n = 1 from (minpoly.monic hx).coeff_natDegree,
    ← Nat.cast_succ,show (n-1).succ = n by omega] at h
  simp only [Subfield.coe_one,mul_one,zero_mul,add_zero] at h
  refine ⟨-(p.coeff (n-1) : E) / n,F.div_mem (F.neg_mem (p.coeff _).property) (natCast_mem F _),?_⟩
  have ne : (n:E) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Derivation.leibniz_div_const _ _ _ (deriv.map_natCast _),smul_eq_mul,map_neg,
    eq_neg_of_add_eq_zero_left h]
  field_simp

theorem exponential_step (fc : Closed F) (hx : IsIntegral F x)
    (xn : x ≠ 0) (hd : x′/x ∈ F) :
    ∃ n : ℕ, 0 < n ∧ ∃ y ∈ F, y ≠ 0 ∧ y′/y = (x^n)′/x^n := by
  let p := minpoly F x
  let y := (p.coeff 0 : E)
  let n := p.natDegree
  have hn : 0 < n := minpoly.natDegree_pos hx
  have yn : y ≠ 0 := fun e => minpoly.coeff_zero_ne_zero hx xn (Subtype.ext e)
  refine ⟨n,hn,y,(p.coeff 0).property,yn,?_⟩
  have h := relation fc hx F.zero_mem hd (by rw [zero_add,div_mul_cancel₀ _ xn]) 0
  simp only [zero_mul,add_zero,Nat.cast_zero,mul_zero] at h
  change y′ = x′/x*n*y at h
  rw [h,mul_div_cancel_right₀ _ yn,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
    pow_sub₀ _ xn (show 1 ≤ n from hn),pow_one]
  field_simp

theorem algebraic_rate (fc : Closed F) (hx : IsAlgebraic F x) :
    let _ := fc.diff
    let p := minpoly F x
    x′ = -aeval x (mapCoeffs p) / aeval x (derivative p) := by
  let _ := fc.diff
  let _ : DifferentialAlgebra F E := ⟨fun _ => rfl⟩
  have d := deriv_aeval_eq x (minpoly F x)
  rw [minpoly.aeval,map_zero] at d
  apply (eq_div_iff ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval F x))).mpr
  rw [mul_comm]
  exact eq_neg_of_add_eq_zero_right d.symm

def Step (F : Subfield E) (x : E) :=
  IsAlgebraic F x ∨ x′ ∈ F ∨ x′/x ∈ F

/-- Start with all constants. Physical time itself is a primitive of 1. -/
inductive Tower : Subfield E → Prop
  | base (F : Subfield E) (constants : ∀ x, x ∈ F ↔ x′ = 0) : Tower F
  | step {F : Subfield E} (prev : Tower F) (x : E) (gen : Step F x) :
      Tower (F⟮x⟯).toSubfield

omit [CharZero E] in
theorem Tower.full (t : Tower F) : Full F := by
  induction t with
  | base _ k => exact fun x h => (k x).mpr h
  | @step K _ y _ ih => exact fun x h => (K⟮y⟯).algebraMap_mem ⟨x,ih x h⟩

theorem Tower.closed (t : Tower F) : Closed F := by
  induction t with
  | base _ k => intro x h; rw [(k x).mp h]; exact zero_mem _
  | @step K _ y g ih =>
    apply ih.extend
    rcases g with alg|p|l
    · rw [algebraic_rate ih alg]
      have m (P : K[X]) : aeval y P ∈ K⟮y⟯ :=
        (mem_adjoin_simple_iff K _).mpr ⟨P,1,by simp⟩
      exact div_mem (neg_mem (m _)) (m _)
    · exact (K⟮y⟯).algebraMap_mem ⟨_,p⟩
    · by_cases n : y = 0
      · rw [n,map_zero]; exact zero_mem _
      have h : y′/y ∈ K⟮y⟯ := (K⟮y⟯).algebraMap_mem ⟨_,l⟩
      simpa only [div_mul_cancel₀ _ n] using mul_mem h (mem_adjoin_simple_self K y)

omit [Differential E] [CharZero E] in
theorem algebraic_mem (m : x ∈ F) : IsAlgebraic F x := isAlgebraic_algebraMap (⟨x,m⟩ : F)

namespace Rate
variable {a b c : E} (h : Rate z a b c)
include h

theorem descend (hz : Transcendental F z) (fc : Closed F) (full : Full F)
    (g : Step F x) : Transcendental (F⟮x⟯) z := by
  by_cases alg : IsAlgebraic F x
  · have := isAlgebraic_adjoin_simple alg.isIntegral
    exact (Algebra.IsAlgebraic.transcendental_iff F (F⟮x⟯)).mp hz
  intro d
  have ax : IsAlgebraic (F⟮z⟯) x := by
    apply isAlgebraic_adjoin_iff.mpr
    exact IsAlgebraic.adjoin_singleton (A:=E) (B:=E) (x:=x) alg hz
      (isAlgebraic_adjoin_iff.mp d)
  have sub {w : E} (hw : w ∈ F) : w ∈ F⟮z⟯ := (F⟮z⟯).algebraMap_mem ⟨_,hw⟩
  have cl : Closed (F⟮z⟯).toSubfield := by
    apply fc.extend
    rw [h.explicit]
    have m := mem_adjoin_simple_self F z
    exact div_mem (pow_mem m _) (add_mem (add_mem (mul_mem (sub (full _ h.da)) (pow_mem m _))
      (mul_mem (sub (full _ h.db)) m)) (sub (full _ h.dc)))
  rcases g with bad|p|l
  · exact alg bad
  · obtain ⟨y,ym,dy⟩ := primitive_step cl ax.isIntegral (sub p)
    have m := h.primitive hz fc full ym (dy.symm ▸ p)
    have v := full (x-y) (by rw [map_sub,dy,sub_self])
    apply alg
    exact algebraic_mem (by simpa using F.add_mem v m)
  · have xn : x ≠ 0 := fun e => alg (algebraic_mem (e ▸ F.zero_mem))
    obtain ⟨n,hn,y,ym,yn,dy⟩ := exponential_step cl ax.isIntegral xn (sub l)
    have ly : y′/y ∈ F := by
      rw [dy]
      change logDeriv (x^n) ∈ F
      rw [logDeriv_pow]
      exact F.mul_mem (natCast_mem F _) l
    have m := h.exponential hz fc full ym ly
    have v := full (x^n/y) (by
      rw [← logDeriv_eq_zero,logDeriv_div _ _ (pow_ne_zero n xn) yn]
      exact sub_eq_zero.mpr dy.symm)
    apply alg
    exact IsAlgebraic.of_pow hn (algebraic_mem (by
      simpa only [div_mul_cancel₀ _ yn] using F.mul_mem v m))

/-- No solution of the mixed clock law is even algebraic over a finite
Liouvillian tower. No differential-algebra classification is assumed. -/
theorem transcendental (t : Tower F) : Transcendental F z := by
  induction t with
  | base K k =>
    intro alg
    have fc : Closed K := (Tower.base K k).closed
    let _ := fc.diff
    have m : mapCoeffs (minpoly K z) = 0 := by
      ext i : 2
      rw [coeff_mapCoeffs,coeff_zero]
      exact Subtype.ext ((k _).mp ((minpoly K z).coeff i).property)
    apply h.moving
    rw [algebraic_rate fc alg,m,map_zero,neg_zero,zero_div]
  | step prev _ g ih => exact h.descend ih prev.closed prev.full g

theorem excluded (t : Tower F) : z ∉ F := fun m => h.transcendental t (algebraic_mem m)

end Rate
end ThreeBody.KeplerForms
