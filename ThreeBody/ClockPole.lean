module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! TB-56. A simple pole prevents the two columns of a fundamental
system from having a common finite derivative span over the base field.
In the application R = K[Z], `atRoot` specializes Z to a zero of the
denominator and `lift` substitutes the transcendental orbital phase. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ClockPole

variable {K R F : Type*} [Field K] [CharZero K] [CommRing R] [Field F]
  [Algebra K R] [Algebra K F]

structure Pole (K R F : Type*) [Field K] [CommRing R] [Field F]
    [Algebra K R] [Algebra K F] where
  lift : R →ₐ[K] F
  inj : Function.Injective lift
  atRoot : R →ₐ[K] K
  d : R → R
  D : F → F
  add : ∀ x y, D (x+y) = D x + D y
  mul : ∀ x y, D (x*y) = D x*y + x*D y
  commute : ∀ p, D (lift p) = lift (d p)
  h : R
  g : R
  denom : lift h ≠ 0
  root : atRoot h = 0
  simple : atRoot (d h) ≠ 0
  residue : atRoot g ≠ 0

namespace Pole
variable (p : Pole K R F)

/-- Numerators in `h^(n+1) D^(n+2) v = A_n v + B_n Dv`. -/
def coeff : ℕ → R × R
  | 0 => (p.g,0)
  | n+1 =>
    let (a,b) := coeff n
    (p.h*p.d a - (n+1:ℕ)*p.d p.h*a + p.g*b,
     p.h*(a+p.d b) - (n+1:ℕ)*p.d p.h*b)

theorem leading (n : ℕ) :
    p.atRoot (p.coeff n).1 ≠ 0 ∧ p.atRoot (p.coeff n).2 = 0 := by
  induction n with
  | zero => exact ⟨p.residue,map_zero _⟩
  | succ n ih =>
    simp only [coeff,map_add,map_sub,map_mul,map_natCast,p.root,ih.2,zero_mul,
      mul_zero,add_zero,zero_sub,neg_zero]
    exact ⟨neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr n.succ_ne_zero) p.simple) ih.1),trivial⟩

omit [CharZero K] in
private theorem power (n : ℕ) :
    p.D (p.lift p.h ^ (n+1)) = (n+1:ℕ)*p.lift (p.d p.h)*p.lift p.h^n := by
  induction n with
  | zero => simp [p.commute]
  | succ n ih =>
    rw [pow_succ _ (n+1),p.mul,ih,p.commute]
    push_cast
    ring

def Solves (v : F) := p.lift p.h * p.D (p.D v) = p.lift p.g * v

omit [CharZero K] in
theorem cleared {v : F} (hv : p.Solves v) (n : ℕ) :
    p.lift p.h ^ (n+1) * p.D^[n+2] v =
      p.lift (p.coeff n).1 * v + p.lift (p.coeff n).2 * p.D v := by
  induction n with
  | zero => simpa [coeff,Function.iterate_succ_apply'] using (show
      p.lift p.h * p.D (p.D v) = p.lift p.g * v from hv)
  | succ n ih =>
    have e := congrArg p.D ih
    rw [p.mul,p.power,p.add,p.mul,p.mul,p.commute,p.commute] at e
    rw [Function.iterate_succ_apply' _ (n+2),coeff]
    simp only [map_add,map_sub,map_mul,map_natCast]
    unfold Solves at hv
    linear_combination p.lift p.h * e - (n+1:ℕ)*p.lift (p.d p.h)*ih +
      p.lift (p.coeff n).2 * hv

theorem fractions :
    LinearIndependent K (fun n => p.lift (p.coeff n).1 / p.lift p.h^(n+1)) := by
  apply linearIndependent_iff'.mpr
  intro s c eq i hi
  by_contra hn
  classical
  let t := s.filter fun j => c j ≠ 0
  have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let m := t.max' ht
  have hm : m ∈ t := t.max'_mem ht
  let term := fun j => c j • (p.lift (p.coeff j).1 / p.lift p.h^(j+1))
  have e : ∑ j ∈ t, term j = 0 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    · exact eq
    intro j hj h
    have z : c j = 0 := by_contra fun hj' => h (Finset.mem_filter.mpr ⟨hj,hj'⟩)
    simp [term,z]
  let poly := fun j => algebraMap K R (c j) * (p.coeff j).1 * p.h^(m-j)
  have clear : ∑ j ∈ t, poly j = 0 := by
    apply p.inj
    rw [map_sum,map_zero,← zero_mul (p.lift p.h^(m+1)),← e,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have le : j ≤ m := t.le_max' j hj
    simp only [poly,term,map_mul,map_pow,AlgHom.commutes,Algebra.smul_def,
      pow_sub₀ _ p.denom le,pow_succ]
    have := p.denom
    field_simp
  have ev := congrArg p.atRoot clear
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem m hm] at ev
  · simp [poly,(Finset.mem_filter.mp hm).2,(p.leading m).1] at ev
  · intro j hj hjm
    have pos := Nat.sub_pos_of_lt (lt_of_le_of_ne (show j ≤ m from t.le_max' j hj) hjm)
    simp [poly,p.root,zero_pow pos.ne']

/-- The paired derivatives of two independent solutions cannot lie
in a finite-dimensional K-space. -/
theorem independent {u v : F} (hu : p.Solves u) (hv : p.Solves v)
    (basis : u*p.D v - v*p.D u ≠ 0) :
    LinearIndependent K (fun n : ℕ => (p.D^[n+2] u,p.D^[n+2] v)) := by
  let project : F × F →ₗ[K] F :=
    { toFun := fun w => (w.1*p.D v - w.2*p.D u) / (u*p.D v - v*p.D u)
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add]; ring
      map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,
        Algebra.smul_def]; ring }
  apply LinearIndependent.of_comp project
  have eq : project ∘ (fun n : ℕ => (p.D^[n+2] u,p.D^[n+2] v)) =
      (fun n => p.lift (p.coeff n).1 / p.lift p.h^(n+1)) := by
    funext n
    apply (div_eq_div_iff basis (pow_ne_zero _ p.denom)).mpr
    linear_combination p.D v * p.cleared hu n - p.D u * p.cleared hv n
  rw [eq]
  exact p.fractions

end Pole
end ThreeBody.ClockPole
