module

public import ThreeBody.CorrectionJet
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Ring

/-! TB-241. Newtonian correction in arbitrary fixed linear coordinates.
Only the uncorrected time functions require input formulas. -/
@[expose] public noncomputable section
namespace ThreeBody.Correction
open Finset Filter Topology RateRefinement

variable {H : ℝ} {W : Budget H} {d a b : ℕ}

/-- One Cartesian component of one edge, including its constant
coefficient in the output coordinate. -/
structure Edge (d : ℕ) where
  X : Fin 3 → Row
  w : Row
  proj : Fin 3 → Fin d → ℂ
  axis : Fin 3
  scale : ℂ

namespace Edge
variable (e : Edge d)

def defect (t : ℝ) := e.w t ^ 2 * (∑ i, e.X i t ^ 2) - 1
def v (x : Fin d → ℂ) (i : Fin 3) := ∑ j, e.proj i j * x j
def arg (t : ℝ) (z : ℂ) (x : Fin d → ℂ) :=
  z * e.defect t + e.w t ^ 2 * ∑ i, (2 * e.X i t + e.v x i) * e.v x i
def force (t : ℝ) (z : ℂ) (x : Fin d → ℂ) :=
  e.scale * ((e.X e.axis t + e.v x e.axis) * e.w t ^ 3 *
    (1 + e.arg t z x) ^ ((-3/2) : ℂ))

theorem bounded (hx : ∀ i, W.fits 1 (e.X i)) (hw : W.fits 1 e.w)
    {f : Fin d → Family} (hf : ∀ j, Jet W 10 (f j)) :
    Jet W 7 (fun t z => e.force t z (fun j => z * f j t z)) := by
  let y := fun i t z => e.v (fun j => f j t z) i
  have hy (i) : Jet W 10 (y i) :=
    Jet.sum (u := fun j t z => e.proj i j * f j t z) univ fun j =>
      (Jet.fixed (W.const _)).mul (hf j)
  have hv (i) : Jet W 0 (fun t z => e.v (fun j => z * f j t z) i) := by
    refine ((hy i).shift (by decide)).congr fun t _ => Eventually.of_forall fun z => ?_
    simp only [y,v,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have w2 : W.fits 2 (fun t => e.w t ^ 2) := by simpa [sq] using W.mul hw hw
  have x2 : W.fits 2 (fun t => ∑ i, e.X i t ^ 2) :=
    W.sum (f := fun i t => e.X i t ^ 2) univ fun i _ => by
      simpa [sq] using W.mul (hx i) (hx i)
  have hd : W.fits 4 e.defect := by
    unfold defect
    simpa [sub_eq_add_neg] using
      W.add (W.mul w2 x2) (W.widen (W.const (-1)) (Nat.zero_le _))
  let u := fun t z => e.arg t z (fun j => z * f j t z)
  have hu : Jet W 0 u := by
    let q := fun i t z => (2 * e.X i t + e.v (fun j => z * f j t z) i) * y i t z
    have hq (i) : Jet W 11 (q i) :=
      ((Jet.fixed (W.scale 2 (hx i))).add ((hv i).widen (by decide))).mul (hy i)
    have r := ((Jet.fixed w2).mul (Jet.sum univ hq)).shift (by decide)
    refine (((Jet.fixed hd).shift (by decide)).add r).congr fun t _ =>
      Eventually.of_forall fun z => ?_
    simp only [u,arg,q,y,v,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun _ _ => by ring
  have root : AnalyticAt ℂ (fun x : ℂ => (1+x) ^ ((-3/2) : ℂ)) 0 :=
    (analyticAt_const.add analyticAt_id).cpow analyticAt_const (by simp)
  have power := hu.subst (fun t _ => by simp [u,arg,v]) root
  have w3 : W.fits 3 (fun t => e.w t ^ 3) := by simpa [pow_succ] using W.mul w2 hw
  exact ((Jet.fixed (W.const e.scale)).mul
    ((((Jet.fixed (hx e.axis)).add ((hv e.axis).widen (by decide))).mul
      (Jet.fixed w3)).mul power)).widen (by decide)
end Edge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
abbrev View (d : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  Fin d → ℝ → E →L[ℂ] ℂ
variable {O : View d E}

def MatrixRows (W : Budget H) (O : View d E) (a : ℕ) (P : E →L[ℂ] E) :=
  ∀ i, ∃ r : Fin d → Row, (∀ j, W.fits a (r j)) ∧
    ∀ t, |t| ≤ H → ∀ x, O i t (P x) = ∑ j, r j t * O j t x

/-- The affine remainder includes the linear velocity field, seed
derivative and subtracted Jacobian. Only a germ of the force is needed. -/
def Newton (W : Budget H) (O : View d E) (N : ℂ × E → E) :=
  ∀ i, ∃ (r : Row) (B : Fin d → Row) (e : Fin 9 → Edge d),
    W.fits 7 r ∧ (∀ j, W.fits 7 (B j)) ∧
    (∀ l k, W.fits 1 ((e l).X k)) ∧ (∀ l, W.fits 1 (e l).w) ∧
    ∀ t, |t| ≤ H → ∀ᶠ u in 𝓝 ((0,0) : ℂ × E),
      O i t (N u) = r t + (∑ j, B j t * O j t u.2) +
        ∑ l, (e l).force t u.1 (fun j => O j t u.2)

structure Tracked (W : Budget H) (O : View d E) (a : ℕ) (f : ℂ → E) : Prop where
  hol : AnalyticAt ℂ f 0
  coord : ∀ i, Jet W a (fun t z => O i t (f z))

namespace Tracked
variable {f g : ℂ → E}

theorem widen (h : Tracked W O a f) (le : a ≤ b) : Tracked W O b f :=
  ⟨h.hol,fun i => (h.coord i).widen le⟩

theorem fixed {x : E} (h : ∀ i, W.fits a (fun t => O i t x)) :
    Tracked W O a (fun _ => x) := ⟨analyticAt_const,fun i => Jet.fixed (h i)⟩

theorem add (h : Tracked W O a f) (k : Tracked W O a g) :
    Tracked W O a (fun z => f z + g z) :=
  ⟨h.hol.add k.hol,fun i => by simp only [map_add]; exact (h.coord i).add (k.coord i)⟩

theorem sub (h : Tracked W O a f) (k : Tracked W O a g) :
    Tracked W O a (fun z => f z - g z) := by
  refine ⟨h.hol.sub k.hol,fun i => ?_⟩
  have m := (Jet.fixed (W.const (-1))).mul (k.coord i)
  simpa only [map_add,map_neg,sub_eq_add_neg,neg_one_mul] using
    (h.coord i).add (m.widen (by omega))

theorem matrix (h : Tracked W O a f) {P} (hp : MatrixRows W O b P) :
    Tracked W O (b+a) (fun z => P (f z)) := by
  refine ⟨(P.analyticAt _).comp h.hol,fun i => ?_⟩
  obtain ⟨r,hr,e⟩ := hp i
  refine (Jet.sum (u := fun j t z => r j t * O j t (f z)) univ
    fun j => (Jet.fixed (hr j)).mul (h.coord j)).congr fun t ht => ?_
  exact Eventually.of_forall fun z => (e t ht (f z)).symm

theorem shift (h : Tracked W O 10 f) : Tracked W O 0 (fun z => z • f z) :=
  ⟨analyticAt_id.smul h.hol,fun i => by
    simp only [map_smul,smul_eq_mul]; exact (h.coord i).shift (by decide)⟩

theorem force (h : Tracked W O 10 f) {N} (origin : AnalyticAt ℂ N (0,0))
    (hn : Newton W O N) : Tracked W O 7 (fun z => N (z,z • f z)) := by
  let p := fun z => (z,z • f z)
  have hp : AnalyticAt ℂ p 0 := analyticAt_id.prod h.shift.hol
  have hp0 : p 0 = (0,0) := by simp [p]
  refine ⟨(show AnalyticAt ℂ N (p 0) by rw [hp0]; exact origin).comp hp,fun i => ?_⟩
  obtain ⟨r,B,e,hr,hB,hx,hw,eq⟩ := hn i
  have lin := Jet.sum (u := fun j t z => B j t * O j t (z • f z)) univ
    fun j => (Jet.fixed (hB j)).mul (h.shift.coord j)
  have nl := Jet.sum univ fun l => (e l).bounded (hx l) (hw l) h.coord
  refine (((Jet.fixed hr).add lin).add nl).congr fun t ht => ?_
  have lim : Tendsto p (𝓝 0) (𝓝 (0,0)) := hp0 ▸ hp.continuousAt
  filter_upwards [lim.eventually (eq t ht)] with z hz
  simpa only [p,map_smul,smul_eq_mul] using hz.symm

variable [CompleteSpace E]

theorem project {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : E →L[ℂ] F) (h : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (fun z => p (f z)) 0 = p (iteratedDeriv n f 0) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',← ih h.deriv]
    apply EventuallyEq.iteratedDeriv_eq
    filter_upwards [h.eventually_analyticAt] with z hz
    exact (p.hasFDerivAt.comp_hasDerivAt z hz.differentiableAt.hasDerivAt).deriv

theorem integrate (h : Tracked W O a f) {J : E →L[ℂ] E}
    (hj : ∀ i t, |t| ≤ H → ∀ x, O i t (J x) = ∫ s in (0:ℝ)..t, O i s x) :
    Tracked W O (a+1) (fun z => J (f z)) := by
  have hol : AnalyticAt ℂ (fun z => J (f z)) 0 := (J.analyticAt _).comp h.hol
  refine ⟨hol,fun i => ⟨fun t _ => ((O i t).analyticAt _).comp hol,fun n => ?_⟩⟩
  rw [← Nat.add_assoc]
  refine W.congr (W.prim ((h.coord i).row n)) fun t ht => ?_
  simp only [jet,project _ hol,project _ h.hol]
  rw [hj i t ht]

end Tracked

variable [CompleteSpace E] {P Q J A : E →L[ℂ] E} {N : ℂ × E → E} {x : E}

/-- The seed operators act by pointwise matrices except for the signed
primitive. `A` here denotes the adjoint defect, not the Jacobian. -/
structure Data (W : Budget H) (O : View d E) (P Q J A : E →L[ℂ] E)
    (x : E) (N : ℂ × E → E) : Prop where
  forward : MatrixRows W O 1 P
  adjoint : MatrixRows W O 1 Q
  defect : MatrixRows W O 8 A
  primitive : ∀ i t, |t| ≤ H → ∀ y, O i t (J y) = ∫ s in (0:ℝ)..t, O i s y
  initial : ∀ i, W.fits 0 (fun t => O i t x)
  force : Newton W O N
  origin : AnalyticAt ℂ N (0,0)

namespace Data
variable (h : Data W O P Q J A x N)
include h

theorem bracket (m : ℕ) :
    ∃ f, Tracked W O 10 f ∧
      stage (update (1-P*Q) P Q J A x N) m = fun z => z • f z := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0,Tracked.fixed fun i => ?_,by funext z; simp [stage]⟩
    simpa using W.widen (W.const 0) (Nat.zero_le 10)
  | succ m ih =>
    obtain ⟨f,hf,eq⟩ := ih
    have v := hf.shift
    have s := (v.widen (b := 2) (by decide)).sub ((v.matrix h.adjoint).matrix h.forward)
    have integrand := (v.matrix h.defect).add ((hf.force h.origin h.force).matrix h.adjoint)
    have rhs := ((Tracked.fixed h.initial).widen (b := 9) (by decide)).add
      (integrand.integrate h.primitive)
    refine ⟨_,(s.widen (by decide)).add (rhs.matrix h.forward),?_⟩
    funext z
    rw [stage,eq]
    rfl

theorem weight (m j : ℕ) (i : Fin d) :
    W.fits (14*j) (fun t => O i t (iteratedDeriv j
      (stage (update (1-P*Q) P Q J A x N) m) 0)) := by
  obtain ⟨f,hf,eq⟩ := h.bracket m
  rw [eq]
  exact W.congr ((hf.shift.coord i).row j) fun t _ => Tracked.project (O i t) hf.shift.hol j

theorem finite (m : ℕ) (i : Fin d) :
    W.fits (14*m) (fun t => O i t (∑ j ∈ range m, PlanetaryBlocks.coeff
      (stage (update (1-P*Q) P Q J A x N) m) j)) := by
  simp only [PlanetaryBlocks.coeff,map_sum,map_smul,smul_eq_mul]
  apply W.sum (f := fun j t => (j.factorial : ℂ)⁻¹ * O i t (iteratedDeriv j
    (stage (update (1-P*Q) P Q J A x N) m) 0))
  intro j hj
  exact W.widen (W.scale _ (h.weight m j i)) (Nat.mul_le_mul_left _ (mem_range.mp hj).le)

end Data
end ThreeBody.Correction
