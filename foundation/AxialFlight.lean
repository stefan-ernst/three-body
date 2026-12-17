module

public import AxialSystem
public import ThreeBody.SpatialAxisForces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Realize the axial oscillators on an ordinary spatial Newtonian flight.
The half-base is a radius, not a fixed Cartesian component. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Axial
open Space Space.Tidal Space.Tidal.Isosceles Space.Burrau Set
open scoped RealInnerProductSpace

def masses : Masses := ⟨6/7,4/7,4/7,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def sites : Triple3 := (0,!₂[0,-1,0],!₂[0,1,0])
def launch (b : ℝ) : Triple3 := (!₂[4*b/7,0,0],!₂[-3*b/7,0,-1],!₂[-3*b/7,0,1])
def radius (P : Triple3) := ‖pair P‖/2
def speed (P Z : Triple3) := ⟪pair P,pair Z⟫/‖pair P‖/2
def height (P : Triple3) := Flyout.offset masses P 0
def distance (P : Triple3) := ‖P.2.2-P.1‖

variable {b t : ℝ} {f : ℝ → Triple3}

lemma sym (b : ℝ) : Isosceles.Symmetric sites ∧ Isosceles.Symmetric (launch b) := by
  constructor <;> simp only [Isosceles.Symmetric,Ejection.Frame.send,Exchange.labels,sites,launch,
    Prod.mk.injEq] <;> constructor
  all_goals try constructor
  all_goals ext i; fin_cases i <;> norm_num [Ejection.Line.flip]

lemma initial_spin (b : ℝ) : ‖Tidal.spin sites (launch b)‖^2 = 16 := by
  norm_num [norm3,Tidal.spin,moment,pair,sites,launch]

lemma safe (H : MaximalFlight masses sites (launch b) univ f) (t : ℝ) :
    Sundman.ordinary (f t) := by
  apply Isosceles.regular H rfl (sym b).1 (sym b).2 _ (mem_univ t)
  intro h
  have := initial_spin b
  norm_num [h] at this

theorem global (b : ℝ) : ∃ f, MaximalFlight masses sites (launch b) univ f := by
  have a : Sundman.ordinary sites := by
    apply Ejection.outside_regular
    · rw [Ejection.separation,equal_distances (sym b).1,min_self]
      exact norm_pos_iff.mpr (by intro h; have := congrArg (fun x : E => x 1) h; norm_num [sites] at this)
    · unfold Detection.innerRadius
      exact norm_pos_iff.mpr (by intro h; have := congrArg (fun x : E => x 1) h; norm_num [pair,sites] at this)
  obtain ⟨D,f,H⟩ := spatial masses sites (launch b) a
  have h : masses.angular sites (launch b) !₂[0,1,0] !₂[0,0,1] ≠ 0 := by
    norm_num [Masses.angular,Masses.relative,components,dot3,norm3,masses,sites,launch,Masses.total]
  exact ⟨f,H.all _ _ h ▸ H⟩

lemma geometry {P : Triple3} (h : Isosceles.Symmetric P) :
    distance P ^ 2 = radius P ^ 2 + height P ^ 2 := by
  rcases P with ⟨A,B,C⟩
  simp only [Isosceles.Symmetric,Ejection.Frame.send,Exchange.labels,Prod.mk.injEq] at h
  have a := congrArg (fun x : E => x 1) h.1
  have c := congrArg (fun x : E => x 2) h.1
  have p := congrArg (fun x : E => x 0) h.2.1
  have q := congrArg (fun x : E => x 1) h.2.1
  have s := congrArg (fun x : E => x 2) h.2.1
  norm_num [Ejection.Line.flip] at a c p q s
  have a' : A 1 = 0 := by linarith
  have c' : A 2 = 0 := by linarith
  norm_num [distance,radius,height,div_pow,norm3,Flyout.offset,Flyout.right,masses,pair,
    a',c',← p,← q,← s]
  ring

private lemma acceleration {x y : ℝ → E} {d : ℝ}
    (hx : HasDerivAt x (y t) t)
    (hy : HasDerivAt y ((-(6/7*(d^3)⁻¹)) • x t - (8/7:ℝ) • pull (x t)) t)
    (spin : ‖moment (x t) (y t)‖^2 = 16) (hp : 0 < ‖x t‖) (hd : 0 < d) :
    HasDerivAt (fun u => ⟪x u,y u⟫/‖x u‖/2)
      (1/(‖x t‖/2)^3 - 1/(7*(‖x t‖/2)^2) - 6*(‖x t‖/2)/(7*d^3)) t := by
  convert! (((hx.inner ℝ hy).div (radial_rate hp hx) hp.ne').div_const 2) using 1
  rw [pull,inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rw [moment_norm] at spin
  field_simp
  linear_combination -7*d^3 * spin

theorem reduced (H : MaximalFlight masses sites (launch b) univ f) :
    Reduced b (fun t => radius (f t)) (fun t => speed (f t) (deriv f t))
      (fun t => height (f t)) (fun t => height (deriv f t)) (fun t => distance (f t)) := by
  have sy (t : ℝ) := symmetric_flight H rfl (sym b).1 (sym b).2 (mem_univ t)
  have law (t : ℝ) := ((H.flight.laws t (mem_univ t)).regular (safe H t)).2
  have spin (t : ℝ) : ‖moment (pair (f t)) (pair (deriv f t))‖^2 = 16 := by
    change ‖BoundedPair.turn f t‖^2 = 16
    rw [turn_constant H rfl (sym b).1 (sym b).2 (mem_univ t), initial_spin]
  have pos (t : ℝ) : 0 < ‖pair (f t)‖ := by
    have a := spin t
    rw [moment_norm] at a
    exact (norm_nonneg _).lt_of_ne (by intro e; rw [← e] at a; nlinarith)
  have side (t : ℝ) : 0 < distance (f t) := by
    have a := geometry (sy t)
    have p : 0 < radius (f t) := half_pos (pos t)
    exact (norm_nonneg _).lt_of_ne (by intro e; change 0 = distance (f t) at e; nlinarith)
  refine ⟨?_,?_,?_,?_,fun t => half_pos (pos t),side,fun t => geometry (sy t),?_,?_,?_,?_⟩
  · rw [H.position,radius,div_eq_iff (by norm_num)]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [norm3,pair,sites]
  · norm_num [H.position,H.velocity.deriv,speed,dot3,pair,sites,launch]
  · norm_num [H.position,height,sites,Flyout.offset,pair]
  · norm_num [H.velocity.deriv,height,launch,Flyout.offset,pair]
    ring
  · intro t
    exact (radial_rate (u:=fun s => pair (f s)) (pos t)
      (pair_deriv (f:=f) (law t).1.hasDerivAt)).div_const 2
  · intro t
    exact coord_deriv (g:=fun s => Flyout.offset masses (f s))
      (Flyout.offset_deriv masses (law t).1.hasDerivAt) 0
  · intro t
    have g := pair_deriv (f:=deriv f) (law t).2
    rw [Bounds.relative,equal_force (sy t),show masses.G*masses.m₁ = 6/7 by norm_num [masses],
      show gm masses = 8/7 by norm_num [gm,masses]] at g
    exact acceleration (x:=fun s => pair (f s)) (y:=fun s => pair (deriv f s)) (d:=distance (f t))
      (pair_deriv (law t).1.hasDerivAt) g (spin t) (pos t) (side t)
  · intro t
    have g := coord_deriv (Flyout.offset_deriv masses (law t).2) 0
    have a := radial_force (f:=f) (t:=t) (sy t) masses
    rw [Ejection.force,Ejection.jacobi,show Detection.gravity masses = 2 by
      norm_num [Detection.gravity,Masses.total,masses]] at a
    rw [a,PiLp.smul_apply,smul_eq_mul] at g
    convert! g using 1
    unfold height distance
    ring

end ThreeBody.Foundation.Axial
