module
public import ThreeBody.FlybyPrediction
public import ThreeBody.SpatialRate
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A genuinely spatial family. Bodies 0 and 1 start by approaching;
at t=1/10 their distance is below three quarters of its launch value. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Flyby.Example
open Escape.Coupling

def launch (m : Body → ℝ) (r : ℝ) : Input :=
  ⟨m, ![0, ![4*r,0,0], ![0,4*r,0]],
    ![0, ![-20*r,20*r,0], ![0,20*r,20*r]]⟩

variable {m : Body → ℝ} {r : ℝ}

theorem admitted (hm : ∀ i, 0 < m i) (hr : 0 < r) (small : ∑ i, m i < r^3/64) :
    Corridor (launch m r) r (16*r) := by
  refine ⟨hr,by linarith,hm,small,?_,?_⟩
  · let d : Body → Body → V3 :=
      ![![0, ![1/3,2/3,0], ![0,1,0]],
        ![![-1/3,-2/3,0], 0, ![0,1/2,1/2]],
        ![![0,-1,0], ![0,-1/2,-1/2], 0]]
    intro i j ij
    use d i j
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals norm_num [d,launch,dot,Fin.sum_univ_three]; constructor <;> linarith
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [launch,abs_of_pos hr] <;> constructor <;> linarith

theorem every_mass (hm : ∀ i, 0 < m i) : ∃ r, Corridor (launch m r) r (16*r) := by
  let M := ∑ i, m i
  have p : 0 < M := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  let r := 64*M+1
  have h : 1 ≤ r := by unfold r; linarith
  refine ⟨r,admitted hm (by linarith) ?_⟩
  change M < r^3/64
  have e : 64*M < r := by unfold r; linarith
  linarith [pow_le_pow_right₀ h (by decide : 1 ≤ 3)]

theorem spatial (m : Body → ℝ) (hr : 0 < r) :
    let a := launch m r
    0 < dot (cross (a.p 1-a.p 0) (a.p 2-a.p 0)) (a.v 2-a.v 0) := by
  simp [dot,cross,launch,Fin.sum_univ_three]
  positivity

theorem excluded (m : Body → ℝ) (hr : 0 < r) (s R : ℝ) :
    ¬ AtRate (launch m r) s R := by
  intro h
  have n := (abs_lt.mp (h.test.near 1 0)).1
  norm_num [Input.reclock,launch] at n
  have neg : -(20*r)/s < 0 := div_neg_of_neg_of_pos (by linarith) h.pos
  obtain ⟨k,hk⟩ := h.test.gap 0 1 (by decide)
  fin_cases k <;> norm_num [Input.reclock,launch,abs_of_pos hr] at hk <;> linarith

def gap (m : Body → ℝ) (r t : ℝ) :=
  let a := launch m r
  let x := track a (correction a) t
  separation (x 0) (x 1)

variable (h : Corridor (launch m r) r (16*r))
include h

theorem initial : gap m r 0 = 4*r := by
  have hr := h.radius
  simp [gap,separation,launch,Fin.sum_univ_three,Real.sqrt_sq (by positivity : 0 ≤ 4*r)]

theorem approaching : HasDerivAt (gap m r) (-20*r) 0 := by
  let a := launch m r
  let x := track a (correction a)
  have d (k : Fin 3) : HasDerivAt (fun t => x t 1 k-x t 0 k) (a.v 1 k-a.v 0 k) 0 := by
    have u (i : Body) : HasDerivAt (fun t => x t i k) (a.v i k) 0 := by
      simpa only [velocity_zero] using h.solves.velocity 0 le_rfl i k
    exact (u 1).fun_sub (u 0)
  have sq := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (d k).fun_pow 2)
  have hr := h.radius
  have nz : (∑ k, (x 0 1 k-x 0 0 k)^2) ≠ 0 := by
    simp [x,a,launch,Fin.sum_univ_three,hr.ne']
  apply (sq.sqrt nz).congr_deriv
  simp [x,a,launch,Fin.sum_univ_three,Real.sqrt_sq (by positivity : 0 ≤ 4*r)]
  field_simp

theorem closer : gap m r (1/10) < 3*r := by
  have hr := h.radius
  let a := launch m r
  have t : (0:ℝ) ≤ 1/10 := by norm_num
  have e := h.distance t
    ⟨h.positive,fun s hs => h.solves.apart s hs.1,fun s hs => h.solves.velocity s hs.1,
      fun s hs => h.solves.gravity s hs.1⟩ (track_zero a _) (velocity_zero a) 0 1
    (u:=fun _ => 0) continuousOn_const (b:=r/16) (by positivity)
    (fun s hs => by simpa using h.valid.bound s hs)
  have b : separation (track a (fun _ => 0) (1/10) 0)
      (track a (fun _ => 0) (1/10) 1) ≤ 29*r/10 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    simp [track,integral,prim,part,a,launch,Fin.sum_univ_three]
    nlinarith
  unfold gap
  dsimp only
  unfold a at b
  linarith [(abs_le.mp e).2]

theorem farther {t : ℝ} (ht : 2 ≤ t) : 4*r < gap m r t := by
  apply lt_of_lt_of_le _ (h.clearance (by linarith : 0 ≤ t) 0 1 (by decide))
  unfold Escape.Power.U
  nlinarith [h.radius]

end ThreeBody.Spatial.Flyby.Example
