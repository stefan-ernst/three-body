module

public import SpatialKAM.Inclination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Analyticity of both inclination maps, including when either or both
nodes vanish. Recovery in a neighborhood implies full differential rank. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open ThreeBody KAM.Planetary
open scoped ContDiff Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

private theorem turn_diff {w : E → Node} {c s : E → ℝ} {z : E → V3}
    (hw : ContDiffAt ℝ ω w x) (hc : ContDiffAt ℝ ω c x)
    (hs : ContDiffAt ℝ ω s x) (hz : ContDiffAt ℝ ω z x) :
    ContDiffAt ℝ ω (fun t => turn (w t) (c t) (s t) (z t)) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;> simp [turn, sq] <;> fun_prop

theorem transverse_diff {a b r : E → ℝ}
    (ha : ContDiffAt ℝ ω a x) (hb : ContDiffAt ℝ ω b x) (hr : ContDiffAt ℝ ω r x)
    (hg : 0 < a x + b x - r x)
    (hd : 0 < (2 * a x - r x) * (2 * b x - r x) * (2 * (a x + b x) - r x) / 8) :
    ContDiffAt ℝ ω (fun t => transverse (a t) (b t) (r t)) x := by
  unfold transverse
  fun_prop (disch := first | exact hd.ne' | exact hg.ne' | norm_num)

theorem tilt_diff {a b : E → ℝ} {u : E → Node} {v : Node}
    (ha : ContDiffAt ℝ ω a x) (hb : ContDiffAt ℝ ω b x) (hu : ContDiffAt ℝ ω u x)
    (h : Valid (a x) (b x) (u x) v) (sign : ℝ) {z : E → V3} (hz : ContDiffAt ℝ ω z x) :
    ContDiffAt ℝ ω (fun t => tilt (a t) (b t) (u t) sign (z t)) x := by
  have hr : ContDiffAt ℝ ω (fun t => action (u t)) x := by unfold action sq; fun_prop
  exact turn_diff hu
    (((contDiffAt_const.mul hb).sub hr).div
      ((contDiffAt_const.mul ((ha.add hb).sub hr)).mul ha)
      (mul_ne_zero (mul_ne_zero (by norm_num) h.hg.ne') h.ha.ne'))
    ((contDiffAt_const.mul (transverse_diff ha hb hr h.hg h.rad)).div ha h.ha.ne') hz

theorem common_diff {g : E → ℝ} {v : E → Node}
    (hg : ContDiffAt ℝ ω g x) (hv : ContDiffAt ℝ ω v x)
    (hp : 0 < g x) (hs : action (v x) < 2 * g x) (sign : ℝ)
    {z : E → V3} (hz : ContDiffAt ℝ ω z x) :
    ContDiffAt ℝ ω (fun t => common (g t) (v t) sign (z t)) x := by
  have ho : ContDiffAt ℝ ω (fun t => outer (g t) (action (v t))) x := by
    unfold outer
    apply ContDiffAt.sqrt
    · unfold action sq; fun_prop
    · exact (show 0 < g x - action (v x) / 2 by linarith).ne'
  exact turn_diff hv
    (contDiffAt_const.div (contDiffAt_const.mul hg) (mul_ne_zero (by norm_num) hp.ne'))
    ((contDiffAt_const.mul ho).div hg hp.ne') hz

theorem up_diff {z : E → Vec 2} (hz : ContDiffAt ℝ ω z x) :
    ContDiffAt ℝ ω (fun t => up (z t)) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;> simp [up] <;> fun_prop

private theorem down_diff {z : E → V3} (hz : ContDiffAt ℝ ω z x) :
    ContDiffAt ℝ ω (fun t => down (z t)) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;> simp [down] <;> fun_prop

private theorem norm_diff {z : E → V3} (hz : ContDiffAt ℝ ω z x) (hp : 0 < length3 (z x)) :
    ContDiffAt ℝ ω (fun t => length3 (z t)) x := by
  unfold length3 at *
  refine ContDiffAt.sqrt ?_ (Real.sqrt_pos.mp hp).ne'
  simp only [dot, Fin.sum_univ_three]
  fun_prop

end

private theorem spin_diff (z : Canonical) (i : Fin 2) :
    ContDiffAt ℝ ω (fun t => spinAt t i) z := by
  refine contDiffAt_pi.mpr fun j => ?_
  fin_cases j <;> simp [spinAt, cross] <;> fun_prop

theorem open_regular : IsOpen {x | regular x} := by
  have he : {x | regular x} =
      {x : Flat | action x.2.1 < 2 * momentum x.1.1} ∩
      {x : Flat | action x.2.1 < 2 * momentum x.1.2} ∩
      {x : Flat | action x.2.2 < 2 * (momentum x.1.1 + momentum x.1.2 - action x.2.1)} := by
    ext x
    exact ⟨fun h => ⟨⟨Valid.left h, Valid.right h⟩, Valid.top h⟩,
      fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [he]
  unfold action sq momentum planeCross
  exact ((isOpen_lt (by fun_prop) (by fun_prop)).inter
    (isOpen_lt (by fun_prop) (by fun_prop))).inter (isOpen_lt (by fun_prop) (by fun_prop))

namespace regular
variable {x : Flat} (h : regular x)
include h

theorem analytic : AnalyticAt ℝ mount x := by
  unfold regular at h
  have ha : ContDiffAt ℝ ω (fun t : Flat => momentum t.1.1) x := by
    unfold momentum planeCross; fun_prop
  have hb : ContDiffAt ℝ ω (fun t : Flat => momentum t.1.2) x := by
    unfold momentum planeCross; fun_prop
  have hu : ContDiffAt ℝ ω (fun t : Flat => t.2.1) x := by fun_prop
  have hv : ContDiffAt ℝ ω (fun t : Flat => t.2.2) x := by fun_prop
  have hg := (ha.add hb).sub (show ContDiffAt ℝ ω (fun t : Flat => action t.2.1) x by
    unfold action sq; fun_prop)
  apply ContDiffAt.analyticAt
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [mount, pack, pairUp, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta,
    Fin.mk_one] <;> apply common_diff hg hv h.hg h.top 1
  · exact tilt_diff ha hb hu h (-1) (up_diff (by fun_prop))
  · exact tilt_diff hb ha hu h.swap 1 (up_diff (by fun_prop))
  · exact tilt_diff ha hb hu h (-1) (up_diff (by fun_prop))
  · exact tilt_diff hb ha hu h.swap 1 (up_diff (by fun_prop))

theorem inverse_analytic : AnalyticAt ℝ unmount (mount x) := by
  let z := mount x
  let a := fun y => length3 (spinAt y 0)
  let b := fun y => length3 (spinAt y 1)
  let g := fun y => length3 (total y)
  let v := fun y => readOuter (total y)
  let R := fun y => common (g y) (v y) (-1)
  let u := fun y => readInner (a y) (b y) (g y) (R y (spinAt y 0))
  obtain ⟨ha, hb, hg⟩ := h.lengths
  obtain ⟨h1, _, h3⟩ := h.spins
  unfold regular at h
  have ev : v z = x.2.2 := by unfold v z; rw [h3, h.read_outer]
  have eu : u z = x.2.1 := by
    unfold u R
    rw [ev]
    unfold a b g z
    rw [ha, hb, hg, h1, h.undo_outer, h.read_inner]
  have hm : Valid (a z) (b z) (u z) (v z) := by
    rw [eu, ev]; unfold a b z; rwa [ha, hb]
  have hgz : g z = a z + b z - action (u z) := by
    rw [eu]; unfold a b g z; rw [ha, hb, hg]
  have gp : 0 < g z := hgz.symm ▸ hm.hg
  have ht : action (v z) < 2 * g z := by rw [hgz]; exact hm.top
  have da : ContDiffAt ℝ ω a z := norm_diff (spin_diff z 0) hm.ha
  have db : ContDiffAt ℝ ω b z := norm_diff (spin_diff z 1) hm.hb
  have dj : ContDiffAt ℝ ω total z := (spin_diff z 0).add (spin_diff z 1)
  have dg : ContDiffAt ℝ ω g z := norm_diff dj gp
  have dv : ContDiffAt ℝ ω v z := by
    have hp : 0 < g z - (g z - total z 2) / 2 := by
      have hj : total z 2 = g z - action (v z) := by
        rw [ev]; unfold g z; rw [hg, h3, common_z h.hg]
      rw [hj]; linarith
    have ds : ContDiffAt ℝ ω (fun y => outer (g y) (g y - total y 2)) z := by
      unfold outer
      exact ContDiffAt.sqrt (by fun_prop) hp.ne'
    have hs := (Real.sqrt_pos.mpr hp).ne'
    exact ((show ContDiffAt ℝ ω (fun y => -total y 0) z by fun_prop).div ds hs).prodMk
      ((show ContDiffAt ℝ ω (fun y => -total y 1) z by fun_prop).div ds hs)
  have du : ContDiffAt ℝ ω u z := by
    have dr := common_diff dg dv gp ht (-1) (spin_diff z 0)
    have hr : a z + b z - g z = action (u z) := by rw [hgz, sub_sub_cancel]
    have ds := transverse_diff da db ((da.add db).sub dg)
      (by rw [hr]; exact hm.hg) (by rw [hr]; exact hm.rad)
    have hs : transverse (a z) (b z) (a z + b z - g z) ≠ 0 := by rw [hr]; exact hm.ht.ne'
    have dr' : ContDiffAt ℝ ω (fun y => R y (spinAt y 0)) z := dr
    exact (((contDiffAt_pi.mp dr') 0).div ds hs).prodMk (((contDiffAt_pi.mp dr') 1).div ds hs)
  apply ContDiffAt.analyticAt
  refine ContDiffAt.prodMk (ContDiffAt.prodMk (ContDiffAt.prodMk ?_ ?_)
    (ContDiffAt.prodMk ?_ ?_)) (du.prodMk dv)
  · exact down_diff (tilt_diff da db du hm 1 (common_diff dg dv gp ht (-1) (by fun_prop)))
  · exact down_diff (tilt_diff da db du hm 1 (common_diff dg dv gp ht (-1) (by fun_prop)))
  · exact down_diff (tilt_diff db da du hm.swap (-1) (common_diff dg dv gp ht (-1) (by fun_prop)))
  · exact down_diff (tilt_diff db da du hm.swap (-1) (common_diff dg dv gp ht (-1) (by fun_prop)))

theorem rank : Function.Injective (fderiv ℝ mount x) := by
  have he : unmount ∘ mount =ᶠ[𝓝 x] id :=
    (open_regular.eventually_mem h).mono fun _ hy => regular.recover hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x h.inverse_analytic.differentiableAt h.analytic.differentiableAt,
    fderiv_id] at hd
  intro u v huv
  have heq := congrArg (fderiv ℝ unmount (mount x)) huv
  change ((fderiv ℝ unmount (mount x)).comp (fderiv ℝ mount x)) u =
    ((fderiv ℝ unmount (mount x)).comp (fderiv ℝ mount x)) v at heq
  rw [hd] at heq
  exact heq

end regular
end SpatialKAM.RPS
