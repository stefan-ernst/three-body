module

public import ThreeBody.ReturnLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. Add the three physical translations to the five
internal directions. Derive the entire R16m real input. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget ReturnGroup BlockArc Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x : M} {K : Five → M} {Q : Z → Five} {R : Rotation S x} {r : ℝ}

def expanded (R : Rotation S x) (K : Five → M) (y : M) (u : Slide) :=
  orbitMap R K y (phaseL u) + driftL u

namespace LocalLaw
variable (a : LocalLaw R K Q r) (m : Mesh p h S k) (bal : Balanced p x)
include a

private theorem near : ∀ᶠ u in 𝓝 (0:Slide), phaseL u ∈ ball 0 r := by
  simpa only [map_zero] using! (phaseL.continuous.tendsto 0).eventually
    (ball_mem_nhds (phaseL 0) a.pos)

theorem overlap : Overlap (expanded R K) := by
  intro y V hv
  have ins := (phaseIn ℝ).continuous.tendsto (0:Five)
  rw [map_zero] at ins
  filter_upwards [a.offset y _ (inter_mem (ball_mem_nhds _ a.pos) (ins.eventually hv))] with z hz
  obtain ⟨w,⟨hw,mem⟩,rfl⟩ := hz
  have ph : phaseL (phaseIn ℝ w) = w := by
    funext j
    exact Fin.append_left w (0:Fin 3 → ℝ) j
  have dr : driftL (phaseIn ℝ w) = 0 := by
    have zero (j) : originPart (phaseIn ℝ w) j = 0 := Fin.append_right w (0:Fin 3 → ℝ) j
    funext i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;> simp [driftL,zero]
  refine ⟨phaseIn ℝ w,mem,?_⟩
  filter_upwards [a.near] with u hu
  simp only [expanded,orbitMap,R.assoc,a.add _ hw _ hu,map_add,ph,dr,zero_add]

include m

theorem expanded_hol (y : M) : AnalyticAt ℝ (expanded R K y) 0 := by
  have d : AnalyticAt ℝ (orbitMap R K y) (phaseL 0) := by rw [map_zero]; exact a.hol m y
  exact (d.comp (phaseL.analyticAt 0)).add (driftL.analyticAt 0)

include bal

theorem pattern : Pattern p h S k (expanded R K) := by
  have zero (y : M) : expanded R K y 0 = y.val := by simp [expanded,a.center]
  have graph (y : M) (u : Slide) : liftState (expanded R K y u) = expanded R K y u :=
    drift_graph (bal.fixed _) u
  refine ⟨zero,m.inside,m.regular,a.expanded_hol m,fun y => Eventually.of_forall (graph y),
    a.overlap,?_⟩
  intro y
  have room : ‖expanded R K y 0‖ < 2^k := by rw [zero]; exact m.small _
  filter_upwards [(a.expanded_hol m y).continuousAt.norm.eventually (gt_mem_nhds room)] with u hu
  rw [Function.comp_apply,graphStep,Function.comp_apply,graph]
  unfold expanded
  rw [drift_step m.safe (z := orbitMap R K y (phaseL u)) _ (m.small _).le hu.le,step m]

omit bal in
private theorem derivative (y : M) (v : Slide) :
    fderiv ℝ (expanded R K y) 0 v =
      fderiv ℝ (orbitMap R K y) 0 (phaseL v) + driftL v := by
  have d : AnalyticAt ℝ (orbitMap R K y) (phaseL 0) := by rw [map_zero]; exact a.hol m y
  have e := (d.differentiableAt.hasFDerivAt.comp 0 phaseL.hasFDerivAt).add driftL.hasFDerivAt
  have eq := DFunLike.congr_fun e.fderiv v
  rw [map_zero] at eq
  exact eq

private theorem total_zero (y : M) (b : Bool) (v : Five) :
    total p b (fderiv ℝ (orbitMap R K y) 0 v) = 0 := by
  have eq : total p b ∘ orbitMap R K y = fun _ => total p b x.val := by
    funext u
    cases b
    · exact bal.center _
    · exact (bal.speed _).trans (bal.speed _).symm
  have d := (total p b).hasFDerivAt.comp 0 (a.hol m y).differentiableAt.hasFDerivAt
  rw [eq] at d
  exact DFunLike.congr_fun (d.unique (hasFDerivAt_const (𝕜 := ℝ) _ _)) v

theorem rank (hm : ∀ i, 0 < p i) : Function.Injective (fderiv ℝ (expanded R K x) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  rw [a.derivative m] at hu
  have e := congrArg (total p false) hu
  rw [map_add,a.total_zero m bal,zero_add,map_zero] at e
  have mass : 0 < ∑ i, (p i:ℝ) := Finset.sum_pos (fun i _ => by exact_mod_cast hm i)
    Finset.univ_nonempty
  have o (j) : originPart u j = 0 := by
    apply (mul_eq_zero.mp (show (∑ i, (p i:ℝ)) * originPart u j = 0 from by
      rw [← show total p false (driftL u) j = (∑ i, (p i:ℝ)) * originPart u j by
        simp [total,driftL,weighted,BlockArc.pos,Finset.sum_mul],e]; rfl)).resolve_left mass.ne'
  have z : driftL u = 0 := by
    funext i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;> simp [driftL,o]
  rw [z,add_zero] at hu
  have atLaunch : orbitMap R K x = point K := by funext v; rw [orbitMap,R.zero]; rfl
  rw [atLaunch] at hu
  have ph : phaseL u = 0 := a.chart.injective (hu.trans (map_zero _).symm)
  funext i
  exact Fin.addCases (m := 5) (n := 3) (fun j => congrFun ph j) (fun j => o j) i

theorem flat [CompactSpace M] (hn : h ≠ 0) :
    Flat p (moment p x.val) (expanded R K x) := by
  filter_upwards [a.near] with t ht
  let y := R.add x (K (phaseL t))
  refine ⟨(drift_moment (bal.speed y) (t)).trans (bal.spin y),?_⟩
  have same : (fun v => expanded R K x (t+v)) =ᶠ[𝓝 0]
      fun v => expanded R K y v + driftL t := by
    filter_upwards [a.near] with v hv
    simp only [expanded,y,orbitMap,R.assoc,a.add _ ht _ hv,map_add]
    abel
  have eq := same.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_left,add_zero,fderiv_add_const] at eq
  intro u v
  have cross (b c : Slide) :
      massForm p (driftL b) (fderiv ℝ (orbitMap R K y) 0 (phaseL c)) = 0 := by
    rw [drift_mass,a.total_zero m bal]; simp [dot]
  have zero : massForm p (driftL u) (driftL v) = 0 := by
    rw [drift_mass]; simp [dot,total,weighted,vel,driftL]
  rw [eq,a.derivative m,a.derivative m,map_add (massForm _),add_apply,map_add,map_add,
    a.isotropic m bal hn,cross,zero,mass_skew _ _ (driftL v),cross]
  simp

end LocalLaw
end ThreeBody.ReturnRows
