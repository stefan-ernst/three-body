module

public import SpatialKAM.Assembly
public import SpatialKAM.Fourth
import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.NormalForm.Remainder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The missing degree-four step, expressed using the *untransformed*
quartic and only the third derivative of the second map. The lifted
frame, its frequencies, and the two derivative tests are outputs. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Set MeasureTheory
open scoped Topology

abbrev Torsion := Matrix (Fin 3) (Fin 3) ℝ

def actionForm (B : Torsion) (z : Phase 3) :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, B i j * oscillatorAction z.1 z.2 i * oscillatorAction z.1 z.2 j

def pairing (I : Fast) (z v : Phase 3) :=
  quadratic I (z + v) - quadratic I z - quadratic I v

namespace Change
variable (N : Change) {I : Fast}

theorem smooth_mean (hI : I ∈ box N.l N.u) : ContDiffAt ℝ 4 (N.mean I) 0 := by
  obtain ⟨U, ho, hu, hd⟩ := N.smooth_average hI
  have h0 := hu (subset_closure (mem_of_mem_nhds (discs_nhds N.pos)))
  refine (((hd.contDiffAt (ho.mem_nhds h0)).sub (contDiffAt_const (c := recoilMean I))).of_le
    (by norm_num)).congr_of_eventuallyEq ?_
  filter_upwards [discs_nhds N.pos] with x hx
  simp only [mean, N.average hI hx, add_sub_cancel_right]

theorem even_mean (hI : I ∈ box N.l N.u) :
    N.mean I =ᶠ[𝓝 0] fun z => N.mean I (-z) := by
  filter_upwards [discs_nhds N.pos] with z hz
  exact (N.even hI hz).symm

def ray (I : Fast) (z : Phase 3) (t : ℝ) := N.slowImage I (t • z.1) (t • z.2)

private theorem ray_mem (z : Phase 3) : ∀ᶠ t : ℝ in 𝓝 0, t • z ∈ discs N.r :=
  (continuousAt_id.smul continuousAt_const).preimage_mem_nhds
    (by simpa using discs_nhds N.pos)

theorem ray_odd (hI : I ∈ box N.l N.u) (z : Phase 3) :
    (fun t => N.ray I z (-t)) =ᶠ[𝓝 0] fun t => -N.ray I z t := by
  filter_upwards [N.ray_mem z] with t ht
  simp only [ray, neg_smul]
  exact N.antipode hI ht

theorem ray_smooth (hI : I ∈ box N.l N.u) (z : Phase 3) : ContDiffAt ℝ 4 (N.ray I z) 0 := by
  let a := fun s : ℝ => assemble I (0 : Fast) (s • z.1) (s • z.2)
  have h0 : a 0 ∈ tube (box N.l N.u) N.r :=
    assemble_mem_tube hI ((N.ray_mem z).self_of_nhds) _
  have ha : ContDiff ℝ 4 a := by
    unfold a assemble
    refine ContDiff.prodMk (contDiff_pi.mpr fun i => ?_) (contDiff_pi.mpr fun i => ?_)
    all_goals induction i using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;> fun_prop
  have h : ContDiffAt ℝ 4 (N.ψ ∘ a) 0 :=
    (N.analytic _ (subset_closure h0)).contDiffAt.comp 0 ha.contDiffAt
  exact (ContDiffAt.prodMk (contDiffAt_pi.mpr fun j => (contDiffAt_pi.mp h.snd) (Fin.natAdd 2 j))
    (contDiffAt_pi.mpr fun j => (contDiffAt_pi.mp h.fst) (Fin.natAdd 2 j)))

/-- Leave room for the frame outside the near-identity change. -/
def framed (W : Window N.l N.u (2 * N.R)) : Change where
  l := N.l
  u := N.u
  R := 2 * N.R
  window := W
  r := N.r
  pos := N.pos
  le := by linarith [N.le, N.pos]
  ψ := Frame.lift ∘ N.ψ
  analytic := fun x hx =>
    (Frame.analytic (W.frame_mem (N.into hx))).comp (N.analytic x hx)
  into := by
    have hm : MapsTo Frame.lift (closure (tube (box N.l N.u) N.R))
        (closure (tube (box N.l N.u) (2 * N.R))) := by
      have h := W.frame.into
      change MapsTo Frame.lift (closure (tube (box N.l N.u) (2 * N.R / 2))) _ at h
      rwa [mul_div_cancel_left₀ _ two_ne_zero] at h
    exact hm.comp N.into
  injective := fun _ hx _ hy he => N.injective hx hy
    (Frame.injective (W.frame_mem (N.into (subset_closure hx)))
      (W.frame_mem (N.into (subset_closure hy))) he)
  canonical := by
    intro z hz v w
    have hm := W.frame_mem (N.into (subset_closure hz))
    rw [fderiv_comp z (Frame.analytic hm).differentiableAt
      (N.analytic _ (subset_closure hz)).differentiableAt,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Frame.canonical hm, one_mul, N.canonical z hz]
  actions := fun z hz => (Frame.actions _).trans (N.actions z hz)
  moment := fun z hz => (Frame.moment (W.frame_mem (N.into (subset_closure hz)))).trans
    (N.moment z hz)

theorem framed_ray (W : Window N.l N.u (2 * N.R)) (hI : I ∈ box N.l N.u) (z : Phase 3) :
    (fun t : ℝ => (N.framed W).mean I (t • z)) =ᶠ[𝓝 0] W.frame.mean I ∘ N.ray I z := by
  filter_upwards [N.ray_mem z] with t ht
  have ha : fast (b := 3) (N.ψ (assemble I 0 (t • z.1) (t • z.2))).2 = I :=
    (N.actions _ (assemble_mem_tube hI ht 0)).trans (funext (Fin.append_left I _))
  simp only [Function.comp_apply, mean, normalizedPotential, W.frame_slow]
  simp only [slowImage, framed, Function.comp_apply, Frame.slow_lift, Prod.smul_fst,
    Prod.smul_snd, ha, ray]

end Change

private theorem mixed_hessian {l u I : Fast} {R : ℝ} (W : Window l u R) (hI : I ∈ box l u)
    (z v : Phase 3) :
    fderiv ℝ (fderiv ℝ (W.frame.mean I)) 0 z v = pairing I z v := by
  let H := fderiv ℝ (fderiv ℝ (W.frame.mean I)) 0
  have hs : H v z = H z v := (W.frame.smooth_mean hI).isSymmSndFDerivAt (by norm_num) v z
  have hd (x : Phase 3) : H x x = 2 * quadratic I x := by
    have h := (W.spatial_jet hI x).1
    rw [iteratedFDeriv_two_apply] at h
    exact h
  have h := hd (z + v)
  simp only [map_add, add_apply, hs] at h
  change H z v = _
  unfold pairing
  linarith [hd z, hd v]

/-- The only additional canonical map is the near-identity step.
`cancel` tests the cubic displacement against the known quadratic form. -/
structure QuarticStep extends Change where
  room : (2 * R)^2 < l 0
  tangent : ∀ I ∈ box l u, ∀ z, deriv (toChange.ray I z) 0 = z
  β : Fast → Torsion
  symm : ∀ I ∈ box l u, (β I).IsSymm
  regular : ContinuousOn (fun I => (β I).det) (Icc l u)
  torsion : ∀ I ∈ Icc l u, (β I).det ≠ 0
  cancel : ∀ I ∈ box l u, ∀ z, quartic I z +
    pairing I z (iteratedDeriv 3 (toChange.ray I z) 0) / 6 = actionForm (β I) z

namespace QuarticStep
variable (N : QuarticStep)

theorem outer : Window N.l N.u (2 * N.R) :=
  ⟨N.window.width, mul_pos two_pos N.window.radius, N.room, N.window.gap⟩

def fullChange := N.framed N.outer

theorem transformed {I : Fast} (hI : I ∈ box N.l N.u) (z : Phase 3) :
    iteratedFDeriv ℝ 2 (N.fullChange.mean I) 0 (fun _ => z) = 2 * quadratic I z ∧
    iteratedFDeriv ℝ 4 (N.fullChange.mean I) 0 (fun _ => z) = 24 * actionForm (N.β I) z := by
  obtain ⟨h2,h4⟩ := even_odd_chain (N.outer.frame.smooth_mean hI) (N.ray_smooth hI z)
    (N.outer.frame.even_mean hI) (N.ray_odd hI z)
  have he := N.framed_ray N.outer hI z
  unfold fullChange
  rw [(N.framed N.outer).diagonal hI (by decide : 2 ≤ 6),
    (N.framed N.outer).diagonal hI (by decide : 4 ≤ 6),
    he.iteratedDeriv_eq 2, he.iteratedDeriv_eq 4, h2, h4, N.tangent I hI z,
    (N.outer.spatial_jet hI z).1, (N.outer.spatial_jet hI z).2,
    mixed_hessian N.outer hI, ← N.cancel I hI z]
  exact ⟨rfl, by ring⟩

private theorem polynomial (I : Fast) (c : ℝ) (B : Torsion) (z : Phase 3)
    (k : ℕ) (hk : k ≤ 5) :
    iteratedFDeriv ℝ k (fun x : Phase 3 => jet c (frequencies I) B x.1 x.2) 0 (fun _ => z) =
      if k = 0 then c else if k = 2 then 2 * quadratic I z else
        if k = 4 then 24 * actionForm B z else 0 := by
  let P := fun x : Phase 3 => jet c (frequencies I) B x.1 x.2
  have hp : ContDiffOn ℝ k P univ := by unfold P jet oscillatorAction; fun_prop
  have he (t : ℝ) : P (0 + t • z) = c + quadratic I z * t ^ 2 + actionForm B z * t ^ 4 := by
    simp only [P, zero_add, jet, quadratic, actionForm, oscillatorAction, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.sum_mul]
    congr 2
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h := p11cB_iteratedDeriv_poly c (quadratic I z) (actionForm B z) k hk
  rw [← funext he, iteratedDeriv_eq_iteratedFDeriv,
    p11cN_iteratedFDeriv_line isOpen_univ k hp 0 z (mem_univ _)] at h
  simpa [P] using h

theorem potentialJet {I : Fast} (hI : I ∈ box N.l N.u) :
    EvenJet (N.fullChange.residual I (frequencies I) (N.β I)) := by
  let c := N.fullChange.mean I 0
  let P := fun x : Phase 3 => jet c (frequencies I) (N.β I) x.1 x.2
  have hp : ContDiffAt ℝ 4 P 0 := by unfold P jet oscillatorAction; fun_prop
  have hf := N.fullChange.smooth_mean hI
  intro z
  obtain ⟨h2,h4⟩ := N.transformed hI z
  have hP2 : iteratedFDeriv ℝ 2 P 0 (fun _ => z) = 2 * quadratic I z :=
    polynomial I c _ z 2 (by decide)
  have hP4 : iteratedFDeriv ℝ 4 P 0 (fun _ => z) = 24 * actionForm (N.β I) z :=
    polynomial I c _ z 4 (by decide)
  change iteratedFDeriv ℝ 2 (N.fullChange.mean I - P) 0 (fun _ => z) = 0 ∧
    iteratedFDeriv ℝ 4 (N.fullChange.mean I - P) 0 (fun _ => z) = 0
  rw [iteratedFDeriv_sub_apply (i := 2) (hf.of_le (by norm_num)) (hp.of_le (by norm_num)),
    iteratedFDeriv_sub_apply (i := 4) hf hp]
  simp only [sub_apply, h2, h4, hP2, hP4, sub_self, and_self]

def normalization : Normalization where
  toChange := N.fullChange
  ω := frequencies
  β := N.β
  symm := N.symm
  regular := N.regular
  torsion := N.torsion
  potentialJet := fun _ hI => N.potentialJet hI

include N in
theorem five_tori {cap : ℝ} (hc : 0 < cap) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < cap ∧ ∃ S : Set Relative, MeasurableSet S ∧
      0 < volume S ∧ ∀ x ∈ S, ∃ w K, Physical q w K ∧ x ∈ range K ∧ range K ⊆ S :=
  N.normalization.five_tori hc

end QuarticStep
end SpatialKAM.RPS
