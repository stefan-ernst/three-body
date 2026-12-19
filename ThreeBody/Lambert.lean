module

public import ThreeBody.LaunchVariation
public import ThreeBody.LambertJet
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! TB-139. From one analytic minor of ordinary momentum rows to
rigidity. The short-branch construction of those rows is in R23. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Lambert

open LaunchVariation Module Filter Topology
abbrev Ends := Triple × Triple
abbrev Nine := Fin 9 → ℝ
abbrev Modes := V3 × V3 × V3

-- Redundant Cartesian representatives: allow a different origin at
-- each end, but take physical momenta in the zero-momentum frame.
def Arc (m : Body → ℝ) (q : Ends) (t : ℝ) (x v : Path 3) : Prop :=
  0 < t ∧ (∃ I, IsOpen I ∧ IsPreconnected I ∧ 0 ∈ I ∧ t ∈ I ∧ Solves m I x v) ∧
  weighted m (v 0) = 0 ∧
  (∃ a, ∀ i, q.1 i = x 0 i + a) ∧ (∃ b, ∀ i, q.2 i = x t i + b)

def IsVector (m : Body → ℝ) (q u : Ends) : Prop :=
  ∀ t x v, Arc m q t x v → pair m (v 0) u.1 = pair m (v t) u.2

def shift (w a : V3) (p : Triple) : Triple := fun i => cross w (p i) + a

def rigid (q : Ends) : Modes →ₗ[ℝ] Ends where
  toFun z := (shift z.1 z.2.1 q.1, shift z.1 z.2.2 q.2)
  map_add' z y := by
    ext i k <;> fin_cases k <;> simp [shift, cross, Matrix.vecHead, Matrix.vecTail] <;> ring
  map_smul' c z := by
    ext i k <;> fin_cases k <;> simp [shift, cross, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem spin_pair {m : Body → ℝ} {p v q : Triple} {a : V3}
    (h : ∀ i, q i = p i + a) (hv : weighted m v = 0) (w b : V3) :
    pair m v (shift w b q) = dot w (angular m p v) := by
  calc
    _ = dot w (angular m p v) + dot (weighted m v) (cross w a + b) := by
      simp [pair, shift, h, dot, angular, weighted, cross, Fin.sum_univ_three]
      ring
    _ = _ := by simp [hv, dot]

theorem rotations (m : Body → ℝ) (q : Ends) (z : Modes) : IsVector m q (rigid q z) := by
  rintro t x v ⟨_,⟨I,ho,hc,hs,ht,sol⟩,hv,⟨a,ha⟩,⟨b,hb⟩⟩
  obtain ⟨mom,spin,_⟩ := sol.conserved ho hc hs ht
  exact (spin_pair ha hv z.1 z.2.1).trans
    ((congrArg (dot z.1) spin).trans (spin_pair hb (mom.symm.trans hv) z.1 z.2.2).symm)

-- Physical duration 2t. The same short arc must work for all test
-- directions; no full-rank premise on its coefficient rows.
def Jet (m : Body → ℝ) (q : Ends) (L : Ends →ₗ[ℝ] Nine) : Prop :=
  ∃ F : ℝ → Ends → ℝ,
    (∀ᶠ t in 𝓝[>] 0, ∃ x v, Arc m q (2*t) x v ∧
      ∀ u, F t u = t * (pair m (v (2*t)) u.2 - pair m (v 0) u.1)) ∧
    ∀ (u : Ends) (i : Fin 9), Tendsto
      (fun t => (F t u - ∑ j ∈ Finset.Iio i, t^(2*j.val) * L u j) / t^(2*i.val))
      (𝓝[>] 0) (𝓝 (L u i))

def minor (J : Nine →ₗ[ℝ] Ends) (L : Ends →ₗ[ℝ] Nine) :=
  (LinearMap.toMatrix' (L.comp J)).det

variable {m : Body → ℝ} {q u : Ends} {L : Ends →ₗ[ℝ] Nine} {J : Nine →ₗ[ℝ] Ends}

theorem annihilate (h : IsVector m q u) (rows : Jet m q L) : L u = 0 := by
  obtain ⟨F,arcs,coeff⟩ := rows
  funext i
  change L u i = 0
  induction i using Fin.strong_induction_on with
  | h i ih =>
    apply tendsto_nhds_unique_of_eventuallyEq (coeff u i) tendsto_const_nhds
    filter_upwards [arcs] with t ht
    obtain ⟨x,v,a,e⟩ := ht
    have z : ∑ j ∈ Finset.Iio i, t^(2*j.val) * L u j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_Iio.mp hj), mul_zero]
    simp [z, e, h _ x v a]

private theorem full (nz : minor J L ≠ 0) : Function.Injective (L.comp J) := by
  intro a b h
  apply Matrix.mulVec_injective_of_det_ne_zero nz
  simpa only [LinearMap.toMatrix'_mulVec] using h

/-- A minor in twelve relative coordinates leaves precisely the three
angular directions. The other six parameters only select origins. -/
theorem only_rotations (free : Function.Injective (rigid q))
    (rows : Jet m q L)
    (nz : minor J L ≠ 0) : IsVector m q u ↔ ∃ z, u = rigid q z := by
  refine ⟨fun h => ?_, ?_⟩
  · have kills (z) : L (rigid q z) = 0 := annihilate (rotations m q z) rows
    have inj : Function.Injective (J.coprod (rigid q)) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ e
      change J a + rigid q b = J c + rigid q d at e
      have ac : a = c := full nz (by simpa [kills] using congrArg L e)
      subst c
      exact Prod.ext rfl (free (add_left_cancel e))
    have dim : finrank ℝ (Nine × Modes) = finrank ℝ Ends := by
      simp [Ends, Modes, Nine, Triple, V3, Vec, Body, finrank_prod, finrank_pi_fintype]
    obtain ⟨⟨a,b⟩,e⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj u
    change J a + rigid q b = u at e
    have az : a = 0 := full nz (by simpa [kills, annihilate h rows] using congrArg L e)
    exact ⟨b,by simpa [az] using e.symm⟩
  · rintro ⟨z,rfl⟩
    exact rotations m q z

/-- Any common differentiable factor must have space for nine independent
directions if its differential kills only directions killed by L. -/
theorem scalars {k : ℕ} (S : Ends →ₗ[ℝ] Fin k → ℝ)
    (factor : ∀ v, S v = 0 → L v = 0) (nz : minor J L ≠ 0) : 9 ≤ k := by
  have inj : Function.Injective (S.comp J) := by
    intro a b h
    apply full nz
    exact sub_eq_zero.mp (by simpa using factor (J a - J b) (by rw [map_sub]; exact sub_eq_zero.mpr h))
  simpa [Nine] using LinearMap.finrank_le_finrank_of_injective inj

/-- Two continuations, in the test directions and then in the scale.
On the real slice the input is a limit of ordinary real minors divided
by δ⁶, with a normalization independent of δ. The limiting matrix is
the computed rational table, not an assumed nonsingular matrix. -/
theorem real_minor {U : Set Ends} {C : Ends → Ends →ₗ[ℝ] Nine}
    {D : Set ℂ} {e : ℂ} (connected : IsPreconnected D) (he : e ∈ D) (hz : 0 ∈ D)
    (A : ℂ → Matrix (Fin 9) (Fin 9) ℂ)
    (analytic : AnalyticOnNhd ℂ (fun z => (A z).det) D)
    (limit : A 0 = (Rat.castHom ℂ).mapMatrix (LambertJet.matrix LambertJet.table))
    (slice : ∃ᶠ z in 𝓝[≠] e, ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H Set.univ ∧
      H Complex.I = (A z).det ∧ ∀ r : ℝ, ∃ (p : ℝ → Ends) (J : Nine →ₗ[ℝ] Ends) (b : ℂ),
        (∀ᶠ δ in 𝓝[>] 0, p δ ∈ U) ∧
        Tendsto (fun δ : ℝ => b * ↑(minor J (C (p δ)) / δ^6)) (𝓝[>] 0) (𝓝 (H r))) :
    ∃ J : Nine →ₗ[ℝ] Ends, ∃ p ∈ U, minor J (C p) ≠ 0 := by
  by_contra! bad
  have zeros : ∃ᶠ z in 𝓝[≠] e, (A z).det = 0 := by
    apply slice.mono
    rintro z ⟨H,ha,hI,h⟩
    have real (r : ℝ) : H r = 0 := by
      obtain ⟨p,J,b,hp,t⟩ := h r
      apply tendsto_nhds_unique_of_eventuallyEq t tendsto_const_nhds
      filter_upwards [hp] with δ hδ
      simp [bad J _ hδ]
    have along : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).continuousWithinAt
          (s := Set.Ioi 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    rw [← hI]
    apply ha.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0)
      analyticOnNhd_const isPreconnected_univ (Set.mem_univ 0) _ (Set.mem_univ _)
    exact along.frequently (Eventually.of_forall real).frequently
  have eq := analytic.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0)
    analyticOnNhd_const connected he zeros hz
  change (A 0).det = 0 at eq
  rw [limit, ← RingHom.map_det] at eq
  exact (Rat.cast_ne_zero.mpr LambertJet.witness : (_ : ℂ) ≠ 0) eq

def rate (p v : Triple) (i j : Body) := dot (p j - p i) (v j - v i)

private theorem fixed (p : Triple) (w b : V3) (i j : Body) :
    rate p (shift w b p) i j = 0 := by
  simp [rate, shift, cross, dot, Fin.sum_univ_three]
  ring

/-- Analytic continuation is on the determinant, never on the field.
The field can be local, and only continuity is required. -/
theorem no_shape {U V : Set Ends} {C : Ends → Ends →ₗ[ℝ] Nine} {X : Ends → Ends}
    (connected : IsPreconnected U) (localOpen : IsOpen V) (sub : V ⊆ U)
    (free : ∀ p ∈ V, Function.Injective (rigid p))
    (rows : ∀ p ∈ V, Jet m p (C p))
    (analytic : AnalyticOnNhd ℝ (fun p => minor J (C p)) U)
    (witness : ∃ p ∈ U, minor J (C p) ≠ 0)
    (cont : ContinuousOn X V) (field : ∀ p ∈ V, IsVector m p (X p))
    (hq : q ∈ V) (i j : Body) :
    rate q.1 (X q).1 i j = 0 ∧ rate q.2 (X q).2 i j = 0 := by
  have transfer (f : Ends → ℝ) (hc : ContinuousAt f q)
      (hf : ∀ p ∈ V, ∀ z, X p = rigid p z → f p = 0) : f q = 0 := by
    by_contra bad
    obtain ⟨r,hr,nz⟩ := witness
    apply nz
    apply analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero connected (sub hq) _ hr
    filter_upwards [localOpen.mem_nhds hq, hc.eventually_ne bad] with p hp ne
    by_contra det
    obtain ⟨z,hz⟩ := (only_rotations (free p hp) (rows p hp) det).mp (field p hp)
    exact ne (hf p hp z hz)
  have hX := cont.continuousAt (localOpen.mem_nhds hq)
  constructor
  · apply transfer (fun p => rate p.1 (X p).1 i j) (by unfold rate dot; fun_prop)
    intro p _ z hz
    rw [hz]
    exact fixed _ _ _ _ _
  · apply transfer (fun p => rate p.2 (X p).2 i j) (by unfold rate dot; fun_prop)
    intro p _ z hz
    rw [hz]
    exact fixed _ _ _ _ _

end ThreeBody.Lambert
