module

public import ThreeBody.BlockMachine
public import ThreeBody.EndpointSearch
public import ThreeBody.ReturnArc

/-! TB-58. The promise is never put on a tape. Separate the proved
finite search from the open polynomial bit bound. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnTarget
open Spatial Spatial.Clip BlockArc BlockCheck BlockLearn

abbrev Angles := Fin 2 → ℝ
abbrev Phase := Triple × Triple

def vector (a : Input) (z : Phase) : Phase := (z.2,accel a.m z.1)

/-- Angles in turns, physical time. The free spatial translation
and boost are restored on readout. No arithmetic modulus is given. -/
structure Carrier (a : Input) where
  X : Angles → Triple
  V : Angles → Triple
  ω : Angles
  origin : Vec 3
  boost : Vec 3
  mass : ∀ i, 0 < a.m i
  pos : ∀ i k, X 0 i k + origin k = a.p i k
  speed : ∀ i k, V 0 i k + boost k = a.v i k
  per : ∀ θ (n : Fin 2 → ℤ), (X (θ + fun i => (n i:ℝ)),V (θ + fun i => (n i:ℝ))) =
    (X θ,V θ)
  analyticX : ∀ θ, AnalyticAt ℝ X θ
  analyticV : ∀ θ, AnalyticAt ℝ V θ
  ordinary : ∀ θ i j, i ≠ j → 0 < separation (X θ i) (X θ j)
  dx : ∀ θ, fderiv ℝ X θ ω = V θ
  dv : ∀ θ, fderiv ℝ V θ ω = accel a.m (X θ)

structure Torus (a : Input) extends Carrier a where
  free : ∀ n : Fin 2 → ℤ, (∑ i, (n i:ℝ)*ω i) = 0 → n = 0
  immersion : ∀ θ, Function.Injective (fderiv ℝ (fun u => (X u,V u)) θ)

variable {a : Input}

/-- The unconstrained real variational promise, for both time signs,
including perturbations transverse to the torus. -/
def Growth (s : Torus a) : Prop :=
  ∃ (C : ℝ) (b : ℕ), 1 ≤ C ∧ ∀ (θ : Angles) (t : ℝ) (w : ℝ → Phase),
    (∀ u ∈ Set.uIcc 0 t, HasDerivAt w
      (fderiv ℝ (vector a) (s.X (θ+u • s.ω),s.V (θ+u • s.ω)) (w u)) u) →
    ‖w t‖ ≤ C*(1+|t|)^b*‖w 0‖

def Carrier.x (s : Carrier a) : Path 3 :=
  fun t i k => s.X (t • s.ω) i k + s.origin k + t*s.boost k

def Carrier.v (s : Carrier a) : Path 3 :=
  fun t i k => s.V (t • s.ω) i k + s.boost k

theorem Carrier.gap (s : Carrier a) (t : ℝ) (i j : Body) :
    separation (s.x t i) (s.x t j) = separation (s.X (t • s.ω) i) (s.X (t • s.ω) j) := by
  simp [separation,x]

/-- Derive ordinary existence from the torus equations themselves.
In particular neither an actual flight nor a date oracle occurs in
the premise of the finite termination theorem. -/
theorem Carrier.arc (s : Carrier a) (T : ℝ) : Arc a s.x s.v T := by
  refine ⟨⟨s.mass,?_,?_,?_⟩,?_,?_⟩
  · intro t _ i j ne
    rw [s.gap]
    exact s.ordinary _ _ _ ne
  · intro t _ i k
    have d : HasDerivAt (fun t : ℝ => s.X (t • s.ω)) (s.V (t • s.ω)) t := by
      rw [← s.dx]
      exact (s.analyticX _).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_id' t).smul_const s.ω)
    have di := hasDerivAt_pi.mp (hasDerivAt_pi.mp d i) k
    simpa [x,v] using (di.add_const (s.origin k)).fun_add ((hasDerivAt_id' t).mul_const (s.boost k))
  · intro t _ i k
    have d : HasDerivAt (fun t : ℝ => s.V (t • s.ω)) (accel a.m (s.X (t • s.ω))) t := by
      rw [← s.dv]
      exact (s.analyticV _).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_id' t).smul_const s.ω)
    have eq : accel a.m (s.x t) i k = accel a.m (s.X (t • s.ω)) i k := by
      simp only [accel,s.gap]
      simp [x]
    rw [eq]
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp d i) k).add_const _
  · funext i k
    simp [x,s.pos]
  · funext i k
    simp [v,s.speed]

theorem Torus.arc (s : Torus a) (T : ℝ) : Arc a s.x s.v T := s.toCarrier.arc T

private theorem multiple (ω : Angles) (m : Fin 2 → ℤ) (ne : m ≠ 0)
    (rel : (∑ i, (m i:ℝ)*ω i) = 0) :
    ∃ P : ℝ, P ≠ 0 ∧ ∃ k : Fin 2 → ℤ, P • ω = fun i => (k i:ℝ) := by
  rw [Fin.sum_univ_two] at rel
  by_cases u : ω 0 = 0
  · by_cases v : ω 1 = 0
    · exact ⟨1,one_ne_zero,0,by ext i; fin_cases i <;> simp [u,v]⟩
    refine ⟨1/ω 1,one_div_ne_zero v,![0,1],?_⟩
    ext i
    fin_cases i <;> simp [u,v]
  have nz : m 1 ≠ 0 := by
    intro h
    have e : m 0 = 0 := by simpa [h,u] using rel
    exact ne (by ext i; fin_cases i <;> assumption)
  refine ⟨(m 1:ℝ)/ω 0,div_ne_zero (by exact_mod_cast nz) u,![m 1,-m 0],?_⟩
  ext i
  fin_cases i
  · simp [u]
  · change (m 1:ℝ)/ω 0 * ω 1 = ((-m 0:ℤ):ℝ)
    rw [Int.cast_neg]
    field_simp
    linarith

/-- An exact integer relation closes the internal motion. A nonzero
boost gives a translation, not a periodic Cartesian position. -/
theorem Carrier.resonance (s : Carrier a) (m : Fin 2 → ℤ) (ne : m ≠ 0)
    (rel : (∑ i, (m i:ℝ)*s.ω i) = 0) :
    ∃ P : ℝ, 0 < P ∧ ∀ t : ℝ, s.v (t+P) = s.v t ∧
      ∀ i k, s.x (t+P) i k = s.x t i k + P*s.boost k := by
  obtain ⟨P,hP,z,hz⟩ := multiple s.ω m ne rel
  have pos : ∃ y : Fin 2 → ℤ, |P| • s.ω = fun i => (y i:ℝ) := by
    rcases lt_or_gt_of_ne hP with h|h
    · refine ⟨-z,?_⟩
      rw [abs_of_neg h,neg_smul,hz]
      ext i
      simp
    exact ⟨z,by rwa [abs_of_pos h]⟩
  obtain ⟨y,hy⟩ := pos
  refine ⟨|P|,abs_pos.mpr hP,fun t => ?_⟩
  obtain ⟨hx,hv⟩ := Prod.mk.inj (s.per (t • s.ω) y)
  constructor
  · funext i k
    simp only [v,add_smul,hy,hv]
  · intro i k
    simp only [x,add_smul,hy,hx]
    ring

def ask (q : Query) (T : ℚ) (p : ℕ) := {q with T, p}

/-- This is the existing rational search with only query data.
Its termination does not imply a bound on its running time. -/
theorem finite_search (q : Query) (s : Carrier q.input) (T : ℚ) (p : ℕ) :
    ∃ z, EndpointSquare.run (ask q T p) = some z ∧
      Correct q.input T p (fun i => (z i:ℝ)) ∧
      BlockArc.distance (s.x T) (s.v T) (fun i => (z i:ℝ)) ≤ 1/2^p := by
  obtain ⟨z,run,ok⟩ := (EndpointSquare.exact_domain (ask q T p)).mp ⟨_,_,s.arc T⟩
  refine ⟨z,run,ok,?_⟩
  obtain ⟨x,v,h,_,err⟩ := ok
  obtain ⟨ex,ev⟩ := (s.arc T).unique h Set.right_mem_uIcc
  rw [ex,ev]
  exact err

def Outputs (e : Binary.Engine) (q : Query) (z : Answer) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime e.machine (Binary.query.put q)
    (some ((Binary.Wire.rat.indexed Binary.physicalIndex).put z)) t)

/-- Open TB-58 bit target. One program before every launch, a separate
polynomial per fixed launch, both signed dates and every precision.
Correctness of returned answers is required even off promise. -/
def R14e : Prop :=
  ∃ e : Binary.Engine,
    (∀ q z t, Outputs e q z t → Correct q.input q.T q.p (fun i => (z i:ℝ))) ∧
    ∀ q : Query, (∃ s : Torus q.input, Growth s) →
      ∃ Q : Polynomial ℕ, ∀ (T : ℚ) (p : ℕ), ∃ z t,
        Outputs e (ask q T p) z t ∧ t ≤ Q.eval (T.num.natAbs.size + T.den.size + p + 2)

end ThreeBody.ReturnTarget
