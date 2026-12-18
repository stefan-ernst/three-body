module

public import ThreeBody.CellLift
public import ThreeBody.BlockCheck
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-91. A polynomial first-exit barrier, an exact launch constraint
and a list of two-end relations. No approximate orbit or matrix of
variations is required. The real polynomial tests are semantic: the
decision procedure for real closed fields is external. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointRelation
open BlockArc BlockCheck Spatial Spatial.Clip Set MvPolynomial
open BlockLearn

abbrev Form := List (List (MvPolynomial (Coord ⊕ Coord) ℚ))

def holds (r : Form) (x y : Z) : Prop :=
  ∃ row ∈ r, ∀ p ∈ row, 0 ≤ eval (Sum.elim x y) (p.map (algebraMap ℚ ℝ))

structure Data where
  R : ℚ
  L : ℚ
  g : MvPolynomial Coord ℚ
  barrier : MvPolynomial (Option Coord) ℚ
  order : ℕ
  stages : List Form
  answer : Answer

variable (q : Query) (c : Data)

def start := graph q.input.p q.input.v
def rev := decide ((q.T : ℝ) < 0)
def step := q.T / 2^(c.stages.length - 1)
def leaf (x : Z) := eval x (c.g.map (algebraMap ℚ ℝ))
def inside (x : Z) := ‖x‖ ≤ (c.R : ℝ) ∧ leaf c x = 0
def clock (t : ℝ) (x : Z) : Option Coord → ℝ
  | none => t
  | some i => x i

def B (t : ℝ) (x : Z) := eval (clock t x) (c.barrier.map (algebraMap ℚ ℝ))

def V : Option Coord → MvPolynomial (Option Coord) ℝ
  | none => 1
  | some i => rename some (Cell.vector q.m q.σ i)

def rate (t : ℝ) (x : Z) :=
  eval (clock t x) (mkDerivation ℝ (V q) (c.barrier.map (algebraMap ℚ ℝ)))

def jet (x : Z) (i : Coord) :=
  ∑ j ∈ Finset.range (c.order+1), eval x (Cell.poly q.m (step q c) j i)

def link (j : ℕ) := holds (c.stages[j]?.getD [])

structure Safety : Prop where
  mass : ∀ i, 0 < q.m i
  apart : ∀ i j, i ≠ j → 0 < q.square i j
  radius : 1 ≤ (c.R : ℝ)
  launch : ‖start q‖ < (c.R : ℝ)
  pin : leaf c (start q) = 0
  preserve : ∀ x : Z, ‖x‖ ≤ (c.R : ℝ) →
    |eval x (mkDerivation ℝ (Cell.vector q.m q.σ) (c.g.map (algebraMap ℚ ℝ)))| ≤
      (c.L : ℝ) * |leaf c x|
  initial : B c 0 (start q) < 0
  decreasing : ∀ t ∈ Icc 0 |(q.T : ℝ)|, ∀ x, inside c x → rate q c t x ≤ 0
  boundary : ∀ t ∈ Icc 0 |(q.T : ℝ)|, ∀ x : Z, ‖x‖ = (c.R : ℝ) →
    leaf c x = 0 → 0 ≤ B c t x

structure Pass : Prop extends Safety q c where
  nonempty : 0 < c.stages.length
  small : Cell.Safe q.m (step q c) c.R
  base : ∀ x y, inside c x → inside c y →
    (∀ i, |jet q c x i - y i| ≤ (c.R:ℝ) * (1/2^c.order)) → link c 0 x y
  double : ∀ j, j+1 < c.stages.length → ∀ x y z,
    inside c x → inside c y → inside c z →
    link c j x y → link c j y z → link c (j+1) x z
  last : ∀ y, inside c y → link c (c.stages.length-1) (start q) y →
    ∀ i, |y (.inl i) - (c.answer i : ℝ)| ≤ 1/(10*2^q.p)

variable {q c} {z : ℝ → Z} {s H : ℝ}

def Runs (q : Query) (z : ℝ → Z) (H : ℝ) :=
  ∀ t ∈ Icc 0 H, HasDerivAt z (sign (rev q) • field q.input.m (z t)) t

theorem sigma (q : Query) : (q.σ : ℝ) = sign (rev q) := by
  by_cases h : q.T < 0
  · simp [rev,sign,Query.σ,h,show (q.T : ℝ) < 0 by exact_mod_cast h]
  · simp [rev,sign,Query.σ,h,show ¬(q.T : ℝ) < 0 by exact_mod_cast h]

theorem Runs.vector (d : Runs q z H) (hs : s ∈ Icc 0 H) :
    HasDerivAt z (fun i => eval (z s) (Cell.vector q.m q.σ i)) s := by
  apply (d s hs).congr_deriv
  funext i
  simp [Cell.vector,Cell.map_raw,sigma,Query.input]

theorem Runs.barrier (d : Runs q z H) (hs : s ∈ Icc 0 H) (c : Data) :
    HasDerivAt (fun t => B c t (z t)) (rate q c s (z s)) s := by
  apply CellLie.chain (v := V q) (z := fun t => clock t (z t))
  apply hasDerivAt_pi.mpr
  rintro (_|i)
  · simpa [clock,V] using hasDerivAt_id' s
  · simpa [clock,V,eval_rename,Function.comp_def] using hasDerivAt_pi.mp (d.vector hs) i

/-- On any prefix still in the closed box, no identity error is
introduced, irrespective of the size of the cofactor bound. -/
theorem Safety.exact (a : Safety q c) (d : Runs q z H) (init : z 0 = start q)
    (hs : s ∈ Icc 0 H) (box : ∀ t ∈ Icc 0 s, ‖z t‖ ≤ (c.R : ℝ)) :
    leaf c (z s) = 0 := by
  have de (t) (ht : t ∈ Icc 0 s) := CellLie.chain (v := Cell.vector q.m q.σ)
    (d.vector (Icc_subset_Icc_right hs.2 ht)) (c.g.map (algebraMap ℚ ℝ))
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (de t ht).continuousAt.continuousWithinAt)
    (fun t ht => (de t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show leaf c (z 0) = 0 by rw [init,a.pin]) (K := (c.L:ℝ))
    (fun t ht => a.preserve _ (box t (Ico_subset_Icc_self ht))) s (right_mem_Icc.mpr hs.1)

theorem Safety.confined (a : Safety q c) (d : Runs q z H) (init : z 0 = start q)
    (date : H ≤ |(q.T:ℝ)|) (hs : s ∈ Icc 0 H) : inside c (z s) := by
  have cz : ContinuousOn z (Icc 0 H) :=
    fun t ht => (d t ht).continuousAt.continuousWithinAt
  suffices box : ∀ t ∈ Icc 0 s, ‖z t‖ ≤ (c.R:ℝ) from
    ⟨box _ (right_mem_Icc.mpr hs.1), a.exact d init hs box⟩
  intro t ht
  by_contra! big
  have sub : Icc 0 s ⊆ Icc 0 H := Icc_subset_Icc_right hs.2
  let S := {u ∈ Icc 0 H | ‖z u‖ = (c.R:ℝ)}
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq cz.norm continuousOn_const) (fun _ hu => hu.1)
  have hit (v) (hv : v ∈ Icc 0 H) (high : (c.R:ℝ) ≤ ‖z v‖) : ∃ u ∈ S, u ≤ v := by
    obtain ⟨u,hu,e⟩ := intermediate_value_Icc hv.1
      (cz.norm.mono (Icc_subset_Icc_right hv.2))
      (show (c.R:ℝ) ∈ Icc ‖z 0‖ ‖z v‖ from ⟨init.symm ▸ a.launch.le,high⟩)
    exact ⟨u,⟨Icc_subset_Icc_right hv.2 hu,e⟩,hu.2⟩
  obtain ⟨v,hv,_⟩ := hit t (sub ht) big.le
  obtain ⟨u,hu,first⟩ := compact.exists_isLeast ⟨v,hv⟩
  have incl : Icc 0 u ⊆ Icc 0 H := Icc_subset_Icc_right hu.1.2
  have box (w) (hw : w ∈ Icc 0 u) : ‖z w‖ ≤ (c.R:ℝ) := by
    by_contra! high
    obtain ⟨r,hr,le⟩ := hit _ (incl hw) high.le
    have e : w = u := le_antisymm hw.2 ((first hr).trans le)
    exact high.ne (e.symm ▸ hu.2.symm)
  have onLeaf (w) (hw : w ∈ Icc 0 u) := a.exact d init (incl hw)
    (fun r hr => box r (Icc_subset_Icc_right hw.2 hr))
  have db (w) (hw : w ∈ Icc 0 u) := d.barrier (incl hw) c
  have anti : AntitoneOn (fun w => B c w (z w)) (Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun w hw => (db w hw).continuousAt.continuousWithinAt)
      (fun w hw => (db w (interior_subset hw)).differentiableAt.differentiableWithinAt)
    intro w hw
    have h := interior_subset hw
    rw [(db w h).deriv]
    exact a.decreasing _ (Icc_subset_Icc_right date (incl h)) _ ⟨box _ h,onLeaf _ h⟩
  have endpt := right_mem_Icc.mpr hu.1.1
  have b := (a.boundary _ (Icc_subset_Icc_right date hu.1) _ hu.2 (onLeaf _ endpt)).trans
    (anti (left_mem_Icc.mpr hu.1.1) endpt hu.1.1)
  exact a.initial.not_ge (by simpa [init] using b)

theorem step_sign (q : Query) (c : Data) :
    |(step q c : ℝ)| * sign (rev q) = (step q c : ℝ) := by
  unfold step
  push_cast
  rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(c.stages.length-1))]
  by_cases h : (q.T:ℝ) < 0
  · simp [rev,sign,h,abs_of_neg h,neg_div]
  · simp [rev,sign,h,abs_of_nonneg (le_of_not_gt h)]

theorem Pass.short (a : Pass q c) (d : Runs q z H)
    (stay : ∀ t ∈ Icc 0 H, inside c (z t)) (hs : 0 ≤ s)
    (endpt : s + |(step q c:ℝ)| ≤ H) :
    link c 0 (z s) (z (s + |(step q c:ℝ)|)) := by
  let h := |(step q c:ℝ)|
  have nn : 0 ≤ h := abs_nonneg _
  have mem (t) (ht : t ∈ Icc (0:ℝ) 1) : s + h*t ∈ Icc 0 H :=
    ⟨add_nonneg hs (mul_nonneg nn ht.1),
      (add_le_add_right (mul_le_of_le_one_right nn ht.2) s).trans endpt⟩
  apply a.base _ _ (stay s ⟨hs,(le_add_of_nonneg_right nn).trans endpt⟩)
    (stay _ ⟨add_nonneg hs nn,endpt⟩)
  let w := fun t => z (s + h*t)
  have dw (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt w (fun i => eval (w t) (Cell.vector q.m (step q c) i)) t := by
    apply ((d _ (mem t ht)).scomp t (((hasDerivAt_id' t).const_mul h).const_add s)).congr_deriv
    simp only [mul_one,smul_smul,h,step_sign]
    funext i
    simp [Cell.vector,Cell.map_raw,w,h,Query.input]
  intro i
  simpa [w,h,jet,Cell.poly] using a.small.small.tail dw
    (fun t ht => (stay _ (mem t ht)).1) i c.order

/-- The induction never constructs the dyadic grid. Only two applications
of the preceding inclusion are used at a join. -/
theorem Pass.cover (a : Pass q c) (d : Runs q z H)
    (stay : ∀ t ∈ Icc 0 H, inside c (z t)) (j : ℕ) (hj : j < c.stages.length)
    (hs : 0 ≤ s) (endpt : s + 2^j * |(step q c:ℝ)| ≤ H) :
    link c j (z s) (z (s + 2^j * |(step q c:ℝ)|)) := by
  induction j generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at endpt ⊢
    exact a.short d stay hs endpt
  | succ j ih =>
    let h := 2^j * |(step q c:ℝ)|
    have nn : 0 ≤ h := by unfold h; positivity
    rw [show s + 2^(j+1) * |(step q c:ℝ)| = s + h + h by unfold h; ring] at endpt ⊢
    have mid := (le_add_of_nonneg_right nn).trans endpt
    have hj' := Nat.lt_of_succ_lt hj
    exact a.double j hj _ _ _ (stay s ⟨hs,(le_add_of_nonneg_right nn).trans mid⟩)
      (stay _ ⟨add_nonneg hs nn,mid⟩) (stay _ ⟨add_nonneg (add_nonneg hs nn) nn,endpt⟩)
      (ih hj' hs mid) (ih hj' (add_nonneg hs nn) endpt)

theorem Pass.endpoint (a : Pass q c) (d : Runs q z |(q.T:ℝ)|) (init : z 0 = start q) :
    ∀ i, |z |(q.T:ℝ)| (.inl i) - (c.answer i : ℝ)| ≤ 1/(10*2^q.p) := by
  have stay := fun t ht => a.confined d init le_rfl (s := t) ht
  have e : 0 + 2^(c.stages.length-1) * |(step q c:ℝ)| = |(q.T:ℝ)| := by
    unfold step
    push_cast
    rw [zero_add,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(c.stages.length-1))]
    exact mul_div_cancel₀ _ (by positivity)
  have b := a.cover d stay _ (Nat.sub_lt a.nonempty Nat.one_pos) le_rfl e.le
  rw [init,e] at b
  exact a.last _ (stay _ (right_mem_Icc.mpr (abs_nonneg _))) b

/-- Shared last step for both barrier and local-domain certificates. -/
theorem of_prefix {R : ℝ} {answer : Answer} (positive : ∀ i, 0 < q.m i)
    (distinct : ∀ i j, i ≠ j → 0 < q.square i j) (radius : 0 ≤ R)
    (bound : ∀ {H z}, H ∈ Icc 0 |(q.T:ℝ)| → Runs q z H → z 0 = start q →
      ‖z H‖ ≤ R ∧ (H = |(q.T:ℝ)| →
        ∀ i, |z H (.inl i) - (answer i : ℝ)| ≤ 1/(10*2^q.p))) :
    Correct q.input q.T q.p (fun i => (answer i : ℝ)) := by
  have mass (i) : 0 < (BlockArc.launch q.input (rev q)).m i := by
    have m : 0 < (q.m i : ℝ) := by exact_mod_cast positive i
    cases rev q <;> exact m
  have apart (i j) (ne : i ≠ j) :
      0 < separation ((BlockArc.launch q.input (rev q)).p i)
        ((BlockArc.launch q.input (rev q)).p j) := by
    have b : 0 < separation (q.input.p i) (q.input.p j) := by
      rw [square_eq]
      exact Real.sqrt_pos.mpr (by exact_mod_cast distinct i j ne)
    cases rev q <;> exact b
  obtain ⟨x,v,f⟩ := continuation mass apart (abs_nonneg (q.T:ℝ)) (rev q)
    radius (fun _ ht _ _ f =>
      (bound ht (fun _ h => trace_deriv f h) (trace_start f)).1)
  have b := (bound (right_mem_Icc.mpr (abs_nonneg _))
    (fun _ h => trace_deriv f h) (trace_start f)).2 rfl
  have arc := (arc_iff (abs_nonneg (q.T:ℝ))).mpr f
  have out (u w : Triple) (h : graph u w = trace (rev q) x v |(q.T:ℝ)|) :
      distance u w (fun i => (answer i : ℝ)) ≤ 1/2^q.p := by
    apply readout (y := graph u w) (r := 1/(10*2^q.p))
      (by rw [sub_self,norm_zero]; positivity) le_rfl
    rw [h]
    exact b
  by_cases h : (q.T:ℝ) < 0
  · have s : Arc q.input (fun t => x (-t)) (fun t => -v (-t)) q.T := by
      simpa [rev,BlockArc.launch,h,Clip.flip,abs_of_neg h] using arc.reverse
    exact ⟨_,_,s,fun _ _ g _ hs => s.unique g hs,
      out _ _ (by simp [trace,rev,sign,h,abs_of_neg h])⟩
  · have s : Arc q.input x v q.T := by
      simpa [rev,BlockArc.launch,h,abs_of_nonneg (le_of_not_gt h)] using arc
    exact ⟨_,_,s,fun _ _ g _ hs => s.unique g hs,
      out _ _ (by simp [trace,rev,sign,h,abs_of_nonneg (le_of_not_gt h)])⟩

/-- No existence, separation in the future, or stability assumption. -/
theorem sound (a : Pass q c) :
    Correct q.input q.T q.p (fun i => (c.answer i : ℝ)) := by
  apply of_prefix a.mass a.apart (zero_le_one.trans a.radius)
  intro H z ht d init
  refine ⟨(a.confined d init ht.2 (right_mem_Icc.mpr ht.1)).1, ?_⟩
  rintro rfl
  exact a.endpoint d init

section Synthesis
variable {E : Type} [NormedAddCommGroup E] {r L η : ℝ}
  {P Q F : Z → E} {x y w u : Z}

private theorem triangle (a b c : E) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

/-- The actual fit test has no reference map: `P` is the previous
pullback, `Q` the proposed replacement. The difference is evaluated
at the allowed middle point before taking a norm. -/
theorem join {α : Type} {F P Q : α → E} {w y x : α}
    (matchRight : ‖F w - P y‖ ≤ r) (fit : ‖P y - Q x‖ ≤ η) :
    ‖F w - Q x‖ ≤ r + η :=
  (triangle _ (P y) _).trans (add_le_add matchRight fit)

/-- Sufficient slack for finding the next polynomial, not a premise
of `sound`. Here `u` denotes the *true* middle point. Stability is
only needed for the pair of constrained points `y,u`. -/
theorem slack {A : Z → Z} (hl : 0 ≤ L)
    (left : ‖F y - P x‖ ≤ r) (realLeft : ‖F u - P x‖ ≤ r)
    (realRight : ‖F (A y) - P y‖ ≤ r)
    (growth : ‖F (A y) - F (A u)‖ ≤ L * ‖F y - F u‖)
    (approx : ‖F (A u) - Q x‖ ≤ η) :
    ‖P y - Q x‖ ≤ (1 + 2*L)*r + η := by
  have mid := (triangle (F y) (P x) (F u)).trans
    (add_le_add left ((norm_sub_rev _ _).le.trans realLeft))
  have amp := growth.trans (mul_le_mul_of_nonneg_left mid hl)
  refine (triangle _ (F (A u)) _).trans (add_le_add ?_ approx)
  refine (triangle _ (F (A y)) _).trans ?_
  rw [norm_sub_rev (P y)]
  exact (add_le_add realRight amp).trans_eq (by ring)

/-- A wide conditional range defeats any single centre at that input. -/
theorem spread {a b o : E} (ha : ‖a - o‖ ≤ r) (hb : ‖b - o‖ ≤ r) :
    ‖a - b‖ ≤ 2*r := by
  rw [two_mul]
  exact (triangle _ o _).trans (add_le_add ha ((norm_sub_rev _ _).le.trans hb))

end Synthesis

/-- Restrict a proposed shared relation to the diagonal of a launch
curve. Disjoint return-to-nonreturn switches cost distinct roots,
even when the Boolean combination of the sign tests is free. -/
theorem switches {n : ℕ} (tests : Finset (Polynomial ℝ)) (accept : ℝ → Prop)
    (depends : ∀ x y, (∀ p ∈ tests, (0 ≤ p.eval x ↔ 0 ≤ p.eval y)) →
      accept x → accept y) (a b : Fin n → ℝ) (order : ∀ i, a i ≤ b i)
    (apart : ∀ i j x, x ∈ Icc (a i) (b i) → x ∈ Icc (a j) (b j) → i = j)
    (yes : ∀ i, accept (a i)) (no : ∀ i, ¬accept (b i)) :
    n ≤ ∑ p ∈ tests, p.natDegree := by
  classical
  let roots := tests.biUnion (fun p => p.roots.toFinset)
  have hit (i) : ∃ x ∈ roots, x ∈ Icc (a i) (b i) := by
    have diff : ¬∀ p ∈ tests, (0 ≤ p.eval (a i) ↔ 0 ≤ p.eval (b i)) :=
      fun h => no i (depends _ _ h (yes i))
    push Not at diff
    obtain ⟨p,hp,flip⟩ := diff
    have nz : p ≠ 0 := by rintro rfl; simp at flip
    have zero : (0:ℝ) ∈ (fun x => p.eval x) '' Icc (a i) (b i) := by
      rcases flip with h | h
      · exact intermediate_value_Icc' (order i) p.continuous.continuousOn
          ⟨h.2.le,h.1⟩
      · exact intermediate_value_Icc (order i) p.continuous.continuousOn
          ⟨h.1.le,h.2⟩
    obtain ⟨x,hx,e⟩ := zero
    exact ⟨x,Finset.mem_biUnion.mpr ⟨p,hp,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots nz).mpr e)⟩,hx⟩
  choose x hx loc using hit
  have count : (Finset.univ : Finset (Fin n)).card ≤ roots.card :=
    Finset.card_le_card_of_injOn x (fun i _ => hx i)
      (fun i _ j _ h => apart i j _ (loc i) (h.symm ▸ loc j))
  rw [Finset.card_univ,Fintype.card_fin] at count
  exact count.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ =>
    p.roots.toFinset_card_le.trans (Polynomial.card_roots' p)))

end ThreeBody.EndpointRelation
