module

public import ThreeBody.BitBlocks
public import ThreeBody.ClippedDomain
public import ThreeBody.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-69. Semantic soundness of the undamped R16 test. Use the exact
reciprocal graph on ordinary prefixes; no lifted existence assumption. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockArc
open Spatial Spatial.Clip Escape.Power Set Filter Topology

abbrev Physical := (Body × Body) ⊕ (Body × Body)
abbrev Coord := Physical ⊕ Body
abbrev Z := Coord → ℝ
abbrev Op := Z →L[ℝ] Z

def left (e : Body) : Body := if e = 1 then 1 else 0
def right (e : Body) : Body := if e = 0 then 1 else 2
def edgeId (i j : Body) : Body :=
  if i ≠ 2 ∧ j ≠ 2 then 0 else if i ≠ 0 ∧ j ≠ 0 then 1 else 2

def physical {R : Type*} (x v : Body → Body → R) : Physical → R
  | .inl (i,k) => x i k
  | .inr (i,k) => v i k

def graph (x v : Triple) : Z
  | .inl c => physical x v c
  | .inr e => (separation (x (left e)) (x (right e)))⁻¹

def pos {R : Type*} (z : Coord → R) (i k : Body) := z (.inl (.inl (i,k)))
def vel {R : Type*} (z : Coord → R) (i k : Body) := z (.inl (.inr (i,k)))

/-- Edges in order 01, 12, 02. This formula also evaluates over rationals. -/
def field {R : Type*} [CommRing R] (m : Body → R) (z : Coord → R) : Coord → R
  | .inl (.inl (i,k)) => vel z i k
  | .inl (.inr (i,k)) => ∑ j, if i = j then 0 else
      m j * (pos z j k - pos z i k) * z (.inr (edgeId i j))^3
  | .inr e => -z (.inr e)^3 * ∑ k,
      (pos z (right e) k - pos z (left e) k) * (vel z (right e) k - vel z (left e) k)

theorem reciprocal (x v : Triple) (i j : Body) (ij : i ≠ j) :
    graph x v (.inr (edgeId i j)) = (separation (x i) (x j))⁻¹ := by
  fin_cases i <;> fin_cases j <;> first
    | exact (ij rfl).elim
    | rfl
    | exact congrArg Inv.inv (separation_symm _ _)

def sign (rev : Bool) : ℝ := if rev then -1 else 1
def launch (a : Input) (rev : Bool) := if rev then Clip.flip a else a
def trace (rev : Bool) (x v : Path 3) (t : ℝ) := graph (x t) (sign rev • v t)

variable {a : Input} {x v : Path 3} {rev : Bool} {t T H : ℝ}

theorem trace_start (f : Flight (launch a rev) x v T) :
    trace rev x v 0 = graph a.p a.v := by
  cases rev <;> simp [trace,f.pos,f.speed,launch,Clip.flip,sign]

theorem trace_deriv (f : Flight (launch a rev) x v T) (ht : t ∈ Icc 0 T) :
    HasDerivAt (trace rev x v) (sign rev • field a.m (trace rev x v t)) t := by
  have mass : (launch a rev).m = a.m := by cases rev <;> rfl
  have sq : sign rev * sign rev = 1 := by cases rev <;> norm_num [sign]
  apply hasDerivAt_pi.mpr
  rintro ((⟨i,k⟩ | ⟨i,k⟩) | e)
  · apply (f.sol.velocity t ht i k).congr_deriv
    simp [trace,field,vel,graph,physical,← mul_assoc,sq]
  · apply ((f.sol.gravity t ht i k).const_mul (sign rev)).congr_deriv
    simp only [Pi.smul_apply,smul_eq_mul,field,accel,mass]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rfl
    rename_i ij
    rw [trace,reciprocal _ _ i j ij,inv_pow,div_eq_mul_inv]
    rfl
  · have ne : left e ≠ right e := by fin_cases e <;> decide
    have d := (f.sol.distance_deriv ht ne).fun_inv (f.sol.apart t ht _ _ ne).ne'
    apply d.congr_deriv
    cases rev <;> simp [field,trace,graph,vel,pos,physical,radial,dot,sign, Fin.sum_univ_three] <;> ring

/-- A uniform bound on the graph on every existing prefix prevents
both a collision and escape to infinity at the end of the interval. -/
theorem continuation (mass : ∀ i, 0 < a.m i)
    (apart : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j))
    (ht : 0 ≤ T) (rev : Bool) {B : ℝ} (hb : 0 ≤ B)
    (prefixBound : ∀ t ∈ Icc 0 T, ∀ x v, Flight a x v t → ‖trace rev x v t‖ ≤ B) :
    ∃ x v, Flight a x v T := by
  let C := max 1 (max (∑ i, a.m i) (max (4*B+1) (U T*B+1)))
  have one : 1 ≤ C := le_max_left _ _
  have cp := zero_lt_one.trans_le one
  have large : ∑ i, a.m i ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have top : max (4*B+1) (U T*B+1) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have strict (t) (h : t ∈ Icc 0 T) (x v) (f : Flight a x v t) (i j) (ij : i ≠ j) :
      1/C < gap x t i j ∧ gap x t i j < C := by
    have z := prefixBound t h x v f
    have b (c : Coord) : |trace rev x v t c| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans z
    have dp := f.sol.apart t (right_mem_Icc.mpr h.1) i j ij
    have w := b (.inr (edgeId i j))
    rw [trace,reciprocal _ _ i j ij,abs_of_pos (inv_pos.mpr dp)] at w
    have upos := Escape.Power.up h.1
    rw [gap,normed,scaled _ upos]
    constructor
    · rw [div_lt_div_iff₀ cp upos,one_mul]
      have m := mul_le_mul_of_nonneg_left w upos.le
      rw [← div_eq_mul_inv,div_le_iff₀ dp] at m
      apply m.trans_lt
      rw [mul_comm (separation _ _)]
      apply mul_lt_mul_of_pos_right _ dp
      have u : U t ≤ U T := by unfold U; linarith [h.2]
      linarith [mul_le_mul_of_nonneg_right u hb, (max_le_iff.mp top).2]
    · have p := change_bound (x t) 0 i j hb (fun l k => by
        simpa [trace,graph,physical] using b (.inl (.inl (l,k))))
      have zero : separation ((0 : Triple) i) ((0 : Triple) j) = 0 := by simp [separation]
      rw [zero,sub_zero,abs_of_pos dp] at p
      rw [div_lt_iff₀ upos]
      exact lt_of_lt_of_le (by linarith [(max_le_iff.mp top).1] : separation _ _ < C)
        (le_mul_of_one_le_right cp.le (by unfold U; linarith [h.1]))
  have bounds : Auxiliary.Bounds a C := ⟨one,mass,large⟩
  obtain ⟨x,v,hx,_,cont,prefixes⟩ := bounds.flow
  let S := {s | ∀ i j, i ≠ j → 1/C ≤ gap x s i j ∧ gap x s i j ≤ C}
  have closed : IsClosed (S ∩ Icc 0 T) := by
    unfold S
    rw [ofPred_forall,iInter_inter]
    apply isClosed_iInter
    intro i
    rw [ofPred_forall,iInter_inter]
    apply isClosed_iInter
    intro j
    by_cases ij : i = j
    · simpa [ij] using (isClosed_Icc : IsClosed (Icc (0:ℝ) T))
    have cg : ContinuousOn (fun s => gap x s i j) (Icc 0 T) :=
      fun s hs => (continuous_gap (cont s hs.1) hs.1 i j).continuousWithinAt
    have lo := isClosed_Icc.isClosed_le (continuousOn_const (c:=1/C)) cg
    have hi := isClosed_Icc.isClosed_le cg (continuousOn_const (c:=C))
    convert lo.inter hi using 1
    ext s
    simp [ij,and_assoc,and_left_comm,and_comm]
  have start : 0 ∈ S := by
    obtain ⟨y,w,arc⟩ := zero_mem_domain mass apart
    intro i j ij
    obtain ⟨lo,hi⟩ := strict 0 (left_mem_Icc.mpr ht) y w ((arc_iff le_rfl).mp arc) i j ij
    simpa [gap,normed,hx,arc.pos] using And.intro lo.le hi.le
  have inside (s : ℝ) (past : Icc 0 s ⊆ S) : Inside a x s C :=
    fun _ hu => ⟨one,mass,large,past hu⟩
  refine ⟨x,v,prefixes T (inside T (closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    start ?_))⟩
  intro s hs past
  apply mem_nhdsWithin_of_mem_nhds
  change ∀ᶠ u in 𝓝 s, ∀ i j, i ≠ j → 1/C ≤ gap x u i j ∧ gap x u i j ≤ C
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases ij : i = j
  · simp [ij]
  obtain ⟨lo,hi⟩ := strict s (Ico_subset_Icc_self hs) x v (prefixes s (inside s past)) i j ij
  have q := (continuous_gap (cont s hs.1) hs.1 i j).tendsto
  exact ((q.eventually_const_lt lo).and (q.eventually_lt_const hi)).mono
    fun _ h _ => ⟨h.1.le,h.2.le⟩

/-- The interface to polynomial checking. All inequalities are about
the trial arrays and the polynomial field, never about a solution.
`A` can be any approximate linearization with the stated remainder. -/
structure Residual (a : Input) (rev : Bool) (H r : ℝ) (Y : ℝ → Z) where
  dY : ℝ → Z
  A : ℝ → Op
  K : ℝ → ℝ → Op
  dK : ℝ → ℝ → Op
  M : ℝ
  δ : ℝ
  ε : ℝ
  B : ℝ
  radius : 0 < r
  hm : 0 ≤ M
  he : 0 ≤ ε
  hb : 0 ≤ B
  cy : ContinuousOn Y (Icc 0 H)
  dy : ∀ s ∈ Ico 0 H, HasDerivWithinAt Y (dY s) (Ici s) s
  init : ‖graph a.p a.v - Y 0‖ ≤ δ
  rem : ∀ s ∈ Ico 0 H, ∀ z : Z, ‖z - Y s‖ < r →
    ‖sign rev • field a.m z - dY s - A s (z - Y s)‖ ≤ B
  ck : ∀ t ∈ Icc 0 H, ContinuousOn (K t) (Icc 0 t)
  dk : ∀ t ∈ Icc 0 H, ∀ s ∈ Ico 0 t, HasDerivWithinAt (K t) (dK t s) (Ici s) s
  diag : ∀ t ∈ Icc 0 H, ‖1 - K t t‖ ≤ 1/2
  size : ∀ t ∈ Icc 0 H, ∀ s ∈ Icc 0 t, ‖K t s‖ ≤ M
  res : ∀ t ∈ Icc 0 H, ∀ s ∈ Ico 0 t, ‖dK t s + K t s * A s‖ ≤ ε
  test : 2 * (M*δ + H*(ε*r+M*B)) < r

variable {r : ℝ} {Y : ℝ → Z}

theorem Residual.track (c : Residual a rev H r Y) (h : T ∈ Icc 0 H)
    (f : Flight (launch a rev) x v T) : ‖trace rev x v T - Y T‖ < r := by
  let z := trace rev x v
  let e := z - Y
  let b := fun s => sign rev • field a.m (z s) - c.dY s - c.A s (e s)
  have sub : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc_right h.2
  have small : Ico 0 T ⊆ Ico 0 H := Ico_subset_Ico_right h.2
  have cz : ContinuousOn z (Icc 0 T) :=
    fun _ hs => (trace_deriv f hs).continuousAt.continuousWithinAt
  refine BitBlocks.verify (e := e) (b := b) (A := c.A) (K := c.K) (δ := c.δ)
    (R := fun t s => c.dK t s + c.K t s * c.A s)
    c.radius c.hm c.he c.hb (cz.sub (c.cy.mono sub)) ?_ ?_ ?_
    (fun _ ht => c.ck _ (sub ht)) ?_ (fun _ ht => c.diag _ (sub ht))
    (fun _ ht => c.size _ (sub ht)) (fun _ ht => c.res _ (sub ht)) ?_
    T (right_mem_Icc.mpr h.1)
  · intro s hs
    simpa only [b,add_sub_cancel] using
      ((trace_deriv f (Ico_subset_Icc_self hs)).hasDerivWithinAt.sub (c.dy _ (small hs)))
  · simpa [e,z,trace_start f] using c.init
  · exact fun s hs he => c.rem _ (small hs) (z s) he
  · intro t ht s hs
    simpa using c.dk _ (sub ht) _ hs
  · have nn := add_nonneg (mul_nonneg c.he c.radius.le) (mul_nonneg c.hm c.hb)
    linarith only [c.test,mul_le_mul_of_nonneg_right h.2 nn]

theorem Residual.exists_flight (c : Residual a rev H r Y)
    (mass : ∀ i, 0 < a.m i)
    (apart : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j))
    (h : T ∈ Icc 0 H) :
    ∃ x v, Flight (launch a rev) x v T := by
  obtain ⟨C,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn c.cy
  have nn := (norm_nonneg _).trans (bound 0 (left_mem_Icc.mpr (h.1.trans h.2)))
  apply continuation (B := r+C) (rev := rev) (by cases rev <;> exact mass)
    (by cases rev <;> exact apart) h.1 (add_nonneg c.radius.le nn)
  intro s hs x v f
  have u := Icc_subset_Icc_right h.2 hs
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (c.track u f).le (bound s u))

def distance (x v : Triple) (answer : Physical → ℝ) : ℝ :=
  Real.sqrt (∑ i, (physical x v i - answer i)^2)

def Correct (a : Input) (T : ℝ) (p : ℕ) (answer : Physical → ℝ) : Prop :=
  ∃ x v, Arc a x v T ∧
    (∀ y u, Arc a y u T → ∀ s ∈ uIcc 0 T, x s = y s ∧ v s = u s) ∧
    distance (x T) (v T) answer ≤ 1/2^p

theorem readout {p : ℕ} {x v : Triple} {answer : Physical → ℝ} {y : Z}
    (track : ‖graph x v - y‖ < r) (budget : r ≤ 1/(10*2^p))
    (rounding : ∀ i, |y (.inl i) - answer i| ≤ 1/(10*2^p)) :
    distance x v answer ≤ 1/2^p := by
  have bound (i : Physical) : |physical x v i - answer i| ≤ 1/(5*2^p) := by
    have b := (norm_le_pi_norm (graph x v - y) (.inl i)).trans (track.le.trans budget)
    rw [Real.norm_eq_abs, Pi.sub_apply, graph] at b
    refine (abs_sub_le _ (y (.inl i)) _).trans ((add_le_add b (rounding i)).trans_eq ?_)
    ring
  rw [distance,Real.sqrt_le_iff]
  refine ⟨by positivity, (Finset.sum_le_sum (fun i _ => ?_ :
    ∀ i ∈ (Finset.univ : Finset Physical), (physical x v i - answer i)^2 ≤
      (1/(5*2^p))^2)).trans ?_⟩
  · simpa using pow_le_pow_left₀ (abs_nonneg _) (bound i) 2
  · simp [Physical,Body]
    field_simp
    norm_num

/-- Signed date, including zero and the final endpoint. No trajectory
or clearance bound on a future interval is supplied to the theorem. -/
theorem sound {p : ℕ} {answer : Physical → ℝ}
    (mass : ∀ i, 0 < a.m i)
    (apart : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j))
    (date : |T| ≤ H) (c : Residual a (decide (T < 0)) H r Y)
    (budget : r ≤ 1/(10*2^p))
    (rounding : ∀ i, |Y |T| (.inl i) - answer i| ≤ 1/(10*2^p)) :
    Correct a T p answer := by
  have ht : |T| ∈ Icc 0 H := ⟨abs_nonneg _,date⟩
  obtain ⟨x,v,f⟩ := c.exists_flight mass apart ht
  have b := c.track ht f
  have arc := (arc_iff (abs_nonneg T)).mpr f
  by_cases h : T < 0
  · have s : Arc a (fun t => x (-t)) (fun t => -v (-t)) T := by
      simpa [launch,h,Clip.flip,abs_of_neg h] using arc.reverse
    refine ⟨_,_,s,fun _ _ g _ hs => s.unique g hs,readout (y := Y |T|) ?_ budget rounding⟩
    simpa [trace,sign,h,abs_of_neg h] using b
  · have s : Arc a x v T := by simpa [launch,h,abs_of_nonneg (le_of_not_gt h)] using arc
    refine ⟨_,_,s,fun _ _ g _ hs => s.unique g hs,readout (y := Y |T|) ?_ budget rounding⟩
    simpa [trace,sign,h,abs_of_nonneg (le_of_not_gt h)] using b

end ThreeBody.BlockArc
