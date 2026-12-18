module

public import ThreeBody.ReturnCertificate
public import ThreeBody.BlockArc
import Mathlib.Analysis.ODE.Gronwall

/-! TB-58. A signed physical certificate using a kernel only within
one turn. The cofactor restricts the nonlinear remainder test to the
launch leaf. No long-time kernel, existence of a flight or comparison
with a supplied orbit is a hypothesis. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnArc
open Spatial Spatial.Clip BlockArc ReturnTower Set List

section Discrete

variable {A : ℝ → Op} {β M δ e : ℝ}

private theorem accumulate (w : ℕ → Z) (n : ℕ) (P : Op)
    (start : ‖w 0‖ ≤ δ) (hm : 0 ≤ M)
    (steps : ∀ i < n, ‖w (i+1) - A (i*β) (w i)‖ ≤ e)
    (budget : ∀ u, u <+: word A β 0 n → ‖P*u.prod‖ ≤ M) :
    ‖P (w n)‖ ≤ M*δ + n*(M*e) := by
  have hp : ‖P‖ ≤ M := by simpa using budget [] nil_prefix
  induction n generalizing P with
  | zero =>
    simpa using (P.le_of_opNorm_le hp (w 0)).trans (mul_le_mul_of_nonneg_left start hm)
  | succ n ih =>
    have eq : word A β 0 (n+1) = A (n*β) :: word A β 0 n := by
      rw [word_add]; simp [word]
    rw [eq] at budget
    have b (u) (hu : u <+: word A β 0 n) : ‖(P*A (n*β))*u.prod‖ ≤ M := by
      simpa [mul_assoc] using budget (A (n*β)::u) (cons_prefix_cons.mpr ⟨rfl,hu⟩)
    have pre := ih _ (fun i hi => steps i (by omega)) b (by simpa using b [] nil_prefix)
    have step := (P.le_of_opNorm_le hp _).trans
      (mul_le_mul_of_nonneg_left (steps n (by omega)) hm)
    rw [map_sub] at step
    rw [mul_apply_eq_comp] at pre
    push_cast
    linarith [norm_le_norm_sub_add (P (w (n+1))) (P (A (n*β) (w n)))]

theorem discrete (w : ℕ → Z) {n N : ℕ} (hn : n ≤ N) (stable : Runs M (word A β 0 N))
    (start : ‖w 0‖ ≤ δ)
    (steps : ∀ i < n, ‖w (i+1) - A (i*β) (w i)‖ ≤ e) :
    ‖w n‖ ≤ M*δ + n*(M*e) := by
  have hm := (norm_nonneg _).trans (stable [] nil_infix)
  have incl : word A β 0 n <:+: word A β 0 N := by
    simpa using word_inside A β 0 (n := n) (k := 0) (m := N) (by omega)
  exact accumulate (A := A) (β := β) w n 1 start hm steps
    (fun u hu => by simpa using stable u (hu.isInfix.trans incl))

end Discrete

/-- Local data and inequalities on the candidate curve. `δ` is
initial error, `η` the nonlinear remainder including the trial defect,
`ε` local kernel defect and `ρ` error in a single turn matrix. -/
structure Local (a : Input) (rev : Bool) (H r : ℝ) (Y : ℝ → Z)
    (A : ℝ → Op) (β P : ℝ) where
  m : ℕ
  g : Z → Fin m → ℝ
  U : Z → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)
  dg : Differentiable ℝ g
  cu : Continuous U
  pin : g (graph a.p a.v) = 0
  law : ∀ z, fderiv ℝ g z (sign rev • field a.m z) = U z (g z)
  dY : ℝ → Z
  D : ℝ → Op
  K : ℝ → ℝ → Op
  dK : ℝ → ℝ → Op
  J : ℝ
  δ : ℝ
  η : ℝ
  ε : ℝ
  ρ : ℝ
  period : 0 < P
  radius : 0 < r
  hj : 0 ≤ J
  he : 0 ≤ ε
  hr : 0 ≤ ρ
  hn : 0 ≤ η
  cy : ContinuousOn Y (Icc 0 H)
  dy : ∀ s ∈ Ico 0 H, HasDerivWithinAt Y (dY s) (Ici s) s
  init : ‖graph a.p a.v - Y 0‖ ≤ δ
  rem : ∀ s ∈ Ico 0 H, ∀ z : Z, g z = 0 → ‖z - Y s‖ < r →
    ‖sign rev • field a.m z - dY s - D s (z - Y s)‖ ≤ η
  ck : ∀ t ∈ Icc 0 H, ContinuousOn (K t) (Icc (max 0 (t-P)) t)
  dk : ∀ t ∈ Icc 0 H, ∀ s ∈ Ico (max 0 (t-P)) t,
    HasDerivWithinAt (K t) (dK t s) (Ici s) s
  diag : ∀ t ∈ Icc 0 H, K t t = 1
  size : ∀ t ∈ Icc 0 H, ∀ s ∈ Icc (max 0 (t-P)) t, ‖K t s‖ ≤ J
  res : ∀ t ∈ Icc 0 H, ∀ s ∈ Ico (max 0 (t-P)) t, ‖dK t s + K t s * D s‖ ≤ ε
  turn : ∀ i : ℕ, (i+1:ℝ)*P ≤ H → ‖K ((i+1:ℝ)*P) (i*P) - A (i*β)‖ ≤ ρ

variable {a : Input} {rev : Bool} {x v : Path 3} {A : ℝ → Op}
  {β P r H T M : ℝ} {Y : ℝ → Z} {N : ℕ}
  (c : Local a rev H r Y A β P)

include c in
theorem on_leaf (f : Flight (launch a rev) x v T) :
    ∀ s ∈ Icc 0 T, c.g (trace rev x v s) = 0 := by
  let z := trace rev x v
  have cz : ContinuousOn z (Icc 0 T) :=
    fun _ ht => (trace_deriv f ht).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (c.cu.comp_continuousOn cz)
  have d (s) (hs : s ∈ Icc 0 T) :
      HasDerivAt (c.g ∘ z) (c.U (z s) (c.g (z s))) s := by
    rw [← c.law]
    exact (c.dg _).hasFDerivAt.comp_hasDerivAt _ (trace_deriv f hs)
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := c.g ∘ z) (f' := fun s => c.U (z s) (c.g (z s))) (K := L)
    (c.dg.continuous.comp_continuousOn cz)
    (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [z,trace_start f,c.pin])
    (fun s hs => ((c.U (z s)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hL s (Ico_subset_Icc_self hs)) (norm_nonneg _)))

def loss := (c.ε*r + c.J*c.η)*P

theorem local_error (f : Flight (launch a rev) x v T) (ht : T ≤ H)
    {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (stop : t ≤ T) (short : t-s ≤ P)
    (prior : ∀ u ∈ Ico 0 t, ‖trace rev x v u - Y u‖ < r) :
    ‖(trace rev x v t - Y t) - c.K t s (trace rev x v s - Y s)‖ ≤ loss c := by
  let z := trace rev x v
  let e := z - Y
  let b := fun u => sign rev • field a.m (z u) - c.dY u - c.D u (e u)
  let R := fun u => c.dK t u + c.K t u * c.D u
  have endpt : t ∈ Icc 0 H := ⟨hs.trans st,stop.trans ht⟩
  have left : max 0 (t-P) ≤ s := max_le hs (by linarith)
  have cz : ContinuousOn z (Icc s t) :=
    fun _ h => (trace_deriv f ⟨hs.trans h.1,h.2.trans stop⟩).continuousAt.continuousWithinAt
  have ce : ContinuousOn e (Icc s t) := cz.sub (c.cy.mono (Icc_subset_Icc hs endpt.2))
  have ck := (c.ck t endpt).mono (Icc_subset_Icc_left (b := t) left)
  have d (u) (hu : u ∈ Ico s t) :
      HasDerivWithinAt (fun w => c.K t w (e w))
        (R u (e u) + c.K t u (b u)) (Ici u) u := by
    have h : u ∈ Icc 0 T := ⟨hs.trans hu.1,hu.2.le.trans stop⟩
    have de : HasDerivWithinAt e (sign rev • field a.m (z u) - c.dY u) (Ici u) u :=
      (trace_deriv f h).hasDerivWithinAt.sub (c.dy u ⟨h.1,hu.2.trans_le endpt.2⟩)
    convert (c.dk t endpt u ⟨left.trans hu.1,hu.2⟩).clm_apply de using 1
    simp [R,b]
  have bd (u) (hu : u ∈ Ico s t) :
      ‖R u (e u) + c.K t u (b u)‖ ≤ c.ε*r + c.J*c.η := by
    have h : u ∈ Ico 0 t := ⟨hs.trans hu.1,hu.2⟩
    have h' : u ∈ Ico (max 0 (t-P)) t := ⟨left.trans hu.1,hu.2⟩
    have leaf := on_leaf c f u ⟨h.1,h.2.le.trans stop⟩
    have rem := c.rem u ⟨h.1,h.2.trans_le endpt.2⟩ _ leaf (prior u h)
    exact (norm_add_le ..).trans (add_le_add
      (((R u).le_of_opNorm_le (c.res t endpt u h') _).trans
        (mul_le_mul_of_nonneg_left (prior u h).le c.he))
      (((c.K t u).le_of_opNorm_le (c.size t endpt u (Ico_subset_Icc_self h')) _).trans
        (mul_le_mul_of_nonneg_left rem c.hj)))
  have diff := norm_image_sub_le_of_norm_deriv_right_le_segment
    (ck.clm_apply ce) d bd t (right_mem_Icc.mpr st)
  rw [c.diag t endpt,one_apply_eq_self] at diff
  exact diff.trans (mul_le_mul_of_nonneg_left short
    (add_nonneg (mul_nonneg c.he c.radius.le) (mul_nonneg c.hj c.hn)))

/-- A full turn incurs both errors; a partial turn uses the local
kernel and only incurs `loss`. This is the scalar acceptance test. -/
def budget (M : ℝ) (N : ℕ) :=
  loss c + c.J*(M*c.δ + N*(M*(loss c + c.ρ*r)))

theorem track (stable : Runs M (word A β 0 N)) (clock : H ≤ N*P)
    (test : budget c M N < r) (ht : T ∈ Icc 0 H) (f : Flight (launch a rev) x v T) :
    ‖trace rev x v T - Y T‖ < r := by
  let e := trace rev x v - Y
  have cz : ContinuousOn (trace rev x v) (Icc 0 T) :=
    fun _ h => (trace_deriv f h).continuousAt.continuousWithinAt
  have ce : ContinuousOn e (Icc 0 T) := cz.sub (c.cy.mono (Icc_subset_Icc_right ht.2))
  refine ReturnBoxes.no_exit (e := e) (M := 1) (δ := budget c M N) (F := 0) ce
    zero_le_one le_rfl ?_ (by simpa using test) T (right_mem_Icc.mpr ht.1)
  intro t h prior
  rw [mul_zero,add_zero,one_mul]
  let n := ⌊t/P⌋₊
  have tp := div_nonneg h.1 c.period.le
  have last : n*P ≤ t := (le_div_iff₀ c.period).mp (Nat.floor_le tp)
  have short : t-n*P ≤ P := by
    have le : t < ((n:ℝ)+1)*P := (div_lt_iff₀ c.period).mp (Nat.lt_floor_add_one _)
    linarith
  have hn : n ≤ N := Nat.floor_le_of_le ((div_le_iff₀ c.period).mpr
    (h.2.trans (ht.2.trans clock)))
  let w := fun i : ℕ => e (i*P)
  have step (i : ℕ) (hi : i < n) :
      ‖w (i+1) - A (i*β) (w i)‖ ≤ loss c + c.ρ*r := by
    have stop : (i+1:ℝ)*P ≤ t := by
      have le : (i+1:ℝ) ≤ n := by exact_mod_cast hi
      exact (mul_le_mul_of_nonneg_right le c.period.le).trans last
    have pos := c.period
    have start : i*P < (i+1:ℝ)*P := by linarith
    have loc := local_error c f ht.2 (by positivity : 0 ≤ (i:ℝ)*P)
      start.le (stop.trans h.2) (by linarith)
      (fun u hu => prior u ⟨hu.1,hu.2.trans_le stop⟩)
    have small : ‖w i‖ ≤ r := (prior _ ⟨by positivity,start.trans_le stop⟩).le
    have err := ((c.K ((i+1:ℝ)*P) (i*P) - A (i*β)).le_of_opNorm_le
      (c.turn i (stop.trans (h.2.trans ht.2))) (w i)).trans
      (mul_le_mul_of_nonneg_left small c.hr)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (c.K ((i+1:ℝ)*P) (i*P) (w i)) _).trans
      (add_le_add ?_ err)
    simpa only [w,e,Pi.sub_apply,Nat.cast_add,Nat.cast_one] using loc
  have begin : ‖w 0‖ ≤ c.δ := by simpa [w,e,trace_start f] using c.init
  have hm := (norm_nonneg _).trans (stable [] nil_infix)
  have nn := add_nonneg (mul_nonneg c.he c.radius.le) (mul_nonneg c.hj c.hn)
  have ok := mul_nonneg hm (add_nonneg (mul_nonneg nn c.period.le) (mul_nonneg c.hr c.radius.le))
  have at_n := (discrete w hn stable begin step).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ok))
  have pos := c.period
  have loc := local_error c f ht.2 (by positivity : 0 ≤ (n:ℝ)*P) last h.2 short prior
  have bd := c.size t ⟨h.1,h.2.trans ht.2⟩ (n*P)
    ⟨max_le (by positivity) (by linarith),last⟩
  exact (norm_le_norm_sub_add _ (c.K t (n*P) (w n))).trans (add_le_add loc
    (((c.K t (n*P)).le_of_opNorm_le bd _).trans (mul_le_mul_of_nonneg_left at_n c.hj)))

theorem exists_flight (stable : Runs M (word A β 0 N)) (clock : H ≤ N*P)
    (test : budget c M N < r) (mass : ∀ i, 0 < a.m i)
    (apart : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j)) (ht : T ∈ Icc 0 H) :
    ∃ x v, Flight (launch a rev) x v T := by
  obtain ⟨C,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn c.cy
  have nn := (norm_nonneg _).trans (bound 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))
  apply continuation (B := r+C) (rev := rev) (by cases rev <;> exact mass)
    (by cases rev <;> exact apart) ht.1 (add_nonneg c.radius.le nn)
  intro s hs x v f
  have u := Icc_subset_Icc_right ht.2 hs
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (track c stable clock test u f).le (bound s u))

/-- A finite-date return proof. The data include real functions and
universal inequalities. This is a semantic certificate, not a claim
about the complexity of finding or checking it. -/
structure Pass (a : Input) (T : ℝ) (p : ℕ) (answer : Physical → ℝ) where
  Y : ℝ → Z
  A : ℝ → Op
  β : ℝ
  P : ℝ
  H : ℝ
  r : ℝ
  B : ℝ
  J : ℝ
  M : ℝ
  N : ℕ
  q : ℕ
  d : ℕ
  z : ℤ
  width : ℝ
  mass : ∀ i, 0 < a.m i
  apart : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j)
  date : |T| ≤ H
  clock : H ≤ N*P
  data : Local a (decide (T < 0)) H r Y A β P
  per : Function.Periodic A 1
  hj : 1 ≤ J
  ha : ∀ x, ‖A x‖ ≤ J
  tower : Box A β q width B
  room : d*|(q:ℝ)*β-z| ≤ width
  enough : N ≤ d*q
  hm : 1 ≤ M
  check : Check M ((tiles A β 0 (replicate d q)).map List.prod)
  test : budget data (B^2*M) N < r
  read : r ≤ 1/(10*2^p)
  rounded : ∀ i, |Y |T| (.inl i) - answer i| ≤ 1/(10*2^p)

theorem signed {p : ℕ} {answer : Physical → ℝ}
    (data : Local a (decide (T < 0)) H r Y A β P)
    (mass : ∀ i, 0 < a.m i)
    (apart : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j))
    (date : |T| ≤ H) (clock : H ≤ N*P) (stable : Runs M (word A β 0 N))
    (test : budget data M N < r) (read : r ≤ 1/(10*2^p))
    (rounded : ∀ i, |Y |T| (.inl i) - answer i| ≤ 1/(10*2^p)) :
    Correct a T p answer := by
  have ht : |T| ∈ Icc 0 H := ⟨abs_nonneg _,date⟩
  obtain ⟨x,v,f⟩ := exists_flight data stable clock test mass apart ht
  have b := track data stable clock test ht f
  have arc := (arc_iff (abs_nonneg T)).mpr f
  by_cases neg : T < 0
  · have s : Arc a (fun t => x (-t)) (fun t => -v (-t)) T := by
      simpa [launch,neg,Clip.flip,abs_of_neg neg] using arc.reverse
    refine ⟨_,_,s,fun _ _ g _ hs => s.unique g hs,readout (y := Y |T|) ?_ read rounded⟩
    simpa [trace,sign,neg,abs_of_neg neg] using b
  · have s : Arc a x v T := by simpa [launch,neg,abs_of_nonneg (le_of_not_gt neg)] using arc
    refine ⟨_,_,s,fun _ _ g _ hs => s.unique g hs,readout (y := Y |T|) ?_ read rounded⟩
    simpa [trace,sign,neg,abs_of_nonneg (le_of_not_gt neg)] using b

theorem sound {p : ℕ} {answer : Physical → ℝ} (h : Pass a T p answer) :
    Correct a T p answer :=
  signed h.data h.mass h.apart h.date h.clock
    (h.tower.finish h.per h.hj h.ha h.z h.room h.enough h.hm h.check)
    h.test h.read h.rounded

end ThreeBody.ReturnArc
