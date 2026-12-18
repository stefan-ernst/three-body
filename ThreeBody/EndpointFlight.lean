module

public import ThreeBody.EndpointDisk
import ThreeBody.BoxDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-113. Real rational correction, signed cells, actual Newtonian
motion on the polynomial zero set. All long maps are constructed here. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointFlight
open BlockArc BlockLearn EndpointDisk PredictionTarget Metric Set MvPolynomial
open Chart (CZ embed)
open Spatial Spatial.Clip

structure Record (n : ℕ) where
  scales : Scales n
  R : ℚ
  order : ℕ
  outer : ℕ → Set Z
  inner : ℕ → Set Z
  link : ℕ → Z → Z → Prop
  num : Coord → MvPolynomial Coord ℝ
  den : MvPolynomial Coord ℝ
  law : MvPolynomial Coord ℝ
  K : ℝ

variable {n : ℕ} (c : Record n) (m : Body → ℚ) (T : ℚ)

def step (n : ℕ) (T : ℚ) := T / 2^n
def Record.correct (x : Z) : Z := fun i => eval x (c.num i) / eval x c.den
def Record.extend (x : CZ) : CZ := fun i =>
  eval₂Hom Complex.ofRealHom x (c.num i) / eval₂Hom Complex.ofRealHom x c.den
def Record.jet (x : Z) : Z := fun i =>
  ∑ k ∈ Finset.range (c.order+1), eval (c.correct x) (Cell.poly m (step n T) k i)

structure Pass : Prop where
  mass : ∀ i, 0 < m i
  safe : Cell.Safe m (step n T) c.R
  gates : Gates n c.scales c.outer c.inner c.link
  cap : 4*(c.R:ℝ) ≤ c.scales.B 0
  room : ∀ x ∈ c.outer 0, ∀ y ∈ closedBall (embed x) (c.scales.r 0),
    eval₂Hom Complex.ofRealHom y c.den ≠ 0 ∧ ‖c.extend y‖+1 ≤ (c.R:ℝ)
  base : ∀ x ∈ c.outer 0, ∀ y : Z,
    (∀ i, |c.jet m T x i - y i| ≤ (c.R:ℝ)*(1/2^c.order)) → c.link 0 x y
  fixed : ∀ x ∈ c.outer 0, eval x c.law = 0 → c.correct x = x
  preserve : ∀ z : Z, ‖z‖ ≤ (c.R:ℝ) →
    |eval z (mkDerivation ℝ (Cell.vector m (step n T)) c.law)| ≤ c.K * |eval z c.law|

def Record.A := realStep m (step n T) ∘ c.correct
def Record.F := complexStep m (step n T) ∘ c.extend

theorem Record.real (x : Z) : c.extend (embed x) = embed (c.correct x) := by
  funext i; simp [Record.extend,Record.correct,Cell.poly_real]

variable {c m T}

theorem step_bound {R : ℝ} {h : ℚ} (safe : Cell.Safe m h R) {x : CZ} (hx : ‖x‖ ≤ R) :
    ‖complexStep m h x‖ ≤ 2*R := by
  have eq : complexStep m h x = joint m h (1,x) := by
    funext i; simp [joint,complexStep]
  rw [eq]
  exact joint_bound safe (by norm_num) hx

theorem Pass.blocks (a : Pass c m T) (j : ℕ) (hj : j ≤ n) (x : Z) (hx : x ∈ c.outer j) :
    c.link j x (block (c.A m T) j x) ∧
    block (c.F m T) j (embed x) = embed (block (c.A m T) j x) ∧
    Disk (block (c.F m T) j) (embed x) (c.scales.r j) (c.scales.B j) := by
  refine a.gates.prove _ _ ?_ j hj x hx
  intro z hz
  have center := mem_closedBall_self (x := embed z) (c.scales.probe 0 (Nat.zero_le _)).radius.le
  have room := (a.room z hz _ center).2
  rw [c.real,Chart.norm_embed] at room
  have bound (y) (hy : y ∈ closedBall (embed z) (c.scales.r 0)) :
      ‖c.F m T y‖ ≤ 2*(c.R:ℝ) :=
    step_bound a.safe (by linarith [(a.room z hz y hy).2] : ‖c.extend y‖ ≤ (c.R:ℝ))
  refine ⟨a.base z hz _ ?_,by rw [Record.F,Function.comp_apply,c.real,step_real]; rfl,?_,?_⟩
  · intro i
    simpa only [Record.jet,Record.A,Function.comp_apply,← Cell.coeff_poly,ulp] using
      (a.safe.expansion (step_arc a.safe room)).tail i c.order
  · intro y hy
    obtain ⟨ne,small⟩ := a.room z hz y hy
    have e : AnalyticAt ℂ c.extend y :=
      analyticAt_pi_iff.mpr fun i => (Cell.poly_hol _ _).div (Cell.poly_hol _ _) ne
    exact (step_analytic a.safe small).comp e
  · intro y hy
    exact (norm_sub_le ..).trans (by linarith [bound y hy,bound _ center,a.cap])

/-- A truncated block supplies confinement; a full one additionally
identifies the endpoint of the auxiliary map and preserves the law. -/
theorem Pass.prefix (a : Pass c m T) {z : ℝ → Z} {H : ℝ}
    (dz : ∀ t ∈ Icc 0 H, HasDerivAt z (vector m (step n T) (z t)) t)
    (j : ℕ) (hj : j ≤ n) (s t : ℝ) (hs : 0 ≤ s)
    (ht : t ∈ Icc (0:ℝ) (2^j)) (stop : s+t ≤ H) (hx : z s ∈ c.outer j)
    (pin : eval (z s) c.law = 0) :
    ‖z (s+t)‖ ≤ (c.R:ℝ) ∧ (t = 2^j →
      z (s+t) = block (c.A m T) j (z s) ∧ eval (z (s+t)) c.law = 0) := by
  induction j generalizing s t with
  | zero =>
    rw [pow_zero] at ht ⊢
    have room := (a.room _ hx _ (mem_closedBall_self
      (c.scales.probe 0 (Nat.zero_le _)).radius.le)).2
    rw [c.real,a.fixed _ hx pin,Chart.norm_embed] at room
    have arc := step_arc a.safe room
    have law := EndpointLeaf.propagate arc c.law c.K pin a.preserve
    obtain ⟨w,init,last,dw⟩ := arc
    have eq : z (s+t) = w t := by
      apply unique_cell (smooth_field (fun i => (m i:ℝ)) (step n T)) (z := fun u => z (s+u)) ht.1
      · intro u hu
        have d := dz (s+u) ⟨add_nonneg hs hu.1,(add_le_add_right hu.2 _).trans stop⟩
        simpa only [one_smul] using! d.scomp u ((hasDerivAt_id' u).const_add s)
      · exact fun u hu => (dw u (Icc_subset_Icc_right ht.2 hu)).2
      · simpa using init.symm
    rw [eq]
    refine ⟨(dw t ht).1,?_⟩
    rintro rfl
    rw [last,EndpointDisk.base,Record.A,Function.comp_apply,a.fixed _ hx pin]
    exact ⟨rfl,law⟩
  | succ j ih =>
    have split : (2:ℝ)^(j+1) = 2^j + 2^j := by ring
    rw [split] at ht ⊢
    have lt : j < n := hj
    have left := a.gates.inside j lt.le (a.gates.nest j lt hx)
    have pos : (0:ℝ) < 2^j := by positivity
    by_cases early : t ≤ 2^j
    · exact ⟨(ih lt.le s t hs ⟨ht.1,early⟩ stop left pin).1,by intro; linarith⟩
    obtain ⟨eq,law⟩ := (ih lt.le s (2^j) hs ⟨pos.le,le_rfl⟩ (by linarith) left pin).2 rfl
    have mid := a.gates.inside j lt.le (a.gates.mid j lt _ hx _ (a.blocks j lt.le _ left).1)
    rw [← eq] at mid
    have right := ih lt.le (s+2^j) (t-2^j) (by linarith)
      ⟨by linarith,by linarith [ht.2]⟩ (by linarith) mid law
    rw [show s+2^j+(t-2^j) = s+t by ring] at right
    rw [square,Function.comp_apply,← eq]
    exact ⟨right.1,fun _ => right.2 (by linarith)⟩

def input (m : Body → ℚ) (x : Z) : Input :=
  ⟨fun i => (m i:ℝ),pos x,BlockArc.vel x⟩

/-- Shared signed continuation for corrected blocks and for a bounded
solution of the lifted equation. Only the full prefix has a readout. -/
theorem of_bound {z out : Z} {B : ℝ} (positive : ∀ i, 0 < m i)
    (valid : EndpointDomain.valid z) (hb : 0 ≤ B)
    (prefixes : ∀ (y : ℝ → Z) (u : ℝ), u ∈ Icc (0:ℝ) (2^n) →
      (∀ t ∈ Icc 0 u, HasDerivAt y (vector m (step n T) (y t)) t) →
      y 0 = z → ‖y u‖ ≤ B ∧ (u = 2^n → y u = out)) :
    ∃ x v, Arc (input m z) x v T ∧ graph (x T) (v T) = out := by
  let b := input m z
  let rev := decide ((T:ℝ) < 0)
  let h := |(step n T:ℝ)|
  have nn : 0 ≤ h := abs_nonneg _
  have date : h * 2^n = |(T:ℝ)| := by
    unfold h step
    push_cast
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n),div_mul_cancel₀ _ (by positivity)]
  have sg : h * sign rev = (step n T:ℝ) := by
    unfold h step
    push_cast
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
    by_cases neg : (T:ℝ) < 0
    · simp [rev,sign,neg,abs_of_neg neg,neg_div]
    · simp [rev,sign,neg,abs_of_nonneg (le_of_not_gt neg)]
  have known {H : ℝ} (ht : H ∈ Icc 0 |(T:ℝ)|) {x v : Path 3}
      (f : Flight (BlockArc.launch b rev) x v H) :
      ‖trace rev x v H‖ ≤ B ∧ (H = |(T:ℝ)| → trace rev x v H = out) := by
    obtain ⟨u,hu,eq,full⟩ : ∃ u ∈ Icc (0:ℝ) (2^n), h*u = H ∧
        (H = |(T:ℝ)| → u = 2^n) := by
      by_cases e : H = |(T:ℝ)|
      · exact ⟨_,right_mem_Icc.mpr (by positivity),date.trans e.symm,fun _ => rfl⟩
      obtain ⟨u,hu,q⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2^n by positivity)
        (show ContinuousOn (fun t => h*t) _ from (continuous_const.mul continuous_id).continuousOn)
        (show H ∈ Icc (h*0) (h*2^n) by rwa [mul_zero,date])
      exact ⟨u,hu,q,fun r => (e r).elim⟩
    let y := fun t => trace rev x v (h*t)
    have init : y 0 = z := by
      rw [show y 0 = trace rev x v 0 by simp [y],trace_start f]
      exact valid.2
    have dy (t) (e : t ∈ Icc 0 u) : HasDerivAt y (vector m (step n T) (y t)) t := by
      have dt := trace_deriv f (t := h*t)
        ⟨mul_nonneg nn e.1,(mul_le_mul_of_nonneg_left e.2 nn).trans_eq eq⟩
      simpa only [y,mul_one,smul_smul,sg] using! dt.scomp t ((hasDerivAt_id' t).const_mul h)
    have res := prefixes y u hu dy init
    rw [show y u = trace rev x v H by simp [y,eq]] at res
    exact ⟨res.1,fun e => res.2 (full e)⟩
  have mass (i) : 0 < (BlockArc.launch b rev).m i := by
    have p : 0 < (m i:ℝ) := by exact_mod_cast positive i
    cases rev <;> exact p
  have apart (i j) (ne : i ≠ j) :
      0 < separation ((BlockArc.launch b rev).p i) ((BlockArc.launch b rev).p j) := by
    cases rev <;> exact valid.1 i j ne
  obtain ⟨x,v,f⟩ := continuation mass apart (abs_nonneg (T:ℝ)) rev
    hb (fun _ ht _ _ f => (known ht f).1)
  have out := (known (right_mem_Icc.mpr (abs_nonneg _)) f).2 rfl
  have arc := (arc_iff (abs_nonneg (T:ℝ))).mpr f
  by_cases neg : (T:ℝ) < 0
  · refine ⟨fun t => x (-t),fun t => -v (-t),?_,?_⟩
    · simpa [rev,BlockArc.launch,neg,Clip.flip,abs_of_neg neg,b] using arc.reverse
    · simpa [trace,rev,sign,neg,abs_of_neg neg] using out
  · exact ⟨x,v,by simpa [rev,BlockArc.launch,neg,abs_of_nonneg (le_of_not_gt neg),b] using arc,
      by simpa [trace,rev,sign,neg,abs_of_nonneg (le_of_not_gt neg)] using out⟩

theorem Pass.flight (a : Pass c m T) {z : Z} (hz : z ∈ c.outer n)
    (valid : EndpointDomain.valid z) (pin : eval z c.law = 0) :
    ∃ x v, Arc (input m z) x v T ∧ graph (x T) (v T) = block (c.A m T) n z := by
  apply of_bound (n := n) a.mass valid (zero_le_one.trans a.safe.1)
  intro y u hu dy init
  have res := a.prefix dy n le_rfl 0 u le_rfl hu (by simp) (init.symm ▸ hz) (by rwa [init])
  rw [zero_add,init] at res
  exact ⟨res.1,fun e => (res.2 e).1⟩

end ThreeBody.EndpointFlight
