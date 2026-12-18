module
public import ThreeBody.BlockTaylor
public import ThreeBody.BlockCompose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. The launch-only state program. A word chooses a cell;
the empty suffix always takes the rightmost remaining cell. `none`
selects the state at its right end, `some j` its j-th Taylor coefficient.
The control path uses only the cached rightmost endpoint. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockCheck MvPolynomial

structure Setup where
  n : ℕ
  u : ℕ
  depth : ℕ
  box : ℕ
  d : ℕ
  A : ℕ
  l : ℕ
  B : ℕ

namespace Setup
variable (c : Setup)
abbrev D := 16*c.u
abbrev deg := degree c.d c.l
abbrev logHeight := height c.d c.A c.l c.B
abbrev b := width c.deg
abbrev a := c.logHeight + 6*(2*c.u)
abbrev Slot := Option (Fin (c.D+1))
abbrev Key := List Bool × c.Slot × Coord
abbrev Label := c.Key → ℚ

def step (q : Query) := q.σ / 2^c.depth

def ticks (r : ℕ) : ℕ → List Bool → ℕ
  | 0,_ => r
  | k+1,w => (if w.headD true then 2^k else 0) + ticks r k w.tail

def extra (s : c.Slot) : ℕ := if s.isSome then 0 else 1

theorem length_le (k : ℕ) (w : List Bool) (s : c.Slot) :
    ticks (c.extra s) k w ≤ 2^k := by
  induction k generalizing w with
  | zero => cases s <;> simp [ticks,extra]
  | succ k ih =>
    rw [ticks,pow_succ]
    have := ih w.tail
    split <;> omega

theorem last (k : ℕ) : ticks 1 k [] = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ticks,ih,pow_succ,mul_two]

def cache (f : c.Label) : c.Label :=
  let v := BlockTrain.Net.tabulate fun j => f ([],none,j)
  fun i => if i.1.isEmpty && i.2.1.isNone then v i.2.2 else f i

theorem cache_eq (f : c.Label) : c.cache f = f := by
  funext ⟨w,r,i⟩
  cases w <;> cases r <;> simp [cache,BlockTrain.Net.tabulate_eq]

def leaf (q : Query) (x : Start) : c.Label :=
  let t := Cell.table q.m (c.step q) x c.D
  let endpt := BlockTrain.Net.tabulate fun i =>
    chop c.D (∑ k ∈ Finset.range (c.D+1), t k i)
  fun key => match key.2.1 with
    | none => endpt key.2.2
    | some j => chop c.D (t j.val key.2.2)

def join (l r : c.Label) : c.Label :=
  fun i => (if i.1.headD true then r else l) (i.1.tail,i.2)

/-- Keep failed attempts from iterating a high-degree Taylor map on
unbounded inputs. On the successful branch every visited start fits. -/
def clip (x : Start) : Start := BlockTrain.Net.tabulate fun i =>
  max (-(2^c.box)) (min (2^c.box) (x i))

theorem clip_bound (x : Start) (i : Coord) : |c.clip x i| ≤ 2^c.box := by
  rw [clip,BlockTrain.Net.tabulate_eq]
  exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_nonpos.mpr (by positivity) |>.trans
    (by positivity)) (min_le_left _ _)⟩

theorem clip_eq {x : Start} (h : ∀ i, |lift x i| ≤ 2^c.box) : c.clip x = x := by
  rw [clip,BlockTrain.Net.tabulate_eq]
  funext i
  have hi : |x i| ≤ 2^c.box := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [lift] using h i
  rw [min_eq_right (abs_le.mp hi).2,max_eq_right (abs_le.mp hi).1]

def program (q : Query) : Plan c.b c.Label where
  bits := c.D
  features := fun x => features c.box c.deg (c.clip x)
  zero := fun _ => 0
  leaf := fun x => c.leaf q (c.clip x)
  finish := fun l i => l ([],none,i)
  join := c.join
  hit := fun x s => c.cache (interpolate c.D (fun i => i.2.1.isNone) x s)

def build (q : Query) (x : Start) := (c.program q).learn c.a c.n x

theorem calls (q : Query) (x : Start) :
    (c.build q x).calls ≤ 1 + 2*(c.n*(c.b*c.b + c.a*c.b)) :=
  (c.program q).call_bound _ _ _

noncomputable section

/-- Mathematical data only. `localPoly j i` is the j-th cell
coefficient at coordinate i as a polynomial in the unscaled start. -/
structure Data where
  mesh : ℕ → Z
  flow : ℕ → Z → Z
  localPoly : Fin (c.D+1) → Coord → Polynomial21
  J : ℝ
  M : ℝ
  H : ℝ
  g : ℕ

namespace Data
variable {c} (F : c.Data)

def observe (s : c.Slot) (y : Z) : Z :=
  match s with
  | none => y
  | some j => fun i => eval y (F.localPoly j i)

def label (k : ℕ) (x : Z) (key : c.Key) : ℝ :=
  F.observe key.2.1 (F.flow (ticks (c.extra key.2.1) k key.1) x) key.2.2

def zone (i : ℕ) (x : Z) := ‖x - F.mesh i‖ ≤ (F.J + 1) * ulp (4*c.u)
def tube (i : ℕ) (x : Z) := ‖x - F.mesh i‖ ≤ ulp (4*c.u)
def factor := 1 + 2*F.J*F.J

/-- The flow and Taylor assumptions are uniform on the mesh tubes.
No mention of a trace, computed approximation or certificate. -/
structure Analytic (q : Query) : Prop where
  initial : F.mesh 0 = graph q.input.p q.input.v
  promise : Promise F.mesh F.flow c.n (4*c.u) c.box c.d c.A
  box : ∀ i ≤ 2^c.n, ∀ x, F.tube i x → ∀ j, |x j| ≤ 2^c.box
  origin : ∀ x, F.flow 0 x = x
  along : ∀ i k, i+k ≤ 2^c.n → F.flow k (F.mesh i) = F.mesh (i+k)
  semi : ∀ i k t, i+k+t ≤ 2^c.n → ∀ x, F.tube i x →
    F.flow (k+t) x = F.flow t (F.flow k x)
  lip : ∀ i k, i+k ≤ 2^c.n → ∀ x y, F.zone i x → F.zone i y →
    ‖F.flow k x - F.flow k y‖ ≤ F.J * ‖x-y‖
  polys : ∀ j i, Budget c.l c.B (F.localPoly j i)
  cell : ∀ i < 2^c.n, ∀ x, F.tube i x → ∃ z : Cell.Field,
    Cell.Expansion q.m (c.step q) x (F.flow 1 x) F.H z ∧
    ∀ j l, PowerSeries.coeff j.val (z l) = eval x (F.localPoly j l)
  observe_lip : ∀ i ≤ 2^c.n, ∀ s x y, F.zone i x → F.zone i y →
    ‖F.observe s x - F.observe s y‖ ≤ F.J * ‖x-y‖
  compact : ∀ i ≤ 2^c.n, ∀ s x, F.zone i x → ∀ j, |F.observe s x j| + 1 ≤ F.M

structure Bounds (q : Query) : Prop extends F.Analytic q where
  slack : Slack c.b c.n c.u F.g F.J F.factor F.M
  padding : F.g ≤ c.u
  tail : ulp c.D + F.H * ulp c.D ≤ ulp (6*(2*c.u))

variable {F} {q : Query} (h : F.Bounds q)
include h

theorem enlarged {i : ℕ} {x : Z} (hx : F.tube i x) : F.zone i x := by
  exact hx.trans (le_mul_of_one_le_left (ulp_pos _).le (le_add_of_nonneg_left h.slack.growth))

theorem moves {i k : ℕ} {x : Z} (hk : i+k ≤ 2^c.n) (hx : F.tube i x) :
    ‖F.flow k x - F.mesh (i+k)‖ ≤ F.J * ‖x - F.mesh i‖ := by
  rw [← h.along i k hk]
  exact h.lip _ _ hk _ _ (enlarged h hx) (enlarged h (by
    rw [tube,sub_self,norm_zero]; exact (ulp_pos _).le))

theorem reaches {i k : ℕ} {x : Z} (hk : i+k ≤ 2^c.n) (hx : F.tube i x)
    {y : Z} (hy : ‖y - F.flow k x‖ ≤ ulp (4*c.u)) : F.zone (i+k) y := by
  rw [zone,add_mul,one_mul,add_comm (F.J * _)]
  have tri := dist_triangle y (F.flow k x) (F.mesh (i+k))
  simp only [dist_eq_norm] at tri
  exact tri.trans (add_le_add hy
    ((moves h hk hx).trans (mul_le_mul_of_nonneg_left hx h.slack.growth)))

theorem at_mesh {i k : ℕ} {x : Z} (hk : i+k ≤ 2^c.n) (hx : F.tube i x) :
    F.zone (i+k) (F.flow k x) :=
  reaches h hk hx (by rw [sub_self,norm_zero]; exact (ulp_pos _).le)

theorem enlargedSlack : Slack c.b c.n (2*c.u) F.g F.J F.factor F.M :=
  {h.slack with spare := h.slack.spare.trans (by omega)}

theorem loss : F.J * ulp (4*(4*c.u)) ≤ ulp (6*(2*c.u)) := by
  have bound := h.padding
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith [h.slack.starts] : F.J ≤ 2^F.g)
    (ulp_pos _).le) ?_
  unfold ulp
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem common (k : ℕ) (key : c.Key) :
    ∃ P : Polynomial21, Budget c.deg c.logHeight P ∧
      ∀ i, i+2^k ≤ 2^c.n → ∀ x, F.tube i x →
        |eval (scaled c.box x) P - F.label k x key| ≤ ulp (6*(2*c.u)) := by
  by_cases hk : 2^k ≤ 2^c.n
  · rcases key with ⟨w,s,j⟩
    let r := ticks (c.extra s) k w
    have hr : r ≤ 2^k := c.length_le k w s
    obtain ⟨P,bd,fit⟩ := h.promise r (hr.trans hk)
    let Q : Polynomial21 := match s with
      | none => P j
      | some t => bind₁ P (F.localPoly t j)
    refine ⟨Q,?_,fun i hi x hx => ?_⟩
    · cases s with
      | none => exact (bd j).mono (Nat.le_add_right ..) (by unfold logHeight height; omega)
      | some t => exact (h.polys t j).compose bd
    · have hi' : i+r ≤ 2^c.n := by omega
      let y : Z := fun v => eval (scaled c.box x) (P v)
      have hy : ‖y - F.flow r x‖ ≤ ulp (4*(4*c.u)) := fit i hi' x hx
      have mem := reaches h hi' hx (hy.trans (ulp_anti (by omega)))
      have bd' := h.observe_lip _ hi' s _ _ mem (at_mesh h hi' hx)
      have eq : eval (scaled c.box x) Q = F.observe s y j := by
        unfold Q
        split
        · rfl
        · rename_i t he
          rw [← aeval_eq_eval,aeval_bind₁]
          simp only [aeval_eq_eval]
          rfl
      rw [eq,← Real.norm_eq_abs]
      have hj : ‖(F.observe s y - F.observe s (F.flow r x)) j‖ ≤
          ‖F.observe s y - F.observe s (F.flow r x)‖ := norm_le_pi_norm _ _
      exact hj.trans (bd'.trans ((mul_le_mul_of_nonneg_left hy h.slack.growth).trans (loss h)))
  · refine ⟨0,⟨by simp,fun e => by simp⟩,fun i hi => ?_⟩
    omega

end Data
end
end Setup
end ThreeBody.BlockLearn
