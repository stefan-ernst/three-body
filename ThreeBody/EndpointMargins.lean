module

public import ThreeBody.EndpointSelect
public import ThreeBody.EndpointTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-108. Numeric data and proof-only geometry for R20a §§2–4.
The feature and patch lists are public. The approximants, separators,
gain, true maps and neighbourhoods are not used to build the record. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck EndpointForms PredictionTarget
open BlockLearn (ulp ulp_pos)

def Height {b : ℕ} (P : Functional b) (H : ℕ) :=
  ∀ i, |P (Pi.single i 1)| ≤ 2^H

theorem Height.dummy {b H : ℕ} {P : Functional b} (h : Height P H) (s : ℕ)
    {α : Type} (z : α) (i : Fin b) :
    |P (BlockLearn.realRow ((BlockLearn.Table.initial (H+s) z).rows i))| ≤ ulp s := by
  have eq : BlockLearn.realRow ((BlockLearn.Table.initial (b := b) (H+s) z).rows i) =
      ((2:ℝ)^(H+s))⁻¹ • (Pi.single i (1:ℝ)) := by
    funext k
    by_cases e : k = i <;> simp [BlockLearn.realRow,BlockLearn.Table.initial,e,Ne.symm]
  rw [eq,map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity),inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (h i) (by positivity)).trans_eq (BlockLearn.dummy_scale H s)

theorem Height.change {b H : ℕ} {P : Functional b} (h : Height P H) {f : Features b}
    {u : Tile} (good : f.RegularOn u) {x y} (hx : u.contains x) (hy : u.contains y)
    {s : ℕ} (close : dist x y ≤ ulp s) (small : b * ((f.J:ℝ) * ulp s * 2^H) ≤ 1) :
    |P (f.φ x) - P (f.φ y)| ≤ 1 := by
  have expand (v : Fin b → ℝ) : P v = ∑ i, v i * P (Pi.single i 1) := by
    conv => lhs; rw [← Finset.univ_sum_single v,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show Pi.single i (v i) = v i • (Pi.single i (1:ℝ)) by
      funext j; by_cases e : j = i <;> simp [e],map_smul,smul_eq_mul]
  rw [expand,expand,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans _ small
  have j : 0 ≤ (f.J:ℝ) := by exact_mod_cast f.nonneg
  apply (Finset.sum_le_sum (g := fun _ => (f.J:ℝ)*ulp s*2^H) ?_).trans
  · simp
  intro i _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul ((good.lip x hx y hy i).trans (mul_le_mul_of_nonneg_left close j))
    (h i) (abs_nonneg _) (mul_nonneg j (ulp_pos s).le)

structure Grid (b c n : ℕ) where
  m : ℕ
  R : ℚ
  B : ℕ
  order : ℕ
  radius : ℕ → ℚ
  bits : ℕ
  F : ℕ
  H : ℕ
  tile : Fin (n+1) → Tile
  maps : Features b
  guards : Features c

namespace Grid
variable {b c n : ℕ} (g : Grid b c n)

def r (j : ℕ) : ℝ := g.radius j
def h (q : Query) := q.T / 2^g.m
def τ := ulp g.bits
def growth (b : ℕ) (L : ℝ) := 32 * ((b:ℝ)+1) * (L+1)
def error (L : ℝ) (j : ℕ) := (growth b L)^j * g.τ

def guardBits := Nat.size ⌈(c:ℚ) * g.guards.J * 2^g.H⌉₊

theorem fine : c * ((g.guards.J:ℝ) * ulp g.guardBits * 2^g.H) ≤ 1 := by
  let v : ℚ := c * g.guards.J * 2^g.H
  have a : v ≤ (2:ℚ)^g.guardBits :=
    (Nat.le_ceil v).trans (by exact_mod_cast (Nat.lt_size_self ⌈v⌉₊).le)
  have e : (c:ℝ) * g.guards.J * 2^g.H ≤ (2:ℝ)^g.guardBits := by
    simpa [v] using (Rat.cast_le (K := ℝ)).mpr a
  unfold ulp
  field_simp
  linarith

def index (x : Answer) :=
  ((List.finRange (n+1)).find? fun i =>
    incident x ⟨(g.tile i).guard,fun _ => 0⟩).getD 0

theorem indexed (x : Answer) (cover : ∃ i, (g.tile i).contains (EndpointForms.cast x)) :
    (g.tile (g.index x)).contains (EndpointForms.cast x) := by
  let f (i) := incident x ⟨(g.tile i).guard,fun _ => 0⟩
  have iff (i) : f i = true ↔ (g.tile i).contains (EndpointForms.cast x) := by
    have eq (p : Poly) : (MvPolynomial.eval x p : ℝ) = value p (EndpointForms.cast x) :=
      (MvPolynomial.eval₂_comp (algebraMap ℚ ℝ) x p).trans (MvPolynomial.eval₂_eq_eval_map ..)
    rw [← Tile.applies_iff]
    simp [f,incident,applies,← eq]
  change (g.tile (((List.finRange _).find? f).getD 0)).contains _
  cases e : (List.finRange (n+1)).find? f with
  | none =>
    obtain ⟨i,hi⟩ := cover
    exact (List.find?_eq_none.mp e i (by simp) ((iff i).mpr hi)).elim
  | some i => exact (iff i).mp (List.find?_some e)

def learner (q : Query) : Learner b (n+1) where
  a := g.F+g.bits
  bits := g.bits
  index := g.index
  features := g.maps.row
  leaf := Taylor.leaf q.m (g.h q) g.B g.bits

def active (test : Test) (V : Source) :=
  (List.finRange (n+1)).filter fun i => test V none (g.tile i)

theorem active_iff {test : Test} (ok : Exact test) (V : Source) (i : Fin (n+1)) :
    i ∈ g.active test V ↔ ∃ x ∈ V.points, (g.tile i).contains x := by
  simp [active,ok V none,Source.wanted]

def recipe (test : Test) : Recipe b c where
  m := g.m
  R := g.R
  order := g.order
  radius := g.radius
  maps _ D := (g.active test (.mask D)).map fun i =>
    g.maps.patch test (.mask D) (g.tile i) g.bits (g.F+g.bits)
  guards _ D ps s := (g.active test (.band D ps s)).map fun i =>
    g.guards.patch test (.band D ps s) (g.tile i) g.guardBits g.H
  label _ _ := 0 -- replaced by the recursive learner before construction

def record (test : Test) (q : Query) (D : Mask) :=
  ((g.recipe test).trained (g.learner q)).trial.build q D

def enlarged (C : Carriers) (A : Maps) (j : ℕ) :=
  C (j+1) ∪ {y | ∃ x ∈ C (j+1), dist y (A j x) ≤ 3*g.r j}

def model (A : Maps) (W : Carriers) (L : ℝ)
    (P : ℕ → Fin (n+1) → Physical → Functional b) : Learner.Model b (n+1) where
  m := g.m
  A := A
  W := W
  F j := P (j+1)
  E := g.error L
  τ := g.τ
  L := L

/-- R20a §2 in a finite feature basis. The geometric maps need only
agree with the signed cell and compose on their stated neighbourhoods. -/
structure Promise (q : Query) (C W : Carriers) (A : Maps) (L : ℝ) : Prop where
  mass : ∀ i, 0 < q.m i
  apart : ∀ i j, i ≠ j → 0 < q.square i j
  small : BlockLearn.Cell.Safe q.m (g.h q) g.R
  size : (g.R:ℝ) ≤ 2^g.B
  room : ∀ x ∈ W 0, Regular (inflate x) ∧ ‖inflate x‖+1 ≤ (g.R:ℝ)
  cell : ∀ x ∈ W 0, A 0 x = view (realStep q.m (g.h q) (inflate x))
  flow : ∀ j < g.m, ∀ x ∈ W (j+1), A (j+1) x = A j (A j x)
  nest : ∀ j < g.m, W (j+1) ⊆ W j
  collar : ∀ j ≤ g.m, ∀ x ∈ C j, ∀ y, dist y x ≤ g.r 0 → y ∈ W j
  middle : ∀ j < g.m, ∀ x ∈ W (j+1), ∀ y, dist y (A j x) ≤ g.r 0 → y ∈ W j
  one : 1 ≤ L
  gain : ∀ j < g.m, ∀ x ∈ W j, ∀ y ∈ W j, dist x y ≤ 4*g.r g.m →
    dist (A j x) (A j y) ≤ L * dist x y
  scale : ∀ j < g.m, 8*L*g.r j ≤ g.r (j+1)
  tail : (g.R:ℝ) * (1/2^g.order) ≤ g.r 0 / 8
  final : g.r g.m ≤ 1/(100*2^q.p)
  reserve : 1000*((b:ℝ)+1)*(L+1)*g.error L g.m ≤ g.r 0
  mapBox : ∀ i, g.maps.RegularOn (g.tile i)
  guardBox : ∀ i, g.guards.RegularOn (g.tile i)
  cover : ∀ j ≤ g.m, ∀ x ∈ W j, ∃ i, (g.tile i).contains x
  coverOuter : ∀ j < g.m, ∀ x ∈ g.enlarged C A j, ∃ i, (g.tile i).contains x
  width : ∀ j ≤ g.m, ∀ i k, ∃ P : Functional b, Height P g.F ∧
    ∀ x ∈ W j, (g.tile i).contains x → |P (g.maps.φ x) - A j x k| ≤ g.τ
  separator : ∀ j < g.m, ∀ i, (∃ y ∈ g.enlarged C A j, (g.tile i).contains y) →
    ∀ x ∉ C j, (g.tile i).contains x → ∃ P : Functional c, Height P g.H ∧
      (∀ y ∈ g.enlarged C A j, (g.tile i).contains y → |P (g.guards.φ y)| ≤ 1) ∧
      6*c+1 < |P (g.guards.φ x)|

variable {g} {q : Query} {C W : Carriers} {A : Maps} {L : ℝ}

namespace Promise
variable (h : g.Promise q C W A L)
include h

theorem bounds {j : ℕ} (hj : j ≤ g.m) :
    0 < g.τ ∧ g.τ ≤ g.error L j ∧ g.error L j ≤ g.r 0 ∧
      b * (3 * (g.error L j + g.τ)) + g.τ ≤ g.r 0 / 8 := by
  have le : 1 ≤ growth b L := by
    unfold growth
    nlinarith [h.one,mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sub_nonneg.mpr h.one)]
  have pos : 0 < g.τ := ulp_pos _
  have low : g.τ ≤ g.error L j := le_mul_of_one_le_left pos.le (one_le_pow₀ le)
  have up : g.error L j ≤ g.error L g.m :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ le hj) pos.le
  have hn : 0 ≤ (b:ℝ) := by positivity
  have ep := pos.le.trans low
  have a : 1000*((b:ℝ)+1)*g.error L j ≤ g.r 0 := by
    refine le_trans ?_ h.reserve
    apply mul_le_mul _ up ep (by have := h.one; positivity)
    exact le_mul_of_one_le_right (by positivity) (by linarith [h.one])
  refine ⟨pos,low,?_,?_⟩ <;>
    linarith [mul_le_mul_of_nonneg_left low hn,mul_nonneg hn ep]

theorem pos : 0 ≤ g.r 0 := by
  obtain ⟨p,l,u,_⟩ := h.bounds (Nat.zero_le _)
  exact p.le.trans (l.trans u)

theorem within {j : ℕ} (hj : j ≤ g.m) : C j ⊆ W j :=
  fun x hx => h.collar j hj x hx x (by simpa using h.pos)

theorem margins (test : Test) :
    Margins q (((g.recipe test).trained (g.learner q)).trial) C A L := by
  refine ⟨h.mass,h.apart,h.small,?_,?_,?_,h.one,?_,h.pos,h.scale,h.tail,h.final⟩
  · intro x vx hx
    have room := (h.room _ (h.within (Nat.zero_le _) hx)).2
    rwa [inflate_view,vx.2] at room
  · intro x vx hx
    change dist (A 0 (view x)) (view (realStep q.m (g.h q) x)) ≤ g.r 0 / 8
    rw [h.cell _ (h.within (Nat.zero_le _) hx),inflate_view,vx.2,dist_self]
    exact div_nonneg h.pos (by norm_num)
  · exact fun j hj x hx => h.flow j hj x (h.within hj hx)
  · intro j hj x hx y hy d
    exact h.gain j hj y (h.within (Nat.le_of_lt hj) hy) _
      (h.middle j hj x (h.within hj hx) _ (by simpa using h.pos)) d

theorem hit (j : ℕ) (hj : j < g.m) :
    (1+L)*g.error L j ≤ g.error L (j+1) ∧
    g.τ + (b * (2 * ((1+L)*g.error L j + g.τ)) + g.τ) ≤ g.error L (j+1) := by
  obtain ⟨pos,lo,_⟩ := h.bounds hj.le
  have e := pos.le.trans lo
  have bn : 0 ≤ (b:ℝ) := by positivity
  have next : g.error L (j+1) = 32*((b:ℝ)+1)*(L+1)*g.error L j := by
    simp only [error,growth,pow_succ']
    ring
  rw [next]
  constructor <;> linarith [mul_le_mul_of_nonneg_left lo bn,mul_nonneg bn e,
    mul_le_mul_of_nonneg_right h.one e,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.one e) bn]

end Promise
end Grid
end ThreeBody.EndpointDiscovery
