module

public import ThreeBody.ChainResidual
public import ThreeBody.SpatialCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Chain invariant and physical-time readout. The file reader streams
singleton walks; the same invariant holds for any finite prefix. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Cert.Chain
open Escape Escape.Power Escape.Cells Set

variable {c : Config} {n dest : Node} {b : Step}

def Covers (c : Config) (n : Node) :=
  0 ≤ n.tick ∧ Enclosed c.data.input c.d ((n.tick:ℝ)/40)
    (fun i k => n.y i k/(c.Q:ℝ)) (fun i k => n.v i k/(c.Q:ℝ))

theorem Good.start (h : Good c) : Covers c c.start := by
  refine ⟨le_rfl,?_⟩
  simp [Config.start,Enclosed,U,Data.input,Config.Q,mul_div_mul_left _ _ h.gp.ne']

theorem Step.Valid.advance (h : b.Valid c n) (hn : Covers c n) :
    Covers c (b.next n) := by
  have a := h.span
  have t : 0 ≤ (n.tick:ℝ) := by exact_mod_cast hn.1
  have time (s : ℝ) (hs : s ∈ UnitI) : 0 ≤ b.T n s := by
    have := hs.1
    unfold T
    positivity
  have init : Enclosed c.data.input c.d (b.T n 0) (b.Y c 0) (b.V c 0) := by
    have y (i k : Body) := (h.init i k).1
    have v (i k : Body) := (h.init i k).2
    simpa only [Enclosed,T,mul_zero,add_zero,Y,V,val_zero,y,v] using hn.2
  have dt : ∀ s, HasDerivAt (b.T n) (b.span/40) s := fun _ => line_deriv _ _ _
  have last := propagate (Data.admits h.admission) h.pos (by positivity) dt time
    (b.Y c) (b.V c) (b.G c n) (b.F c n) init
    (fun s hs i k => (h.deriv (time s hs) i k).1)
    (fun s hs i k => (h.deriv (time s hs) i k).2) (fun _ => h.near)
    (fun _ => h.velocity) (fun _ => h.acceleration)
  have span : 0 < b.span := by exact_mod_cast a
  refine ⟨add_nonneg hn.1 span.le,?_⟩
  simpa only [Enclosed,next,T,Y,V,val_one,mul_one,Int.cast_add,add_div] using last

theorem Covers.walk {steps : List Step} (hc : Good c) (hn : Covers c n)
    (ok : walk c n steps = some dest) : Covers c dest := by
  induction steps generalizing n with
  | nil => simp only [Chain.walk,Option.some.injEq] at ok; exact ok ▸ hn
  | cons b bs ih =>
    rw [Chain.walk] at ok
    split at ok
    · rename_i test
      exact ih ((b.checked hc test).advance hn) ok
    · contradiction

variable {t bits : ℕ} {a : Answer}

def Node.coord (n : Node) (c : Config) (t : ℕ) : Grid ℚ :=
  fun i k => (argument t:ℚ)*n.y i k/c.Q

theorem Covers.readout (hn : Covers c n) (tick : n.tick = 40*(t:ℤ)) (i k : Body) :
    |c.data.input.position t i k-(n.coord c t i k:ℝ)| ≤ c.d*t := by
  have u := hn.2.1 i k
  have eq : (n.tick:ℝ)/40 = t := by rw [tick]; push_cast; ring
  rw [eq] at u
  simp only [Node.coord,Rat.cast_div,Rat.cast_mul,Rat.cast_intCast,Rat.cast_natCast,arg,mul_div_assoc]
  exact u

theorem verify {steps : List Step} (ok : c.ok) (chain : walk c c.start steps = some n)
    (out : n.query c t bits = some a) :
    let b := c.data.input
    (∃ x v, Solves b.m (Ici 0) x v ∧ x 0 = b.p ∧ v 0 = b.v) ∧
    (∀ x v, Solves b.m (Icc 0 t) x v → x 0 = b.p → v 0 = b.v →
      separation (x t 0) (x t 1) ∈ Icc (↑(a.mid-a.rad:ℚ)) (↑(a.mid+a.rad:ℚ))) ∧
    (↑(a.mid+a.rad:ℚ):ℝ) - ↑(a.mid-a.rad:ℚ) ≤ (2^bits:ℝ)⁻¹ := by
  have h := c.good ok
  have ha := Data.admits h.admission
  have hn := Covers.walk h h.start chain
  refine ⟨⟨_,_,ha.solves,Input.position_zero _,Input.velocity_zero _⟩,?_⟩
  unfold Node.query at out
  dsimp only at out
  split at out
  · rename_i test
    obtain ⟨tick,y,lo,hi,width⟩ := test
    have d := change_bound _ _ 0 1 (mul_nonneg h.pos (Nat.cast_nonneg t)) (hn.readout tick)
    have e := (abs_sub_le _ _ _).trans (add_le_add d
      (Plan.sqrt_check (z:=n.coord c t) (i:=0) (j:=1) h.denom y lo hi))
    rw [← Option.some.inj out]
    constructor
    · intro x v s hx hv
      rw [pair_unique s ha.solves (by positivity) (by simpa) (by simpa) 0 1]
      simp only [mem_Icc]
      unfold Config.d Data.R at e
      push_cast at e ⊢
      exact ⟨by linarith [abs_le.mp e],by linarith [abs_le.mp e]⟩
    · have W := Rat.cast_le (K:=ℝ) |>.mpr width
      dsimp only
      push_cast at W ⊢
      rw [← one_div,le_div_iff₀ (by positivity)]
      linarith
  · contradiction

end ThreeBody.Spatial.Cert.Chain

namespace ThreeBody.Spatial.Cert
open Escape.Power Set

/-- Common output contract for either spatial checker. The producer of
the two dyadic numerators need not implement any particular rounding rule. -/
theorem dyadic {a : Answer} {x : ℝ} {p : ℕ} {l r : ℤ}
    (inside : x ∈ Icc (↑(a.mid-a.rad:ℚ)) (↑(a.mid+a.rad:ℚ)))
    (lo : (l:ℚ)/2^(p+4) ≤ a.mid-a.rad) (hi : a.mid+a.rad ≤ (r:ℚ)/2^(p+4))
    (width : r-l ≤ 16) :
    x ∈ Icc ((l:ℝ)/2^(p+4)) ((r:ℝ)/2^(p+4)) ∧
      (r:ℝ)/2^(p+4) - (l:ℝ)/2^(p+4) ≤ (2^p:ℝ)⁻¹ := by
  constructor
  · have a := Rat.cast_le (K:=ℝ) |>.mpr lo
    have b := Rat.cast_le (K:=ℝ) |>.mpr hi
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat] at a b
    exact ⟨a.trans inside.1,inside.2.trans b⟩
  · have w : (r:ℝ)-l ≤ 16 := by exact_mod_cast width
    rw [← sub_div,pow_add,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right w (by positivity : (0:ℝ) ≤ 2^p)]

end ThreeBody.Spatial.Cert
