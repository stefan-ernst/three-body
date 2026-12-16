module

public import ThreeBody.PowerLogJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite syntax for time rows. `Good F d n` checks every coefficient
and exponent, even before equal monomials have been collected. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling Escape.Coupling.Deform Set Finset

inductive Poly where
  | term (j k : ℕ)
  | add (x y : Poly)
  | scale (c : ℂ) (x : Poly)

namespace Poly

def eval : Poly → ℝ → ℂ
  | term j k => atom j k
  | add x y => fun t => x.eval t + y.eval t
  | scale c x => fun t => c * x.eval t

def Good (F : Subfield ℂ) (d n : ℕ) : Poly → Prop
  | term j k => j ≤ n ∧ (k+d ≤ j ∨ (j = 0 ∧ k = 0))
  | add x y => Good F d n x ∧ Good F d n y
  | scale c x => c ∈ F ∧ Good F d n x

structure Rep (F : Subfield ℂ) (d n : ℕ) (p : Poly) (f : ℝ → ℂ) : Prop where
  good : p.Good F d n
  eq : ∀ t ≥ 0, p.eval t = f t

def C (c : ℂ) := scale c (term 0 0)
def sub (x y : Poly) := add x (scale (-1) y)
def shift (i l : ℕ) : Poly → Poly
  | term j k => term (i+j) (l+k)
  | add x y => add (x.shift i l) (y.shift i l)
  | scale c x => scale c (x.shift i l)

def mul : Poly → Poly → Poly
  | term i l, y => y.shift i l
  | add x z, y => add (x.mul y) (z.mul y)
  | scale c x, y => scale c (x.mul y)

def total (f : ℕ → Poly) : ℕ → Poly
  | 0 => C 0
  | n+1 => add (total f n) (f n)

-- Primitive of S^k / U^(j+2), including its lower endpoint.
def lower (j : ℕ) : ℕ → Poly
  | 0 => scale (5*(j+1:ℂ))⁻¹ ((C 1).sub (term (j+1) 0))
  | k+1 => scale (5*(j+1:ℂ))⁻¹
      ((scale (5*↑(k+1:ℕ)) (lower j k)).sub (term (j+1) (k+1)))

def kick : Poly → Poly
  | term j k => lower j k
  | add x y => add x.kick y.kick
  | scale c x => scale c x.kick

def drift : Poly → Poly
  | term 0 _ => scale (1/5) ((C 1).sub (term 1 0))
  | term 1 _ => scale (1/5) (term 1 1)
  | term (j+2) k => (lower j k).shift 1 0
  | add x y => add x.drift y.drift
  | scale c x => scale c x.drift

variable {F : Subfield ℂ} {d n m : ℕ} {x y : Poly} {f g : ℝ → ℂ}

theorem cont (x : Poly) : ContinuousOn x.eval ray := by
  induction x with
  | term => exact Rows.ac _ _
  | add _ _ a b => exact a.add b
  | scale _ _ a => exact continuousOn_const.mul a

theorem Rep.congr (a : Rep F d n x f) (e : ∀ t ≥ 0, f t = g t) : Rep F d n x g :=
  ⟨a.good,fun t ht => (a.eq t ht).trans (e t ht)⟩

theorem Rep.const (c : ℂ) (hc : c ∈ F) : Rep F d n (C c) (fun _ => c) :=
  ⟨⟨hc,Nat.zero_le _,Or.inr ⟨rfl,rfl⟩⟩,fun _ _ => by simp [C,eval,atom]⟩

theorem Rep.add (a : Rep F d n x f) (b : Rep F d n y g) :
    Rep F d n (x.add y) (fun t => f t + g t) :=
  ⟨⟨a.good,b.good⟩,fun t ht => by simp only [eval,a.eq t ht,b.eq t ht]⟩

theorem Rep.scale (a : Rep F d n x f) (c : ℂ) (hc : c ∈ F) :
    Rep F d n (x.scale c) (fun t => c*f t) :=
  ⟨⟨hc,a.good⟩,fun t ht => by simp only [eval,a.eq t ht]⟩

theorem Rep.sub (a : Rep F d n x f) (b : Rep F d n y g) :
    Rep F d n (x.sub y) (fun t => f t - g t) :=
  (a.add (b.scale (-1) (by simp))).congr fun _ _ => by ring

theorem Rep.total {p : ℕ → Poly} {u : ℕ → ℝ → ℂ} (l : ℕ)
    (h : ∀ i < l, Rep F d n (p i) (u i)) :
    Rep F d n (Poly.total p l) (fun t => ∑ i ∈ range l, u i t) := by
  induction l with
  | zero => simpa [Poly.total] using (Rep.const (F:=F) (d:=d) (n:=n) 0 F.zero_mem)
  | succ l ih =>
    simp only [Poly.total,sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h l (by omega))

private theorem shifted (a : Good F 0 m y) {i l : ℕ} (hi : i ≤ n) (hl : l ≤ i) :
    Rep F 0 (n+m) (y.shift i l) (fun t => atom i l t * y.eval t) := by
  induction y with
  | term j k =>
    simp only [Good] at a
    refine ⟨by simp only [shift,Good]; omega,fun t _ => ?_⟩
    simp only [shift,eval,atom,pow_add,div_eq_mul_inv,mul_inv]; ring
  | add x y b c => exact ((b a.1).add (c a.2)).congr fun _ _ => by rw [eval]; ring
  | scale c x b => exact ((b a.2).scale c a.1).congr fun _ _ => by rw [eval]; ring

private theorem product (a : Good F 0 n x) (b : Good F 0 m y) :
    Rep F 0 (n+m) (x.mul y) (fun t => x.eval t * y.eval t) := by
  induction x with
  | term j k =>
    simp only [Good] at a
    exact shifted b a.1 (by omega : k ≤ j)
  | add x y c e => exact ((c a.1).add (e a.2)).congr fun _ _ => by rw [eval]; ring
  | scale c x e => exact ((e a.2).scale c a.1).congr fun _ _ => by rw [eval]; ring

theorem Rep.mul (a : Rep F 0 n x f) (b : Rep F 0 m y g) {l : ℕ} (e : n+m = l) :
    Rep F 0 l (x.mul y) (fun t => f t * g t) := by
  subst l
  exact (product a.good b.good).congr fun t ht => by rw [a.eq t ht,b.eq t ht]

private theorem primitive (j k : ℕ) (hk : k+d ≤ j+1) (hj : j+1 ≤ n) :
    Rep F d n (lower j k) (prim (atom (j+2) k)) := by
  have hc : (5*(j+1:ℂ))⁻¹ ∈ F := F.inv_mem (F.mul_mem (by simp) (F.add_mem (by simp) F.one_mem))
  have r (l : ℕ) (hl : l+d ≤ j+1) : Rep F d n (term (j+1) l) (atom (j+1) l) :=
    ⟨⟨hj,.inl hl⟩,fun _ _ => rfl⟩
  induction k with
  | zero =>
    apply (((Rep.const 1 F.one_mem).sub (r 0 hk)).scale _ hc).congr
    intro t ht
    rw [Rows.reduce j 0 ht]
    simp [atom,U]
  | succ k ih =>
    apply ((((ih (by omega)).scale (5*↑(k+1:ℕ)) (F.mul_mem (by simp)
      (natCast_mem _ _))).sub (r _ hk)).scale _ hc).congr
    intro t ht
    rw [Rows.reduce j (k+1) ht]
    simp [atom,S]

private theorem impulse (a : Good F 0 n x) :
    Rep F 1 (n+1) x.kick (prim fun t => x.eval t / U t^2) := by
  have c (p : Poly) : ContinuousOn (fun t => p.eval t / U t^2) ray :=
    p.cont.div (by unfold U; fun_prop) (fun _ ht => pow_ne_zero 2 (nz ht))
  induction x with
  | term j k =>
    simp only [Good] at a
    apply (primitive (F:=F) (d:=1) (n:=n+1) j k (by omega) (by omega)).congr
    intro t _
    simp [prim,eval,atom,pow_add,div_div]
  | add x y b e =>
    apply ((b a.1).add (e a.2)).congr
    intro t ht
    simp only [prim,eval,add_div,intervalIntegral.integral_add
      (onArc (c x) le_rfl ht) (onArc (c y) le_rfl ht)]
  | scale c x b =>
    exact ((b a.2).scale c a.1).congr fun _ _ => by
      simp only [prim,eval,mul_div_assoc,intervalIntegral.integral_const_mul]

private theorem advance (a : Good F 1 n x) (hn : 1 ≤ n) :
    Rep F 0 n x.drift (fun t => prim x.eval t / U t) := by
  induction x with
  | term j k =>
    simp only [Good] at a
    match j with
    | 0 =>
      obtain rfl : k = 0 := by omega
      refine ⟨by simp [drift,sub,C,Good,hn],fun t ht => ?_⟩
      simp only [drift,sub,C,eval,atom,pow_zero,pow_one,div_one,prim,
        intervalIntegral.integral_const,sub_zero,Complex.real_smul,mul_one]
      have := nz ht
      field_simp
      unfold U; push_cast; ring
    | 1 =>
      obtain rfl : k = 0 := by omega
      exact ⟨by simp [drift,Good,hn],fun _ ht => Rows.resonance ht⟩
    | j+2 =>
      have r := primitive (F:=F) (d:=0) (n:=n-1) j k (by omega) (by omega)
      have b := shifted r.good (le_refl 1) (by decide : 0 ≤ 1)
      rw [show 1+(n-1) = n by omega] at b
      exact b.congr fun t ht => by rw [r.eq t ht,eval]; simp [atom,div_eq_inv_mul]
  | add x y b e =>
    apply ((b a.1).add (e a.2)).congr
    intro t ht
    simp only [prim,eval,intervalIntegral.integral_add (onArc x.cont le_rfl ht)
      (onArc y.cont le_rfl ht),add_div]
  | scale c x b =>
    exact ((b a.2).scale c a.1).congr fun _ _ => by
      simp only [prim,eval,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem Rep.kick (a : Rep F 0 n x f) :
    Rep F 1 (n+1) x.kick (prim fun t => f t / U t^2) := by
  apply (impulse a.good).congr
  intro t ht
  exact intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le ht] at hs
    rw [a.eq s hs.1]

theorem Rep.drift (a : Rep F 1 (n+1) x f) :
    Rep F 0 (n+1) x.drift (fun t => prim f t / U t) :=
  (advance a.good (by omega)).congr fun _ ht =>
    congrArg (· / U _) (intervalIntegral.integral_congr fun s hs =>
      a.eq s (by rw [uIcc_of_le ht] at hs; exact hs.1))

end Poly
end ThreeBody.Spatial
