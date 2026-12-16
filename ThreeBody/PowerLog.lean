module

public import ThreeBody.CouplingPicard
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite basis for the common-speed expansion. Each row is a polynomial
in log U divided by U^j. Velocity has one less log degree than position. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling.Deform
open Set

def U (t : ℝ) : ℂ := ↑(1+5*t : ℝ)
def S (t : ℝ) : ℂ := ↑(Real.log (1+5*t))
def atom (j k : ℕ) (t : ℝ) := S t ^ k / U t ^ j

/-- Only field operations and the positive free length √2. -/
def K : Subfield ℂ := Subfield.closure {↑(Real.sqrt 2)}

theorem sqrt_mem : (↑(Real.sqrt 2):ℂ) ∈ K :=
  Subfield.subset_closure (Set.mem_singleton _)

theorem nz {t : ℝ} (ht : 0 ≤ t) : U t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

inductive Rows (gap n : ℕ) : (ℝ → ℂ) → Prop
  | const (c : ℂ) (hc : c ∈ K) : Rows gap n (fun _ => c)
  | row (j k : ℕ) (hj : 0 < j) (h : k + gap ≤ j) (hn : j ≤ n) :
      Rows gap n (atom j k)
  | add {f g} : Rows gap n f → Rows gap n g → Rows gap n (fun t => f t + g t)
  | scale (c : ℂ) (hc : c ∈ K) {f} : Rows gap n f → Rows gap n (fun t => c * f t)
  | congr {f g} : Rows gap n f → (∀ t ≥ 0, f t = g t) → Rows gap n g

namespace Rows
variable {f g : ℝ → ℂ} {d n m : ℕ}

theorem sub (hf : Rows d n f) (hg : Rows d n g) : Rows d n (fun t => f t - g t) :=
  (hf.add (hg.scale (-1) (by simp))).congr fun _ _ => by ring

theorem widen (hf : Rows d n f) (h : n ≤ m) : Rows d m f := by
  induction hf with
  | const c hc => exact .const c hc
  | row j k hj hk hn => exact .row j k hj hk (hn.trans h)
  | add _ _ a b => exact a.add b
  | scale c hc _ a => exact a.scale c hc
  | congr _ e a => exact a.congr e

theorem ac (j k : ℕ) : ContinuousOn (atom j k) ray := by
  have u : ContinuousOn (fun t : ℝ => 1+5*t) ray := by fun_prop
  have s : ContinuousOn S ray := Complex.continuous_ofReal.comp_continuousOn
    (u.log fun t ht => by have : 0 ≤ t := ht; positivity)
  have v : ContinuousOn U ray := Complex.continuous_ofReal.comp_continuousOn u
  exact (s.pow k).div (v.pow j) fun _ ht => pow_ne_zero _ (nz ht)

theorem cont (hf : Rows d n f) : ContinuousOn f ray := by
  induction hf with
  | const => exact continuousOn_const
  | row => exact ac _ _
  | add _ _ a b => exact a.add b
  | scale c _ _ a => exact continuousOn_const.mul a
  | congr _ e a => exact a.congr fun t ht => (e t ht).symm

theorem mul (hf : Rows 0 n f) (hg : Rows 0 m g) :
    Rows 0 (n+m) (fun t => f t * g t) := by
  induction hf with
  | const c hc => exact (hg.scale c hc).widen (by omega)
  | add _ _ a b => exact (a.add b).congr fun _ _ => by ring
  | scale c hc _ a => exact (a.scale c hc).congr fun _ _ => by ring
  | congr _ e a => exact a.congr fun t ht => by rw [e t ht]
  | row j k hj hk hn =>
    induction hg with
    | const c hc =>
      exact ((Rows.row (gap:=0) j k hj hk hn).scale c hc).widen
        (m:=n+m) (by omega) |>.congr fun _ _ => by ring
    | row i l hi hl hm =>
      apply (Rows.row (gap:=0) (n:=n+m) (j+i) (k+l) (by omega) (by omega) (by omega)).congr
      intro t _
      simp only [atom,pow_add,div_eq_mul_inv,mul_inv]
      ring
    | add _ _ a b => exact (a.add b).congr fun _ _ => by ring
    | scale c hc _ a => exact (a.scale c hc).congr fun _ _ => by ring
    | congr _ e a => exact a.congr fun t ht => by rw [e t ht]

theorem sum {ι : Type} (s : Finset ι) {p : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Rows d n (p i)) : Rows d n (fun t => ∑ i ∈ s, p i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Rows.const (gap:=d) (n:=n) 0 K.zero_mem)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

private theorem ds {t : ℝ} (ht : 0 ≤ t) : HasDerivAt S (5/U t) t := by
  apply ((line_deriv 1 5 t).log (by positivity)).ofReal_comp.congr_deriv
  simp [U]

private theorem da (j k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (atom (j+1) k)
      (5*k*atom (j+2) (k-1) t - 5*(j+1:ℂ)*atom (j+2) k t) t := by
  have du : HasDerivAt U 5 t := (line_deriv 1 5 t).ofReal_comp.congr_deriv (by norm_num)
  apply (((ds ht).fun_pow k).fun_div (du.fun_pow (j+1)) (pow_ne_zero _ (nz ht))).congr_deriv
  simp only [atom,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  have := nz ht
  field_simp

/-- The nonresonant triangular solve. The division by j+1 is safe. -/
theorem reduce (j k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    prim (atom (j+2) k) t = (5*(j+1:ℂ))⁻¹ *
      (5*k*prim (atom (j+2) (k-1)) t - (atom (j+1) k t - atom (j+1) k 0)) := by
  have i := onArc (ac (j+2) (k-1)) le_rfl ht
  have h := onArc (ac (j+2) k) le_rfl ht
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => da j k (by rw [uIcc_of_le ht] at hs; exact hs.1 : 0 ≤ s))
    ((i.const_mul (5*k:ℂ)).sub (h.const_mul (5*(j+1:ℂ))))
  rw [intervalIntegral.integral_sub (i.const_mul _) (h.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
  have p : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : j+1 ≠ 0)
  unfold prim
  rw [← e]
  field_simp
  ring

private theorem lower (j k : ℕ) (hd : k+d ≤ j+1) (hn : j+1 ≤ n) :
    Rows d n (prim (atom (j+2) k)) := by
  have h (i : ℕ) : atom (j+1) i 0 ∈ K := by
    simpa [atom,S,U] using K.pow_mem K.zero_mem i
  have m : (5*(j+1:ℂ))⁻¹ ∈ K :=
    K.inv_mem (K.mul_mem (by simp) (K.add_mem (by simp) K.one_mem))
  have r := (Rows.row (gap:=d) (j+1) k (by omega) hd hn).sub (.const _ (h k))
  induction k with
  | zero =>
    apply ((Rows.const 0 K.zero_mem |>.sub r).scale _ m).congr
    intro t ht
    rw [reduce j 0 ht]
    simp
  | succ k ih =>
    have a := ih (by omega) ((Rows.row (gap:=d) (j+1) k (by omega) (by omega) hn).sub
      (.const _ (h k)))
    exact (((a.scale (5*↑(k+1:ℕ)) (K.mul_mem (by simp) (natCast_mem _ _))).sub r).scale _ m).congr
      fun _ ht => (reduce j (k+1) ht).symm

theorem kick (hf : Rows 0 n f) :
    Rows 1 (n+1) (prim fun t => f t / U t^2) := by
  have c (p : ℝ → ℂ) (hp : Rows 0 n p) : ContinuousOn (fun t => p t / U t^2) ray :=
    hp.cont.div (by unfold U; fun_prop) (fun _ ht => pow_ne_zero 2 (nz ht))
  induction hf with
  | const a ha =>
    apply ((lower (d:=1) (n:=n+1) 0 0 (by omega) (by omega)).scale a ha).congr
    intro t _
    simp only [prim,← intervalIntegral.integral_const_mul,atom,pow_zero]
    simp [div_eq_mul_inv]
  | row j k hj hk hn =>
    apply (lower (d:=1) (n:=n+1) j k (by omega) (by omega)).congr
    intro t _
    simp [prim,atom,pow_add,div_div]
  | add a b x y =>
    apply (x.add y).congr
    intro t ht
    simp only [prim,add_div,intervalIntegral.integral_add
      (onArc (c _ a) le_rfl ht) (onArc (c _ b) le_rfl ht)]
  | scale a ha _ h =>
    apply (h.scale a ha).congr
    intro t _
    simp only [prim,mul_div_assoc,intervalIntegral.integral_const_mul]
  | congr _ e h =>
    apply h.congr
    intro t ht
    exact intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht] at hs
      rw [e s hs.1]

theorem resonance {t : ℝ} (ht : 0 ≤ t) :
    1/5 * atom 1 1 t = prim (atom 1 0) t / U t := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun s => S s / 5) (f':=atom 1 0) (fun s hs => by
      rw [uIcc_of_le ht] at hs
      apply ((ds hs.1).div_const 5).congr_deriv
      simp [atom]; ring) (onArc (ac 1 0) le_rfl ht)
  rw [prim,eq]
  simp [atom,S]
  ring

theorem drift (hf : Rows 1 n f) (hn : 1 ≤ n) :
    Rows 0 n (fun t => prim f t / U t) := by
  have inv : Rows 0 n (fun t => 1 / U t) :=
    (Rows.row 1 0 (by decide) (by decide) hn).congr fun _ _ => by simp [atom]
  induction hf with
  | const c hc =>
    apply (((Rows.const 1 K.one_mem).sub inv).scale (c/5) (K.div_mem hc (by simp))).congr
    intro t ht
    rw [prim,intervalIntegral.integral_const,sub_zero,Complex.real_smul]
    have := nz ht
    field_simp
    unfold U
    push_cast
    ring
  | row j k hj hk h =>
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have : k = 0 := by omega
        subst k
        apply ((Rows.row (gap:=0) 1 1 (by decide) (by decide) hn).scale (1/5)
          (K.div_mem K.one_mem (by simp))).congr
        exact fun _ ht => resonance ht
      | succ j =>
        have b := lower (d:=0) (n:=n-1) j k (by omega) (by omega)
        have i : Rows 0 1 (fun t => 1/U t) :=
          (Rows.row 1 0 (by decide) (by decide) le_rfl).congr fun _ _ => by simp [atom]
        exact ((b.mul i).widen (m:=n) (by omega)).congr fun _ _ => by ring
  | add a b x y =>
    apply (x.add y).congr
    intro t ht
    rw [prim,prim,prim,intervalIntegral.integral_add (onArc a.cont le_rfl ht)
      (onArc b.cont le_rfl ht),add_div]
  | scale a ha _ h =>
    apply (h.scale a ha).congr
    intro t _
    rw [prim,prim,intervalIntegral.integral_const_mul,mul_div_assoc]
  | congr _ e h =>
    apply h.congr
    intro t ht
    exact congrArg (· / U t) (intervalIntegral.integral_congr fun s hs =>
      e s (by rw [uIcc_of_le ht] at hs; exact hs.1))

end Rows
end ThreeBody.Escape.Coupling.Deform
