module
public import ThreeBody.ClippedFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite power-log syntax for the polynomial-force iteration. The
degree parameter is supplied, so no test for zero real coefficients
is needed in the predictor. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Escape Escape.Coupling Flyby

theorem degree_weights (H B : ℝ) (d : ℕ) : (weights H B d).natDegree ≤ d := by
  open Polynomial in
    apply natDegree_sum_le_of_forall_le
    intro k _
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_comp_le.trans
    have e : (1-X : Polynomial ℝ).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have l : (bernsteinPolynomial ℝ d k).natDegree ≤ d := by
      unfold bernsteinPolynomial
      apply natDegree_mul_le.trans
      apply (Nat.add_le_add natDegree_mul_le natDegree_pow_le).trans
      rw [natDegree_natCast,natDegree_X_pow,zero_add]
      exact (Nat.add_le_add_left (mul_le_of_le_one_right (Nat.zero_le (d-k.val)) e) _).trans
        (by have := k.isLt; omega)
    exact (Nat.mul_le_mul l (natDegree_mul_C_le _ _)).trans (by simp)

def power (q : Poly) : ℕ → Poly
  | 0 => Poly.C 1
  | j+1 => (power q j).mul q

def applyRow (w : Polynomial ℝ) (d : ℕ) (q : Poly) :=
  Poly.total (fun j => (power q j).scale (w.coeff j)) (d+1)

def forces (a : Input) (w : Polynomial ℝ) (d : ℕ) (x : Frame) (i k : Body) :=
  sumRow fun j => if i = j then Poly.C 0 else
    let s := sumRow fun l => let u := edgeRow x i j l; u.mul u
    ((edgeRow x i j k).scale (a.m j)).mul (applyRow w d s)

def table (a : Input) (w : Polynomial ℝ) (d : ℕ) : ℕ → Frame
  | 0 => freeRow a
  | j+1 => fun i k => (freeRow a i k).add (forces a w d (table a w d j) i k).kick.drift

def degree (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => let D := degree d j; D+d*(D+D)+1

variable {w : Polynomial ℝ} {d D : ℕ} {q : Poly} {f : ℝ → ℝ}

private theorem powers (h : Poly.Rep ⊤ 0 D q (fun t => ↑(f t))) (j : ℕ) :
    Poly.Rep ⊤ 0 (j*D) (power q j) (fun t => ↑(f t ^ j)) := by
  induction j with
  | zero => simp only [power,pow_zero,Complex.ofReal_one]; exact Poly.Rep.const _ (by simp)
  | succ j ih =>
    exact (ih.mul h (Nat.succ_mul _ _).symm).congr fun _ _ => by simp [pow_succ]

private theorem substitution (hw : w.natDegree ≤ d)
    (h : Poly.Rep ⊤ 0 D q (fun t => ↑(f t))) :
    Poly.Rep ⊤ 0 (d*D) (applyRow w d q) (fun t => ↑(w.eval (f t))) := by
  apply Poly.Rep.congr (f:=fun t => ∑ j ∈ Finset.range (d+1), (w.coeff j:ℂ)*↑(f t ^ j))
  · apply Poly.Rep.total (u:=fun j t => (w.coeff j:ℂ)*↑(f t ^ j))
    intro j hj
    have b := powers h j
    exact ⟨⟨by simp,b.good.widen (Nat.mul_le_mul_right _ (by omega))⟩,
      fun t ht => by simp only [Poly.eval,b.eq t ht]⟩
  intro t _
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hw)]
  push_cast
  rfl

private theorem force_rep {x : Frame} {p : ℝ → Triple}
    (hw : w.natDegree ≤ d) (b : ModelsFrame ⊤ D x p) (a : Input) (i k : Body) :
    Poly.Rep ⊤ 0 (D+d*(D+D)) (forces a w d x i k) (fun t => ↑(model a w (p t) i k)) := by
  apply sum_rep (f:=fun j t => if i = j then 0 else
    a.m j*(p t j k-p t i k)*w.eval (separation (p t i) (p t j)^2))
  intro j
  by_cases ij : i = j
  · simp only [ite_eq_left ij,Complex.ofReal_zero]
    exact Poly.Rep.const _ (by simp)
  simp only [ite_eq_right ij]
  exact (((b.edge i j k).scale (a.m j) (by simp)).mul (substitution hw (b.squared i j)) rfl).congr
    fun _ _ => by push_cast; rfl

theorem generated (a : Input) (hw : w.natDegree ≤ d) (n : ℕ) :
    ModelsFrame ⊤ (degree d n) (table a w d n) (point a (loop a w n)) := by
  have c : Contains ⊤ a 0 := ⟨by simp,by simp,by simp,by simp⟩
  induction n with
  | zero =>
    intro i k
    exact (c.free 0 i k).congr fun _ _ => by simp [point,loop,part,prim]
  | succ n ih =>
    intro i k
    exact c.propagate (f:=fun t => model a w (point a (loop a w n) t)) i k
      (force_rep hw ih a i k) (regular a w (cont a w n))
      (fun _ ht => integral_eq _ ht) (cont a w (n+1)) (fun _ hr => real_loop a w (n+1) hr)

/-- The last kick is already computed when forming the position row. -/
def impulseRow (a : Input) (w : Polynomial ℝ) (d : ℕ) : ℕ → Frame
  | 0 => fun _ _ => Poly.C 0
  | n+1 => fun i k => (forces a w d (table a w d n) i k).kick

theorem impulse_rep (a : Input) (hw : w.natDegree ≤ d) (n : ℕ) (i k : Body) :
    Poly.Rep ⊤ 1 (degree d n) (impulseRow a w d n i k)
      (fun t => axis i k (loop a w n t)) := by
  cases n with
  | zero => simpa [loop,impulseRow] using
      (Poly.Rep.const (F:=⊤) (d:=1) (n:=degree d 0) 0 (by simp))
  | succ n =>
    exact Contains.kick_rep (f:=fun t => model a w (point a (loop a w n) t)) i k
      (force_rep hw (generated a hw n) a i k) (regular a w (cont a w n))
      (fun _ ht => integral_eq _ ht)

end ThreeBody.Spatial.Clip
