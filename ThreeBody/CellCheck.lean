module

public import ThreeBody.CellPoly
public import ThreeBody.CellEstimate
public import ThreeBody.EscapeNewton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace ThreeBody.Escape.Cells

def Node.Covers (n : Node) (Q : ℤ) (f : Flight 1) : Prop :=
  let t := (n.tick : ℝ)/16
  |Q*f.x t - n.x| ≤ (n.pos : ℝ) ∧ |Q*f.y t - n.y| ≤ (n.pos : ℝ) ∧
  |Q*(f.u t/16) - n.u| ≤ (n.vel : ℝ) ∧ |Q*(f.v t/16) - n.v| ≤ (n.vel : ℝ)

theorem initial_covers (m : ℤ) (f : Flight 1) : (initial m).Covers (16*m) f := by
  simp [Node.Covers, initial, f.x0, f.y0, f.u0, f.v0]
  constructor <;> ring

namespace Cell
variable (c : Cell) (Q : ℤ)

noncomputable section
def atTime (c : Cell) (n : Node) (s : ℝ) := (n.tick : ℝ)/16 + (c.S : ℝ)/16*s

private theorem on_cell (hQ : 0 < Q) (h : c.defect Q = true) {s : ℝ} (hs : s ∈ I)
    (hx : Q ≤ lower c.x) (mx : size c.x ≤ 16*Q)
    (hy : Q ≤ lower c.y) (my : size c.y ≤ 16*Q)
    (hb : 0 ≤ lower c.b) (mb : size c.b ≤ 2*Q) :
    let X := val c.x s / Q
    let Y := val c.y s / Q
    1 ≤ X ∧ 1 ≤ Y ∧
    |256*c.S*(val (diff (diff c.x)) s / Q) - fx 1 X Y| ≤ 512*(c.d/Q : ℝ) ∧
    |256*c.S*(val (diff (diff c.y)) s / Q) - fy 1 X Y| ≤ 512*(c.d/Q : ℝ) := by
  have pos : (0:ℝ) < Q := by exact_mod_cast hQ
  have xl : 1 ≤ val c.x s / Q := (one_le_div pos).mpr
    ((Int.cast_le.mpr hx).trans (val_lower _ _ hs))
  have yl : 1 ≤ val c.y s / Q := (one_le_div pos).mpr
    ((Int.cast_le.mpr hy).trans (val_lower _ _ hs))
  have upper (p : Poly) (k : ℤ) (m : size p ≤ k*Q) : val p s / Q ≤ (k : ℝ) := by
    apply (div_le_iff₀ pos).mpr
    apply (le_abs_self _).trans ((val_bound _ _ hs).trans _)
    exact_mod_cast m
  have bl := div_nonneg ((by exact_mod_cast hb : (0:ℝ) ≤ lower c.b).trans
    (val_lower _ _ hs)) pos.le
  refine ⟨xl, yl, residual xl yl (by simpa using upper _ 16 mx) (by simpa using upper _ 16 my)
    bl (by simpa using upper _ 2 mb) ?_ ?_ ?_⟩
  all_goals
    simp only [defect, decide_eq_true_eq] at h
    have transfer (p : Poly) (k : ℕ) (l : size p ≤ c.d*Q^k) :
        |val p s| ≤ (c.d : ℝ)*Q^k :=
      (val_bound _ _ hs).trans (by exact_mod_cast l)
  · have e := transfer _ 3 h.1
    simp only [val_plus, val_times, val_single, Int.cast_neg, Int.cast_pow] at e
    rw [show (val c.b s/Q)^2*((val c.x s/Q)^2+(val c.y s/Q)^2)-1 =
      (val c.b s*val c.b s*(val c.x s*val c.x s+val c.y s*val c.y s) + -(Q:ℝ)^4)/Q^4 by
        field_simp; ring, abs_div, abs_of_pos (by positivity : (0:ℝ)<Q^4)]
    exact (div_le_div_of_nonneg_right e (by positivity)).trans_eq (by field_simp)
  · have e := transfer _ 5 h.2.1
    simp only [val_plus, val_times, val_single, val_mulC, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat] at e
    apply le_trans _ ((div_le_div_of_nonneg_right e (by positivity : (0:ℝ) ≤ Q^6)).trans_eq
      (by field_simp : (c.d:ℝ)*Q^5/Q^6 = c.d/Q))
    rw [← abs_of_pos (by positivity : (0:ℝ) < Q^6), ← abs_div]
    rw [abs_of_pos (by positivity : (0:ℝ) < Q^6)]
    apply le_of_eq
    congr 1
    field_simp
  · have e := transfer _ 3 h.2.2
    simp only [val_plus, val_times, val_mulC, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at e
    apply le_trans _ ((div_le_div_of_nonneg_right e (by positivity : (0:ℝ) ≤ Q^4)).trans_eq
      (by field_simp : (c.d:ℝ)*Q^3/Q^4 = c.d/Q))
    rw [← abs_of_pos (by positivity : (0:ℝ) < Q^4), ← abs_div]
    apply le_of_eq
    congr 1
    field_simp

private theorem enter {a : ℝ} {q r v z S p : ℤ} (hq : 0 < q) (hS : 0 < S)
    (h : |q*a - v| ≤ (r:ℝ)) (e : r + |v-S*z| ≤ S*p) :
    |a/S - z/q| ≤ (p:ℝ)/q := by
  have he : (r:ℝ) + |(v:ℝ)-S*z| ≤ S*(p:ℝ) := by exact_mod_cast e
  have l := (abs_sub_le (q*a) v (S*z)).trans ((add_le_add_left h _).trans he)
  rw [div_sub_div _ _ (by positivity : (S:ℝ) ≠ 0) (by positivity : (q:ℝ) ≠ 0),
    abs_div, abs_of_pos (by positivity : (0:ℝ) < S*q)]
  field_simp
  simpa [mul_comm] using l

private theorem leave {a p : ℝ} {q z S r : ℤ} (hq : 0 < q) (hS : 0 < S)
    (h : |a/S - z/q| ≤ p) (e : p = (r:ℝ)/q) :
    |q*a - S*z| ≤ (S:ℝ)*r := by
  rw [e, div_sub_div _ _ (by positivity : (S:ℝ) ≠ 0) (by positivity : (q:ℝ) ≠ 0),
    abs_div, abs_of_pos (by positivity : (0:ℝ) < S*q)] at h
  field_simp at h
  simpa [mul_comm] using h

private theorem scaled_force (x y : ℝ) {S : ℝ} (hS : 0 < S) :
    fx 1 x y * S^2 = fx 1 (x/S) (y/S) ∧ fy 1 x y * S^2 = fy 1 (x/S) (y/S) := by
  have hl : leg (x/S) (y/S) = leg x y / S := by
    unfold leg
    rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq hS.le]
  unfold fx fy
  rw [hl]
  simp only [div_eq_mul_inv, mul_inv]
  constructor <;> field_simp

private theorem combine {S r d a b u v : ℝ} (hS : 0 < S) (hr : 0 ≤ r)
    (he : 256*S*a = u) (hu : |u-v| ≤ 21*r) (hb : |256*S*b-v| ≤ 512*d) :
    256*S*|a-b| ≤ 32*r + 512*d := by
  rw [← abs_of_pos (by positivity : 0 < 256*S), ← abs_mul, mul_sub, he]
  rw [abs_sub_comm] at hb
  exact (abs_sub_le u v _).trans (by linarith)

theorem sound {n : Node} {f : Flight 1} (hQ : 0 < Q) (hn : n.Covers Q f)
    (hc : c.check Q n = true) : (c.next n).Covers Q f := by
  simp only [check, links, Bool.and_eq_true, decide_eq_true_eq, Int.natCast_natAbs] at hc
  obtain ⟨⟨hS,ha,hx,mx,hy,my,hb,mb,px,py,pu,pv,hbud⟩,hd⟩ := hc
  have ps : 0 < c.S := by omega
  have P : (0:ℝ) < c.S := by positivity
  have one : (1:ℝ) ≤ c.S := by exact_mod_cast hS
  have H : 16*(c.S:ℝ) ≤ 16+n.tick := by exact_mod_cast ha
  let T := c.atTime n
  have dt (s : ℝ) : HasDerivAt T ((c.S:ℝ)/16) s := line_deriv _ _ _
  have sep (s : ℝ) (hs : s ∈ I) : (c.S:ℝ) ≤ 1+T s := by
    unfold T atTime
    nlinarith [hs.1]
  have ht (s : ℝ) (hs : s ∈ I) : 0 ≤ T s := by linarith [sep s hs]
  let X (s : ℝ) := f.x (T s)/c.S - val c.x s/Q
  let Y (s : ℝ) := f.y (T s)/c.S - val c.y s/Q
  let U (s : ℝ) := f.u (T s)/16 - val (diff c.x) s/Q
  let W (s : ℝ) := f.v (T s)/16 - val (diff c.y) s/Q
  let A (s : ℝ) := fx 1 (f.x (T s)) (f.y (T s)) * (c.S/16:ℝ)/16 -
    val (diff (diff c.x)) s/Q
  let B (s : ℝ) := fy 1 (f.x (T s)) (f.y (T s)) * (c.S/16:ℝ)/16 -
    val (diff (diff c.y)) s/Q
  have dx (s : ℝ) (hs : s ∈ I) : HasDerivAt X (U s) s := by
    apply ((((f.dx _ (ht s hs)).comp s (dt s)).div_const (c.S:ℝ)).fun_sub
      ((val_deriv c.x s).div_const (Q:ℝ))).congr_deriv
    unfold U
    field_simp
  have dy (s : ℝ) (hs : s ∈ I) : HasDerivAt Y (W s) s := by
    apply ((((f.dy _ (ht s hs)).comp s (dt s)).div_const (c.S:ℝ)).fun_sub
      ((val_deriv c.y s).div_const (Q:ℝ))).congr_deriv
    unfold W
    field_simp
  have du (s : ℝ) (hs : s ∈ I) : HasDerivAt U (A s) s :=
    (((f.du _ (ht s hs)).comp s (dt s)).div_const 16).fun_sub
      ((val_deriv (diff c.x) s).div_const (Q:ℝ))
  have dv (s : ℝ) (hs : s ∈ I) : HasDerivAt W (B s) s :=
    (((f.dv _ (ht s hs)).comp s (dt s)).div_const 16).fun_sub
      ((val_deriv (diff c.y) s).div_const (Q:ℝ))
  have budget : 256*(c.S:ℝ)*(c.w/Q:ℝ) + 32*((c.p/Q:ℝ)+(c.V/Q:ℝ)) +
      512*(c.d/Q:ℝ) ≤ 256*(c.S:ℝ)*(c.V/Q:ℝ) := by
    field_simp
    exact_mod_cast hbud
  obtain ⟨nx,ny,nu,nv⟩ := hn
  have x0 : |X 0| ≤ (c.p/Q:ℝ) := by
    simpa [X, T, atTime, val_zero] using enter hQ ps nx px
  have y0 : |Y 0| ≤ (c.p/Q:ℝ) := by
    simpa [Y, T, atTime, val_zero] using enter hQ ps ny py
  have u0 : |U 0| ≤ (c.w/Q:ℝ) := by
    simpa [U, T, atTime, val_zero] using enter hQ (by decide : (0:ℤ)<1) nu
      (z := first (diff c.x)) (p := c.w) (by simpa using pu)
  have v0 : |W 0| ≤ (c.w/Q:ℝ) := by
    simpa [W, T, atTime, val_zero] using enter hQ (by decide : (0:ℤ)<1) nv
      (z := first (diff c.y)) (p := c.w) (by simpa using pv)
  have force (s : ℝ) (hs : s ∈ I) (r : ℝ) (ex : |X s| ≤ r) (ey : |Y s| ≤ r) :
      256*(c.S:ℝ)*|A s| ≤ 32*r + 512*(c.d/Q:ℝ) ∧
      256*(c.S:ℝ)*|B s| ≤ 32*r + 512*(c.d/Q:ℝ) := by
    obtain ⟨lx,ly,rx,ry⟩ := c.on_cell Q hQ hd hs hx mx hy my hb mb
    have l : 1 ≤ f.x (T s)/c.S := (one_le_div P).mpr ((sep s hs).trans (f.xb _ (ht s hs)).1)
    have k : 1 ≤ f.y (T s)/c.S := (one_le_div P).mpr (by linarith [sep s hs, f.yb _ (ht s hs), ht s hs])
    have hr := (abs_nonneg _).trans ex
    have h1 := (force_changes one_pos l k lx ly ex ey).1
    have h2 := (force_changes one_pos k l ly lx ey ex).2
    obtain ⟨e1,e2⟩ := scaled_force (f.x (T s)) (f.y (T s)) P
    exact ⟨combine P hr (by rw [← e1]; ring) (h1.trans (by linarith)) rx,
      combine P hr (by rw [← e2]; ring) (h2.trans (by linarith)) ry⟩
  obtain ⟨bx,by',bu,bv⟩ := stable dx dy du dv x0 y0 u0 v0 one budget force
  have endtime : ((c.next n).tick:ℝ)/16 = T 1 := by simp [next, T, atTime]; ring
  simp only [X,Y,U,W,val_one] at bx by' bu bv
  have bp : (c.p/Q:ℝ)+(c.V/Q:ℝ) = ((c.p+c.V:ℤ):ℝ)/Q := by rw [Int.cast_add, add_div]
  unfold Node.Covers
  rw [endtime]
  refine ⟨by simpa [next] using leave hQ ps bx bp, by simpa [next] using leave hQ ps by' bp,
    ?_, ?_⟩
  · simpa [next] using leave hQ (by decide : (0:ℤ)<1) (a := f.u (T 1)/16)
      (z := (diff c.x).sum) (by simpa using bu) (r := c.V) rfl
  · simpa [next] using leave hQ (by decide : (0:ℤ)<1) (a := f.v (T 1)/16)
      (z := (diff c.y).sum) (by simpa using bv) (r := c.V) rfl

end
end Cell
end ThreeBody.Escape.Cells
