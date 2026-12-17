module
public import ThreeBody.BlockColumns
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-69. Turn the rational contractions into the continuous residual
on the whole closed horizon, using no hypotheses about Newtonian motion. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockColumns.Arrays
open BlockArc BlockTrain BlockTrain.Poly BlockMesh Set
variable {n : ℕ} (c : Arrays n)

def y (j : ℕ) (v : ℝ) : Z := fun l => one (line (c.Y l)) j v
def dy (j : ℕ) (v : ℝ) : Z := fun l => one (derivV (line (c.Y l))) j v
def mat (j : ℕ) (v : ℝ) : Mat := fun l b => one (line (c.A l b)) j v
def kernel (i : ℕ) (u : ℝ) (j : ℕ) (v : ℝ) : Mat :=
  fun l b => two (pair (c.K l b)) i j u v
def dk (i : ℕ) (u : ℝ) (j : ℕ) (v : ℝ) : Mat :=
  fun l b => two (derivV (pair (c.K l b))) i j u v

theorem dy_at (j : ℕ) (s : ℝ) :
    HasDerivAt (fun t => c.y j (t-j)) (c.dy j (s-j)) s := by
  apply hasDerivAt_pi.mpr
  intro l
  simpa only [mul_one,one_mul,one,y,dy] using
    Poly.deriv (line (c.Y l)) (word n 0 j 0) 0 j 0 s 1

theorem dk_at (i : ℕ) (u : ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun t => op (c.kernel i u j (t-j))) (op (c.dk i u j (s-j))) s := by
  apply op.hasFDerivAt.comp_hasDerivAt (f := fun t => c.kernel i u j (t-j))
  apply hasDerivAt_pi.mpr
  intro l
  apply hasDerivAt_pi.mpr
  intro b
  simpa only [mul_one,one_mul,two,kernel,dk] using
    Poly.deriv (pair (c.K l b)) (word n i j 0) u j 0 s 1

variable {m : Body → ℚ} {σ a r M ε B : ℚ}
  {i j : ℕ} {u v : ℝ}

theorem remainder (ok : c.passes m σ a r M ε B)
    (hr : 0 < (r:ℝ)) (hb : 0 ≤ (B:ℝ)) (hj : j < 2^n) (hv : v ∈ Icc 0 1)
    (z : Z) (near : ‖z - c.y j v‖ < r) :
    ‖(σ:ℝ) • field (fun l => (m l:ℝ)) z - (a:ℝ) • c.dy j v -
      op (c.mat j v) (z - c.y j v)‖ ≤ B := by
  let X : Z := (r:ℝ)⁻¹ • (z - c.y j v)
  have hx : ‖X‖ ≤ 1 := by
    rw [show X = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr,mul_one]
    exact near.le
  have scaleX (l : Coord) : (r:ℝ) * X l = z l - c.y j v l := by
    simp [X,hr.ne']
  have value : (fun l => val (c.trial r l) (word n j j 0) 0 v X) = z := by
    funext l
    rw [trial,val_add,val_scale,val_varX,line_val,scaleX,y]
    ring
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro l
  have h := certified _ _ 0 v X (ok.2.2.1 l) (ordered j j 0 hj le_rfl) ⟨le_rfl,zero_le_one⟩ hv hx
  rw [defect,val_sub,val_sub,val_scale,val_rhs,value,val_scale,line_deriv,val_sumZ] at h
  simp only [val_mul,val_scale,val_varX,scaleX,line_val] at h
  rw [Real.norm_eq_abs]
  exact h

theorem size (ok : c.passes m σ a r M ε B) (hm : 0 ≤ (M:ℝ))
    (hi : i < 2^n) (hj : j ≤ i) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    ‖op (c.kernel i u j v)‖ ≤ M := by
  apply matrix_bound _ _ hm
  intro l b
  have h := certified _ _ u v 0 (ok.2.2.2.1 l b) (ordered i j 0 hi hj) hu hv (by simp)
  push_cast at h
  exact h

theorem diagonal_bound (ok : c.passes m σ a r M ε B)
    (hi : i < 2^n) (hu : u ∈ Icc 0 1) :
    ‖1 - op (c.kernel i u i u)‖ ≤ 1/2 := by
  have id : op (fun l b => if l = b then 1 else 0) = 1 := by
    ext z l
    rw [apply_op]
    simp
  rw [← id,← map_sub]
  apply matrix_bound _ _ (by norm_num)
  intro l b
  have h := certified _ _ u u 0 (ok.2.2.2.2.2 l b) (ordered i i 0 hi le_rfl) hu hu (by simp)
  rw [diagonal,val_sub,val_const,val_diag] at h
  rw [apply_ite Rat.cast] at h
  push_cast at h
  exact h

theorem product (P Q : Mat) :
    op P * op Q = op (fun l b => ∑ k, P l k * Q k b) := by
  ext x l
  change op P (op Q x) l = _
  simp only [apply_op,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem source_bound (ok : c.passes m σ a r M ε B) (he : 0 ≤ (ε:ℝ))
    (hi : i < 2^n) (hj : j ≤ i) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    ‖(a:ℝ) • op (c.dk i u j v) + op (c.kernel i u j v) * op (c.mat j v)‖ ≤ ε := by
  rw [product,← map_smul,← map_add]
  apply matrix_bound _ _ he
  intro l b
  have h := certified _ _ u v 0 (ok.2.2.2.2.1 l b) (ordered i j 0 hi hj) hu hv (by simp)
  rw [backward,val_add,val_scale,val_sumZ] at h
  simp only [val_mul,line_val] at h
  push_cast at h
  exact h

def state (a s : ℝ) := glue (2^n) c.y (s*a)
def green (a t s : ℝ) :=
  op (c.kernel (idx (2^n) (t*a)) (frac (2^n) (t*a)) (idx (2^n) (s*a)) (frac (2^n) (s*a)))
def source (a t s : ℝ) :=
  a • op (c.dk (idx (2^n) (t*a)) (frac (2^n) (t*a)) (idx (2^n) (s*a)) (frac (2^n) (s*a)))

def residual {input : Spatial.Input} {rev : Bool} {δ H : ℝ}
    (ok : c.passes m σ a r M ε B) (mass : input.m = fun i => (m i:ℝ))
    (direction : sign rev = (σ:ℝ)) (ha : 0 < (a:ℝ)) (len : H*a ≤ ↑(2^n : ℕ))
    (hr : 0 < (r:ℝ)) (hm : 0 ≤ (M:ℝ)) (he : 0 ≤ (ε:ℝ)) (hb : 0 ≤ (B:ℝ))
    (init : ‖graph input.p input.v - c.state a 0‖ ≤ δ)
    (test : 2 * ((M:ℝ)*δ + H*(ε*r+(M:ℝ)*B)) < r) :
    Residual input rev H r (c.state a) := by
  have hn : 0 < 2^n := by positivity
  have addr (s : ℝ) := index hn (s*(a:ℝ))
  have bound (t : ℝ) (ht : t ∈ Icc 0 H) : t*a ∈ Icc 0 (↑(2^n:ℕ):ℝ) :=
    ⟨mul_nonneg ht.1 ha.le,(mul_le_mul_of_nonneg_right ht.2 ha.le).trans len⟩
  have cy := clock (index hn (H*a)) (fun j hj => funext fun l =>
    line_join _ _ (c.Y l) (ok.1 l) (addr H) hj) c.dy_at ha len le_rfl
  have ck (t : ℝ) (ht : t ∈ Icc 0 H) :
      ContinuousOn (c.green a t) (Icc 0 t) ∧
      ∀ s ∈ Ico 0 t, HasDerivWithinAt (c.green a t) (c.source a t s) (Ici s) s := by
    apply clock (f := fun j v => op (c.kernel _ (frac (2^n) (t*a)) j v))
      (df := fun j v => op (c.dk _ (frac (2^n) (t*a)) j v))
      (addr t) _ (c.dk_at _ _) ha (bound t ht).2 le_rfl
    intro j hj
    exact congrArg op (funext fun l => funext fun b =>
      pair_join _ _ _ _ (ok.2.1 l b) (addr t) hj (BlockMesh.unit (bound t ht)))
  refine ⟨fun s => (a:ℝ) • glue (2^n) c.dy (s*a),
    fun s => op (glue (2^n) c.mat (s*a)),c.green a,c.source a,M,δ,ε,B,
    hr,hm,he,hb,cy.1,cy.2,init,?_,fun t ht => (ck t ht).1,fun t ht => (ck t ht).2,
    ?_,?_,?_,test⟩
  · intro s hs z hz
    rw [direction,mass]
    exact c.remainder ok hr hb (addr s) (BlockMesh.unit (bound s (Ico_subset_Icc_self hs))) z hz
  · exact fun t ht => c.diagonal_bound ok (addr t) (BlockMesh.unit (bound t ht))
  · intro t ht s hs
    exact c.size ok hm (addr t) (BlockMesh.mono _ (mul_le_mul_of_nonneg_right hs.2 ha.le))
      (BlockMesh.unit (bound t ht)) (BlockMesh.unit (bound s (Icc_subset_Icc_right ht.2 hs)))
  · intro t ht s hs
    exact c.source_bound ok he (addr t) (BlockMesh.mono _ (mul_le_mul_of_nonneg_right hs.2.le ha.le))
      (BlockMesh.unit (bound t ht))
      (BlockMesh.unit (bound s (Icc_subset_Icc_right ht.2 (Ico_subset_Icc_self hs))))

end ThreeBody.BlockColumns.Arrays
