module

public import ThreeBody.BoxPolynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity

/-! TB-67. Certify a continuous parameter family with exact joins and
four contracted polynomial inequalities. No sampled-launch premise. -/
@[expose] public section
namespace ThreeBody.BoxCheck
open BlockArc BlockColumns BlockTrain BlockMesh Set
variable {n : ℕ}

abbrev Lines (n : ℕ) := List (Key × Line n)
abbrev Pairs (n : ℕ) := List (Key × Pair n)
def lines (p : Lines n) : Family n := p.map fun t => (t.1,line t.2)
def pairs (p : Pairs n) : Family n := p.map fun t => (t.1,pair t.2)
def derivative (p : Family n) := p.map fun t => (t.1,Poly.derivV t.2)
def diagonal (p : Family n) := p.map fun t => (t.1,Poly.diag t.2)
def joined (p : Family n) := p.all fun t => joins t.2
def error (r : ℚ) (l : Coord) : Family n := scale r (single (Poly.varX l))

structure Data (n : ℕ) where
  Y : Coord → Lines n
  A : Coord → Coord → Lines n
  K : Coord → Coord → Pairs n

namespace Data
variable (c : Data n)

def defect (m : Body → ℚ) (σ a r : ℚ) (l : Coord) :=
  diff (diff (scale σ (force m (fun b => lines (c.Y b) ++ error r b) l))
    (scale a (derivative (lines (c.Y l))))) (sum fun b => times (lines (c.A l b)) (error r b))
def backward (a : ℚ) (l b : Coord) :=
  scale a (derivative (pairs (c.K l b))) ++
    sum (fun q => times (pairs (c.K l q)) (lines (c.A q b)))
def identityError (l b : Coord) :=
  diff (num (if l = b then 1 else 0)) (diagonal (pairs (c.K l b)))

def passes (m : Body → ℚ) (σ a r M ε B : ℚ) : Prop :=
  (∀ l, joined (lines (c.Y l)) = true) ∧
  (∀ l b, joined (pairs (c.K l b)) = true) ∧
  (∀ l, bounded (c.defect m σ a r l) B = true) ∧
  (∀ l b, bounded (pairs (c.K l b)) (M/21) = true) ∧
  (∀ l b, bounded (c.backward a l b) (ε/21) = true) ∧
  (∀ l b, bounded (c.identityError l b) (1/2/21) = true)

instance (m : Body → ℚ) (σ a r M ε B : ℚ) : Decidable (c.passes m σ a r M ε B) := by
  unfold passes
  infer_instance

noncomputable section
variable (z : Param)
def y (j : ℕ) (v : ℝ) : Z := fun l => value z (word n 0 j 0) 0 v 0 (lines (c.Y l))
def dy (j : ℕ) (v : ℝ) : Z :=
  fun l => value z (word n 0 j 0) 0 v 0 (derivative (lines (c.Y l)))
def mat (j : ℕ) (v : ℝ) : Mat := fun l b => value z (word n 0 j 0) 0 v 0 (lines (c.A l b))
def kernel (i : ℕ) (u : ℝ) (j : ℕ) (v : ℝ) : Mat :=
  fun l b => value z (word n i j 0) u v 0 (pairs (c.K l b))
def dk (i : ℕ) (u : ℝ) (j : ℕ) (v : ℝ) : Mat :=
  fun l b => value z (word n i j 0) u v 0 (derivative (pairs (c.K l b)))

theorem derived (p : Family n) (w : Word n) (u v t : ℝ) :
    HasDerivAt (fun s => value z w u (s-v) 0 p)
      (value z w u (t-v) 0 (derivative p)) t := by
  induction p with
  | nil => simpa [derivative,value] using hasDerivAt_const t (0:ℝ)
  | cons a p ih =>
    have h := Poly.deriv a.2 w u v 0 t 1
    simp only [mul_one,one_mul] at h
    exact (h.const_mul (weight z a.1)).add ih

theorem dy_at (j : ℕ) (s : ℝ) :
    HasDerivAt (fun t => c.y z j (t-j)) (c.dy z j (s-j)) s :=
  hasDerivAt_pi.mpr fun l => derived z (lines (c.Y l)) _ _ _ _

theorem dk_at (i : ℕ) (u : ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun t => op (c.kernel z i u j (t-j))) (op (c.dk z i u j (s-j))) s := by
  apply op.hasFDerivAt.comp_hasDerivAt (f := fun t => c.kernel z i u j (t-j))
  exact hasDerivAt_pi.mpr fun l => hasDerivAt_pi.mpr fun b => derived z (pairs (c.K l b)) _ _ _ _

theorem line_at (p : Lines n) (i j : ℕ) (u v : ℝ) (x : Z) :
    value z (word n i j 0) u v x (lines p) = value z (word n 0 j 0) 0 v 0 (lines p) ∧
    value z (word n i j 0) u v x (derivative (lines p)) =
      value z (word n 0 j 0) 0 v 0 (derivative (lines p)) := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons a p ih =>
    simp only [lines,derivative,List.map_cons,value,line_val,line_deriv] at *
    exact ⟨by rw [ih.1],by rw [ih.2]⟩

theorem line_link (p : Lines n) (ok : joined (lines p) = true)
    {i j : ℕ} (hi : i < 2^n) (hj : j < i) :
    value z (word n 0 j 0) 0 1 0 (lines p) = value z (word n 0 (j+1) 0) 0 0 0 (lines p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [lines,joined,List.map_cons,List.all_cons,Bool.and_eq_true] at ok
    rw [lines,List.map_cons,value,value,← lines,ih ok.2]
    rw [← one,← one,line_join i j a.2 ok.1 hi hj]

theorem pair_link (p : Pairs n) (ok : joined (pairs p) = true)
    {i j : ℕ} (hi : i < 2^n) (hj : j < i) {u : ℝ} (hu : u ∈ Icc 0 1) :
    value z (word n i j 0) u 1 0 (pairs p) = value z (word n i (j+1) 0) u 0 0 (pairs p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [pairs,joined,List.map_cons,List.all_cons,Bool.and_eq_true] at ok
    rw [pairs,List.map_cons,value,value,← pairs,ih ok.2]
    rw [← two,← two,pair_join i j u a.2 ok.1 hi hj hu]

theorem diag_at (p : Family n) (i : ℕ) (u : ℝ) :
    value z (word n i i 0) u u 0 (diagonal p) = value z (word n i i 0) u u 0 p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [diagonal,List.map_cons,value,Poly.val_diag,← diagonal,ih,value]

variable {z} {m : Body → ℚ} {σ a r M ε B : ℚ} {i j : ℕ} {u v : ℝ}

theorem remainder (ok : c.passes m σ a r M ε B) (hz : ‖z‖ ≤ 1)
    (hr : 0 < (r:ℝ)) (hb : 0 ≤ (B:ℝ)) (hj : j < 2^n) (hv : v ∈ Icc 0 1)
    (y' : Z) (near : ‖y' - c.y z j v‖ < r) :
    ‖(σ:ℝ) • field (fun l => (m l:ℝ)) y' - (a:ℝ) • c.dy z j v -
      op (c.mat z j v) (y' - c.y z j v)‖ ≤ B := by
  let X : Z := (r:ℝ)⁻¹ • (y' - c.y z j v)
  have hx : ‖X‖ ≤ 1 := by
    rw [show X = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr,mul_one]
    exact near.le
  have sx (l : Coord) : (r:ℝ) * X l = y' l - c.y z j v l := by simp [X,hr.ne']
  have atY (p : Lines n) := (line_at z p j j 0 v X).1
  have eq : (fun l => value z (word n j j 0) 0 v X (lines (c.Y l) ++ error r l)) = y' := by
    funext l
    rw [value_add,atY,error,value_scale,value_single,Poly.val_varX,sx,y,add_sub_cancel]
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun l => ?_
  have h := certified _ _ 0 v X _ (ok.2.2.1 l) (ordered j j 0 hj le_rfl)
    hz ⟨le_rfl,zero_le_one⟩ hv hx
  rw [defect,value_diff,value_diff,value_scale,value_force,eq,value_scale,
    (line_at z _ j j 0 v X).2,value_sum] at h
  simp only [value_times,atY,error,value_scale,value_single,Poly.val_varX,sx] at h
  rw [Real.norm_eq_abs]
  exact h

theorem size (ok : c.passes m σ a r M ε B) (hz : ‖z‖ ≤ 1) (hm : 0 ≤ (M:ℝ))
    (hi : i < 2^n) (hj : j ≤ i) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    ‖op (c.kernel z i u j v)‖ ≤ M := by
  refine matrix_bound _ _ hm fun l b => ?_
  have h := certified _ _ u v 0 _ (ok.2.2.2.1 l b) (ordered i j 0 hi hj) hz hu hv (by simp)
  push_cast at h
  exact h

theorem diagonal_bound (ok : c.passes m σ a r M ε B) (hz : ‖z‖ ≤ 1)
    (hi : i < 2^n) (hu : u ∈ Icc 0 1) :
    ‖1 - op (c.kernel z i u i u)‖ ≤ 1/2 := by
  have id : op (fun l b => if l = b then 1 else 0) = 1 := by
    ext x l
    rw [apply_op]
    simp
  rw [← id,← map_sub]
  refine matrix_bound _ _ (by norm_num) fun l b => ?_
  have h := certified _ _ u u 0 _ (ok.2.2.2.2.2 l b) (ordered i i 0 hi le_rfl) hz hu hu (by simp)
  rw [identityError,value_diff,value_num,diag_at,apply_ite Rat.cast] at h
  push_cast at h
  exact h

theorem source_bound (ok : c.passes m σ a r M ε B) (hz : ‖z‖ ≤ 1) (he : 0 ≤ (ε:ℝ))
    (hi : i < 2^n) (hj : j ≤ i) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    ‖(a:ℝ) • op (c.dk z i u j v) + op (c.kernel z i u j v) * op (c.mat z j v)‖ ≤ ε := by
  rw [Arrays.product,← map_smul,← map_add]
  refine matrix_bound _ _ he fun l b => ?_
  have h := certified _ _ u v 0 _ (ok.2.2.2.2.1 l b) (ordered i j 0 hi hj) hz hu hv (by simp)
  rw [backward,value_add,value_scale,value_sum] at h
  simp only [value_times,fun p => (line_at z p i j u v 0).1] at h
  push_cast at h
  exact h

def state (z : Param) (a s : ℝ) := glue (2^n) (c.y z) (s*a)
def green (z : Param) (a t s : ℝ) :=
  op (c.kernel z (idx (2^n) (t*a)) (frac (2^n) (t*a)) (idx (2^n) (s*a)) (frac (2^n) (s*a)))
def source (z : Param) (a t s : ℝ) :=
  a • op (c.dk z (idx (2^n) (t*a)) (frac (2^n) (t*a)) (idx (2^n) (s*a)) (frac (2^n) (s*a)))

def residual {input : Spatial.Input} {rev : Bool} {δ H : ℝ}
    (ok : c.passes m σ a r M ε B) (hz : ‖z‖ ≤ 1) (mass : input.m = fun i => (m i:ℝ))
    (direction : sign rev = (σ:ℝ)) (ha : 0 < (a:ℝ)) (len : H*a ≤ ↑(2^n : ℕ))
    (hr : 0 < (r:ℝ)) (hm : 0 ≤ (M:ℝ)) (he : 0 ≤ (ε:ℝ)) (hb : 0 ≤ (B:ℝ))
    (init : ‖graph input.p input.v - c.state z a 0‖ ≤ δ)
    (test : 2 * ((M:ℝ)*δ + H*(ε*r+(M:ℝ)*B)) < r) :
    Residual input rev H r (c.state z a) := by
  have hn : 0 < 2^n := by positivity
  have addr (s : ℝ) := index hn (s*(a:ℝ))
  have bound (t : ℝ) (ht : t ∈ Icc 0 H) : t*a ∈ Icc 0 (↑(2^n:ℕ):ℝ) :=
    ⟨mul_nonneg ht.1 ha.le,(mul_le_mul_of_nonneg_right ht.2 ha.le).trans len⟩
  have cy := clock (addr H) (fun j hj => funext fun l =>
    line_link z _ (ok.1 l) (addr H) hj) (c.dy_at z) ha len le_rfl
  have ck (t : ℝ) (ht : t ∈ Icc 0 H) :
      ContinuousOn (c.green z a t) (Icc 0 t) ∧
      ∀ s ∈ Ico 0 t, HasDerivWithinAt (c.green z a t) (c.source z a t s) (Ici s) s := by
    apply clock (f := fun j v => op (c.kernel z _ (frac (2^n) (t*a)) j v))
      (df := fun j v => op (c.dk z _ (frac (2^n) (t*a)) j v))
      (addr t) _ (c.dk_at z _ _) ha (bound t ht).2 le_rfl
    intro j hj
    exact congrArg op (funext fun l => funext fun b =>
      pair_link z _ (ok.2.1 l b) (addr t) hj (BlockMesh.unit (bound t ht)))
  refine ⟨fun s => (a:ℝ) • glue (2^n) (c.dy z) (s*a),
    fun s => op (glue (2^n) (c.mat z) (s*a)),c.green z a,c.source z a,M,δ,ε,B,
    hr,hm,he,hb,cy.1,cy.2,init,?_,fun t ht => (ck t ht).1,fun t ht => (ck t ht).2,
    ?_,?_,?_,test⟩
  · intro s hs z' h
    rw [direction,mass]
    exact c.remainder ok hz hr hb (addr s) (BlockMesh.unit (bound s (Ico_subset_Icc_self hs))) z' h
  · exact fun t ht => c.diagonal_bound ok hz (addr t) (BlockMesh.unit (bound t ht))
  · intro t ht s hs
    exact c.size ok hz hm (addr t) (BlockMesh.mono _ (mul_le_mul_of_nonneg_right hs.2 ha.le))
      (BlockMesh.unit (bound t ht)) (BlockMesh.unit (bound s (Icc_subset_Icc_right ht.2 hs)))
  · intro t ht s hs
    exact c.source_bound ok hz he (addr t) (BlockMesh.mono _ (mul_le_mul_of_nonneg_right hs.2.le ha.le))
      (BlockMesh.unit (bound t ht)) (BlockMesh.unit (bound s (Ico_subset_Icc_self
        (Ico_subset_Ico_right ht.2 hs))))

end
end Data
end ThreeBody.BoxCheck
