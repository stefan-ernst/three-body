module

public import ThreeBody.BlockResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-67. Outer sparse polynomials in normalized launch variables.
Each collected coefficient is a TB-69 polynomial network. -/
@[expose] public section
namespace ThreeBody.BoxCheck
open BlockArc BlockTrain BlockColumns Set

abbrev Param := Fin 12 → ℝ
abbrev Key := Fin 12 → ℕ
abbrev Family (n : ℕ) := List (Key × Poly n)
variable {n : ℕ}

noncomputable def weight (z : Param) (e : Key) := ∏ i, z i ^ e i
noncomputable def value (z : Param) (w : Word n) (u v : ℝ) (x : Z) : Family n → ℝ
  | [] => 0
  | (e,p)::ps => weight z e * Poly.val p w u v x + value z w u v x ps

def single (p : Poly n) : Family n := [(0,p)]
def num (a : ℚ) : Family n := single (Poly.const a)
def times (p q : Family n) : Family n :=
  p.flatMap fun t => q.map fun s => (t.1+s.1,Poly.mul t.2 s.2)
def scale (a : ℚ) (p : Family n) := times (num a) p
def diff (p q : Family n) := p ++ scale (-1) q
def three (f : Body → Family n) := f 0 ++ f 1 ++ f 2
def sum (f : Coord → Family n) :=
  three (fun i => three fun k => f (.inl (.inl (i,k)))) ++
  three (fun i => three fun k => f (.inl (.inr (i,k)))) ++
  three (fun e => f (.inr e))
def third (p : Family n) := times (times p p) p
def force (m : Body → ℚ) (z : Coord → Family n) : Coord → Family n
  | .inl (.inl (i,k)) => vel z i k
  | .inl (.inr (i,k)) => three fun j => if i = j then num 0 else
      times (scale (m j) (diff (pos z j k) (pos z i k))) (third (z (.inr (edgeId i j))))
  | .inr e => times (scale (-1) (third (z (.inr e)))) (three fun k =>
      times (diff (pos z (right e) k) (pos z (left e) k))
        (diff (vel z (right e) k) (vel z (left e) k)))

def keys (p : Family n) := (p.map Prod.fst).toFinset
def collect (e : Key) : Family n → Poly n
  | [] => []
  | (k,p)::ps => if e = k then p ++ collect e ps else collect e ps

def bounded (p : Family n) (b : ℚ) : Bool :=
  decide (0 ≤ b ∧ ∀ e ∈ keys p, Poly.test order (collect e p) (b / (keys p).card) = true)

def initial (p : Family n) (e : Key) : ℚ :=
  Poly.atPoint (collect e p) (word n 0 0 0) 0 0
def cost (p : Family n) : ℚ := ∑ e ∈ keys p, |initial p e|

variable (z : Param) (w : Word n) (u v : ℝ) (x : Z) (p q : Family n)

@[simp] theorem value_single (a : Poly n) :
    value z w u v x (single a) = Poly.val a w u v x := by simp [single,value,weight]
@[simp] theorem value_num (a : ℚ) :
    value z w u v x (num a) = a := by simp [num]
@[simp] theorem value_add :
    value z w u v x (p ++ q) = value z w u v x p + value z w u v x q := by
  induction p with
  | nil => simp [value]
  | cons a p ih => simp [value,ih,add_assoc]

@[simp] theorem value_times :
    value z w u v x (times p q) = value z w u v x p * value z w u v x q := by
  induction p with
  | nil => simp [times,value]
  | cons a p ih =>
    rw [times,List.flatMap_cons,value_add,← times,ih,value,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [value]
    | cons b q ih =>
      rw [List.map_cons,value,ih,value,Poly.val_mul]
      simp only [weight,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
      ring

@[simp] theorem value_scale (a : ℚ) :
    value z w u v x (scale a p) = a * value z w u v x p := by simp [scale]
@[simp] theorem value_diff :
    value z w u v x (diff p q) = value z w u v x p - value z w u v x q := by
  simp [diff,sub_eq_add_neg]
@[simp] theorem value_three (f : Body → Family n) :
    value z w u v x (three f) = ∑ i, value z w u v x (f i) := by
  simp [three,Fin.sum_univ_three,add_assoc]
@[simp] theorem value_sum (f : Coord → Family n) :
    value z w u v x (sum f) = ∑ i, value z w u v x (f i) := by
  simp only [sum,value_add,value_three,Fintype.sum_sum_type,Fintype.sum_prod_type]
theorem value_force (m : Body → ℚ) (f : Coord → Family n) (l : Coord) :
    value z w u v x (force m f l) =
      field (fun i => (m i:ℝ)) (fun i => value z w u v x (f i)) l := by
  rcases l with ((⟨i,k⟩|⟨i,k⟩)|e)
  · rfl
  · rw [force,field,value_three]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp [third,pos,pow_succ]
  · simp [force,field,third,pos,vel,pow_succ]

theorem regroup (s : Finset Key) (h : keys p ⊆ s) :
    value z w u v x p = ∑ e ∈ s, weight z e * Poly.val (collect e p) w u v x := by
  induction p with
  | nil => simp [value,collect,Poly.val]
  | cons t p ih =>
    simp only [keys,List.map_cons,List.toFinset_cons,Finset.insert_subset_iff] at h
    rw [value,ih h.2]
    conv_lhs =>
      lhs
      rw [← Finset.sum_ite_eq' s t.1 (fun e => weight z e * Poly.val t.2 w u v x) |>.trans
        (ite_eq_left h.1)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e = t.1 <;> simp [he,collect,mul_add]

theorem unit_weight (hz : ‖z‖ ≤ 1) (e : Key) : |weight z e| ≤ 1 := by
  rw [weight,Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hz)

theorem certified {b : ℚ} (ok : bounded p b = true) (active : order.read w = 1)
    (hz : ‖z‖ ≤ 1) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (hx : ‖x‖ ≤ 1) :
    |value z w u v x p| ≤ b := by
  obtain ⟨hb,h⟩ := of_decide_eq_true ok
  rw [regroup z w u v x p (keys p) (Finset.Subset.refl _)]
  rcases (keys p).eq_empty_or_nonempty with empty|ne
  · simp [empty,hb]
  have hn : (0:ℝ) < (keys p).card := by exact_mod_cast Finset.card_pos.mpr ne
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (g := fun _ => (b : ℝ) / (keys p).card) ?_).trans
  · rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  intro e he
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (unit_weight z hz e)).trans
  simpa only [Rat.cast_div,Rat.cast_natCast] using
    Poly.certified _ _ _ _ _ (h e he) active hu hv hx

theorem start_bound (hz : ‖z‖ ≤ 1) :
    |value z (word n 0 0 0) 0 0 0 p| ≤ cost p := by
  rw [regroup z _ _ _ _ p (keys p) (Finset.Subset.refl _),cost,Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul,initial,Rat.cast_abs,Poly.atPoint_eq,Rat.cast_zero]
  exact mul_le_of_le_one_left (abs_nonneg _) (unit_weight z hz e)

end ThreeBody.BoxCheck
