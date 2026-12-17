module
public import ThreeBody.BlockArc
public import ThreeBody.BlockTrain
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-69. Sparse local polynomials with rational bit products as
coefficients. The last 21 indeterminates parametrize a unit error box.
Collect like powers *before* squaring, including on the diagonal. -/
@[expose] public section
namespace ThreeBody.BlockTrain
open BlockArc Set
abbrev Power := ℕ × ℕ × (Coord → ℕ)
abbrev Poly (n : ℕ) := List (Power × Net n)
variable {n : ℕ}

namespace Poly

noncomputable def mon (e : Power) (u v : ℝ) (x : Z) :=
  u^e.1 * v^e.2.1 * ∏ i, x i ^ e.2.2 i

noncomputable def val : Poly n → Word n → ℝ → ℝ → Z → ℝ
  | [],_,_,_,_ => 0
  | t :: p,w,u,v,x => (t.2.read w : ℝ) * mon t.1 u v x + val p w u v x

def const (q : ℚ) : Poly n := [(0,Net.single q)]
def varX (i : Coord) : Poly n := [((0,0,Pi.single i 1),Net.single 1)]
def mul (p q : Poly n) : Poly n :=
  p.flatMap fun t => q.map fun s => (t.1+s.1,t.2.times s.2)
def scale (q : ℚ) (p : Poly n) := mul (const q) p
def sub (p q : Poly n) := p ++ scale (-1) q

def coeff (e : Power) : Poly n → Net n
  | [] => Net.single 0
  | t :: p => if e = t.1 then t.2.plus (coeff e p) else coeff e p

def keys (p : Poly n) := (p.map Prod.fst).toFinset

def test (mask : Net n) (p : Poly n) (b : ℚ) : Bool :=
  decide (0 ≤ b ∧ ∀ e ∈ keys p,
    ((keys p).card : ℚ)^2 * (mask.times (coeff e p)).energy ≤ b^2)

def derivV (p : Poly n) : Poly n := (p.filter fun t => t.1.2.1 != 0).map fun t =>
  ((t.1.1,t.1.2.1-1,t.1.2.2),(Net.single t.1.2.1).times t.2)
def diag (p : Poly n) : Poly n := p.map fun t =>
  ((0,t.1.1+t.1.2.1,t.1.2.2),t.2.map fun d => (d.2.1,d.2.1,d.2.2))
def boundary (p : Poly n) (old : Bool) : Poly n := p.map fun t =>
  ((t.1.1,0,t.1.2.2),(Net.single ((if old then 1 else 0 : ℚ)^t.1.2.1)).times
    (t.2.map fun d => (d.1,if old then d.2.2 else d.2.1,d.2.2)))

def atPoint : Poly n → Word n → ℚ → ℚ → ℚ
  | [],_,_,_ => 0
  | t :: p,w,u,v => t.2.atWord w * (u^t.1.1 * v^t.1.2.1 *
      ∏ i, (0 : ℚ) ^ t.1.2.2 i) + atPoint p w u v

variable (p q : Poly n) (w : Word n) (u v : ℝ) (x : Z)

@[simp] theorem val_const (a : ℚ) : val (const a) w u v x = a := by
  simp [const,val,mon]

@[simp] theorem val_varX (i : Coord) : val (varX i) w u v x = x i := by
  simp only [varX,val,mon,Net.read_single,Rat.cast_one,pow_zero,one_mul,add_zero]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

@[simp] theorem val_add : val (p ++ q) w u v x = val p w u v x + val q w u v x := by
  induction p with
  | nil => simp [val]
  | cons t p ih => simp [val,ih,add_assoc]

theorem mon_add (e f : Power) : mon (e+f) u v x = mon e u v x * mon f u v x := by
  simp only [mon,Prod.fst_add,Prod.snd_add,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  ring

@[simp] theorem val_mul : val (mul p q) w u v x = val p w u v x * val q w u v x := by
  induction p with
  | nil => simp [mul,val]
  | cons t p ih =>
    rw [mul,List.flatMap_cons,val_add,← mul,ih,val,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [val]
    | cons s q ih =>
      rw [List.map_cons,val,ih,val,Net.read_times,Rat.cast_mul,mon_add]
      ring

@[simp] theorem val_scale (a : ℚ) :
    val (scale a p) w u v x = a * val p w u v x := by simp [scale]
@[simp] theorem val_sub :
    val (sub p q) w u v x = val p w u v x - val q w u v x := by simp [sub,sub_eq_add_neg]

theorem collect (s : Finset Power) (h : keys p ⊆ s) :
    val p w u v x = ∑ e ∈ s, ((coeff e p).read w : ℝ) * mon e u v x := by
  induction p with
  | nil => simp [val,coeff]
  | cons t p ih =>
    simp only [keys,List.map_cons,List.toFinset_cons,Finset.insert_subset_iff] at h
    rw [val,ih h.2]
    conv_lhs =>
      lhs
      rw [← Finset.sum_ite_eq' s t.1 (fun e => (t.2.read w : ℝ)*mon e u v x) |>.trans
        (ite_eq_left h.1)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e = t.1
    · simp [he,coeff,add_mul]
    · simp [he,coeff]

theorem mon_le (e : Power) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (hx : ‖x‖ ≤ 1) :
    |mon e u v x| ≤ 1 := by
  rw [mon,abs_mul,abs_mul,Finset.abs_prod]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans ?_
  · apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    rw [abs_pow]
    apply pow_le_one₀ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans hx
  · rw [abs_of_nonneg (pow_nonneg hu.1 _),abs_of_nonneg (pow_nonneg hv.1 _)]
    exact (mul_le_of_le_one_right (pow_nonneg hu.1 _) (pow_le_one₀ hv.1 hv.2)).trans
      (pow_le_one₀ hu.1 hu.2)

theorem certified {mask : Net n} {b : ℚ} (ok : test mask p b = true)
    (active : mask.read w = 1) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (hx : ‖x‖ ≤ 1) :
    |val p w u v x| ≤ b := by
  obtain ⟨hb,h⟩ := of_decide_eq_true ok
  rw [collect p w u v x (keys p) (Finset.Subset.refl _)]
  rcases (keys p).eq_empty_or_nonempty with empty|ne
  · simp [empty,hb]
  have hn : (0:ℝ) < (keys p).card := by exact_mod_cast Finset.card_pos.mpr ne
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (g := fun _ => (b : ℝ) / (keys p).card) ?_).trans
  · rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  intro e he
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (mon_le u v x e hu hv hx)).trans
  have bd := (mul_le_mul_of_nonneg_left ((mask.times (coeff e p)).pointwise w)
    (sq_nonneg _)).trans (h e he)
  rw [Net.read_times,active,one_mul,← mul_pow] at bd
  have l := le_of_sq_le_sq bd hb
  have l' := le_of_sq_le_sq (by rw [neg_sq]; exact bd :
    (-((keys p).card * (coeff e p).read w)) ^ 2 ≤ b^2) hb
  rw [le_div_iff₀ hn,mul_comm,← abs_of_pos hn,← abs_mul]
  exact_mod_cast abs_le.mpr ⟨neg_le.mp l',l⟩

theorem atPoint_eq (s t : ℚ) : (atPoint p w s t : ℝ) = val p w s t 0 := by
  induction p with
  | nil => simp [atPoint,val]
  | cons a p ih => simp [atPoint,val,mon,ih,Net.atWord_eq]

theorem deriv (t h : ℝ) :
    HasDerivAt (fun s => val p w u (s*h-v) x) (h * val (derivV p) w u (t*h-v) x) t := by
  induction p with
  | nil => simpa [val,derivV] using hasDerivAt_const t (0:ℝ)
  | cons a p ih =>
    have d := (((hasDerivAt_id' t).mul_const h).sub_const v).pow a.1.2.1
    apply ((((d.const_mul (u^a.1.1)).mul_const (∏ i, x i ^ a.1.2.2 i)).const_mul
      (a.2.read w : ℝ)).add ih).congr_deriv
    by_cases h0 : a.1.2.1 = 0
    · simp [derivV,h0]
    · simp only [derivV,List.filter_cons, bne_iff_ne,h0,ne_eq,not_false_eq_true,
        ite_true,List.map_cons,val,mon,Net.read_times,Net.read_single,Rat.cast_mul,
        Rat.cast_natCast]
      ring

theorem val_diag (i j k : ℕ) :
    val (diag p) (word n i j k) u v x = val p (word n j j k) v v x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [diag,List.map_cons,val,← diag,ih,val,Net.read_map]
    simp only [mon,pow_add,pow_zero,one_mul]
    rfl

theorem val_boundary (i j k : ℕ) (old : Bool) :
    val (boundary p old) (word n i j k) u v x =
      val p (word n i (if old then k else j) k) u (if old then 1 else 0) x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [boundary,List.map_cons,val,← boundary,ih,val,Net.read_times,Net.read_single,Net.read_map]
    have eq : (fun d : Digit => (d.1,if old then d.2.2 else d.2.1,d.2.2)) ∘ word n i j k =
        word n i (if old then k else j) k := by cases old <;> rfl
    rw [eq]
    cases old <;> simp [mon]
    ring

end Poly
end ThreeBody.BlockTrain
