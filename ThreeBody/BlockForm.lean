module
public import ThreeBody.BlockCheckWidth
public import ThreeBody.ChartMass
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. Interpret the sparse test on each address as a formal
polynomial. Keep the two time variables distinct except on the diagonal.
This permits cancellation before estimating the coefficient norm. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Form
open BlockArc BlockTrain BlockColumns MvPolynomial Chart
abbrev Axis := Option (Option Coord)
abbrev P := MvPolynomial Axis ℝ
abbrev dst : Axis := none
abbrev src : Axis := some none
abbrev err (i : Coord) : Axis := some (some i)
def rat : ℚ →+* P := C.comp (Rat.castHom ℝ)

def code (e : Power) : Axis →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | none => e.1
    | some none => e.2.1
    | some (some i) => e.2.2 i

theorem inj : Function.Injective code := by
  intro e d h
  exact Prod.ext (DFunLike.congr_fun h dst)
    (Prod.ext (DFunLike.congr_fun h src) (funext fun i => DFunLike.congr_fun h (err i)))

def term (t : Axis) (e : Power) (a : ℚ) : P :=
  rat a * X t ^ e.1 * X src ^ e.2.1 * ∏ i, X (err i)^e.2.2 i

theorem term_eq (e : Power) (a : ℚ) :
    term dst e a = monomial (code e) (a:ℝ) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_option,Fintype.prod_option]
  simp only [term,mul_assoc]
  rfl

variable {n : ℕ}
def form (t : Axis) (w : Word n) : Poly n → P
  | [] => 0
  | a::p => term t a.1 (a.2.read w) + form t w p

theorem read_coeff (p : Poly n) (w : Word n) (e : Power) :
    (form dst w p).coeff (code e) = ((Poly.coeff e p).read w : ℝ) := by
  induction p with
  | nil => simp [form,Poly.coeff]
  | cons a p ih =>
    rw [form,term_eq,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_monomial,ih]
    by_cases h : e = a.1 <;> simp [Poly.coeff,h,inj.eq_iff,eq_comm]

theorem small {p : Poly n} {b : ℚ} {B : ℕ} (hb : 0 ≤ b)
    (size : (Poly.keys p).card ≤ B)
    (h : ∀ i < 2^n, ∀ j ≤ i, ∀ k < 2^n,
      (4:ℝ)^n * B * mass (form dst (word n i j k) p) ≤ b) : BlockCheck.Small p b := by
  refine ⟨hb,fun i hi j hj k hk e _ => ?_⟩
  have le := coeff_le_mass (form dst (word n i j k) p) (code e)
  rw [read_coeff] at le
  have step : (4:ℝ)^n * (Poly.keys p).card * |((Poly.coeff e p).read (word n i j k):ℝ)| ≤ b :=
    le_trans (by gcongr) (h i hi j hj k hk)
  have sqle := pow_le_pow_left₀ (by positivity) step 2
  rw [mul_pow,mul_pow,← pow_mul,mul_comm n, pow_mul, sq_abs] at sqle
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact le_trans (by gcongr; norm_num) sqle

variable (t : Axis) (w : Word n)

@[simp] theorem add (p q : Poly n) : form t w (p ++ q) = form t w p + form t w q := by
  induction p <;> simp_all [form,add_assoc]

@[simp] theorem mul (p q : Poly n) : form t w (Poly.mul p q) = form t w p * form t w q := by
  induction p with
  | nil => simp [form,Poly.mul]
  | cons a p ih =>
    rw [Poly.mul,List.flatMap_cons,add,← Poly.mul,ih,form,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [form]
    | cons b q ih =>
      rw [List.map_cons,form,ih,form,mul_add,Net.read_times]
      simp only [term,Prod.fst_add,Prod.snd_add,Pi.add_apply,pow_add,
        map_mul,Finset.prod_mul_distrib]
      ring

@[simp] theorem constant (a : ℚ) : form t w (Poly.const a) = rat a := by
  simp [Poly.const,form,term]
@[simp] theorem variableX (i : Coord) : form t w (Poly.varX i) = X (err i) := by
  simp only [Poly.varX,form,term,Net.read_single,map_one,pow_zero,one_mul,add_zero]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp
@[simp] theorem scaled (a : ℚ) (p : Poly n) : form t w (Poly.scale a p) = rat a * form t w p := by
  simp [Poly.scale]
@[simp] theorem sub (p q : Poly n) : form t w (Poly.sub p q) = form t w p - form t w q := by
  simp [Poly.sub,sub_eq_add_neg]
@[simp] theorem three (f : Body → Poly n) : form t w (sum3 f) = ∑ i, form t w (f i) := by
  simp [sum3,Fin.sum_univ_three,add_assoc]
@[simp] theorem coords (f : Coord → Poly n) : form t w (sumZ f) = ∑ i, form t w (f i) := by
  simp only [sumZ,add,three,Fintype.sum_sum_type,Fintype.sum_prod_type]

theorem field_eq (m : Body → ℚ) (z : Coord → Poly n) (i : Coord) :
    form t w (rhs m z i) = field (rat ∘ m) (fun j => form t w (z j)) i := by
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e
  · rfl
  · rw [rhs,field,three]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp [cube,pos,pow_succ]
  · simp [rhs,field,cube,pos,vel,pow_succ]

theorem diagonal (p : Poly n) (i j k : ℕ) :
    form dst (word n i j k) (Poly.diag p) = form src (word n j j k) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [Poly.diag,List.map_cons,form,← Poly.diag,ih,form,Net.read_map]
    simp only [term,pow_zero,mul_one,pow_add,mul_assoc]
    rfl

theorem derivative (p : Poly n) :
    form dst w (Poly.derivV p) = pderiv src (form dst w p) := by
  induction p with
  | nil => simp [Poly.derivV,form]
  | cons a p ih =>
    rw [form,map_add,term_eq,pderiv_monomial,Poly.derivV,List.filter_cons]
    have shift : code a.1 - Finsupp.single src 1 = code (a.1.1,a.1.2.1-1,a.1.2.2) := by
      ext i
      rcases i with _|(_|i) <;>
        simp [code,src]
    rw [shift,show code a.1 src = a.1.2.1 from rfl]
    split
    · rw [List.map_cons,form,← Poly.derivV,ih,term_eq,Net.read_times,Net.read_single,
        Rat.cast_mul,Rat.cast_natCast,mul_comm]
    · rename_i h
      simp only [bne_iff_ne,not_not] at h
      rw [← Poly.derivV,ih,h]
      simp

end ThreeBody.BlockLearn.Form
