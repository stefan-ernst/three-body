module

public import ThreeBody.EndpointFeatureCut
public import ThreeBody.EndpointMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One changing rational basis on a lifted pair. Its dual gives the
actual inequalities. The hidden set U enters only the invariant. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull
open BlockArc Storage MvPolynomial
open BlockLearn (Table realRow ulp ulp_pos)
open EndpointRelation (Form holds)

abbrev Target := Z → Z → Prop
abbrev Family (b : ℕ) := Fin b → SignPoly
variable {b a : ℕ} (f : Family b)

def φ (x y : Z) := fun i => eval (Sum.elim x y) ((f i).map (algebraMap ℚ ℝ))

def TestOn (a : ℕ) (U : Target) (P : Functional b) :=
  Height P a ∧ ∀ x y, U x y → |P (φ f x y)| ≤ 1

def outer (a : ℕ) (U : Target) (x y : Z) :=
  ∀ P, TestOn f a U P → |P (φ f x y)| ≤ 6*b+1

structure Good (a : ℕ) (U : Target) (t : Samples b) : Prop where
  basis : t.Valid a
  small : ∀ P, TestOn f a U P → ∀ i, |P (realRow (t.rows i))| ≤ 2

def weight (t : Samples b) (i : Fin b) : SignPoly := ∑ k, f k * C (t.dual k i)
def form (t : Samples b) : Form := [EndpointForms.box 3 (weight f t)]
def mix (t : Samples b) (z : Fin b → ℝ) (i : Fin b) := ∑ k, z k * (t.dual k i : ℝ)

theorem form_iff (t : Samples b) (x y : Z) :
    holds (form f t) x y ↔ ∀ i, |mix t (φ f x y) i| ≤ 3 := by
  simp only [holds,form,List.mem_singleton,exists_eq_left,EndpointForms.box_iff]
  simp [weight,φ,mix]

variable {f} {U : Target} {t : Samples b} {x y : Z}

theorem start : Good f a U (Table.initial a none) := by
  refine ⟨Table.start _ _,fun P h i => ?_⟩
  have d := h.1.dummy 0 (none : Option BlockCheck.Answer) i
  simp only [Nat.add_zero,ulp,pow_zero,div_one] at d
  exact d.trans (by norm_num)

theorem Good.inside (g : Good f a U t) (h : holds (form f t) x y) : outer f a U x y := by
  have dual (k j : Fin b) : ∑ i, (t.dual k i : ℝ) * (t.rows i j : ℝ) =
      if j = k then 1 else 0 := by
    have eq := congrFun (g.basis.duality k) j
    rw [BlockLearn.mix_apply,Pi.single_apply] at eq
    by_cases e : j = k <;> simp [e] at eq ⊢ <;> exact_mod_cast eq
  have eq : ∑ i, mix t (φ f x y) i • realRow (t.rows i) = φ f x y := by
    funext j
    simp only [mix,realRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,dual]
    simp
  intro P hp
  exact EndpointDomain.power_guard (k := 1) (r := 1) (u := P (φ f x y))
    (s := 6*b+1) (fun i => realRow (t.rows i)) _ P one_ne_zero (by positivity)
    ((form_iff ..).mp h) (by simpa using g.small P hp) (by simp [eq]) (by simp)

def precision (b a : ℕ) := b + (a + (b*b+a*b))

private theorem change_sum {u v w : Fin b → ℝ}
    (close : ∀ i, |u i - v i| ≤ ulp (precision b a))
    (size : ∀ i, |w i| ≤ 2^(a+(b*b+a*b))) :
    |(∑ i, u i * w i) - ∑ i, v i * w i| ≤ 1 := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (g := fun _ => ulp (precision b a) * 2^(a+(b*b+a*b)))
    (fun i _ => by
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (close i) (size i) (abs_nonneg _) (ulp_pos _).le)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ulp,one_div,
    inv_mul_eq_div,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,precision,pow_add _ b]
  have h : (b:ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  exact mul_le_mul_of_nonneg_right h (by positivity)

variable {r : BlockLearn.Row b}

theorem pivot_exists (g : Good f a U t)
    (close : ∀ i, |φ f x y i - realRow r i| ≤ ulp (precision b a))
    (miss : ¬ holds (form f t) x y) : ∃ j, BlockLearn.pick (t.solve r) = some j := by
  cases e : BlockLearn.pick (t.solve r) with
  | some j => exact ⟨j,rfl⟩
  | none =>
    apply (miss ((form_iff ..).mpr ?_)).elim
    intro i
    have diff : |mix t (φ f x y) i - (t.solve r i:ℝ)| ≤ 1 := by
      simp only [mix,Table.solve,BlockTrain.Net.tabulate_eq,BlockLearn.mix_apply,
        Rat.cast_sum,Rat.cast_mul]
      apply change_sum close
      intro j
      have bd := Features.dual_bound g.basis j i
      exact_mod_cast bd.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Nat.le_add_left _ a))
    have bd : |(t.solve r i:ℝ)| ≤ 2 := by exact_mod_cast BlockLearn.small e i
    linarith [abs_sub_abs_le_abs_sub (mix t (φ f x y) i) (t.solve r i)]

theorem Good.insert (g : Good f a U t) (mem : U x y) (unit : ∀ i, |r i| ≤ 1)
    (close : ∀ i, |φ f x y i - realRow r i| ≤ ulp (precision b a))
    {j} (piv : BlockLearn.pick (t.solve r) = some j) :
    Good f a U (t.replace r j none) := by
  refine ⟨Table.valid_replace _ g.basis unit piv _,fun P hp i => ?_⟩
  by_cases e : i = j
  · subst i
    simp only [Table.replace,Matrix.updateRow_self]
    have expand (z : Fin b → ℝ) : P z = ∑ k, z k * P (Pi.single k 1) := by
      conv => lhs; rw [← Finset.univ_sum_single z,map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show Pi.single k (z k) = z k • (Pi.single k (1:ℝ)) by
        funext l; by_cases e : l = k <;> simp [e],map_smul,smul_eq_mul]
    have diff : |P (φ f x y) - P (realRow r)| ≤ 1 := by
      rw [expand,expand]
      exact change_sum close fun k => (hp.1 k).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))
    rw [abs_sub_comm] at diff
    linarith [hp.2 x y mem,abs_sub_abs_le_abs_sub (P (realRow r)) (P (φ f x y))]
  · simpa only [Table.replace,Matrix.updateRow_ne e] using g.small P hp i

end ThreeBody.EndpointDiscovery.Hull
