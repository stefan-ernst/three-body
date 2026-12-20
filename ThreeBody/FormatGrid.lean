module
public import ThreeBody.FormatContact
public import ThreeBody.PredictionGrid
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-154. Count on the actual translated grid. The good set may
depend on B arbitrarily, and is chosen before the exceptional sets. -/
@[expose] public noncomputable section
namespace ThreeBody.FormatGrid
open PredictionTarget MvPolynomial Finset
open scoped NNRat

def row (a : Anchor) (B : ℕ) (i : Address B) : Row :=
  fun j => (point a B i j : ℂ)

private theorem injective (a : Anchor) (B : ℕ) : Function.Injective (row a B) := by
  intro i k eq
  exact injective_point a B (funext fun j => Rat.cast_injective (congrFun eq j))

/-- No factor of twelve: the grid widths agree, though the twelve sets
of inputs in general differ. -/
theorem zeros (a : Anchor) (B : ℕ) {p : Poly 12} (hp : p ≠ 0)
    (H : Finset (Address B)) (vanish : ∀ i ∈ H, eval (row a B i) p = 0) :
    H.card ≤ p.totalDegree * (2^B)^11 := by
  classical
  let axis := fun j (l : Fin (2^B)) => (a j : ℂ) + l.val / (2:ℂ)^B
  let S := fun j => univ.image (axis j)
  have count (j) : (S j).card = 2^B := by
    have inj : Function.Injective (axis j) := by
      intro l k eq
      unfold axis at eq
      rw [add_right_inj,div_left_inj₀ (by norm_num : (2:ℂ)^B ≠ 0)] at eq
      exact Fin.ext (by exact_mod_cast eq)
    simp [S,card_image_of_injective _ inj]
  let Z := (Fintype.piFinset S).filter fun x => eval x p = 0
  have sub : H.image (row a B) ⊆ Z := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
      mem_image.mpr ⟨i j,mem_univ _,?_⟩,vanish i hi⟩
    simp [axis,row,point]
  have size : H.card ≤ Z.card := by
    rw [← card_image_of_injective _ (injective a B)]
    exact card_le_card sub
  let N : ℚ≥0 := 2^B
  have pos : 0 < N := by unfold N; positivity
  have prob : (Z.card : ℚ≥0)/N^12 ≤ p.totalDegree/N := by
    have h := schwartz_zippel_sup_sum hp S
    simp only [count,Nat.cast_pow,Nat.cast_ofNat,prod_const,card_univ,Fintype.card_fin] at h
    apply h.trans
    apply Finset.sup_le
    intro e he
    have bound := le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at bound
    rw [← sum_div,← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast bound) pos.le
  have bound : (Z.card:ℚ≥0) ≤ p.totalDegree * N^11 := by
    apply le_of_mul_le_mul_right _ pos
    simpa only [pow_succ N 11,mul_assoc] using (div_le_div_iff₀ (by positivity) pos).mp prob
  unfold N at bound
  exact size.trans (by exact_mod_cast bound)

variable {B s : ℕ} {η : ℝ} {G : Finset (Address B)}

theorem fraction (a : Anchor) (eta : 0 < η) (big : η * ((2:ℝ)^B)^12 ≤ G.card)
    {p : Poly 12} (hp : p ≠ 0) (H : Finset (Address B))
    (vanish : ∀ i ∈ H, eval (row a B i) p = 0) :
    η * 2^B * H.card ≤ (p.totalDegree:ℝ) * G.card := by
  have z : (H.card:ℝ) ≤ p.totalDegree * ((2:ℝ)^B)^11 := by
    exact_mod_cast zeros a B hp H vanish
  apply (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ η * 2^B)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left big (by positivity))

theorem fixed (a : Anchor) {X : Row → Prop} (proper : Proper X) :
    ∃ D : ℕ, ∀ {B : ℕ} {η : ℝ} {G : Finset (Address B)}, 0 < η →
      η * ((2:ℝ)^B)^12 ≤ G.card → ∀ H ⊆ G, (∀ i ∈ H, X (row a B i)) →
        η * 2^B * H.card ≤ (D:ℝ) * G.card := by
  obtain ⟨p,hp,h⟩ := proper
  exact ⟨p.totalDegree,fun eta big H _ hit => fraction a eta big hp H fun i hi =>
    h _ (hit i hi)⟩

theorem formats (contact : Contact) (elim : Eliminate) (a : Anchor)
    (eta : 0 < η) (big : η * ((2:ℝ)^B)^12 ≤ G.card)
    (F : Finset (Problem s)) (codes : F.card ≤ 2^s) (proper : ∀ f ∈ F, Proper f.hits)
    (H : Finset (Address B)) (hit : ∀ i ∈ H, ∃ f ∈ F, f.hits (row a B i)) :
    η * 2^B * H.card ≤ (budget s : ℝ) * G.card := by
  obtain ⟨p,hp,deg,all⟩ := exceptional contact elim F codes proper
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr deg) (Nat.cast_nonneg G.card))
  apply fraction a eta big hp
  intro i hi
  obtain ⟨f,hf,works⟩ := hit i hi
  exact all f hf _ works

/-- At the square-root budget all rows outside a relatively
exponentially small set avoid every template at once. -/
theorem growing (contact : Contact) (elim : Eliminate) (a : Anchor)
    (eta : 0 < η) (big : η * ((2:ℝ)^B)^12 ≤ G.card)
    (F : Finset (Problem (threshold B))) (codes : F.card ≤ 2^threshold B)
    (proper : ∀ f ∈ F, Proper f.hits) :
    ∃ H ⊆ G, η * 2^(B-B/2) * H.card ≤ (G.card:ℝ) ∧
      ∀ i ∈ G, i ∉ H → ∀ f ∈ F, ¬ f.hits (row a B i) := by
  classical
  let H := G.filter fun i => ∃ f ∈ F, f.hits (row a B i)
  refine ⟨H,filter_subset _ _,?_,fun i hi out f hf good =>
    out (mem_filter.mpr ⟨hi,f,hf,good⟩)⟩
  have h := formats contact elim a eta big F codes proper H fun _ hi => (mem_filter.mp hi).2
  have cap : (budget (threshold B):ℝ) ≤ 2^(B/2) := by exact_mod_cast threshold_budget B
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(B/2))
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _)))
  have eq : (2:ℝ)^(B-B/2)*2^(B/2) = 2^B := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [← eq]
  exact le_of_eq (by ring)

end ThreeBody.FormatGrid
