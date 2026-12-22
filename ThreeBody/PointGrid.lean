module

public import ThreeBody.CellScaleNodes
import Mathlib.Data.Vector.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-224. A uniform local estimate can be indexed by mesh depth.
Discard the short centered launch words before instantiating any query. -/
@[expose] public noncomputable section
namespace ThreeBody.PointGrid
open PredictionTarget BlockLearn Binary Filter MeasureTheory

def wire := (Wire.rat.table 3).pair
  (((Wire.rat.table 3).table 3).pair ((Wire.rat.table 3).table 3))

def word (μ : ℚ) (y : Launch) : Tape :=
  wire.put (masses μ, centered μ y 0, centered μ y 1)

private theorem recover {μ : ℚ} {y z : Launch} {s t : Tape}
    (eq : word μ y ++ s = word μ z ++ t) : y = z := by
  apply_fun wire.get at eq
  rw [word,word,wire.parse,wire.parse] at eq
  have h : ∀ b, centered μ y b = centered μ z b := by
    intro b
    have hc := (Prod.mk.inj (Prod.mk.inj eq).1).2
    fin_cases b
    · exact (Prod.mk.inj hc).1
    · exact (Prod.mk.inj hc).2
  funext j
  obtain ⟨⟨⟨b,i⟩,k⟩,rfl⟩ := index.surjective j
  rw [← relative μ y,← relative μ z,h]

/-- The self-delimiting launch prefix parses with arbitrary trailing
bits, so padding all short words to `B-1` is injective. -/
theorem short (μ : ℚ) (B : ℕ) (G : Finset Launch) :
    (G.filter (fun y => (word μ y).length < B)).card < 2^B := by
  cases B with
  | zero => simp
  | succ n =>
    let S := G.filter (fun y => (word μ y).length < n+1)
    let pad (y : S) : List.Vector Bool n :=
      ⟨word μ y.val ++ List.replicate (n-(word μ y.val).length) false, by
        rw [List.length_append,List.length_replicate,Nat.add_sub_of_le]
        exact Nat.le_of_lt_succ (Finset.mem_filter.mp y.property).2⟩
    have h : Function.Injective pad := fun _ _ he =>
      Subtype.ext (recover (congrArg Subtype.val he))
    have c := Fintype.card_le_of_injective _ ((Equiv.vectorEquivFin Bool n).injective.comp h)
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at c
    exact c.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))

private theorem loss {η : ℝ} (h : 0 < η) :
    ∀ᶠ B : ℕ in atTop, (2:ℝ)^B ≤ η/2 * (2^B)^12 := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (2/η))] with B hB
  have big := (div_le_iff₀ h).mp hB
  have one : 1 ≤ (2:ℝ)^B := one_le_pow₀ (by norm_num)
  have more := pow_le_pow_right₀ one (show 1 ≤ 11 by decide)
  rw [pow_one] at more
  rw [show 12 = 11+1 from rfl,pow_succ,← mul_assoc]
  exact le_mul_of_one_le_left (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right more h.le])

/-- `Ready` need only hold locally near each point, with its own
countable budget and onset. Select both before counting grid points. -/
theorem select (μ : ℚ) (Ready : ℕ → ℕ → Launch → Prop)
    {S : Set Relative} (pos : 0 < volume S)
    (near : ∀ x ∈ S, ∃ b : ℕ, ∀ᶠ B : ℕ in atTop, ∀ y : Launch,
      ‖flatten x - embed y‖ ≤ 1/2^B → Ready b B y) :
    ∃ (a : Anchor) (b : ℕ) (η : ℝ), 0 < η ∧ ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset Launch, G ⊆ mesh a B ∧ η * ((2:ℝ)^B)^12 ≤ G.card ∧
        ∀ y ∈ G, B ≤ (word μ y).length ∧ Ready b B y := by
  obtain ⟨a,b,η,hη,ev⟩ := CellScale.uniform_fraction
    (fun b B z => ∀ y, embed y = z → Ready b B y) pos (by
      intro x hx
      obtain ⟨b,hb⟩ := near x hx
      refine ⟨b,hb.mono ?_⟩
      rintro B hB _ hz y rfl
      exact hB y hz)
  refine ⟨a,b,η/2,by positivity,?_⟩
  filter_upwards [ev,loss hη] with B rows small
  obtain ⟨G,sz,ok⟩ := rows
  let F := G.image (point a B)
  have card : F.card = G.card := Finset.card_image_of_injective _ (injective_point a B)
  let bad := F.filter (fun y => (word μ y).length < B)
  have bd : (bad.card : ℝ) < 2^B := by exact_mod_cast short μ B F
  refine ⟨F \ bad,?_,?_,?_⟩
  · exact Finset.Subset.trans Finset.sdiff_subset (Finset.image_subset_image (Finset.subset_univ _))
  · have eq : (↑(F \ bad).card : ℝ) + bad.card = F.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ F)
    rw [card] at eq
    linarith
  · intro y hy
    obtain ⟨mem,keep⟩ := Finset.mem_sdiff.mp hy
    refine ⟨le_of_not_gt fun h => keep (Finset.mem_filter.mpr ⟨mem,h⟩),?_⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    exact ok i hi _ rfl

end ThreeBody.PointGrid
