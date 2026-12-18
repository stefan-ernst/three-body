module

public import ThreeBody.PredictionInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. Exact rational mesh and a reduction of R16c to local,
single-query construction. No torus has to contain any mesh launch. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open PlanetaryBlocks MeasureTheory Filter Set

abbrev Address (B : ℕ) := Fin 12 → Fin (2^B)
def point (a : Anchor) (B : ℕ) (i : Address B) : Launch :=
  fun k => a k + (i k).val / (2:ℚ)^B

theorem embed_point (a : Anchor) (B : ℕ) (i : Address B) :
    embed (point a B i) = corner (origin a) (1/2^B) i := by
  ext k
  simp [embed,point,corner,origin,div_eq_mul_inv]

theorem injective_point (a : Anchor) (B : ℕ) : Function.Injective (point a B) := by
  intro i j e
  apply distinct (origin a) (show 0 < (1:ℝ)/2^B by positivity)
  rw [← embed_point,← embed_point,e]

def mesh (a : Anchor) (B : ℕ) := Finset.univ.image (point a B)

theorem mesh_card (a : Anchor) (B : ℕ) : (mesh a B).card = (2^B)^12 := by
  rw [mesh,Finset.card_image_of_injective _ (injective_point a B)]
  simp [Address]

theorem mem_mesh (a : Anchor) (B : ℕ) (y : Launch) :
    y ∈ mesh a B ↔ embed y ∈ box a ∧ dyadic B y := by
  simp only [mesh,Finset.mem_image,Finset.mem_univ,true_and]
  have hp : (0:ℝ) < 2^B := by positivity
  constructor
  · rintro ⟨i,rfl⟩
    constructor
    · intro k _
      have lt : ((i k).val : ℝ) < 2^B := by exact_mod_cast (i k).isLt
      simp only [embed,point,origin,Rat.cast_add,Rat.cast_intCast,Rat.cast_div,
        Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,mem_Ico]
      exact ⟨le_add_of_nonneg_right (by positivity),
        add_lt_add_right ((div_lt_one hp).mpr lt) _⟩
    · intro k
      refine ⟨a k * 2^B + (i k).val,?_⟩
      unfold point
      push_cast
      field_simp
  · rintro ⟨inside,grid⟩
    choose z hz using grid
    let u := fun k => z k - a k * 2^B
    have bounds (k) : 0 ≤ u k ∧ u k < (2:ℤ)^B := by
      have h : (a k : ℝ) ≤ (y k : ℝ) ∧ (y k : ℝ) < (a k : ℝ) + 1 := inside k trivial
      rw [hz] at h
      push_cast at h
      have lo := (le_div_iff₀ hp).mp h.1
      have hi := (div_lt_iff₀ hp).mp h.2
      unfold u
      exact_mod_cast (show (0:ℝ) ≤ z k - a k * (2:ℝ)^B ∧
        (z k : ℝ) - a k * (2:ℝ)^B < (2:ℝ)^B from ⟨by linarith,by linarith⟩)
    let i : Address B := fun k => ⟨(u k).toNat, by
      have h : u k < ((2^B : ℕ) : ℤ) := by exact_mod_cast (bounds k).2
      have hn := (bounds k).1
      omega⟩
    refine ⟨i,?_⟩
    funext k
    have eq : ((i k).val : ℤ) = u k := Int.toNat_of_nonneg (bounds k).1
    have e : ((i k).val : ℚ) = (z k : ℚ) - a k * 2^B := by exact_mod_cast eq
    rw [point,hz,e]
    field_simp
    ring

/-- The base is strictly between the fifth and fourth roots of two. -/
theorem horizon_bounds (B : ℕ) :
    1 ≤ (horizon B : ℝ) ∧ (horizon B : ℝ) ≤ 2*(23/20:ℝ)^B := by
  simp only [horizon,Rat.cast_pow,Rat.cast_ofNat]
  refine ⟨one_le_pow₀ (by norm_num),?_⟩
  calc
    (2:ℝ)^(B/5) ≤ ((23/20:ℝ)^5)^(B/5) := by gcongr; norm_num
    _ ≤ (23/20:ℝ)^B := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by linarith [show 0 ≤ (23/20:ℝ)^B by positivity]

structure Budget where
  algorithm : Algorithm
  cost : Polynomial ℕ
  bound : ℕ
  start : ℕ
  radius : ℝ
  positive : 0 < radius

/-- Per reference point and single query. The selected program and
constants are indexed by a natural number, not by a real parameter. -/
def Local (μ : ℚ) (b : Budget) (x : Space) : Prop :=
  ∀ B ≥ b.start, ∀ y : Launch, dyadic B y →
    ∀ T : ℚ, (max 1 |(T:ℝ)|)^4 * ‖x - embed y‖ < b.radius →
      ∀ p : ℕ, ∃ c, Paid b.algorithm b.cost B μ y T p c ∧
        (p = 0 → TrialBound b.bound T c)

def LocalFamily : Prop :=
  ∃ μ : ℚ, 0 < μ ∧ ∃ (S : Set Space) (plans : ℕ → Budget),
    0 < volume S ∧ ∀ x ∈ S, ∃ j, Local μ (plans j) x

theorem select_box {μ : ℚ} {S : Set Space} {plans : ℕ → Budget}
    (pos : 0 < volume S) (cover : ∀ x ∈ S, ∃ j, Local μ (plans j) x) :
    ∃ a : Anchor, ∃ b : Budget, 0 < volume (box a ∩ {x | Local μ b x}) := by
  obtain ⟨f,onto⟩ := exists_surjective_nat (Anchor × ℕ)
  let classes := fun j => box (f j).1 ∩ {x | Local μ (plans (f j).2) x}
  have sub : S ⊆ ⋃ j, classes j := by
    intro x hx
    obtain ⟨j,hj⟩ := cover x hx
    obtain ⟨k,hk⟩ := onto (fun i => ⌊x i⌋,j)
    refine mem_iUnion.mpr ⟨k,?_⟩
    unfold classes
    rw [hk]
    exact ⟨fun i _ => ⟨Int.floor_le _,Int.lt_floor_add_one _⟩,hj⟩
  obtain ⟨j,hj⟩ := budget pos classes sub
  exact ⟨_,_,hj.trans_le (measure_mono inter_subset_right)⟩

/-- Conditional integration theorem. `LocalFamily` is the remaining
mathematics and bit-machine obligation, not a theorem of this module. -/
theorem of_local_family (family : LocalFamily) : R16c := by
  obtain ⟨μ,hm,S,plans,pos,cover⟩ := family
  obtain ⟨a,b,hb⟩ := select_box pos cover
  let W := box a ∩ {x | Local μ b x}
  have sub : W ⊆ cube (origin a) 1 := inter_subset_left
  let good := fun z H => ∀ B ≥ b.start, ∀ y, embed y = z → dyadic B y →
    (horizon B : ℝ) ≤ H → Successful b.algorithm b.cost μ b.bound B y
  have transfer (x) (hx : x ∈ W) (z : Space) (H : ℝ) (lo : 1 ≤ H)
      (near : H^4 * ‖x-z‖ < b.radius) : good z H := by
    intro B hB y ey grid date T ht p
    apply hx.2 B hB y grid T _ p
    rw [ey]
    have le : |(T:ℝ)| ≤ (horizon B:ℝ) := by exact_mod_cast ht
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (max_le lo (le.trans date)) 4) (norm_nonneg _)) near
  obtain ⟨η,hη,ev⟩ := grid_theorem sub hb (b := 23/20) (by norm_num) b.positive good transfer
  refine ⟨μ,hm,a,hb.trans_le (measure_mono sub),η,b.bound+1,1/(b.bound+1),hη,
    by positivity,by positivity,b.algorithm,b.cost,?_⟩
  filter_upwards [ev,eventually_ge_atTop b.start] with B selected hB
  obtain ⟨G,count,works⟩ := selected
  refine ⟨mesh a B,G.image (point a B),mem_mesh a B,mesh_card a B,
    Finset.image_mono _ (Finset.subset_univ G),?_,?_⟩
  · rw [mesh_card,Finset.card_image_of_injective _ (injective_point a B)]
    push_cast
    exact count
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have grid := ((mem_mesh a B _).mp
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)).2
    obtain ⟨lo,up⟩ := horizon_bounds B
    exact interval_of_checks (works i hi _ lo up B hB _ (embed_point a B i) grid le_rfl)

end ThreeBody.PredictionTarget
