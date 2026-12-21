module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! TB-218. Uniform slack through two switches with compact reply spaces.
The decision sets need no topology and the policy need not be continuous. -/
@[expose] public noncomputable section
namespace ThreeBody.AdaptiveLabel
open Set

private theorem ordered (d : ℝ → ℝ) (inc : StrictMono fun x => x + d x)
    (inv : ∀ x, d (x + d x) = d x) : Monotone d := by
  have iter (n : ℕ) (x y : ℝ) (h : x < y) : x + n*d x < y + n*d y := by
    induction n generalizing x y with
    | zero => simpa
    | succ n ih =>
      have a := ih (x + d x) (y + d y) (inc h)
      rw [inv,inv] at a
      rw [Nat.cast_succ]
      linarith
  intro x y h
  rcases h.eq_or_lt with h|h
  · exact h ▸ le_rfl
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/(d x-d y))
  have big := (div_lt_iff₀ (sub_pos.mpr bad)).mp hn
  linarith [iter n x y h]

/-- In the zero-free branch of the two-date lemma, invariance of the
displacement under an increasing onto shift forces a translation. -/
theorem translation (d : ℝ → ℝ) (inc : StrictMono fun x => x + d x)
    (onto : Function.Surjective fun x => x + d x)
    (inv : ∀ x, d (x + d x) = d x) (x y : ℝ) : d x = d y := by
  have back (t : ℝ) : d (t + -d t) = d t := by
    obtain ⟨u,hu⟩ := onto t
    change u + d u = t at hu
    rw [← hu,inv,add_neg_cancel_right]
  have rev : StrictMono fun t => t + -d t := by
    intro a b h
    apply inc.lt_iff_lt.mp
    simpa only [back,neg_add_cancel_right] using h
  have forward := ordered d inc inv
  have backward := ordered (fun t => -d t) rev (fun t => congrArg Neg.neg (back t))
  rcases le_total x y with h|h
  · exact le_antisymm (forward h) (neg_le_neg_iff.mp (backward h))
  · exact le_antisymm (neg_le_neg_iff.mp (backward h)) (forward h)

private theorem allOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (p : X → Y → Prop)
    (h : IsOpen {z : X × Y | p z.1 z.2}) : IsOpen {x | ∀ y, p x y} := by
  have eq : {x | ∀ y, p x y} = (Prod.fst '' {z : X × Y | p z.1 z.2}ᶜ)ᶜ := by
    ext x
    simp [Set.mem_image]
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ h.isClosed_compl).isOpen_compl

private theorem someOpen {X I : Type*} [TopologicalSpace X] (p : X → I → Prop)
    (h : ∀ i, IsOpen {x | p x i}) : IsOpen {x | ∃ i, p x i} := by
  rw [show {x | ∃ i, p x i} = ⋃ i, {x | p x i} by ext; simp]
  exact isOpen_iUnion h

/-- The first decision must work before seeing the intermediate answer.
Keep this order even after demanding a common strictly positive margin. -/
theorem uniform {P Q S I J : Type*}
    [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Q] [CompactSpace Q]
    [TopologicalSpace S] [CompactSpace S]
    (test : I → J → P → Q → S → ℝ)
    (cont : ∀ i j, Continuous fun x : (P × Q) × S => test i j x.1.1 x.1.2 x.2)
    (exactTree : ∀ p, ∃ i, ∀ q, ∃ j, ∀ s, 0 < test i j p q s) :
    ∃ a : ℝ, 0 < a ∧ ∀ p, ∃ i, ∀ q, ∃ j, ∀ s, a < test i j p q s := by
  have h : IsOpen {a : ℝ | ∀ p, ∃ i, ∀ q, ∃ j, ∀ s, a < test i j p q s} := by
    apply allOpen
    apply someOpen
    intro i
    apply allOpen
    apply someOpen
    intro j
    apply allOpen
    exact isOpen_lt continuous_fst.fst.fst ((cont i j).comp
      ((continuous_fst.fst.snd.prodMk continuous_fst.snd).prodMk continuous_snd))
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp h 0 exactTree
  refine ⟨r/2,half_pos hr,sub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
  linarith

end ThreeBody.AdaptiveLabel
