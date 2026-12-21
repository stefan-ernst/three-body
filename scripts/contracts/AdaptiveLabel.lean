import ThreeBody.AdaptiveLabel
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith

noncomputable section
namespace Review.AdaptiveLabel

theorem constantSignal (f step : ℝ → ℝ) (inj : Function.Injective step)
    (inc : StrictMono fun t => t + step (f t))
    (onto : Function.Surjective fun t => t + step (f t))
    (same : ∀ t, f (t + step (f t)) = f t) (t : ℝ) : f t = f 0 :=
  inj (ThreeBody.AdaptiveLabel.translation (step ∘ f) inc onto
    (fun s => congrArg step (same s)) t 0)

-- Only exact first/third answers occur in the input hypothesis. A noisy
-- answer chooses a path that works on *every* consistent normalized pair.
theorem noisy {P Q S I J : Type} [MetricSpace P] [CompactSpace P]
    [MetricSpace Q] [CompactSpace Q] [TopologicalSpace S] [CompactSpace S]
    (first : S → P) (third : I → S → Q) (gap : I → J → S → ℝ)
    (hf : Continuous first) (ht : ∀ i, Continuous (third i))
    (hg : ∀ i j, Continuous (gap i j))
    (good : ∀ p, ∃ i, ∀ q, ∃ j, ∀ s, p = first s → q = third i s → 0 < gap i j s) :
    ∃ a : ℝ, 0 < a ∧ ∀ p, ∃ i, ∀ q, ∃ j, ∀ s, dist p (first s) ≤ a →
      dist q (third i s) ≤ a → ∀ d e : ℝ, 0 ≤ d → d * gap i j s ≤ 4*e → d*a ≤ 4*e := by
  let test := fun i j p q s => max (dist p (first s)) (max (dist q (third i s)) (gap i j s))
  have hc (i : I) (j : J) :
      Continuous fun x : (P × Q) × S => test i j x.1.1 x.1.2 x.2 :=
    (continuous_fst.fst.dist (hf.comp continuous_snd)).max
      ((continuous_fst.snd.dist ((ht i).comp continuous_snd)).max ((hg i j).comp continuous_snd))
  have pos : ∀ p, ∃ i, ∀ q, ∃ j, ∀ s, 0 < test i j p q s := by
    intro p
    obtain ⟨i,hi⟩ := good p
    refine ⟨i,fun q => ?_⟩
    obtain ⟨j,hj⟩ := hi q
    refine ⟨j,fun s => ?_⟩
    simp only [test,lt_max_iff,dist_pos]
    by_cases h : p = first s
    · by_cases k : q = third i s
      · exact Or.inr (Or.inr (hj s h k))
      · exact Or.inr (Or.inl k)
    · exact Or.inl h
  obtain ⟨a,ha,tree⟩ := ThreeBody.AdaptiveLabel.uniform test hc pos
  refine ⟨a,ha,fun p => ?_⟩
  obtain ⟨i,hi⟩ := tree p
  refine ⟨i,fun q => ?_⟩
  obtain ⟨j,hj⟩ := hi q
  refine ⟨j,fun s h k d e hd he => ?_⟩
  have big := (lt_max_iff.mp (hj s)).resolve_left (not_lt.mpr h)
  have margin := (lt_max_iff.mp big).resolve_left (not_lt.mpr k)
  exact (mul_le_mul_of_nonneg_left margin.le hd).trans he

-- Each coefficient word determines its own schedule. Within-label
-- separation is uniform for a common schedule, not across schedules.
theorem words {L A C : Type} [Fintype L] [Fintype A] [Fintype C]
    (code : L → A → C) (value : C → L → A → Fin 10 → ℝ)
    (center : C → Fin 10 → ℝ) (ε : ℝ)
    (many : Fintype.card C < Fintype.card L * Fintype.card A)
    (apart : ∀ c l i j, i ≠ j → 2*ε < ‖value c l i - value c l j‖)
    (close : ∀ l i, ‖value (code l i) l i - center (code l i)‖ ≤ ε) :
    ¬ ∃ read : C → L, ∀ l i, read (code l i) = l := by
  rw [← Fintype.card_prod] at many
  obtain ⟨⟨l,i⟩,⟨m,j⟩,ne,eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (Function.uncurry code) many
  change code l i = code m j at eq
  rintro ⟨read,ok⟩
  have h := ok l i
  rw [eq,ok] at h
  subst m
  have hi := close l i
  rw [eq] at hi
  have hj := close l j
  rw [norm_sub_rev] at hj
  have sep := apart (code l j) l i j (fun k => ne (by rw [k]))
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (value (code l j) l i) (center (code l j)) (value (code l j) l j)]

end Review.AdaptiveLabel
