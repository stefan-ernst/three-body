module

public import ThreeBody.PredictionStable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-67. A single training setup on a closed cell, chosen before the
rational interpolation nodes. This concerns the actual learned columns,
not arbitrary outputs of first-acceptance search. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockCheck BlockLearn PlanetaryBlocks Filter Set MeasureTheory

def Trained (c : Setup) (q : Query) (t : ℕ) : Prop :=
  ∃ (F : c.Data) (H : ℝ),
    Uniform.Range 9 t c F H ∧ F.Bounds q ∧ F.Variation (Cell.slope F) ∧
    Form.Local F (Cell.slope F) q H ∧
    Form.error F H ≤ 1 / (Uniform.S t)^32 ∧
    Form.Close c.n q (Form.error F H) (H + Form.error F H)
      (Form.learned c q) (Form.reference F (Cell.slope F))

def WideNodes (w : ℝ) (μ : ℚ) (B : ℕ) (z : Space) :=
  ∃ d k : ℕ, ∃ Q : Polynomial ℕ, Q.natDegree ≤ 2 ∧
    ∀ t : ℕ, let n := d+B/5
    let c := Cell.setup n (t^4) d k (Q.eval (n+4*t^4))
    ∀ y : Launch, ‖z - embed y‖ ≤ w/2^B →
    ∀ T : ℚ, |T| ≤ horizon B → ∀ p : ℕ, let q := query μ y T p
    (Uniform.inputSize B q + 4)^2 ≤ t → Trained c q t

abbrev Nodes := WideNodes 1

/-- A fixed enlargement of the training region costs no horizon bits.
Choose `w` before the setup and the threshold, not per node. -/
theorem Stable.wide_nodes {μ : ℚ} (hm : 0 < μ) {x : Relative} (s : Stable μ x)
    {w : ℝ} (hw : 0 ≤ w)
    (ordinary : ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j)) :
    ∀ᶠ B : ℕ in atTop, ∀ z : Space, ‖flatten x - z‖ ≤ 1/2^B → WideNodes w μ B z := by
  let δ := 1/(‖reference μ x‖+1)
  have hd : 0 < δ := by unfold δ; positivity
  have safe : Clear μ x δ := by
    intro i j ij
    have gap := ordinary i j ij
    have inv := norm_le_pi_norm (reference μ x) (.inr (edgeId i j))
    rw [reference,reciprocal _ _ i j ij,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gap),
      ← one_div,div_le_iff₀ gap] at inv
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    unfold reference at *
    linarith
  have hl : 0 < loss δ := by unfold loss; positivity
  obtain ⟨_,d,k,Q,deg,all⟩ :=
    (s.realTubes ordinary).restart.common (loss δ * (1+w)) (by positivity)
  obtain ⟨threshold,ready⟩ := Uniform.threshold 9
  have small := horizons (b := 1) (by norm_num) (show 0 ≤ 16*(1+w) by positivity) hd
  filter_upwards [all,small,eventually_ge_atTop threshold] with B win tiny big
  intro z near
  refine ⟨d,k,Q,deg,?_⟩
  intro t n c y cell T ht p q prec
  have dist : ‖flatten x - embed y‖ ≤ (1+w)/2^B := by
    rw [← sub_add_sub_cancel (flatten x) z (embed y)]
    exact (norm_add_le ..).trans ((add_le_add near cell).trans_eq (by ring))
  have le : 16 * ‖flatten x - embed y‖ ≤ δ := by
    have h : 16*(1+w)/2^B < δ := by simpa using tiny 1 zero_le_one (by simp)
    exact (mul_le_mul_of_nonneg_left dist (by norm_num : (0:ℝ) ≤ 16)).trans
      ((by ring : (16:ℝ)*((1+w)/2^B) = 16*(1+w)/2^B).le.trans h.le)
  obtain ⟨apart,err⟩ := graph_transfer hm hd safe le T p
  have fit := err.trans (mul_le_mul_of_nonneg_left dist hl.le)
  rw [← mul_div_assoc] at fit
  obtain ⟨F,H,a,analytic,var,loc⟩ := (win y T ht p apart fit).1 t prec
  have start := ready ⟨t,c,F,H,a,0,le_rfl,zero_le_one⟩
    (big.trans ((show B ≤ Uniform.inputSize B q + 4 by unfold Uniform.inputSize; omega).trans
      ((Nat.le_pow (by decide : 0 < 2)).trans prec)))
  have bounds := Uniform.bounds a analytic start
  have hu : 0 < c.u := by rw [a.precision]; have := a.large; positivity
  exact ⟨F,H,a,bounds,var,loc,(Uniform.small_error a start).2,Form.close bounds var loc hu apart⟩

theorem Stable.nodes {μ : ℚ} (hm : 0 < μ) {x : Relative} (s : Stable μ x)
    (ordinary : ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j)) :
    ∀ᶠ B : ℕ in atTop, ∀ z : Space, ‖flatten x - z‖ ≤ 1/2^B → Nodes μ B z :=
  s.wide_nodes hm zero_le_one ordinary

/-- Count cells, not training points. The reference need not itself
be rational and no measurability of the stable witnesses is used. -/
theorem wide_node_fraction {μ : ℚ} (hm : 0 < μ) {w : ℝ} (hw : 0 ≤ w)
    {S : Set Relative} (pos : 0 < volume S)
    (ordinary : ∀ x ∈ S, ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j))
    (stable : ∀ x ∈ S, Stable μ x) :
    ∃ (a : Anchor) (η : ℝ), 0 < η ∧ ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset (Address B), η * ((2:ℝ)^B)^12 ≤ G.card ∧
        ∀ i ∈ G, WideNodes w μ B (embed (point a B i)) := by
  obtain ⟨f,onto⟩ := exists_surjective_nat (Anchor × ℕ)
  let classes := fun j =>
    box (f j).1 ∩ {x | ∀ B ≥ (f j).2, ∀ z, ‖x-z‖ ≤ 1/2^B → WideNodes w μ B z}
  have cover : flatten '' S ⊆ ⋃ j, classes j := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((stable x hx).wide_nodes hm hw (ordinary x hx))
    obtain ⟨j,hj⟩ := onto (fun i => ⌊flatten x i⌋,N)
    refine mem_iUnion.mpr ⟨j,?_⟩
    unfold classes
    rw [hj]
    exact ⟨fun i _ => ⟨Int.floor_le _,Int.lt_floor_add_one _⟩,hN⟩
  obtain ⟨j,hj⟩ := PlanetaryBlocks.budget (flatten_positive pos) classes cover
  let a := (f j).1
  have h := hj.trans_le (measure_mono inter_subset_right)
  have sub : classes j ⊆ box a := inter_subset_left
  have finite : volume (box a) ≠ ⊤ := by simp [box,cube,Real.volume_pi_Ico]
  refine ⟨a,volume.real (classes j),
    ENNReal.toReal_pos h.ne' (measure_ne_top_of_subset sub finite),?_⟩
  filter_upwards [eventually_ge_atTop (f j).2] with B hB
  have side : ((2^B : ℕ):ℝ) * (1/2^B) = 1 := by push_cast; field_simp
  have fits : classes j ⊆ cube (origin a) (((2^B : ℕ):ℝ) * (1/2^B)) := by rwa [side]
  obtain ⟨G,works,count⟩ := fraction (2^B) (by positivity) fits (WideNodes w μ B)
    (fun _ hx => hx.2 B hB)
  rw [side,one_pow,mul_one] at count
  exact ⟨G,by simpa using count,fun i hi => by rw [embed_point]; exact works i hi⟩

theorem node_fraction {μ : ℚ} (hm : 0 < μ) {S : Set Relative} (pos : 0 < volume S)
    (ordinary : ∀ x ∈ S, ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j))
    (stable : ∀ x ∈ S, Stable μ x) :
    ∃ (a : Anchor) (η : ℝ), 0 < η ∧ ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset (Address B), η * ((2:ℝ)^B)^12 ≤ G.card ∧
        ∀ i ∈ G, Nodes μ B (embed (point a B i)) :=
  wide_node_fraction hm zero_le_one pos ordinary stable

end ThreeBody.PredictionTarget
