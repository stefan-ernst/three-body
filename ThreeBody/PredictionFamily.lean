module

public import ThreeBody.PredictionLaunch
public import ThreeBody.PredictionCost
public import ThreeBody.PredictionCells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Count the exact mesh at its actual scale. All pointwise
thresholds, including the onset of uniform polynomial budgets, can
depend on the reference. Select the threshold, confinement and date
law together by a countable cover. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockLearn BlockArc BlockCheck PlanetaryBlocks MeasureTheory Filter Set

def Admissible (B C : ℕ) (q : Query) :=
  (∀ t, (Uniform.inputSize B q+4)^2 ≤ t → Uniform.Horizon q 9 t) ∧
  (q.p = 0 → ∃ n d z, |q.T| ≤ (2:ℚ)^n / 2^d ∧ Cells q n d z C)

/-- No uniform torus constants or choice of individual approximants
is required over the family. `L` pays for the reciprocal graph map. -/
def Nearby (μ : ℚ) (x : Relative) :=
  ∀ L : ℝ, 0 < L → ∃ C : ℕ, ∀ᶠ B : ℕ in atTop,
    ∀ y : Launch, dyadic B y → ∀ T : ℚ, |T| ≤ horizon B → ∀ p : ℕ,
    let q := query μ y T p
    (∀ i j, i ≠ j → 0 < q.square i j) →
    ‖reference μ x - graph q.input.p q.input.v‖ ≤ L / 2^B → Admissible B C q

def InputReady (D : ℕ → ℚ) (mass : Body → ℚ) (center : Launch → Fin 2 → Points)
    (C start : ℕ) (x : Space) :=
  ∀ B ≥ start, ∀ y : Launch, dyadic B y → ‖x - embed y‖ ≤ 1/2^B →
    ∀ T : ℚ, |T| ≤ D B → ∀ p : ℕ, let q : Query := ⟨mass,center y 0,center y 1,T,p⟩
    (∀ i j, i ≠ j → 0 < q.square i j) ∧ Admissible B C q

def GridReady (D : ℕ → ℚ) (μ : ℚ) := InputReady D (masses μ) (centered μ)

private theorem ready {μ : ℚ} (hm : 0 < μ) {x : Relative}
    (ordinary : ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j))
    (nearby : Nearby μ x) : ∃ C start, GridReady horizon μ C start (flatten x) := by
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
  obtain ⟨C,ok⟩ := nearby (loss δ) hl
  have small := horizons (b := 1) (by norm_num) (by norm_num : (0:ℝ) ≤ 16) hd
  obtain ⟨start,h⟩ := eventually_atTop.1 (ok.and small)
  refine ⟨C,start,?_⟩
  intro B hB y grid near T ht p
  have le : 16 * ‖flatten x - embed y‖ ≤ δ := by
    apply (mul_le_mul_of_nonneg_left near (by norm_num : (0:ℝ) ≤ 16)).trans
    simpa [div_eq_mul_inv] using ((h B hB).2 1 zero_le_one (by simp)).le
  obtain ⟨apart,dist⟩ := graph_transfer hm hd safe le T p
  refine ⟨apart,(h B hB).1 y grid T ht p apart (dist.trans ?_)⟩
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left near hl.le

/-- The program and its polynomial are fixed before selecting any grid
points. This also applies when another property restricts that selection. -/
theorem ready_input (A : Algorithm) (mass : Body → ℚ) (center : Launch → Fin 2 → Points)
    (a : Anchor) (sizes : ∃ h : ℕ, ∀ B y, embed y ∈ box a → dyadic B y →
      ∀ T p, let q : Query := ⟨mass,center y 0,center y 1,T,p⟩
      (∀ i j, i ≠ j → 0 < q.square i j) →
      (∀ t, (Uniform.inputSize B q+4)^2 ≤ t → Uniform.Horizon q 9 t) →
      Uniform.Promised 9 2 (height h B) q) :
    ∃ Q : Polynomial ℕ, ∀ {D : ℕ → ℚ} {C start : ℕ} {x : Space},
      InputReady D mass center C start x → ∀ B ≥ start, 0 < D B →
      ∀ y, embed y ∈ box a → dyadic B y → ‖x-embed y‖ ≤ 1/2^B →
        ThroughInput A Q mass (((C+1:ℕ):ℝ)+1) (1/(((C+1:ℕ):ℝ)+1)) B
          (center y 0) (center y 1) (D B) := by
  obtain ⟨h,fix⟩ := sizes
  obtain ⟨Q,paid⟩ := paid_query A h 9 2
  refine ⟨Q,?_⟩
  intro D C start x ready B hB date y hy grid near
  apply interval_input (C := C+1) date
  intro T ht p
  obtain ⟨apart,theory,cells⟩ := ready B hB y grid near T ht p
  let q : Query := ⟨mass,center y 0,center y 1,T,p⟩
  obtain ⟨c,run⟩ := paid B q (fix B y hy grid T p apart theory)
  refine ⟨c,run,fun zero => ?_⟩
  obtain ⟨n,d,w,time,paths⟩ := cells zero
  obtain ⟨u,v,arc,_⟩ := BlockCheck.sound q c run.1
  exact trial_of_arc (q := q) (C := C) run.1 arc (paths.arc_bound time arc)

theorem ready_through (A : Algorithm) {μ : ℚ} (hm : 0 < μ) (a : Anchor) :
    ∃ Q : Polynomial ℕ, ∀ {D : ℕ → ℚ} {C start : ℕ} {x : Space},
      GridReady D μ C start x → ∀ B ≥ start, 0 < D B →
      ∀ y, embed y ∈ box a → dyadic B y → ‖x-embed y‖ ≤ 1/2^B →
        Through A Q μ (((C+1:ℕ):ℝ)+1) (1/(((C+1:ℕ):ℝ)+1)) B y (D B) := by
  obtain ⟨h,f⟩ := fixed μ a
  exact ready_input A (masses μ) (centered μ) a
    ⟨h,fun _ _ inside grid T p => f.promised (T := T) (p := p) hm inside grid⟩

/-- Select one date law from a countable list before choosing any
depth. The selected class need not itself be measurable. -/
theorem grid_input (A : Algorithm) (mass : Body → ℚ) (center : Launch → Fin 2 → Points)
    (sizes : ∀ a : Anchor, ∃ h : ℕ, ∀ B y, embed y ∈ box a → dyadic B y →
      ∀ T p, let q : Query := ⟨mass,center y 0,center y 1,T,p⟩
      (∀ i j, i ≠ j → 0 < q.square i j) →
      (∀ t, (Uniform.inputSize B q+4)^2 ≤ t → Uniform.Horizon q 9 t) →
      Uniform.Promised 9 2 (height h B) q) {S : Set Space}
    (pos : 0 < volume S)
    (D : ℕ → ℕ → ℚ) (positiveDate : ∀ b B, 0 < D b B)
    (cover : ∀ x ∈ S, ∃ b C start, InputReady (D b) mass center C start x) :
    ∃ b, GridInput (D b) mass center A := by
  obtain ⟨f,onto⟩ := exists_surjective_nat (Anchor × ℕ × ℕ × ℕ)
  let classes := fun j => box (f j).1 ∩
    {x | InputReady (D (f j).2.1) mass center (f j).2.2.1 (f j).2.2.2 x}
  have sub : S ⊆ ⋃ j, classes j := by
    intro x hx
    obtain ⟨b,C,start,works⟩ := cover x hx
    obtain ⟨j,hj⟩ := onto (fun i => ⌊x i⌋,b,C,start)
    refine mem_iUnion.mpr ⟨j,?_⟩
    unfold classes
    rw [hj]
    exact ⟨fun i _ => ⟨Int.floor_le _,Int.lt_floor_add_one _⟩,works⟩
  obtain ⟨j,hj⟩ := budget pos classes sub
  let a := (f j).1
  let b := (f j).2.1
  let C := (f j).2.2.1
  have positive := hj.trans_le (measure_mono inter_subset_right)
  have inside : classes j ⊆ box a := inter_subset_left
  have finite : volume (box a) ≠ ⊤ := by simp [box,cube,Real.volume_pi_Ico]
  obtain ⟨Q,paid⟩ := ready_input A mass center a (sizes a)
  refine ⟨b,a,positive.trans_le (measure_mono inside),volume.real (classes j),
    ((C+1:ℕ):ℝ)+1,1/(((C+1:ℕ):ℝ)+1),
    ENNReal.toReal_pos positive.ne' (measure_ne_top_of_subset inside finite),
    by positivity,by positivity,Q,?_⟩
  filter_upwards [eventually_ge_atTop (f j).2.2.2] with B hB
  have side : ((2^B : ℕ):ℝ) * (1/2^B) = 1 := by push_cast; field_simp
  have fits : classes j ⊆ cube (origin a) (((2^B : ℕ):ℝ) * (1/2^B)) := by rwa [side]
  let good := fun z => ∀ y, embed y = z → embed y ∈ box a → dyadic B y →
    ThroughInput A Q mass (((C+1:ℕ):ℝ)+1) (1/(((C+1:ℕ):ℝ)+1)) B
      (center y 0) (center y 1) (D b B)
  have transfer (x) (hx : x ∈ classes j) (z) (near : ‖x-z‖ ≤ 1/2^B) : good z := by
    rintro y rfl hy grid
    exact paid hx.2 B hB (positiveDate b B) y hy grid near
  obtain ⟨G,works,count⟩ := fraction (2^B) (by positivity) fits good transfer
  rw [side,one_pow,mul_one] at count
  refine ⟨mesh a B,G.image (point a B),mem_mesh a B,mesh_card a B,
    Finset.image_mono _ (Finset.subset_univ G),?_,?_⟩
  · rw [mesh_card,Finset.card_image_of_injective _ (injective_point a B),Nat.cast_pow]
    exact count
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨mem,grid⟩ := (mem_mesh a B _).mp (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
    exact works i hi _ (embed_point a B i) mem grid

theorem grid_through (A : Algorithm) {μ : ℚ} (hm : 0 < μ) {S : Set Relative}
    (pos : 0 < volume S)
    (D : ℕ → ℕ → ℚ) (positiveDate : ∀ b B, 0 < D b B)
    (cover : ∀ x ∈ S, ∃ b C start, GridReady (D b) μ C start (flatten x)) :
    ∃ b, GridThrough (D b) := by
  have run := grid_input A (masses μ) (centered μ) (by
    intro a
    obtain ⟨h,f⟩ := fixed μ a
    exact ⟨h,fun _ _ inside grid T p => f.promised (T := T) (p := p) hm inside grid⟩)
      (flatten_positive pos) D positiveDate (by rintro _ ⟨x,hx,rfl⟩; exact cover x hx)
  obtain ⟨b,a,vol,η,M,δ,hη,hM,hδ,Q,works⟩ := run
  exact ⟨b,μ,hm,a,vol,η,M,δ,hη,hM,hδ,A,Q,works⟩

theorem of_horizons (A : Algorithm) {μ : ℚ} (hm : 0 < μ) {S : Set Relative}
    (pos : 0 < volume S)
    (ordinary : ∀ x ∈ S, ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j))
    (cover : ∀ x ∈ S, Nearby μ x) : R16c := by
  obtain ⟨_,h⟩ := grid_through A hm pos (fun _ => horizon)
    (fun _ _ => by unfold horizon; positivity)
    (fun x hx => ⟨0,ready hm (ordinary x hx) (cover x hx)⟩)
  exact h

end ThreeBody.PredictionTarget
