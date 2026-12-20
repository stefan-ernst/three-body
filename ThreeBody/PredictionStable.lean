module

public import ThreeBody.PredictionPatch
public import ThreeBody.PredictionPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. A discrete stability criterion at the reference alone.
All constants precede grid depth. Iterates are witnesses in the
analysis, never machine inputs or a proposed evaluation algorithm. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockCheck BlockLearn Set Filter MeasureTheory

structure StableAt (p : Body → ℚ) (h : ℚ) (k d n a : ℕ) (x : Z)
    (G : Set Z) (C : ℝ) : Prop extends Patches p h k d n a G where
  along : ∀ i ≤ 2^n, scaled k (samples p h i x) ∈ G
  linear : ∀ i ≤ 2^n, Tangent k x (longMap p h k i) C (Chart.horizon d n)

def StableGraph (mass : Body → ℚ) (z : Z) : Prop :=
  ∃ k : ℕ, ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ a : ℕ, ∃ C ≥ (0:ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ σ : ℚ, |σ| = 1 → ∃ G : Set Z,
      StableAt mass (σ / 2^d) k d n a z G C

def Stable (μ : ℚ) (x : Relative) : Prop := StableGraph (masses μ) (reference μ x)

theorem StableAt.track {p : Body → ℚ} {h : ℚ} {k d n a m : ℕ} {x y : Z}
    {G : Set Z} {C D L S : ℝ} (b : StableAt p h k d n a x G C)
    (safe : Cell.Safe p h (2^k+1)) (hc : 0 ≤ C) (hd : 0 ≤ D) (hl : 0 < L)
    (hH : 1 ≤ Chart.horizon d n) (h5 : Chart.horizon d n ^ 5 ≤ S)
    (room : 2*2^a*L ≤ Chart.horizon d n ^ 2)
    (cost : driftCost (2^k) (2^a) L (D*L^2+C*L) ≤ 2^m)
    (near : ‖y-x‖ ≤ L/S)
    (bend : ‖inputPoint k y - inputPoint k x - fderiv ℝ (regraph k) x (y-x)‖ ≤ D * ‖y-x‖^2) :
    ∀ i ≤ 2^n, ∃ z ∈ G, ‖scaled k (samples p h i y) - z‖ ≤ 2^m * Chart.horizon d n / S := by
  intro i hi
  refine ⟨_,b.along i hi,(Chart.scaled_dist _ _ _).trans ?_⟩
  have ref : scaled k x ∈ G := b.along 0 (Nat.zero_le _)
  have hol := longMap_hol (i := i) safe (fun j hj => b.center ref (hj.trans hi))
  have e := graph_drift hH h5 (by positivity) (by positivity) hl hc hd room hol
    (b.center ref hi) near bend (b.linear i hi)
  rw [longMap_real,longMap_real,← Chart.embed_sub,Chart.norm_embed] at e
  have hp := Chart.horizon_pos d n
  exact e.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cost hp.le)
    ((pow_pos hp 5).le.trans h5))

theorem StableGraph.tubes {mass : Body → ℚ} {x v : Body → Vec 3} (s : StableGraph mass (graph x v))
    (apart : ∀ i j : Body, i ≠ j → 0 < separation (x i) (x j))
    (L : ℝ) (hL : 0 < L) :
    ∃ k : ℕ, ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ m ≥ d, k ≤ m ∧
      ∃ r ≥ 1/(2:ℝ)^m, ∀ᶠ B : ℕ in atTop, ∀ q : Query,
      let start := graph q.input.p q.input.v
      let n := d+B/5
      ‖graph x v - start‖ ≤ L / 2^B → ∀ σ : ℚ, |σ| = 1 →
        ∃ (z : ℕ → Z) (flow : ℕ → Z → Z) (G : Set Z) (φ : ℕ → Chart.CZ → Chart.CZ),
          RealFlow mass (σ / 2^d) start n z flow ∧
          Chart.Tubes m d k n r (2^m * Chart.horizon d n / 2^B) z flow G φ := by
  obtain ⟨k,stable⟩ := s
  obtain ⟨D,hD,δ,hδ,bend⟩ := graph_bend k (x := graph x v) apart
  obtain ⟨e,depth⟩ := Cell.depth mass
    (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
  refine ⟨k,fun d₀ => ?_⟩
  obtain ⟨d,hd,a,C,hC,late⟩ := stable (max d₀ e)
  obtain ⟨N,hN⟩ := eventually_atTop.1 late
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (driftCost (2^k) (2^a) L (D*L^2+C*L))
    (by norm_num : (1:ℝ) < 2)
  let m := d+k+a+b+2
  have dm : d ≤ m := by unfold m; omega
  have am : a ≤ m := by unfold m; omega
  have km : k ≤ m := by unfold m; omega
  have cost := hb.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show b ≤ m by unfold m; omega))
  refine ⟨d,(le_max_left _ _).trans hd,m,dm,km,1/2^a,
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) am),?_⟩
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2*2^a*L) (by norm_num : (1:ℝ) < 2)
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (L/δ) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (5*(N+j+l+20*m+10))] with B big
  intro q start n near σ unit
  obtain ⟨G,patch⟩ := hN n (by unfold n; omega) σ unit
  have safe := depth d ((le_max_right _ _).trans hd) σ unit.le
  have eq : Chart.horizon d n = 2^(B/5) := by
    rw [Chart.horizon,show n = d+B/5 from rfl,pow_add]
    field_simp
  have hH : 1 ≤ Chart.horizon d n := eq.symm ▸ one_le_pow₀ (by norm_num)
  have h5 : Chart.horizon d n ^ 5 ≤ (2:ℝ)^B := by
    rw [eq,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have room : 2*2^a*L ≤ Chart.horizon d n ^ 2 := by
    rw [eq,← pow_mul]
    exact hj.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have close : ‖start-graph x v‖ ≤ L/2^B := by rwa [norm_sub_rev]
  have small : L/2^B ≤ δ := by
    rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ hδ]
    exact hl.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have track := patch.track safe hC hD hL hH h5 room cost close (bend start (close.trans small))
  have tube := patch.tube safe am km (by unfold m; omega) track
  exact ⟨_,_,_,_,patch.real safe am dm (by unfold n; omega) (Chart.mesh_le le_rfl) tube,tube⟩

theorem Stable.realTubes {μ : ℚ} {x : Relative} (s : Stable μ x)
    (apart : ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j)) : RealTubes μ x := by
  intro L hl
  obtain ⟨k,all⟩ := StableGraph.tubes (x := absolute μ (x 0)) (v := absolute μ (x 1))
    (mass := masses μ) s apart L hl
  refine ⟨k,fun e => ?_⟩
  obtain ⟨d,hd,m,dm,_,r,hr,late⟩ := all e
  exact ⟨d,hd,m,dm,r,hr,late.mono fun _ h y _ => h (query μ y 0 0)⟩

theorem of_stable (A : Algorithm) {μ : ℚ} (hm : 0 < μ)
    {S : Set Relative} (pos : 0 < volume S)
    (ordinary : ∀ x ∈ S, ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j))
    (cover : ∀ x ∈ S, Stable μ x) : R16c :=
  of_real_tubes A hm pos ordinary fun x hx => (cover x hx).realTubes (ordinary x hx)

end ThreeBody.PredictionTarget
