module

public import SpatialKAM.Assembly
public import SpatialKAM.SpatialTorsion
public import ThreeBody.BlockComplete
public import ThreeBody.CellObstruction
public import ThreeBody.FormatGrid
public import ThreeBody.PlanetaryReturn
public import ThreeBody.CellScaleCost
public import ThreeBody.CellScaleMixed
public import ThreeBody.EndpointMachine
public import ThreeBody.PredictionIntrinsic
public import ThreeBody.PredictionNodes
import Mathlib.Tactic.FinCases

/-! Optional TB-71 → TB-73 bridge. See research/R16-integration.md
for the pinned SpatialKAM build. -/
@[expose] public section
namespace ThreeBody.PredictionTarget
open SpatialKAM

/-- The two outstanding inputs are upstream of the choice of a
particular positive-measure set. No rational point on a torus is used. -/
theorem of_planetary_chart (d : Secular) (A : Chart d) {cap : ℝ} (hc : 0 < cap)
    (construct : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap → ∃ plans : ℕ → Budget,
      ∀ w K, Physical μ w K → ∀ θ, ∃ j, Constructs μ (plans j) (K θ)) :
    R16c := by
  obtain ⟨μ,hm,small,S,_,pos,tori⟩ := spatial_five_tori d A hc
  obtain ⟨plans,works⟩ := construct μ hm small
  refine of_spatial_family hm pos ?_ plans ?_
  · intro x hx i j ij
    obtain ⟨w,K,physical,⟨θ,rfl⟩,_⟩ := tori x hx
    have gap := (physical.motion θ).apart 0 (Set.mem_univ _) i j ij
    simpa only [zero_smul,add_zero,SpatialKAM.centered,absolute] using gap
  · intro x hx
    obtain ⟨w,K,physical,⟨θ,rfl⟩,_⟩ := tori x hx
    exact works w K physical θ

#check of_planetary_chart
#print axioms of_planetary_chart

/-- Version 2: the physical premise concerns real and complex flows
and true jet estimates. No local certificate or search premise. -/
theorem of_planetary_tubes (d : Secular) (A : SpatialKAM.Chart d)
    (program : Algorithm) {cap : ℝ} (hc : 0 < cap)
    (restart : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap →
      ∀ w K, Physical μ w K → ∀ θ, Restart μ (K θ)) : R16c := by
  obtain ⟨μ,hm,small,S,_,pos,tori⟩ := spatial_five_tori d A hc
  refine of_tubes program hm pos ?_ ?_
  · intro x hx i j ij
    obtain ⟨w,K,physical,⟨θ,rfl⟩,_⟩ := tori x hx
    have gap := (physical.motion θ).apart 0 (Set.mem_univ _) i j ij
    simpa only [zero_smul,add_zero,SpatialKAM.centered,absolute] using gap
  · intro x hx
    obtain ⟨w,K,physical,⟨θ,rfl⟩,_⟩ := tori x hx
    exact restart μ hm small w K physical θ

#check of_planetary_tubes
#print axioms of_planetary_tubes

theorem of_planetary_flows (d : Secular) (A : SpatialKAM.Chart d)
    (program : Algorithm) {cap : ℝ} (hc : 0 < cap)
    (flows : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap →
      ∀ w K, Physical μ w K → ∀ θ, RealTubes μ (K θ)) : R16c :=
  of_planetary_tubes d A program hc fun μ hm small w K physical θ =>
    (flows μ hm small w K physical θ).restart

#check of_planetary_flows
#print axioms of_planetary_flows

theorem physical_turns {μ : ℚ} {w : Five} {K : Five → Relative}
    (phys : Physical μ w K) : Turns μ K w := by
  have mass : SpatialKAM.masses μ = fun j => (PredictionTarget.masses μ j : ℝ) := by
    funext j
    fin_cases j <;> simp [SpatialKAM.masses,PredictionTarget.masses]
  intro θ
  simpa only [mass,SpatialKAM.centered,absolute] using phys.motion θ

theorem physical_image {μ : ℚ} {w : Five} {K : Five → Relative}
    (phys : Physical μ w K) (k : ℕ) : PeriodicImage (angles μ k K) := by
  refine angles_periodic k (fun θ => phys.analytic θ trivial) ?_ phys.rank phys.period phys.fibers
  intro θ
  simpa only [zero_smul,add_zero] using ((physical_turns phys) θ).apart 0 (Set.mem_univ _)

/-- Version 3: ask only for patches with bounded discrete iterates
and first variation on the physical graph. Use the actual invariant
torus for the reference motion of both signs. -/
theorem of_planetary_bounds (d : Secular) (A : SpatialKAM.Chart d)
    (program : Algorithm) {cap : ℝ} (hc : 0 < cap)
    (bounds : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap →
      ∀ w K, Physical μ w K → ∀ θ, PhaseBounds μ (Set.range K) (K θ)) : R16c := by
  apply of_planetary_flows d A program hc
  intro μ hm small w K phys θ
  have motion := physical_turns phys θ
  have stable := (bounds μ hm small w K phys θ).stable (u := fun t => K (θ + t • w))
    (by simp) (fun _ => Set.mem_range_self _) motion
  apply stable.realTubes
  simpa only [zero_smul,add_zero] using motion.apart 0 (Set.mem_univ _)

#check of_planetary_bounds
#print axioms of_planetary_bounds

/-- Version 4. The only dynamics estimates are the first-exit
inequality and linear growth of first variation on the real graph. -/
theorem of_planetary_dynamics (d : Secular) (A : SpatialKAM.Chart d)
    (cols : BlockLearn.Binary.Trial.Columns) (out : BlockLearn.Binary.Trial.Readout)
    (check : BlockLearn.Binary.Trial.Verifier)
    {cap : ℝ} (hc : 0 < cap)
    (est : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap →
      ∀ w K, Physical μ w K → ∀ θ, LocalDynamics μ K w θ) : R16c := by
  obtain ⟨program⟩ := algorithm_of_programs cols out check
  apply of_planetary_bounds d A program hc
  intro μ hm small w K phys θ
  have image := physical_image phys
  exact ((est μ hm small w K phys θ).estimates image (physical_turns phys)).bounds image

#print axioms physical_image
#print axioms physical_turns
#check of_planetary_dynamics
#print axioms of_planetary_dynamics

/-- Version 5. The remaining geometric test is local to the physical
torus. The bound on signed iterates and the tangent estimate are conclusions. -/
theorem of_planetary_geometry (d : Secular) (A : SpatialKAM.Chart d)
    (cols : BlockLearn.Binary.Trial.Columns) (out : BlockLearn.Binary.Trial.Readout)
    (check : BlockLearn.Binary.Trial.Verifier)
    {cap : ℝ} (hc : 0 < cap)
    (geom : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap →
      ∀ w K, Physical μ w K → Geometry μ K w) : R16c := by
  apply of_planetary_dynamics d A cols out check hc
  intro μ hm small w K phys
  exact ((geom μ hm small w K phys).frames (physical_turns phys) (physical_image phys 0)).dynamics

#check of_planetary_geometry
#print axioms of_planetary_geometry

/-- Version 6. The remaining coordinate condition is static: its rows
refer only to the embedded torus, not to any step size or flow. -/
theorem of_planetary_static (d : Secular) (A : SpatialKAM.Chart d)
    (cols : BlockLearn.Binary.Trial.Columns) (out : BlockLearn.Binary.Trial.Readout)
    (check : BlockLearn.Binary.Trial.Verifier)
    {cap : ℝ} (hc : 0 < cap)
    (geom : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap →
      ∀ w K, Physical μ w K → StaticGeometry μ K) : R16c := by
  apply of_planetary_geometry d A cols out check hc
  intro μ hm small w K phys
  exact (geom μ hm small w K phys).geometry (physical_turns phys) (physical_image phys 0)

#check of_planetary_static
#print axioms of_planetary_static

theorem physical_static {μ : ℚ} (hm : 0 < μ) {w : Five} {K : Five → Relative}
    (phys : Physical μ w K) : StaticGeometry μ K := by
  refine (physical_turns phys).static hm (physical_image phys 0) phys.period ?_ ?_
  · obtain ⟨γ,τ,hγ,_,freq⟩ := phys.frequency
    intro k hk
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
    have pos : 0 < ∑ j, |(k j:ℝ)| :=
      (abs_pos.mpr (by exact_mod_cast (show k i ≠ 0 from hi))).trans_le
        (Finset.single_le_sum (f := fun j => |(k j:ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    exact abs_pos.mp ((div_pos hγ (Real.rpow_pos_of_pos pos _)).trans_le (freq k hk))
  · have mass : SpatialKAM.masses μ = fun j => (PredictionTarget.masses μ j : ℝ) := by
      funext j
      fin_cases j <;> simp [SpatialKAM.masses,PredictionTarget.masses]
    simpa only [axial,mass] using! phys.spin 0

/-- Version 7. All analytic, geometric, tracking and grid-transfer
conditions follow from the upstream physical family. -/
theorem of_normalization (n : RPS.Normalization) (cols : BlockLearn.Binary.Trial.Columns) : R16c :=
  of_planetary_static n.secular n.chart cols BlockLearn.Binary.Trial.roundedReadout
    BlockLearn.Binary.Trial.checked_program (cap := 1) zero_lt_one
    fun _ hm _ _ _ phys => physical_static hm phys

#check physical_static
#print axioms physical_static
#check of_normalization
#print axioms of_normalization

/-- Version 8. The physical-family input reduces to the two mixed
entries of the Hessian of the Newtonian average. -/
theorem of_mixed_limits (h : RPS.Projected.MixedLimits)
    (cols : BlockLearn.Binary.Trial.Columns) : R16c := by
  obtain ⟨n⟩ := RPS.Projected.normalization h
  exact of_normalization n cols

#check of_mixed_limits
#print axioms of_mixed_limits

theorem of_torsion_limits (h : RPS.Projected.MixedLimits) : R16c :=
  of_mixed_limits h (BlockLearn.Binary.Trial.from_traces BlockLearn.Binary.Trial.traces)

#check of_torsion_limits
#print axioms of_torsion_limits

/-- TB-73. One binary machine and polynomial, a positive fraction of
each sufficiently fine dyadic mesh, all signed rational dates through
`2^⌊B/5⌋` and every requested precision. -/
theorem r16c : R16c := of_torsion_limits RPS.Hierarchy.mixed_limits

#print R16c
#print Predicts
#print GridThrough
#print Through
#print Paid
#check r16c
#print axioms r16c

/-- TB-119. The ordinary-domain machine also serves the grid in
polynomial time, including the overhead of unsuccessful trials. -/
theorem full_grid : EndpointTensor.Machine.FullGrid := EndpointTensor.Machine.grid r16c

#print axioms full_grid

/-- TB-158. Inverse-mesh time for the checked first-acceptance machine.
The physical torus and the grid depth occur only in the proof. -/
theorem inverse_grid : InverseGrid := by
  obtain ⟨e,P,impl⟩ := BlockLearn.Binary.Trial.implementation
  obtain ⟨n⟩ := RPS.Projected.normalization RPS.Hierarchy.mixed_limits
  obtain ⟨μ,hm,_,S,_,pos,tori⟩ := n.five_tori (cap := 1) zero_lt_one
  refine grid_through ⟨e,P,impl⟩ hm pos (fun b B => 2^(B-b)) (fun _ _ => by positivity) ?_
  intro x hx
  obtain ⟨w,K,phys,⟨θ,rfl⟩,_⟩ := tori x hx
  exact CellScale.grid_ready hm (physical_turns phys) (fun t => phys.analytic t trivial)
    phys.rank phys.period phys.fibers (physical_static hm phys) θ

/-- The ordinary-domain machine inherits the same horizon. -/
theorem full_inverse_grid :
    ∃ b₀ : ℕ, EndpointTensor.Machine.FullGridThrough (fun B => 2^(B-b₀)) := by
  obtain ⟨b₀,h⟩ := inverse_grid
  exact ⟨b₀,EndpointTensor.Machine.grid_through h⟩

#print InverseGrid
#print axioms inverse_grid
#print axioms full_inverse_grid

/-- TB-156. This selection needs neither an acceptance assumption nor
binary bodies. `Prepared` includes the real paths' analytic data, a
common signed complex graph and the trained columns at all precisions. -/
theorem inverse_cells :
    ∃ μ : ℚ, 0 < μ ∧ ∃ (a : Anchor) (b : ℕ) (η : ℝ), 0 < η ∧
      ∀ᶠ B : ℕ in Filter.atTop, ∃ G : Finset (Address B),
        η * ((2:ℝ)^B)^12 ≤ G.card ∧
        ∀ i ∈ G, CellScale.Prepared μ b B (embed (point a B i)) := by
  obtain ⟨n⟩ := RPS.Projected.normalization RPS.Hierarchy.mixed_limits
  obtain ⟨μ,hm,_,S,_,pos,tori⟩ := n.five_tori (cap := 1) zero_lt_one
  refine ⟨μ,hm,CellScale.prepared_fraction pos ?_⟩
  intro x hx
  obtain ⟨w,K,phys,⟨θ,rfl⟩,_⟩ := tori x hx
  exact CellScale.prepare hm (physical_turns phys) (fun t => phys.analytic t trivial)
    phys.rank phys.period phys.fibers (physical_static hm phys) θ

#print axioms inverse_cells

/-- TB-159. One uniform component and one positive fraction, with
both the closed-cell training budgets and the all-date obstruction. -/
theorem inverse_degree_below {cap : ℝ} (hc : 0 < cap) :
    ∃ μ : ℚ, 0 < μ ∧ (μ:ℝ) < cap ∧ CellDegree.Joint μ := by
  obtain ⟨e,P,impl⟩ := BlockLearn.Binary.Trial.implementation
  obtain ⟨n⟩ := RPS.Projected.normalization RPS.Hierarchy.mixed_limits
  obtain ⟨μ,hm,small,S,_,pos,tori⟩ := n.five_tori hc
  refine ⟨μ,hm,small,CellDegree.select ⟨e,P,impl⟩ hm pos ?_⟩
  intro x hx
  obtain ⟨w,K,phys,⟨θ,rfl⟩,_⟩ := tori x hx
  have hol := fun t => phys.analytic t trivial
  refine ⟨CellDegree.visible (physical_turns phys) (continuous_iff_continuousAt.mpr
    fun t => (hol t).continuousAt) phys.period θ ?_,
    CellScale.grid_ready hm (physical_turns phys) hol phys.rank phys.period phys.fibers
      (physical_static hm phys) θ,
    fun l => CellScale.prepare_after l hm (physical_turns phys) hol phys.rank phys.period phys.fibers
      (physical_static hm phys) θ⟩
  have mass : SpatialKAM.masses μ = fun j => (PredictionTarget.masses μ j : ℝ) := by
    funext j
    fin_cases j <;> simp [SpatialKAM.masses,PredictionTarget.masses]
  simpa only [axial,mass,SpatialKAM.centered,absolute] using phys.spin θ

theorem inverse_degree : ∃ μ : ℚ, 0 < μ ∧ CellDegree.Joint μ := by
  obtain ⟨μ,hm,_,joint⟩ := inverse_degree_below zero_lt_one
  exact ⟨μ,hm,joint⟩

#print axioms inverse_degree_below
#print axioms inverse_degree

open FormatGrid in
/-- TB-154. Select the masses, program and rows *before* any exceptional
set. The unbounded exact-format question is separate from the bit cost. -/
theorem fast_rows :
    ∃ μ : ℚ, 0 < μ ∧ (μ:ℝ) < 1/3 ∧
    ∃ (a : Anchor) (b : ℕ) (η M δ : ℝ) (A : Algorithm) (Q : Polynomial ℕ),
      0 < η ∧ 0 < M ∧ 0 < δ ∧ ∀ᶠ B : ℕ in Filter.atTop,
      ∃ G : Finset (Address B), η * ((2:ℝ)^B)^12 ≤ G.card ∧
        (∀ i ∈ G, Through A Q μ M δ B (point a B i) (2^(B-b))) ∧
        (∀ p : FormatGrid.Poly 12, p ≠ 0 → ∀ H ⊆ G,
          (∀ i ∈ H, MvPolynomial.eval (row a B i) p = 0) →
          η * 2^B * H.card ≤ (p.totalDegree:ℝ) * G.card) ∧
        (Contact → Eliminate → ∀ F : Finset (Problem (threshold B)),
          F.card ≤ 2^threshold B → (∀ f ∈ F, Proper f.hits) →
          ∃ H ⊆ G, η * 2^(B-B/2) * H.card ≤ (G.card:ℝ) ∧
            ∀ i ∈ G, i ∉ H → ∀ f ∈ F, ¬ f.hits (row a B i)) := by
  obtain ⟨μ,hm,small,a,b,_,_,η,_,_,_,M,δ,hη,_,_,_,hM,hδ,A,Q,ev⟩ :=
    inverse_degree_below (show (0:ℝ) < 1/3 by norm_num)
  refine ⟨μ,hm,small,a,b,η,M,δ,A,Q,hη,hM,hδ,ev.mono fun B h => ?_⟩
  obtain ⟨G,big,good⟩ := h
  exact ⟨G,big,fun i hi => (good i hi).2.1,fun _ hp H _ => fraction a hη big hp H,
    fun h₁ h₂ => growing h₁ h₂ a hη big⟩

#print axioms fast_rows

/-- TB-67. Common training budgets for every rational point of a
positive fraction of closed cells. No input torus or mesh oracle. -/
theorem planetary_nodes :
    ∃ μ : ℚ, 0 < μ ∧ ∃ (a : Anchor) (η : ℝ), 0 < η ∧ ∀ᶠ B : ℕ in Filter.atTop,
      ∃ G : Finset (Address B), η * ((2:ℝ)^B)^12 ≤ G.card ∧
        ∀ i ∈ G, Nodes μ B (embed (point a B i)) := by
  obtain ⟨n⟩ := RPS.Projected.normalization RPS.Hierarchy.mixed_limits
  obtain ⟨μ,hm,_,S,_,pos,tori⟩ := spatial_five_tori n.secular n.chart (cap := 1) zero_lt_one
  refine ⟨μ,hm,node_fraction hm pos ?_ ?_⟩
  · intro x hx
    obtain ⟨w,K,phys,⟨θ,rfl⟩,_⟩ := tori x hx
    simpa only [zero_smul,add_zero] using (physical_turns phys θ).apart 0 (Set.mem_univ _)
  intro x hx
  obtain ⟨w,K,phys,⟨θ,rfl⟩,_⟩ := tori x hx
  have turn := physical_turns phys
  have image := physical_image phys
  have geom := (physical_static hm phys).geometry turn (image 0)
  have dyn := (geom.frames turn (image 0)).dynamics θ
  have bounds := (dyn.estimates image turn).bounds image
  exact bounds.stable (u := fun t => K (θ + t • w)) (by simp)
    (fun _ => Set.mem_range_self _) (turn θ)

#print axioms planetary_nodes

end ThreeBody.PredictionTarget
