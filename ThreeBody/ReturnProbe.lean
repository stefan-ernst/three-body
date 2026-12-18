module

public import ThreeBody.ReturnSymmetry

/-! TB-98. Interpolate only the projected launch columns, with no
lag index. The two commuting fields need no signed tests. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Set Series

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {P : Rows5} {v : ℕ → Five} {U : Fin 5 → Z}

def Probe (S : M → M) (x : M) (P : Rows5) (v : ℕ → Five) : Prop :=
  ∃ (r : ℝ) (V : Set M) (C : ℝ), 0 < r ∧ V ∈ 𝓝 x ∧ 0 ≤ C ∧
    ∀ (l : ℕ) (i : Fin l → Fin l), (∀ a, S^[(i a).val] x ∈ V) →
      Cancels (fun a => r • obs P x (S^[(i a).val] x)) (fun a => v (i a).val) C

def Column (S : M → M) (x : M) (P : Rows5) (v : ℕ → Five) : Prop :=
  ∃ f : Five → Five, AnalyticAt ℝ f 0 ∧ ∀ᶠ y in 𝓝 x, ∀ j : ℕ, S^[j] x = y →
    f (obs P x y) = v j

theorem Probe.column (a : Probe S x P v) : Column S x P v := by
  obtain ⟨r,V,C,_,hv,hc,test⟩ := a
  have scalar (b : Fin 5) : Tests S x (r • P) (fun i _ _ => v i b) := by
    refine ⟨V,C,hv,hc,fun l i h _ _ c ε he size mom => ?_⟩
    have bd := test l i h c ε he size mom
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc he)).mpr
    intro u
    simpa only [Finset.sum_apply,Pi.smul_apply] using!
      (norm_le_pi_norm _ b).trans bd
  choose F hol hit using fun b => (scalar b).fits.germ
  let D := r • (1 : Matrix5)
  let A : Z →L[ℝ] ℝ := ContinuousLinearMap.proj (.inr 0)
  refine ⟨fun w b => A (atTime 0 (F b (D w))),analyticAt_pi_iff.mpr fun b => ?_,?_⟩
  · have h : AnalyticAt ℝ (F b) (D 0) := by rw [map_zero]; exact hol b
    exact (A.analyticAt _).comp (((atTime 0).analyticAt _).comp (h.comp (D.analyticAt _)))
  filter_upwards [eventually_all.mpr hit] with y hy
  intro j hj
  funext b
  exact congrFun (hy b j hj 0) (.inr 0)

def response (p : Body → ℚ) (h : ℚ) (x : M) (P : Rows5) (u : Z) (j : ℕ) :=
  P (fderiv ℝ (samples p h j) x.val u)

theorem Symmetry.column {W : Z → Z} (a : Symmetry p h W) (m : Mesh p h S k)
    (dense : DenseRange (fun j : ℕ => S^[j] x)) (cut : Cut S x P) :
    Column S x P (response p h x P (W x)) := by
  obtain ⟨G,hol,base,read⟩ := cut.inverse_dense dense (observe_hol P x) (observe_zero P x)
    (observe_deriv P x)
  refine ⟨P ∘ W ∘ G,(P.analyticAt _).comp ((a.hol _).comp hol),?_⟩
  filter_upwards [read] with y hy
  rintro j rfl
  simp only [response,a.along m,Function.comp_apply,obs,hy]

/-- The actual ambient secants fix the directions tested by the
variational equation. No synchronisation of the five scales. -/
def Tangent (S : M → M) (x : M) (u : Z) : Prop :=
  ∃ (i : ℕ → ℕ) (s : ℕ → ℝ), (∀ n, 0 ≤ s n) ∧
    Tendsto (fun n => S^[i n] x) atTop (𝓝 x) ∧
    Tendsto (fun n => s n • ((S^[i n] x).val - x.val)) atTop (𝓝 u)

structure Probes (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M)
    (P : Rows5) (U : Fin 5 → Z) : Prop where
  cut : Cut S x P
  axes : ∀ b, P (U b) = axis b
  tangent : ∀ b, Tangent S x (U b)
  time : U 0 = Symmetry.drift p x
  spin : ∃ e : V3, U 1 = rotation e x
  test : ∀ b, b ≠ 0 → b ≠ 1 → Probe S x P (response p h x P (U b))

theorem Probes.frame (a : Probes p h S x P U) (m : Mesh p h S k)
    (dense : DenseRange (fun j : ℕ => S^[j] x)) :
    ∃ B : Five → Matrix5, AnalyticAt ℝ B 0 ∧ B 0 = 1 ∧
      ∀ᶠ y in 𝓝 x, ∀ j : ℕ, S^[j] x = y → ∀ b,
        B (obs P x y) (axis b) = response p h x P (U b) j := by
  have all (b) : Column S x P (response p h x P (U b)) := by
    by_cases h₀ : b = 0
    · rw [h₀,a.time]
      exact (Symmetry.time p h).column m dense a.cut
    by_cases h₁ : b = 1
    · obtain ⟨e,eq⟩ := a.spin
      rw [h₁,eq]
      exact (Symmetry.spin p h e).column m dense a.cut
    exact (a.test b h₀ h₁).column
  choose f hol hit using all
  refine ⟨fun w => columns (fun b => f b w),(columns.analyticAt _).comp
    (f := fun w b => f b w) (analyticAt_pi_iff.mpr hol),?_,?_⟩
  · have e (b) : f b 0 = axis b := by
      simpa [response,samples,a.axes] using (hit b).self_of_nhds 0 rfl
    simp_rw [e]
    exact assemble 1
  filter_upwards [eventually_all.mpr hit] with y hy
  intro j hj b
  rw [columns_axis]
  exact hy b j hj

end ThreeBody.ReturnRows
