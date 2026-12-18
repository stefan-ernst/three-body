module

public import ThreeBody.ReturnReverse
public import ThreeBody.ReturnCriteria

/-! TB-98. A first-variation test at one launch. All finite limits
of launch Jacobians over the local chart belong to a countable set.
The chain rule then leaves only countably many possible derivatives
for a fixed lag acting between chart points. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc Filter Topology Set

abbrev Matrix5 := Five →L[ℝ] Five

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x y : M} {K : Five → M} {Q : Z → Five} {C : Set Matrix5}

def point (K : Five → M) (u : Five) : Z := (K u).val
def readAt (Q : Z → Five) (y : M) := Q y.val

structure Landing (x : M) (K : Five → M) (Q : Z → Five) : Prop where
  start : K 0 = x
  hol : AnalyticAt ℝ (point K) 0
  read : AnalyticAt ℝ Q x.val
  left : ∀ᶠ u in 𝓝 0, readAt Q (K u) = u
  right : ∀ᶠ y in 𝓝 x, K (readAt Q y) = y

def actionAt (S : M → M) (K : Five → M) (Q : Z → Five) (i : ℕ) (u : Five) :=
  readAt Q (S^[i] (K u))

def LimitAt (S : M → M) (x : M) (A : ℕ → Matrix5) (y : M) (L : Matrix5) : Prop :=
  ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun i => S^[n i] x) atTop (𝓝 y) ∧
    Tendsto (fun i => A (n i)) atTop (𝓝 L)

def Fiber (S : M → M) (x : M) (A : ℕ → Matrix5) (C : Set Matrix5) (y : M) : Prop :=
  (∀ L, LimitAt S x A y L → L ∈ C) ∧ ∃ L, LimitAt S x A y L ∧ Function.Surjective L

def jet (S : M → M) (K : Five → M) (Q : Z → Five) (i : ℕ) : Matrix5 :=
  fderiv ℝ (actionAt S K Q i) 0

def Spectrum (S : M → M) (x : M) (K : Five → M) (Q : Z → Five) : Prop :=
  ∃ C : Set Matrix5, C.Countable ∧ ∀ᶠ y in 𝓝 x, Fiber S x (jet S K Q) C y

def ratios (C : Set Matrix5) : Set Matrix5 :=
  ⋃ A ∈ C, ⋃ B ∈ C, {D : Matrix5 | Function.Surjective A ∧ D.comp A = B}

theorem countable_ratios (hc : C.Countable) : (ratios C).Countable := by
  refine hc.biUnion fun A _ => hc.biUnion fun B _ => Set.Subsingleton.countable ?_
  rintro D ⟨onto,d⟩ E ⟨_,e⟩
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := onto u
  exact DFunLike.congr_fun (d.trans e.symm) v

namespace Landing
variable (l : Landing x K Q) (m : Mesh p h S k)

include l

theorem zero : readAt Q x = 0 := by simpa [l.start] using l.left.self_of_nhds

theorem cont : ContinuousAt K 0 := tendsto_subtype_rng.mpr l.hol.continuousAt

theorem reader : ContinuousAt (readAt Q : M → Five) x :=
  l.read.continuousAt.comp continuous_subtype_val.continuousAt

theorem injective : Function.Injective (fderiv ℝ (point K) 0) := by
  have read : AnalyticAt ℝ Q (point K 0) := by rw [point,l.start]; exact l.read
  have inv : Q ∘ point K =ᶠ[𝓝 0] id := l.left
  have d := read.differentiableAt.hasFDerivAt.comp 0 l.hol.differentiableAt.hasFDerivAt
  exact Function.LeftInverse.injective (g := fderiv ℝ Q (point K 0)) fun u =>
    DFunLike.congr_fun (d.unique ((hasFDerivAt_id (𝕜 := ℝ) (0:Five)).congr_of_eventuallyEq inv)) u

omit l in
theorem analytic (m : Mesh p h S k) (j : ℕ) {u : Five}
    (hu : AnalyticAt ℝ (point K) u) (hv : AnalyticAt ℝ Q (S^[j] (K u)).val) :
    AnalyticAt ℝ (actionAt S K Q j) u := by
  have eq : actionAt S K Q j = Q ∘ (realStep p h)^[j] ∘ point K := by
    funext a
    simp only [Function.comp_apply,point,m.along,actionAt,readAt]
  rw [eq]
  rw [← m.along] at hv
  exact hv.comp (f := (realStep p h)^[j] ∘ point K)
    ((m.hol j (K u)).comp (f := point K) hu)

include m

theorem cocycle (i j : ℕ) (good : AnalyticAt ℝ Q (S^[i] x).val)
    (inv : ∀ᶠ z in 𝓝 (S^[i] x), K (readAt Q z) = z)
    (diff : DifferentiableAt ℝ (actionAt S K Q j) (readAt Q (S^[i] x))) :
    jet S K Q (j+i) = (fderiv ℝ (actionAt S K Q j) (readAt Q (S^[i] x))).comp
      (jet S K Q i) := by
  have hi := analytic m i l.hol (by rwa [l.start])
  have c := ((m.cont.iterate i).continuousAt.comp l.cont).tendsto
  simp only [Function.comp_apply,l.start] at c
  have eq : actionAt S K Q (j+i) =ᶠ[𝓝 0] actionAt S K Q j ∘ actionAt S K Q i := by
    filter_upwards [c.eventually inv] with u e
    change K (readAt Q (S^[i] (K u))) = _ at e
    simp only [Function.comp_apply,actionAt,Function.iterate_add_apply,e]
  have atZero : actionAt S K Q i 0 = readAt Q (S^[i] x) := by rw [actionAt,l.start]
  unfold jet
  rw [eq.fderiv_eq,fderiv_comp _ (by rwa [atZero]) hi.differentiableAt,atZero]

theorem transfer {A : Matrix5} (lim : LimitAt S x (jet S K Q) y A) (j : ℕ)
    (good : AnalyticAt ℝ Q y.val) (inv : ∀ᶠ z in 𝓝 y, K (readAt Q z) = z)
    (hol : AnalyticAt ℝ (actionAt S K Q j) (readAt Q y)) :
    LimitAt S x (jet S K Q) (S^[j] y)
      ((fderiv ℝ (actionAt S K Q j) (readAt Q y)).comp A) := by
  obtain ⟨n,late,arrive,mat⟩ := lim
  refine ⟨fun i => j+n i,tendsto_atTop_mono (fun _ => Nat.le_add_left ..) late,?_,?_⟩
  · simp only [Function.iterate_add_apply]
    exact ((m.cont.iterate j).tendsto y).comp arrive
  have val := (continuous_subtype_val.tendsto y).comp arrive
  have coord : Tendsto (fun i => readAt Q (S^[n i] x)) atTop (𝓝 (readAt Q y)) :=
    good.continuousAt.tendsto.comp val
  have mult : Continuous (fun v : Matrix5 × Matrix5 => v.1.comp v.2) :=
    ((ContinuousLinearMap.compL ℝ Five Five Five).continuous.comp continuous_fst).clm_apply
      continuous_snd
  have prod := (mult.tendsto _).comp
    ((hol.fderiv.continuousAt.tendsto.comp coord).prodMk_nhds mat)
  refine prod.congr' ?_
  filter_upwards [val.eventually good.eventually_analyticAt,
    arrive.eventually (eventually_eventually_nhds.mpr inv),
    coord.eventually hol.eventually_analyticAt] with i hi he hj
  exact (l.cocycle m (n i) j hi he hj.differentiableAt).symm

theorem ratio (j : ℕ) {u : Five} (left : readAt Q (K u) = u)
    (a : Fiber S x (jet S K Q) C (K u)) (b : Fiber S x (jet S K Q) C (S^[j] (K u)))
    (good : AnalyticAt ℝ Q (K u).val) (inv : ∀ᶠ z in 𝓝 (K u), K (readAt Q z) = z)
    (hol : AnalyticAt ℝ (actionAt S K Q j) u) :
    fderiv ℝ (actionAt S K Q j) u ∈ ratios C := by
  obtain ⟨A,lim,surj⟩ := a.2
  have next := l.transfer m lim j good inv (by rwa [left])
  rw [left] at next
  exact mem_iUnion₂.mpr ⟨A,a.1 _ lim,mem_iUnion₂.mpr ⟨_,b.1 _ next,surj,rfl⟩⟩

end Landing
end ThreeBody.ReturnRows
