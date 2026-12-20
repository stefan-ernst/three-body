module
public import ThreeBody.PredictionPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-153. Use the ambient tube only for coefficient growth. Accuracy
is tested on actual launch balls, along one complex chord per point. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockLearn Metric Set
open Chart (CZ)

def starts (k n s : ℕ) (z : ℕ → Z) : Set Z :=
  {x | ∃ i ≤ 2^n, ∃ y, ‖y-z i‖ ≤ ulp s ∧ x = scaled k y}

structure Disks (p : Body → ℚ) (h : ℚ) (k m n s : ℕ) (r : ℝ)
    (z : ℕ → Z) (G : Set Z) : Prop where
  inside : ∀ u ∈ G, ‖u‖ ≤ 1/2
  cover : ∀ x ∈ starts k n s z, ∃ u ∈ G, ‖x-u‖ ≤ r/4
  small : r ≤ 1
  patch : ∀ u ∈ G, ∃ P : CZ → CZ,
    let B := closedBall (Chart.embed u) (2*r)
    AnalyticOnNhd ℂ P B ∧ (∀ y ∈ B, ‖y-P y‖ ≤ 2^m) ∧
    (∀ y ∈ B, ∀ v ∈ closedBall (P y) (Chart.radius m 0 n), ∀ i ≤ 2^n,
      ‖longMap p h k i v‖ ≤ 2^k) ∧
    ∀ x ∈ starts k n s z, ‖x-u‖ ≤ r → ∀ c : ℂ, ‖c‖ ≤ 2 → ∀ i ≤ 2^n,
      ‖longMap p h k i (P (Chart.embed x) + c • (Chart.embed x - P (Chart.embed x)))‖ ≤ 2^k

variable {p : Body → ℚ} {h : ℚ} {k m n s : ℕ} {r : ℝ} {z : ℕ → Z} {G : Set Z}

theorem Disks.point (a : Disks p h k m n s r z G) {x : Z} (hx : x ∈ starts k n s z)
    {i : ℕ} (hi : i ≤ 2^n) : ‖x‖ ≤ 1 ∧ ‖longMap p h k i (Chart.embed x)‖ ≤ 2^k := by
  obtain ⟨u,hu,near⟩ := a.cover x hx
  obtain ⟨P,_,_,_,line⟩ := a.patch u hu
  refine ⟨by linarith [a.inside u hu,a.small,norm_le_norm_sub_add x u],?_⟩
  simpa using line x hx (by linarith [norm_nonneg (x-u)]) 1 (by simp) i hi

theorem promise (m : ℕ) :
    ∃ q : Polynomial ℕ, q.natDegree ≤ 2 ∧
      ∀ {r : ℝ}, 1/(2:ℝ)^m ≤ r → ∀ {p h k n s z G},
        k ≤ m → Cell.Safe p h (2^k+1) → Disks p h k m n s r z G →
        Promise z (samples p h) n s k (q.eval (n+s)) (q.eval (n+s)) := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (Real.exp (2 * Fintype.card Coord))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨q,dq,hq⟩ := Chart.cost_polynomial m (c*2^m)
    (Chart.localization (Fintype.card Coord) (2^m))
  refine ⟨q,dq,?_⟩
  intro r hr p h k n s z G hk safe a i hi
  have km : (2:ℝ)^k ≤ 2^m := pow_le_pow_right₀ (by norm_num) hk
  have pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  let f := fun (j : Coord) (v : CZ) => longMap p h k i v j
  have component (j : Coord) :
      ∃ b : MvPolynomial Coord ℝ, b.totalDegree ≤ q.eval (n+s) ∧ Chart.mass b ≤ 2^q.eval (n+s) ∧
        ∀ x ∈ starts k n s z, |MvPolynomial.eval x b - (f j (Chart.embed x)).re| ≤
          1/2^(4*s) := by
    rw [hq]
    apply Chart.common_on hr (by positivity : 0 < (2:ℕ)^m) (by push_cast; exact hr)
      hc.le s a.inside _ a.cover
    · intro u hu
      obtain ⟨P,hol,disp,small,line⟩ := a.patch u hu
      let π : CZ →L[ℂ] ℂ := ContinuousLinearMap.proj j
      have atPoint (v : CZ) (b : ∀ l ≤ 2^n, ‖longMap p h k l v‖ ≤ 2^k) :
          AnalyticAt ℂ (f j) v ∧ ‖f j v‖ ≤ 2^m := by
        have g := longMap_hol (i := i) (V := {v}) safe
          (fun l hl w hw => by rw [mem_singleton_iff.mp hw]; exact b l (hl.trans hi)) v rfl
        exact ⟨(π.analyticAt _).comp g,(norm_le_pi_norm _ j).trans ((b i hi).trans km)⟩
      obtain ⟨hp,le,room⟩ := Chart.disk_room m 0 n s
      obtain ⟨U,H,B,T⟩ := Chart.two_radius_line (f := f j) hol disp
        (fun y hy v hv => (atPoint v (small y hy v hv)).1)
        (fun y hy v hv => (atPoint v (small y hy v hv)).2) hp le room (by positivity)
        (Chart.radius_pos _ _ _) (Chart.order m (n+s))
      refine ⟨U,H,fun y hy => (B y hy).trans (Chart.growth_bound _ _),?_⟩
      intro x hx near
      have mem : Chart.embed x ∈ closedBall (Chart.embed u) (2*r) := by
        rw [mem_closedBall_iff_norm,← Chart.embed_sub,Chart.norm_embed]; linarith
      refine (T _ mem ?_ ?_).trans_eq (Chart.tail_cost _ _)
      · refine DifferentiableOn.diffContOnCl_ball (U := closedBall 0 2) ?_ (Subset.refl _)
        intro t ht
        have g := (atPoint _ (line x hx near t (mem_closedBall_zero_iff.mp ht))).1
        exact (g.differentiableAt.comp t (show DifferentiableAt ℂ
          (fun c : ℂ => P (Chart.embed x) + c • (Chart.embed x - P (Chart.embed x))) t
            by fun_prop)).differentiableWithinAt
      · exact fun t ht => (atPoint _ (line x hx near t
          (mem_closedBall_zero_iff.mp (sphere_subset_closedBall ht)))).2
    · intro x hx
      obtain ⟨cap,b⟩ := a.point hx hi
      exact ⟨cap,(Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ j).trans (b.trans km))⟩
  choose b db mb fit using component
  refine ⟨b,fun j => ⟨db j,fun e => (Chart.coeff_le_mass _ e).trans (mb j)⟩,?_⟩
  intro l hl y hy
  refine (pi_norm_le_iff_of_nonneg (by unfold ulp; positivity)).mpr fun j => ?_
  have eq := fit j _ ⟨l,by omega,y,hy,rfl⟩
  change |MvPolynomial.eval _ _ - (longMap p h k i (inputPoint k y) j).re| ≤ _ at eq
  rw [longMap_real,Chart.embed_apply,Complex.ofReal_re] at eq
  exact eq

end ThreeBody.PredictionTarget.CellScale
