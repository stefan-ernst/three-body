module

public import ThreeBody.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-55. Two point sources, without the zeroth potential moment.
Assumes the projected moments; extracting them from a launch function
is a separate step. -/
@[expose] public section
noncomputable section
namespace ThreeBody.SourceMoments

/-- Bad projection: the vector is along the omitted axis. -/
def axial (v : V3) (i : Fin 3) : Prop := ∀ j, j ≠ i → v j = 0

private lemma unique_axis {v : V3} (h : v ≠ 0) {i j : Fin 3}
    (a : axial v i) (b : axial v j) : i = j := by
  by_contra n
  apply h
  funext k
  by_cases e : k = i
  · exact b k (e ▸ n)
  exact a k e

/-- Three coordinate planes suffice: the two nonzero nodes and their
difference cannot point along three different axes. -/
theorem plane (u v : V3) (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v) :
    ∃ i, ¬axial u i ∧ ¬axial v i ∧ ¬axial (u-v) i := by
  have hd : u-v ≠ 0 := sub_ne_zero.mpr hne
  have miss (i j : Fin 3) : ∃ k, k ≠ i ∧ k ≠ j := by decide +revert
  have avoid (w : V3) (h : w ≠ 0) : ∃ i, ∀ k, axial w k → k = i := by
    by_cases e : ∃ i, axial w i
    · obtain ⟨i,a⟩ := e
      exact ⟨i,fun _ b => unique_axis h b a⟩
    exact ⟨0,fun k b => (e ⟨k,b⟩).elim⟩
  obtain ⟨i,a⟩ := avoid u hu
  obtain ⟨j,b⟩ := avoid v hv
  obtain ⟨l,c⟩ := avoid (u-v) hd
  by_contra bad
  obtain ⟨k,ki,kj⟩ := miss i j
  obtain ⟨r,rj,rl⟩ := miss j l
  obtain ⟨s,si,sl⟩ := miss i l
  have d : axial (u-v) k := by
    by_contra e
    exact bad ⟨k,mt (a k) ki,mt (b k) kj,e⟩
  have f : axial u r := by
    by_contra e
    exact bad ⟨r,e,mt (b r) rj,mt (c r) rl⟩
  have g : axial v s := by
    by_contra e
    exact bad ⟨s,mt (a s) si,e,mt (c s) sl⟩
  apply hd
  funext t
  by_cases e : t = k
  · subst t
    exact sub_eq_zero.mpr ((f k (fun h => ki (h.trans (a r f)))).trans
      (g k (fun h => kj (h.trans (b s g)))).symm)
  exact d t e

variable {K : Type*} [Field K]

def moment (a b x y : K) (n : ℕ) := a*x^n + b*y^n
def det (s : ℕ → K) := s 1*s 3 - s 2^2
def rootSum (s : ℕ → K) := (s 1*s 4 - s 2*s 3) / det s
def rootProd (s : ℕ → K) := (s 2*s 4 - s 3^2) / det s

variable {a b x y : K}

theorem factor (a b x y : K) :
    det (moment a b x y) = a*b*x*y*(x-y)^2 := by
  unfold det moment
  ring

theorem usable (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≠ y) :
    det (moment a b x y) ≠ 0 := by
  rw [factor]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hx) hy)
    (pow_ne_zero _ (sub_ne_zero.mpr h))

/-- No assumptions on a prospective root. Only moments 1 through 4 are used. -/
theorem roots (h : det (moment a b x y) ≠ 0) (t : K) :
    t^2 - rootSum (moment a b x y)*t + rootProd (moment a b x y) = 0 ↔
      t = x ∨ t = y := by
  have eq : t^2 - rootSum (moment a b x y)*t + rootProd (moment a b x y) =
      (t-x)*(t-y) := by
    unfold rootSum rootProd
    field_simp
    unfold det moment
    ring
  rw [eq,mul_eq_zero,sub_eq_zero,sub_eq_zero]

def weight (s : ℕ → K) (x y : K) := (s 2 - y*s 1) / (x*(x-y))
def height (s : ℕ → K) (h₀ h₁ x y : K) := (h₁ - y*h₀) / (weight s x y * (x-y))

theorem recover (h : det (moment a b x y) ≠ 0) (u v : K) :
    weight (moment a b x y) x y = a ∧
    height (moment a b x y) (a*u+b*v) (a*x*u+b*y*v) x y = u := by
  rw [factor] at h
  have hn : x-y ≠ 0 := fun e => h (by simp [e])
  have hx : x ≠ 0 := fun e => h (by simp [e])
  have ha : a ≠ 0 := fun e => h (by simp [e])
  have hw : weight (moment a b x y) x y = a := by
    unfold weight moment
    field_simp
    ring
  refine ⟨hw,?_⟩
  rw [height,hw]
  field_simp
  ring

end ThreeBody.SourceMoments
