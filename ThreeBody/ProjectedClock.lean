module

public import ThreeBody.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-221. Gravitational curvature of three ordered projected gaps.
The axis is a Cartesian coordinate after a fixed orthogonal change
of frame. No lower bound on a mass ratio or on a gap ratio. -/
@[expose] public noncomputable section
namespace ThreeBody.ProjectedClock

private theorem triangle (p q r : V3) :
    separation p r ≤ separation p q + separation q r := by
  let x := q - p
  let y := r - q
  have h (a b : V3) : separation a b ^ 2 = dot (b-a) (b-a) := by
    rw [← edge_length, length_sq]
  have cs : dot x y ≤ separation p q * separation q r := by
    have e : (dot x y)^2 ≤ (separation p q * separation q r)^2 := by
      rw [mul_pow, h, h]
      exact sub_nonneg.mp ((gram x y) ▸ dot_nonneg (cross x y))
    exact le_of_sq_le_sq e (by unfold separation; positivity)
  have expand : separation p r ^ 2 =
      separation p q ^ 2 + separation q r ^ 2 + 2 * dot x y := by
    rw [h, h, h]
    simp [x, y, dot, Fin.sum_univ_three]
    ring
  apply le_of_sq_le_sq _ (by unfold separation; positivity)
  linarith only [cs, expand]

private theorem coord (p q : V3) (k : Fin 3) : q k - p k ≤ separation p q := by
  apply le_of_sq_le_sq _ (by unfold separation; positivity)
  rw [separation, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (f := fun j => (q j - p j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- The potentially large subtraction in the contribution of one
outer body. When `b` is small, the two pulls must be compared before
taking absolute values. -/
theorem outer {a b r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : a ≤ r) (hR : 0 < R) (ht : R ≤ r + 8*b) :
    (a/b) * ((r^3)⁻¹ - (R^3)⁻¹) ≤ (r^3)⁻¹ / 2 + 8192 * (R^3)⁻¹ := by
  have rp := ha.trans_le hr
  by_cases far : 2*a ≤ b
  · have h : a/b ≤ 1/2 := by rw [div_le_div_iff₀ hb (by norm_num : (0:ℝ) < 2)]; linarith
    calc
      _ ≤ a/b * (r^3)⁻¹ := by gcongr; exact sub_le_self _ (by positivity)
      _ ≤ 1/2 * (r^3)⁻¹ := by gcongr
      _ ≤ _ := by linarith [show 0 < (R^3)⁻¹ by positivity]
  have h : b ≤ 2*r := by linarith
  have h₁ : b*r ≤ 2*r^2 := by nlinarith [mul_le_mul_of_nonneg_right h rp.le]
  have h₂ : b^2 ≤ 4*r^2 := by nlinarith [sq_le_sq₀ hb.le (by positivity : 0 ≤ 2*r) |>.mpr h]
  have dvd : R^3 - r^3 ≤ 8192*b*r^2 := by
    calc
      _ ≤ (r+8*b)^3 - r^3 := by gcongr
      _ = b*(24*r^2 + 192*b*r + 512*b^2) := by ring
      _ ≤ b*(8192*r^2) := by gcongr; linarith [sq_nonneg r]
      _ = _ := by ring
  have bound : a*(R^3-r^3) ≤ 8192*b*r^3 := by
    calc
      _ ≤ a*(8192*b*r^2) := by gcongr
      _ ≤ r*(8192*b*r^2) := by gcongr
      _ = _ := by ring
  apply le_trans (b := 8192 * (R^3)⁻¹)
  · field_simp
    linarith only [bound]
  · exact le_add_of_nonneg_left (by positivity)

def weight (m : Body → ℝ) (p : Triple) :=
  (m 0+m 1) * (separation (p 0) (p 1)^3)⁻¹ +
  (m 1+m 2) * (separation (p 1) (p 2)^3)⁻¹ +
  (m 0+m 2) * (separation (p 0) (p 2)^3)⁻¹

def gap (p : Triple) (k : Fin 3) (i j : Body) := p j k - p i k

structure Ordered (p : Triple) (k : Fin 3) : Prop where
  left : 0 < gap p k 0 1
  right : 0 < gap p k 1 2
  first : separation (p 0) (p 1) ≤ 8 * gap p k 0 1
  second : separation (p 1) (p 2) ≤ 8 * gap p k 1 2

def ratio (p v : Triple) (k : Fin 3) (i j : Body) :=
  gap v k i j / gap p k i j

def score (p v : Triple) (k : Fin 3) :=
  ratio p v k 0 1 + ratio p v k 1 2 + 8192 * ratio p v k 0 2

private theorem combine {a b A B C l u r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (hu : 0 < u) (hr : 0 < r)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (x : a/b*(A-C) ≤ A/2 + 8192*C) (y : b/a*(B-C) ≤ B/2 + 8192*C) :
    ((l+u)*A + (u+r)*B + (l+r)*C)/2 ≤
      - (((-(l+u)*a*A + r*(b*B-(a+b)*C))/a) +
         ((-(u+r)*b*B + l*(a*A-(a+b)*C))/b) +
         8192 * ((-(l+r)*(a+b)*C - u*(a*A+b*B))/(a+b))) := by
  have z : 0 ≤ 8192 * u * (a*A+b*B)/(a+b) := by positivity
  have e : - (((-(l+u)*a*A + r*(b*B-(a+b)*C))/a) +
         ((-(u+r)*b*B + l*(a*A-(a+b)*C))/b) +
         8192 * ((-(l+r)*(a+b)*C - u*(a*A+b*B))/(a+b))) =
      l*(A+C+8192*C-a/b*(A-C)) + r*(B+C+8192*C-b/a*(B-C)) +
      u*(A+B) + 8192*u*(a*A+b*B)/(a+b) := by
    have := add_pos ha hb
    field_simp
    ring
  rw [e]
  linarith only [z, mul_le_mul_of_nonneg_left x hl.le, mul_le_mul_of_nonneg_left y hr.le,
    mul_pos hl hC, mul_pos hr hC, mul_pos hu hA, mul_pos hu hB]

theorem pressure {m : Body → ℝ} {p : Triple} {k : Fin 3}
    (hm : ∀ i, 0 < m i) (hp : Ordered p k) :
    weight m p / 2 ≤ -score p (accel m p) k := by
  let a := gap p k 0 1
  let b := gap p k 1 2
  let A := (separation (p 0) (p 1)^3)⁻¹
  let B := (separation (p 1) (p 2)^3)⁻¹
  let C := (separation (p 0) (p 2)^3)⁻¹
  have e : gap p k 0 2 = a+b := by unfold a b gap; ring
  have ap := hp.left.trans_le (coord (p 0) (p 1) k)
  have bp := hp.right.trans_le (coord (p 1) (p 2) k)
  have cp : 0 < separation (p 0) (p 2) :=
    lt_of_lt_of_le (by change 0 < gap p k 0 2; rw [e]; exact add_pos hp.left hp.right)
      (coord _ _ k)
  have x := outer hp.left hp.right (coord _ _ k) cp
    ((triangle (p 0) (p 1) (p 2)).trans (by linarith [hp.second]))
  have y := outer hp.right hp.left (coord _ _ k) cp
    ((triangle (p 0) (p 1) (p 2)).trans (by linarith [hp.first]))
  have h := combine hp.left hp.right (hm 0) (hm 1) (hm 2)
    (show 0 < A by unfold A; positivity) (show 0 < B by unfold B; positivity)
    (show 0 < C by unfold C; positivity) x y
  apply h.trans_eq
  unfold score ratio
  rw [e]
  simp [a, b, A, B, C, gap, accel, Fin.sum_univ_three]
  rw [separation_symm (p 1) (p 0), separation_symm (p 2) (p 0),
      separation_symm (p 2) (p 1)]
  ring

def kinetic (p v : Triple) (k : Fin 3) :=
  ratio p v k 0 1 ^ 2 + ratio p v k 1 2 ^ 2 + 8192 * ratio p v k 0 2 ^ 2

theorem score_sq (p v : Triple) (k : Fin 3) :
    score p v k ^ 2 ≤ 8194 * kinetic p v k := by
  let a := ratio p v k 0 1
  let b := ratio p v k 1 2
  let c := ratio p v k 0 2
  change (a+b+8192*c)^2 ≤ 8194*(a^2+b^2+8192*c^2)
  linarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

variable {m : Body → ℝ} {I : Set ℝ} {x v : Path 3} {t : ℝ} {k : Fin 3}

theorem curvature (H : Solves m I x v) (ht : t ∈ I) (hp : Ordered (x t) k) :
    ∃ d, HasDerivAt (fun r => score (x r) (v r) k) d t ∧
      weight m (x t)/2 + kinetic (x t) (v t) k ≤ -d := by
  have rate (i j : Body) (hg : 0 < gap (x t) k i j) :
      HasDerivAt (fun r => ratio (x r) (v r) k i j)
        (ratio (x t) (accel m (x t)) k i j - ratio (x t) (v t) k i j ^ 2) t := by
    have a := (H.gravity t ht j k).fun_sub (H.gravity t ht i k)
    have b := (H.velocity t ht j k).fun_sub (H.velocity t ht i k)
    apply (a.fun_div b hg.ne').congr_deriv
    unfold ratio gap
    unfold gap at hg
    field_simp
  have long : 0 < gap (x t) k 0 2 := by
    have l := hp.left
    have r := hp.right
    unfold gap at *
    linarith
  refine ⟨_, ((rate 0 1 hp.left).fun_add (rate 1 2 hp.right)).fun_add
    ((rate 0 2 long).const_mul 8192), ?_⟩
  have e := pressure H.positive hp
  unfold score at e
  unfold kinetic
  linarith only [e]

def cost (m : Body → ℝ) (p v : Triple) (k : Fin 3) :=
  weight m p / 2 + kinetic p v k

private theorem falling {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, ∃ d, HasDerivAt f d t ∧ d ≤ 0) :
    f b ≤ f a := by
  have anti : AntitoneOn f (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨d,hd,le⟩ := h t (interior_subset ht)
        rwa [hd.deriv])
  exact anti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- A time-weighted square removes the potentially unbounded rate
at the anchor. Either endpoint may serve as the anchor. -/
theorem barrier (H : Solves m I x v) {a b : ℝ} (hab : a ≤ b)
    (hs : Set.Icc a b ⊆ I) (ho : ∀ r ∈ Set.Icc a b, Ordered (x r) k) (u : ℝ) :
    (b-u)^2 * score (x b) (v b) k - 8194*b ≤
    (a-u)^2 * score (x a) (v a) k - 8194*a := by
  apply falling (f := fun r => (r-u)^2 * score (x r) (v r) k - 8194*r) hab
  intro r hr
  obtain ⟨d,hd,le⟩ := curvature H (hs hr) (ho r hr)
  have w : 0 ≤ weight m (x r) := by
    have := H.positive 0
    have := H.positive 1
    have := H.positive 2
    unfold weight separation
    positivity
  have q : score (x r) (v r) k ^ 2 ≤ -8194*d := by
    linarith only [score_sq (x r) (v r) k, le, w]
  refine ⟨_, ((((hasDerivAt_id' r).sub_const u).fun_pow 2).fun_mul hd).fun_sub
    ((hasDerivAt_id' r).const_mul 8194), ?_⟩
  norm_num
  linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg (r-u)),
    sq_nonneg ((r-u)*score (x r) (v r) k - 8194)]

private theorem score_drop (H : Solves m I x v) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hs : Set.Icc (a-δ) (b+δ) ⊆ I)
    (ho : ∀ r ∈ Set.Icc (a-δ) (b+δ), Ordered (x r) k) :
    δ * (score (x a) (v a) k - score (x b) (v b) k) ≤ 16388 := by
  have l : Set.Icc (a-δ) a ⊆ Set.Icc (a-δ) (b+δ) :=
    Set.Icc_subset_Icc le_rfl (by linarith)
  have r : Set.Icc b (b+δ) ⊆ Set.Icc (a-δ) (b+δ) :=
    Set.Icc_subset_Icc (by linarith) le_rfl
  have left := barrier H (by linarith : a-δ ≤ a) (l.trans hs) (fun t h => ho t (l h)) (a-δ)
  have right := barrier H (by linarith : b ≤ b+δ) (r.trans hs) (fun t h => ho t (r h)) (b+δ)
  apply le_of_mul_le_mul_left _ hδ
  linarith only [left,right]

/-- On every inner interval some time has small projected cost,
regardless of the launch velocities or the clearance. -/
theorem window (H : Solves m I x v) {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hs : Set.Icc (a-δ) (b+δ) ⊆ I)
    (ho : ∀ r ∈ Set.Icc (a-δ) (b+δ), Ordered (x r) k)
    {z : ℝ} (hz : ∀ r ∈ Set.Icc a b, z ≤ cost m (x r) (v r) k) :
    δ * (b-a) * z ≤ 16388 := by
  have mid : Set.Icc a b ⊆ Set.Icc (a-δ) (b+δ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have dec : score (x b) (v b) k + z*b ≤ score (x a) (v a) k + z*a := by
    apply falling (f := fun t => score (x t) (v t) k + z*t) hab.le
    intro t ht
    obtain ⟨d,hd,le⟩ := curvature H (hs (mid ht)) (ho t (mid ht))
    refine ⟨_, hd.fun_add ((hasDerivAt_id' t).const_mul z), ?_⟩
    have p := hz t ht
    unfold cost at p
    linarith only [p,le]
  linarith only [score_drop H hab.le hδ hs ho, mul_le_mul_of_nonneg_left dec hδ.le]

private theorem pairs {i j : Body} (hij : i < j) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> simp_all

private theorem margins {p : Triple} (hp : Ordered p k) {i j : Body} (hij : i < j) :
    0 < gap p k i j ∧ separation (p i) (p j) ≤ 8 * gap p k i j := by
  rcases pairs hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hp.left, hp.first⟩
  · have e : gap p k 0 2 = gap p k 0 1 + gap p k 1 2 := by unfold gap; ring
    rw [e]
    exact ⟨add_pos hp.left hp.right,
      (triangle _ (p 1) _).trans (by linarith [hp.first, hp.second])⟩
  · exact ⟨hp.right, hp.second⟩

private theorem single (p v : Triple) {i j : Body} (hij : i < j) :
    ratio p v k i j ^ 2 ≤ kinetic p v k := by
  unfold kinetic
  rcases pairs hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    linarith only [sq_nonneg (ratio p v k 0 1), sq_nonneg (ratio p v k 1 2),
      sq_nonneg (ratio p v k 0 2)]

/-- No edge can expand by a large factor on a sufficiently short
fraction of the available two-sided window. -/
theorem comparable (H : Solves m I x v) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (short : 16388 * (b-a) ≤ δ) (hs : Set.Icc (a-δ) (b+δ) ⊆ I)
    (ho : ∀ r ∈ Set.Icc (a-δ) (b+δ), Ordered (x r) k) {i j : Body} (hij : i < j) :
    separation (x b i) (x b j) ≤ 24 * separation (x a i) (x a j) := by
  have mid : Set.Icc a b ⊆ Set.Icc (a-δ) (b+δ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨ha,_⟩ := margins (ho a (mid (Set.left_mem_Icc.mpr hab))) hij
  obtain ⟨hb,top⟩ := margins (ho b (mid (Set.right_mem_Icc.mpr hab))) hij
  let h := b-a
  let f := fun r => h^2 * score (x r) (v r) k + 2*h*Real.log (gap (x r) k i j) - r
  have fall : f b ≤ f a := by
    apply falling hab
    intro r hr
    have ht := hs (mid hr)
    have hp := ho r (mid hr)
    obtain ⟨d,hd,le⟩ := curvature H ht hp
    have w : 0 ≤ weight m (x r) := by
      have := H.positive 0
      have := H.positive 1
      have := H.positive 2
      unfold weight separation
      positivity
    have y : d ≤ -(ratio (x r) (v r) k i j)^2 :=
      by linarith only [single (k := k) (x r) (v r) hij, le, w]
    have dg : HasDerivAt (fun s => Real.log (gap (x s) k i j))
        (ratio (x r) (v r) k i j) r :=
      ((H.velocity r ht j k).fun_sub (H.velocity r ht i k)).log (margins hp hij).1.ne'
    refine ⟨_, ((hd.const_mul (h^2)).fun_add (dg.const_mul (2*h))).fun_sub
      (hasDerivAt_id' r), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg h),
      sq_nonneg (h * ratio (x r) (v r) k i j - 1)]
  have bound : Real.log (gap (x b) k i j) ≤ 1 + Real.log (gap (x a) k i j) := by
    rcases hab.eq_or_lt with e | lt
    · rw [e]; linarith
    have pos : 0 < h := sub_pos.mpr lt
    have drop := score_drop H hab hδ hs ho
    have small : h * (score (x a) (v a) k - score (x b) (v b) k) ≤ 1 := by
      apply le_of_mul_le_mul_left _ hδ
      change 16388*h ≤ δ at short
      linarith only [mul_le_mul_of_nonneg_left drop pos.le, short]
    unfold f at fall
    apply le_of_mul_le_mul_left _ pos
    linarith only [fall, mul_le_mul_of_nonneg_left small pos.le, show h = b-a from rfl]
  have cmp := Real.exp_le_exp.mpr bound
  rw [Real.exp_log hb, Real.exp_add, Real.exp_log ha] at cmp
  have c : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have lo : gap (x a) k i j ≤ separation (x a i) (x a j) := coord _ _ k
  linarith only [top, cmp, mul_le_mul_of_nonneg_right c ha.le, lo]

/-- Interior free-fall estimate from the actual Newtonian equations.
Any three positive masses, either physical time direction. -/
theorem interior (H : Solves m I x v) {δ : ℝ} (hδ : 0 < δ)
    (hs : Set.Icc (t-2*δ) (t+2*δ) ⊆ I)
    (ho : ∀ r ∈ Set.Icc (t-2*δ) (t+2*δ), Ordered (x r) k) :
    δ^2 * weight m (x t) ≤ 2 * 24^3 * 16388^2 := by
  have sub : Set.Icc (t-δ) (t+δ/16388+δ) ⊆ Set.Icc (t-2*δ) (t+2*δ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have h := window H (by linarith : t < t+δ/16388) hδ (sub.trans hs)
    (fun r hr => ho r (sub hr)) (z := weight m (x t) / (2*24^3))
  suffices δ * (t+δ/16388-t) * (weight m (x t) / (2*24^3)) ≤ 16388 by
    linarith only [this]
  apply h
  intro r hr
  have cut : Set.Icc (t-δ) (r+δ) ⊆ Set.Icc (t-2*δ) (t+2*δ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith [hr.2])
  have safe := H.apart r (hs (cut ⟨by linarith [hr.1], by linarith⟩))
  have term (i j : Body) (ij : i < j) :
      (m i+m j)*(separation (x t i) (x t j)^3)⁻¹ ≤
        24^3 * ((m i+m j)*(separation (x r i) (x r j)^3)⁻¹) := by
    have near := comparable H hr.1 hδ (by linarith [hr.2]) (cut.trans hs)
      (fun s h => ho s (cut h)) ij
    have pos := safe i j ij.ne
    have pos₀ : 0 < separation (x t i) (x t j) := by linarith
    have pow := pow_le_pow_left₀ pos.le near 3
    rw [mul_pow] at pow
    have mass := add_pos (H.positive i) (H.positive j)
    field_simp
    linarith only [pow]
  have paid : 0 ≤ kinetic (x r) (v r) k := by unfold kinetic; positivity
  unfold cost weight
  linarith only [term 0 1 (by decide), term 1 2 (by decide), term 0 2 (by decide), paid]

end ThreeBody.ProjectedClock
