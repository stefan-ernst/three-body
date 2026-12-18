module

public import ThreeBody.EndpointRelation
public import ThreeBody.KickClock
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-137. A fixed kick: the quartic rate in the physical angle
and the cost of following that angle on a whole energy shell. -/
@[expose] public noncomputable section
namespace ThreeBody.KickDrift
open Set Real

-- x is the radial action, y is √6 times the vertical action.
def loss (x y : ℝ) := 3/2*x^2 + 123/46*x*y + 2259/736*y^2

/-- On x+y=h this is the first correction to the frequency ratio,
before division by √6. -/
theorem twist (x h : ℝ) :
    -(3*x + 123/46*(h-x)) + (123/46*x + 2*(2259/736)*(h-x)) =
    1275/368*h - 1395/368*x := by ring

/-- On the rescaled annulus subtract the constant rotation first.
The twist error must include the earlier radial errors. These bounds
also work on the complex strip used for derivative control. -/
theorem iterate (r φ : ℕ → ℂ) (γ : ℂ) (n : ℕ) {δ : ℝ}
    (rad : ∀ i < n, ‖r (i+1)-r i‖ ≤ δ)
    (rot : ∀ i < n, ‖φ (i+1)-φ i-γ*r i‖ ≤ δ) :
    ‖r n-r 0‖ ≤ n*δ ∧ ‖φ n-φ 0-n*γ*r 0‖ ≤ n*δ + ‖γ‖*(n:ℝ)^2*δ := by
  have radius (m : ℕ) (hm : m ≤ n) : ‖r m-r 0‖ ≤ m*δ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (r m) _).trans
        (add_le_add (rad m hm) (ih (by omega)))
  refine ⟨radius n le_rfl, ?_⟩
  have step (m : ℕ) (hm : m ≤ n) :
      ‖φ m-φ 0-m*γ*r 0‖ ≤ m*(δ + ‖γ‖*(n*δ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hδ := (norm_nonneg _).trans (rad m hm)
      have d := (radius m (by omega)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : m ≤ n)) hδ)
      have eq : φ (m+1)-φ 0-↑(m+1)*γ*r 0 =
          (φ m-φ 0-m*γ*r 0) + ((φ (m+1)-φ m-γ*r m)+γ*(r m-r 0)) := by
        push_cast
        ring
      rw [eq,Nat.cast_succ,add_mul,one_mul]
      exact (norm_add_le ..).trans (add_le_add (ih (by omega))
        ((norm_add_le ..).trans (add_le_add (rot m hm)
          ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left d (norm_nonneg _))))))
  exact (step n le_rfl).trans_eq (by ring)

/-- Two separating curves need only trap the iterate. Each gap
between iterates must be controlled on the entire captured region. -/
theorem trap {E : Type*} (F : E → E) (U : Set E) (x : E) (m : ℕ) (hm : 0 < m)
    (I : E → ℝ) {δ : ℝ} (inside : x ∈ U)
    (barrier : ∀ y ∈ U, F^[m] y ∈ U)
    (width : ∀ y ∈ U, |I y-I x| ≤ 3*δ)
    (short : ∀ y ∈ U, ∀ j < m, |I (F^[j] y)-I y| ≤ δ) (n : ℕ) :
    |I (F^[n] x)-I x| ≤ 4*δ := by
  have h (k : ℕ) : F^[m*k] x ∈ U := by
    induction k with
    | zero => simpa using inside
    | succ k ih =>
      rw [Nat.mul_succ,add_comm,Function.iterate_add_apply]
      exact barrier _ ih
  have b := h (n/m)
  have d := short _ b (n%m) (Nat.mod_lt n hm)
  rw [← Function.iterate_add_apply,Nat.mod_add_div] at d
  linarith only [abs_sub_le (I (F^[n] x)) (I (F^[m*(n/m)] x)) (I x),d,width _ b]

/-- Once the actions are confined, apply a unitary variation of
constants to each complex oscillator and to the corrected azimuth. -/
theorem frozen {z b : ℝ → ℂ} {v : ℝ → ℝ} {T ω A δ : ℝ}
    (hδ : 0 ≤ δ)
    (eqn : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt z
      ((T:ℂ) * (v s * Complex.I * z s + b s)) s)
    (size : ∀ s ∈ Icc (0:ℝ) 1, ‖z s‖ ≤ A)
    (rate : ∀ s ∈ Icc (0:ℝ) 1, |v s-ω| ≤ δ)
    (err : ∀ s ∈ Icc (0:ℝ) 1, ‖b s‖ ≤ δ) :
    ‖z 1 - Kick.turn (T*ω)*z 0‖ ≤ |T| * (δ*A+δ) := by
  apply Kick.transport (f := fun s => (T:ℂ)*(((v s:ℂ)-ω)*Complex.I*z s+b s))
  · intro s hs
    apply (eqn s hs).congr_deriv
    push_cast
    ring
  · intro s hs
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul (rate s hs) (size s hs) (norm_nonneg _) hδ) (err s hs)

/-- Tangential speed squared is clockwise angular speed at unit spin.
Subtract the derivative of twice the physical dilation moment. -/
theorem virial {r u z w d h : ℝ} (hr : 0 < r) (hd : 0 < d)
    (leg : d^2 = r^2+z^2)
    (energy : u^2+w^2/21+(1-1/r)^2+4/7*(1/r-1/d) = 2*h) :
    1/r^2 - 2*(u^2 + r*(1/r^3 - 5/(7*r^2) - 2*r/(7*d^3)) +
        (w^2+z*(-6*z/d^3))/21) = 1-2*h-(u^2+w^2/21) := by
  rw [← energy]
  field_simp
  ring_nf
  grind

theorem near_axis {x y h A : ℝ} (hh : 0 ≤ h) (hx : x ∈ Icc 0 (2*h))
    (hy : y ∈ Icc 0 (2*h)) (thin : x ≤ A*h^2) (close : |y-h| ≤ A*h^2) :
    |loss x y - 2259/736*h^2| ≤ 20*A*h^3 := by
  have m := mul_le_mul thin hx.2 hx.1 (hx.1.trans thin)
  have n := mul_le_mul thin hy.2 hy.1 (hx.1.trans thin)
  have l := mul_le_mul close (show y+h ≤ 3*h by linarith [hy.2])
    (show 0 ≤ y+h by linarith [hy.1]) (hx.1.trans thin)
  rw [← abs_of_nonneg (show 0 ≤ y+h by linarith [hy.1]), ← abs_mul] at l
  have p := abs_le.mp l
  unfold loss
  apply abs_le.mpr
  constructor <;> linarith only [m,n,p.1,p.2,mul_nonneg hx.1 hy.1,sq_nonneg x,
    mul_nonneg (hx.1.trans thin) hh]

/-- Normal-form inputs on the signed interval parametrized by [0,1].
The boundary term B is twice the dilation minus a primitive converting
the reduced momentum form to the symmetric action form. -/
theorem angle {T h A M : ℝ} {θ B x y J : ℝ → ℝ}
    (hh : 0 ≤ h) (initial : θ 0 = 0)
    (rate : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => θ t - B t) (T*(1-2*h-J s)) s)
    (thin : ∀ s ∈ Icc (0:ℝ) 1, x s ∈ Icc 0 (2*h) ∧ y s ∈ Icc 0 (2*h) ∧
      x s ≤ A*h^2 ∧ |y s-h| ≤ A*h^2)
    (energy : ∀ s ∈ Icc (0:ℝ) 1, |x s+y s-loss (x s) (y s)-h| ≤ M*h^3)
    (action : ∀ s ∈ Icc (0:ℝ) 1, |J s-(x s+y s-2*loss (x s) (y s))| ≤ M*h^3) :
    |θ 1 - T*(1-3*h+2259/736*h^2)| ≤ |B 1-B 0| + |T| * ((20*A+2*M)*h^3) := by
  let v := T*(1-3*h+2259/736*h^2)
  have d (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => θ t - B t - v*t) (T*(1-2*h-J s)-v) s := by
    simpa using (rate s hs).fun_sub ((hasDerivAt_id' s).const_mul v)
  have bound (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
      ‖T*(1-2*h-J s)-v‖ ≤ |T| * ((20*A+2*M)*h^3) := by
    have h1 := Ico_subset_Icc_self hs
    obtain ⟨a,b,c,e⟩ := thin s h1
    unfold v
    rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg T)
    obtain ⟨l,r⟩ := abs_le.mp (near_axis hh a b c e)
    obtain ⟨f,g⟩ := abs_le.mp (energy s h1)
    obtain ⟨i,j⟩ := abs_le.mp (action s h1)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs => (d s hs).hasDerivWithinAt) bound
  rw [Real.norm_eq_abs,initial,mul_zero,mul_one] at h1
  unfold v at h1
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, neg_le_abs (B 1-B 0)],
    by linarith [(abs_le.mp h1).2, le_abs_self (B 1-B 0)]⟩

/-- The first clock and the planar Kepler comparison have the same
linear term in h. Even the latter cannot cancel the kick drift. -/
theorem gap {T h a b D : ℝ} (ht : 0 ≤ T)
    (kick : |a-T*(1-3*h+2259/736*h^2)| ≤ D + T*h^2/4)
    (planar : |b-T*(1-3*h+3/2*h^2)| ≤ D + T*h^2/4) :
    T*h^2 - 2*D ≤ a-b ∧ 2*T*h^2 - D ≤ a-T*(1-3*h) := by
  obtain ⟨u,v⟩ := abs_le.mp kick
  obtain ⟨w,z⟩ := abs_le.mp planar
  constructor <;> linarith [mul_nonneg ht (sq_nonneg h)]

/-- Curvature is only required for the computable clock `v`, not for the
true phase `θ`. Use the sign-adjusted phase and `T` the duration. -/
theorem local_gap {v d dd θ : ℝ → ℝ} {a h T D : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ T)
    (dv : ∀ s ∈ Icc (-a) a, HasDerivAt v (d s) s)
    (ddv : ∀ s ∈ Icc (-a) a, HasDerivAt d (dd s) s)
    (bend : ∀ s ∈ Icc (-a) a, dd s ≤ -8*h^2)
    (fit : ∀ s ∈ Icc (-a) a, |θ s-T*v s| ≤ D + T*h^2*a^2) :
    ∃ b ∈ ({-a,a} : Set ℝ), 2*T*h^2*a^2-2*D ≤ θ 0-θ b := by
  let f := fun s => v s + 4*h^2*s^2
  let g := fun s => d s + 8*h^2*s
  have df (s) (hs : s ∈ Icc (-a) a) : HasDerivAt f (g s) s := by
    apply ((dv _ hs).fun_add (((hasDerivAt_id' s).pow 2).const_mul (4*h^2))).congr_deriv
    dsimp [g]
    ring
  have dg (s) (hs : s ∈ Icc (-a) a) : HasDerivAt g (dd s + 8*h^2) s := by
    simpa [g] using (ddv _ hs).fun_add ((hasDerivAt_id' s).const_mul (8*h^2))
  have curve : ConcaveOn ℝ (Icc (-a) a) f :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc ..)
      (fun s hs => (df s hs).continuousAt.continuousWithinAt)
      (fun s hs => (df s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => (dg s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => by linarith [bend s (interior_subset hs)])
  have l : -a ∈ Icc (-a) a := ⟨le_rfl,neg_le_self ha⟩
  have r : a ∈ Icc (-a) a := ⟨neg_le_self ha,le_rfl⟩
  have mid := curve.2 l r (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1:ℝ)/2 * -a + 1/2 * a = 0 by ring] at mid
  have pick : ∃ b ∈ ({-a,a} : Set ℝ), b ∈ Icc (-a) a ∧ v b + 4*h^2*a^2 ≤ v 0 := by
    dsimp [f] at mid
    rcases le_total (v (-a)) (v a) with h'|h'
    · exact ⟨-a,by simp,l,by linarith⟩
    · exact ⟨a,by simp,r,by linarith⟩
  obtain ⟨b,hb,inb,lt⟩ := pick
  exact ⟨b,hb,by linarith [(abs_le.mp (fit 0 ⟨neg_nonpos.mpr ha,ha⟩)).1,
    (abs_le.mp (fit b inb)).2,mul_le_mul_of_nonneg_left lt ht]⟩

/-- One whole turn of unwrapped error forces a bad integer sample,
even with arbitrary backtracking between samples. -/
theorem miss (f : ℕ → ℝ) (m L : ℕ)
    (turn : f m + 2*π ≤ f (m+L))
    (step : ∀ i ∈ Ico m (m+L), f (i+1)-f i ≤ 1/2) :
    ∃ i ∈ Icc m (m+L), cos (f i) ≤ -1/2 := by
  classical
  let k := ⌈(f m-π)/(2*π)⌉
  let a := (k:ℝ)*(2*π)+π
  have low : f m ≤ a := by
    have h : (f m-π)/(2*π) ≤ k := Int.le_ceil _
    unfold a
    linarith [(div_le_iff₀ (by positivity : 0 < 2*π)).mp h]
  have high : a ≤ f (m+L) := by
    have h : (k:ℝ) < (f m-π)/(2*π)+1 := Int.ceil_lt_add_one _
    have h' := (lt_div_iff₀ (by positivity : 0 < 2*π)).mp (sub_lt_iff_lt_add.mpr h)
    unfold a
    linarith
  have ex : ∃ i : ℕ, m ≤ i ∧ a ≤ f i := ⟨m+L,Nat.le_add_right ..,high⟩
  let i := Nat.find ex
  have h : m ≤ i ∧ a ≤ f i := Nat.find_spec ex
  have hi : i ≤ m+L := Nat.find_min' ex ⟨Nat.le_add_right ..,high⟩
  have close : f i-a ≤ 1/2 := by
    by_cases eq : i = m
    · rw [eq]; linarith
    have hm := h.1
    have prev : f (i-1) < a := lt_of_not_ge fun ge =>
      Nat.find_min ex (show i-1 < i by omega) ⟨by omega,ge⟩
    have st := step (i-1) ⟨by omega,by omega⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at st
    linarith
  have bd := abs_cos_sub_cos_le (f i) a
  have ca : cos a = -1 := (cos_add_pi _).trans (congrArg Neg.neg (cos_int_mul_two_pi k))
  rw [ca,abs_of_nonneg (sub_nonneg.mpr h.2)] at bd
  exact ⟨i,⟨h.1,hi⟩,by linarith [(abs_le.mp bd).2]⟩

/-- No monotonicity of the angle in the launch parameter is required.
Choose the *first* crossing of each intermediate level. -/
private theorem crossings {f : ℝ → ℝ} {b H : ℝ} (hb : 0 ≤ b)
    (cont : ContinuousOn f (Icc 0 b)) (init : f 0 = 0) (last : H ≤ f b) :
    ∃ u : Icc (0:ℝ) H → ℝ, StrictMono u ∧
      ∀ t, u t ∈ Icc 0 b ∧ f (u t) = t.val := by
  have first (t : Icc (0:ℝ) H) : ∃ x, IsLeast {v ∈ Icc 0 b | f v = t.val} x := by
    have compact : IsCompact {v ∈ Icc 0 b | f v = t.val} :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq cont continuousOn_const)
        (fun _ hv => hv.1)
    obtain ⟨x,hx,hit⟩ := intermediate_value_Icc hb cont
      (show t.val ∈ Icc (f 0) (f b) from
        ⟨by rw [init]; exact t.property.1,t.property.2.trans last⟩)
    exact compact.exists_isLeast ⟨x,hx,hit⟩
  choose u hu using first
  refine ⟨u,?_,fun t => (hu t).1⟩
  intro s t st
  have vt : u t ∈ Icc 0 b ∧ f (u t) = t.val := (hu t).1
  have sub : Icc 0 (u t) ⊆ Icc 0 b := Icc_subset_Icc_right vt.1.2
  obtain ⟨x,hx,hit⟩ := intermediate_value_Icc vt.1.1 (cont.mono sub)
    (show s.val ∈ Icc (f 0) (f (u t)) from
      ⟨by rw [init]; exact s.property.1,by rw [vt.2]; exact le_of_lt st⟩)
  refine lt_of_le_of_ne (((hu s).2 (show x ∈ {v ∈ Icc 0 b | f v = s.val}
    from ⟨sub hx,hit⟩)).trans hx.2) ?_
  intro same
  exact st.ne (Subtype.ext ((hu s).1.2.symm.trans ((congrArg f same).trans vt.2)))

theorem degree {n : ℕ} {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (cont : ContinuousOn f (Icc 0 b)) (init : f 0 = 0) (last : n*(2*π) ≤ f b)
    (tests : Finset (Polynomial ℝ)) (accept : ℝ → Prop)
    (depends : ∀ x y, (∀ p ∈ tests, (0 ≤ p.eval x ↔ 0 ≤ p.eval y)) →
      accept x → accept y)
    (yes : ∀ x ∈ Icc 0 b, cos (f x) = 1 → accept x)
    (no : ∀ x ∈ Icc 0 b, cos (f x) = -1 → ¬accept x) :
    n ≤ ∑ p ∈ tests, p.natDegree := by
  obtain ⟨u,mono,hit⟩ := crossings hb cont init last
  let a (i : Fin n) : Icc (0:ℝ) (n*(2*π)) :=
    ⟨i.val*(2*π), by positivity, mul_le_mul_of_nonneg_right
      (by exact_mod_cast i.isLt.le) (by positivity)⟩
  let c (i : Fin n) : Icc (0:ℝ) (n*(2*π)) :=
    ⟨i.val*(2*π)+π, by positivity, by
      have le : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
      nlinarith [mul_le_mul_of_nonneg_right le pi_pos.le,pi_pos]⟩
  have order (i j : Fin n) (lt : i < j) : u (c i) < u (a j) := by
    apply mono
    change (i.val:ℝ)*(2*π)+π < j.val*(2*π)
    have le : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    linarith [mul_le_mul_of_nonneg_right le pi_pos.le,pi_pos]
  refine EndpointRelation.switches tests accept depends (fun i => u (a i)) (fun i => u (c i))
    (fun i => mono.monotone (show a i ≤ c i from
      (show (i.val:ℝ)*(2*π) ≤ i.val*(2*π)+π from le_add_of_nonneg_right pi_pos.le))) ?_ ?_ ?_
  · intro i j x hi hj
    exact le_antisymm (le_of_not_gt fun h => (order j i h).not_ge (hi.1.trans hj.2))
      (le_of_not_gt fun h => (order i j h).not_ge (hj.1.trans hi.2))
  · intro i
    exact yes _ (hit (a i)).1 (by rw [(hit (a i)).2]; exact cos_nat_mul_two_pi i.val)
  · intro i
    apply no _ (hit (c i)).1
    rw [(hit (c i)).2]
    exact (cos_add_pi _).trans (congrArg Neg.neg (cos_nat_mul_two_pi i.val))

end ThreeBody.KickDrift
