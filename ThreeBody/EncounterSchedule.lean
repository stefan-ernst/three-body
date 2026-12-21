module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-202. Finite steps of the launch-to-schedule decoder. The
roundoff estimates and reconstruction of the circuit are on paper. -/
@[expose] public noncomputable section
namespace ThreeBody.EncounterSchedule

-- The positive wire sum, slack sum and absolute final column.
-- B = 2^(p+1), T = 4^g, S = 1 + ... + 4^(g-1).
theorem scale {B T S : ℝ} (sum : 3*S = T-1) :
    1+B + (B*(T+4*S)+B/2-1) + B*S + (B*(T+S)-B/2) = B*(4*T-1) := by
  linarith [congrArg (fun x => B*x) sum]

-- A slot is a multiple of the complementary product m. All
-- other slots together contribute a multiple of this slot's Q.
theorem slot {Q m c y z : ℤ} (cop : IsCoprime Q m)
    (encoded : Q ∣ y-c) (support : m ∣ c)
    (readout : Q ∣ y-z) (multiple : m ∣ z)
    (small : 2*|c| < Q*m) (centered : 2*|z| < Q*m) : z = c := by
  have q : Q ∣ z-c := by
    simpa only [sub_sub_sub_cancel_left] using dvd_sub encoded readout
  have both := cop.mul_dvd q (dvd_sub multiple support)
  by_contra h
  have large := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h)) ((dvd_abs _ _).mpr both)
  linarith [abs_sub z c]

-- There is no wrap at half the period. A data-bit contribution
-- of at most 1/4 does not change the rounded gate column.
theorem wire {T S r x : ℝ} {d : ℕ}
    (ht : 4 ≤ T) (sum : 3*S = T-1) (size : (d:ℝ) ≤ T+2*S)
    (data : 0 ≤ r ∧ r ≤ 1/4) (err : |x-(d+r)| < 1/8) :
    |x| < (4*T-1)/2 ∧ ⌊|x|+1/2⌋ = (d:ℤ) := by
  obtain ⟨l,h⟩ := abs_lt.mp err
  have dn : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hi : |x| < (d:ℝ)+1/2 := abs_lt.mpr ⟨by linarith [data.1],by linarith [data.2]⟩
  refine ⟨by linarith,Int.floor_eq_iff.mpr ?_⟩
  push_cast
  constructor <;> linarith [le_abs_self x,data.1]

-- The repeated-input column (2,2) can be traversed either way.
theorem repeated (x y : Bool) : (y = !(x && x)) ↔ (x = !(y && y)) := by
  cases x <;> cases y <;> decide

-- Rank the single flips at the first label, without knowing the
-- permutation of the input bits. Index zero is the rejected flip.
def flip (r : ℕ) := if r = 0 then 0 else 1+2^r

theorem order (N w : ℕ) (label : ℕ → ℤ) (width : 2^w ≤ N-1)
    (decreases : ∀ i j, 1 ≤ i → i < j → j ≤ N → label j < label i)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (rw : r ≤ w) (sw : s ≤ w) :
    flip r ∈ Set.Icc 1 N ∧ flip s ∈ Set.Icc 1 N ∧
    (label (flip s) < label (flip r) ↔ r < s) := by
  have grow : StrictMono (fun i : ℕ => (2:ℕ)^i) := pow_right_strictMono₀ (by decide)
  have bound (i : ℕ) (hi : i ≤ w) : 1+2^i ∈ Set.Icc 1 N := by
    have h : 2^i ≤ N-1 := (grow.monotone hi).trans width
    have := Nat.two_pow_pos i
    constructor <;> omega
  simp only [flip,ite_eq_right hr.ne',ite_eq_right hs.ne']
  refine ⟨bound r rw,bound s sw,?_,?_⟩
  · intro h
    rcases lt_trichotomy r s with lt|eq|gt
    · exact lt
    · subst s; exact (lt_irrefl _ h).elim
    · exact (not_lt.mpr (decreases _ _ (bound s sw).1
        (Nat.add_lt_add_left (grow gt) 1) (bound r rw).2).le h).elim
  · exact fun h => decreases _ _ (bound r rw).1
      (Nat.add_lt_add_left (grow h) 1) (bound s sw).2

-- Compare the true and dyadic clocks at just the two boundaries.
-- Index i means the event taking the count from i to i+1.
def brackets (clock : ℕ → ℝ) (t : ℝ) (n q : ℕ) : Prop :=
  q ≤ n ∧ (∀ i < q, clock i ≤ t) ∧ (∀ i, q ≤ i → i < n → t < clock i)

private theorem ahead {a b : ℕ → ℝ} {t e : ℝ} {n q r : ℕ}
    (left : brackets a t n q) (right : brackets b t n r)
    (close : ∀ i < n, |a i-b i| ≤ e)
    (apart : ∀ i j, i < j → j < n → 2*e < a j-a i)
    (lt : q < r) : r = q+1 ∧ |a q-t| ≤ e ∧ |b q-t| ≤ e := by
  obtain ⟨_,_,after⟩ := left
  obtain ⟨rn,before,_⟩ := right
  have later := after q le_rfl (by omega)
  have early := before q lt
  have h := (abs_le.mp (close q (by omega))).2
  refine ⟨?_,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  by_contra bad
  have hn : q+1 < n := by omega
  linarith [apart q (q+1) (by omega) hn, before (q+1) (by omega),
    (abs_le.mp (close (q+1) hn)).2]

theorem locate {a b : ℕ → ℝ} {t e : ℝ} {n q r : ℕ}
    (left : brackets a t n q) (right : brackets b t n r)
    (close : ∀ i < n, |a i-b i| ≤ e)
    (apart : ∀ i j, i < j → j < n → 2*e < a j-a i)
    (apart' : ∀ i j, i < j → j < n → 2*e < b j-b i) :
    q = r ∨ (r = q+1 ∧ |a q-t| ≤ e) ∨ (q = r+1 ∧ |a r-t| ≤ e) := by
  rcases lt_trichotomy q r with lt|eq|gt
  · obtain ⟨h,u,_⟩ := ahead left right close apart lt
    exact .inr (.inl ⟨h,u⟩)
  · exact .inl eq
  · obtain ⟨h,_,u⟩ := ahead right left
      (fun i hi => by rw [abs_sub_comm]; exact close i hi) apart' gt
    exact .inr (.inr ⟨h,u⟩)

-- Avoid normalizing a potentially tiny relative displacement.
theorem predict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y z w : E} {u r out e : ℝ}
    (model : ‖y-(z+u • w)‖ ≤ e/4)
    (kick : |u-r| * ‖w‖ ≤ e/2)
    (rounding : |out-‖z+r • w‖| ≤ e/4) : |out-‖y‖| ≤ e := by
  have h := dist_triangle (z+r • w) (z+u • w) y
  simp only [dist_eq_norm] at h
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,
    abs_sub_comm r u,norm_sub_rev (z+u • w) y] at h
  have gap := (abs_norm_sub_norm_le (z+r • w) y).trans h
  apply le_trans (abs_sub_le out ‖z+r • w‖ ‖y‖)
  linarith

-- At outgoing anomaly π/2, the known unmatched shift is absorbed
-- into B. S is a rational approximation to the physical signal unit.
theorem recover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y v : E} {B S f x e : ℝ} (pos : 0 < S) (unit : ‖v‖ = 1)
    (far : 0 ≤ B-S*f) (model : ‖y-(B-S*f) • v‖ ≤ S*e/2)
    (answer : |x-‖y‖| ≤ S*e/2) : |(B-x)/S-f| ≤ e := by
  have gap := (abs_norm_sub_norm_le y ((B-S*f) • v)).trans model
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg far,unit,mul_one] at gap
  obtain ⟨l,h⟩ := abs_le.mp gap
  obtain ⟨a,b⟩ := abs_le.mp answer
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> linarith

end ThreeBody.EncounterSchedule
