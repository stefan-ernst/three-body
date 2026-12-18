module

public import ThreeBody.EndpointAlgebraic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-127. Read a signed date strictly inside a larger certified
doubling table. The step belongs to the table, not to the query.
Only one bit and two adjacent enclosures enter each new test. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnAddress
open BlockArc BlockCheck BlockLearn PredictionTarget Set EndpointDomain
open EndpointRelation (Form holds start rev)

structure Ticket where
  horizon : ℚ
  table : Data
  law : EndpointAlgebraic.Law
  digits : ℕ
  boxes : List Form
  fraction : ℚ
  answer : Answer

variable (q : Query) (b : Ticket)

def large := { q with T := b.horizon }
def pitch := step (large q b) b.table
def part := pitch q b * b.fraction
def inbox (j : ℕ) (x : Z) := holds (b.boxes[j]?.getD []) x x

-- Only the low `top` bits are read. The date test binds their value.
def address : ℕ → ℝ
  | 0 => 0
  | j+1 => if b.digits.testBit j then 2^j + address j else address j

def finalJet (x : Z) (i : Coord) :=
  ∑ k ∈ Finset.range (b.table.order+1), MvPolynomial.eval x (Cell.poly q.m (part q b) k i)

structure Read (D : ℕ → Z → Prop) (S : ℕ → Z → Z → Prop) : Prop where
  first : inbox b (top b.table) (start q)
  bit : ∀ j < top b.table, ∀ x, D (j+1) x → inbox b (j+1) x →
    if b.digits.testBit j then ∀ y, S j x y → inbox b j y else inbox b j x
  last : ∀ x, D 0 x → inbox b 0 x → ∀ i,
    |finalJet q b x (.inl i) - (b.answer i : ℝ)| +
      (b.table.R:ℝ) * (1/2^b.table.order) ≤ 1/(10*2^q.p)

structure Pass : Prop where
  ladder : EndpointAlgebraic.Pass (large q b) b.table b.law
  positive : 0 < |(pitch q b : ℝ)|
  direction : |(pitch q b : ℝ)| * sign (rev q) = (pitch q b : ℝ)
  frac : (b.fraction:ℝ) ∈ Icc 0 1
  date : |(pitch q b : ℝ)| * (address b (top b.table) + b.fraction) = |(q.T:ℝ)|
  short : Cell.Safe q.m (part q b) b.table.R
  guard : ∀ a, b.law.root.selects a → Read q b
    (EndpointAlgebraic.starts b.table (b.law.atRoot a))
    (EndpointAlgebraic.ends b.table (b.law.atRoot a))

theorem range (j : ℕ) : 0 ≤ address b j ∧ address b j + 1 ≤ 2^j := by
  induction j with
  | zero => simp [address]
  | succ j ih =>
    rw [address,pow_succ]
    split <;> constructor <;> linarith [show (0:ℝ) ≤ 2^j by positivity]

variable {q b} {D : ℕ → Z → Prop} {S : ℕ → Z → Z → Prop}
  {H : ℝ} {z : ℝ → Z}

theorem Read.descend (a : Certified (large q b) b.table D S) (r : Read q b D S)
    (dz : ∀ t ∈ Icc 0 H, HasDerivAt z (vector q.m (pitch q b) (z t)) t)
    (j : ℕ) (hj : j ≤ top b.table) (s : ℝ) (hs : 0 ≤ s)
    (room : s + address b j ≤ H) (hx : D j (z s)) (box : inbox b j (z s)) :
    D 0 (z (s + address b j)) ∧ inbox b 0 (z (s + address b j)) := by
  induction j generalizing s with
  | zero => simpa [address] using And.intro hx box
  | succ j ih =>
    have down := r.bit j hj _ hx box
    have low := a.nest j hj _ hx
    rw [address] at room ⊢
    split at down
    · rename_i yes
      simp only [yes,ite_true,← add_assoc] at room ⊢
      have link := (a.prefix dz j (Nat.le_of_succ_le hj) s (2^j) hs
        ⟨by positivity,le_rfl⟩ (by linarith [(range b j).1]) low).2 rfl
      exact ih (Nat.le_of_succ_le hj) _ (by positivity) room
        (a.middle j hj _ _ hx link) (down _ link)
    · rename_i no
      simp only [Bool.eq_false_iff.mpr no, Bool.false_eq_true, ite_false] at room ⊢
      exact ih (Nat.le_of_succ_le hj) s hs room low down

theorem Pass.finish (p : Pass q b) (a : Certified (large q b) b.table D S)
    (r : Read q b D S)
    (dz : ∀ t ∈ Icc 0 H, HasDerivAt z (vector q.m (pitch q b) (z t)) t)
    (init : z 0 = start q) (endpt : H = address b (top b.table) + b.fraction) :
    ∀ i, |z H (.inl i) - (b.answer i : ℝ)| ≤ 1/(10*2^q.p) := by
  let s := address b (top b.table)
  have hs : 0 ≤ s := (range b _).1
  have eq : H = s + b.fraction := endpt
  obtain ⟨hx,box⟩ := r.descend a dz _ le_rfl 0 le_rfl (by linarith [p.frac.1])
    (init.symm ▸ (show D _ (start q) from a.launch)) (init.symm ▸ r.first)
  rw [zero_add] at hx box
  let w := fun t : ℝ => z (s + (b.fraction:ℝ)*t)
  have dw (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt w (vector q.m (part q b) (w t)) t := by
    have mem : s + (b.fraction:ℝ)*t ∈ Icc 0 H :=
      ⟨add_nonneg hs (mul_nonneg p.frac.1 ht.1), by
        rw [eq]; exact add_le_add le_rfl (mul_le_of_le_one_right p.frac.1 ht.2)⟩
    simpa only [w,vector,part,Rat.cast_mul,mul_one,smul_smul,
      mul_comm (b.fraction:ℝ) (pitch q b:ℝ)]
      using! (dz _ mem).scomp t (((hasDerivAt_id' t).const_mul (b.fraction:ℝ)).const_add s)
  have bound := unit_bound p.short (w := w) (by simpa [w,s] using a.room _ hx) dw
  have arc : Cell.Arc q.m (part q b) b.table.R (z s) (z H) :=
    ⟨w,by simp [w],by simp [w,eq],fun t ht => ⟨bound t ht,dw t ht⟩⟩
  intro i
  have tail : |z H (.inl i) - finalJet q b (z s) (.inl i)| ≤
      (b.table.R:ℝ) * (1/2^b.table.order) := by
    rw [abs_sub_comm]
    simpa only [finalJet,← Cell.coeff_poly,ulp] using
      (p.short.expansion arc).tail (.inl i) b.table.order
  exact (abs_sub_le _ (finalJet q b (z s) (.inl i)) _).trans
    ((add_le_add tail le_rfl).trans (by rw [add_comm]; exact r.last _ hx box i))

theorem sound (p : Pass q b) :
    Correct q.input q.T q.p (fun i => (b.answer i : ℝ)) := by
  obtain ⟨α,hα,_⟩ := p.ladder.isolated
  have a := (p.ladder.tests α hα).certified
  apply EndpointRelation.of_prefix (q := q) a.mass a.apart (zero_le_one.trans a.small.1)
  intro H z ht d init
  let h := |(pitch q b:ℝ)|
  have hp : 0 < h := p.positive
  let u := H / h
  have eq : h*u = H := mul_div_cancel₀ _ hp.ne'
  have date : h*(address b (top b.table) + b.fraction) = |(q.T:ℝ)| := p.date
  have hu : u ∈ Icc (0:ℝ) (2^top b.table) := by
    refine ⟨div_nonneg ht.1 hp.le, (le_of_mul_le_mul_left (eq.trans_le
      (ht.2.trans_eq date.symm)) hp).trans ?_⟩
    linarith [(range b (top b.table)).2,p.frac.2]
  let y := fun t => z (h*t)
  have sg : h * sign (rev q) = (pitch q b:ℝ) := p.direction
  have dy (t) (ht : t ∈ Icc 0 u) : HasDerivAt y (vector q.m (pitch q b) (y t)) t := by
    have dt := d (h*t) ⟨mul_nonneg hp.le ht.1,(mul_le_mul_of_nonneg_left ht.2 hp.le).trans_eq eq⟩
    simpa only [y,mul_one,smul_smul,sg] using!
      dt.scomp t ((hasDerivAt_id' t).const_mul h)
  have iy : y 0 = start q := by simp [y,init]
  have stay := (a.prefix dy _ le_rfl 0 u le_rfl hu (by simp)
    (by rw [iy]; exact a.launch)).1
  refine ⟨by simpa only [zero_add,y,eq] using stay, fun full => ?_⟩
  have fin := p.finish a (p.guard α hα) dy iy
    (mul_left_cancel₀ hp.ne' (eq.trans (full.trans date.symm)))
  simpa only [y,eq] using fin

section Width
variable {E : Type*} [MetricSpace E] {r d L : ℝ}

/-- Fresh boxes, in chronological order. `image` includes all allowed
outputs, possibly from unreachable starts. `rounding` states the
outward rounding property of coordinate ranges in the sup metric. -/
theorem width (box image : ℕ → Set E) (A : ℕ → E → E) (N : ℕ)
    (hr : 0 ≤ r) (hl : 1 ≤ L) (budget : (L+6)^N*r ≤ d)
    (initial : ∀ x ∈ box 0, ∀ y ∈ box 0, dist x y ≤ r)
    (links : ∀ i < N, ∀ u ∈ image i, ∃ x ∈ box i, dist u (A i x) ≤ 2*r)
    (gain : ∀ i < N, ∀ x ∈ box i, ∀ y ∈ box i, dist x y ≤ d →
      dist (A i x) (A i y) ≤ L*dist x y)
    (rounding : ∀ i < N, ∀ w : ℝ, (∀ x ∈ image i, ∀ y ∈ image i, dist x y ≤ w) →
      ∀ u ∈ box (i+1), ∀ v ∈ box (i+1), dist u v ≤ w + 2*r) :
    ∀ i ≤ N, ∀ x ∈ box i, ∀ y ∈ box i, dist x y ≤ (L+6)^i*r := by
  intro i hi
  induction i with
  | zero => simpa using initial
  | succ i ih =>
    have one : 1 ≤ L+6 := by linarith
    have small := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one
      (Nat.le_of_succ_le hi)) hr).trans budget
    have big := le_mul_of_one_le_left hr (one_le_pow₀ (n := i) one)
    have bound : ∀ u ∈ image i, ∀ v ∈ image i, dist u v ≤ L*((L+6)^i*r)+4*r := by
      intro u hu v hv
      obtain ⟨x,hx,ux⟩ := links i hi u hu
      obtain ⟨y,hy,vy⟩ := links i hi v hv
      have xy := ih (Nat.le_of_succ_le hi) x hx y hy
      have g := (gain i hi x hx y hy (xy.trans small)).trans
        (mul_le_mul_of_nonneg_left xy (zero_le_one.trans hl))
      rw [dist_comm v] at vy
      linarith [dist_triangle u (A i x) v,dist_triangle (A i x) (A i y) v]
    intro x hx y hy
    rw [pow_succ']
    linarith [rounding i hi _ bound x hx y hy]

end Width
end ThreeBody.ReturnAddress
