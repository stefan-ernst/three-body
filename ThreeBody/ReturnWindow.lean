module

public import ThreeBody.ReturnClock
public import ThreeBody.ReturnGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A variable-radius local decoder for a binary substitution. Store
three parent symbols and a block offset, not a table of all words. -/
@[expose] public section
namespace ThreeBody.ReturnClock

variable {a : ℕ}

structure Rule (a : ℕ) where
  left : Fin a → Fin a
  right : Fin a → Fin a

namespace Rule
variable (r : Rule a)

structure Fixed (s : ℤ → Fin a) : Prop where
  even : ∀ i, s (2*i) = r.left (s i)
  odd : ∀ i, s (2*i+1) = r.right (s i)

abbrev Triple (a : ℕ) := Fin a × Fin a × Fin a
abbrev Window (a k : ℕ) := Fin (2*2^k+1) → Fin a
abbrev width (a k : ℕ) := a*(a*a)*2^k
abbrev State (a k : ℕ) := Triple a × Fin (2^k)

def pack (a k : ℕ) : State a k ≃ Fin (width a k) :=
  Equiv.trans (Equiv.prodCongr
    (Equiv.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv) finProdFinEquiv)
    (Equiv.refl _)) finProdFinEquiv

def triple (s : ℤ → Fin a) (i : ℤ) : Triple a := (s (i-1),s i,s (i+1))

def offset (k : ℕ) (i : ℤ) : Fin (2^k) :=
  ⟨(i % 2^k).toNat,by
    have h := Int.emod_lt_of_pos i (show (0:ℤ) < 2^k by positivity)
    have e : ((2^k:ℕ):ℤ) = 2^k := by push_cast; rfl
    omega⟩

def state (k : ℕ) (s : ℤ → Fin a) (i : ℤ) : State a k :=
  (triple s (i / 2^k),offset k i)

def next (k : ℕ) (b : ℤ) (p : State a k) : State a k :=
  let (x,y,z) := p.1
  let j := 2*(p.2.val:ℤ)+b
  if j < 2^k then ((r.right x,r.left y,r.right y),offset k j)
  else ((r.left y,r.right y,r.left z),offset k j)

def descend : ℕ → Fin a → ℤ → Fin a
  | 0, x, _ => x
  | k+1, x, j =>
    let y := descend k x (j/2)
    if j%2 = 0 then r.left y else r.right y

def window (k : ℕ) (p : State a k) : Window a k := fun t =>
  let j := (p.2.val:ℤ) + t.val - 2^k
  if j < 0 then r.descend k p.1.1 (j+2^k)
  else if j < 2^k then r.descend k p.1.2.1 j
  else r.descend k p.1.2.2 (j-2^k)

/-- Inputs: two transitions, three symbols at launch, and a local rule.
There is no long prefix in the construction. -/
def compile (k : ℕ) (seed : Triple a) (duration : Window a k → ℚ) : Code (width a k) where
  root := pack a k (seed,offset k 0)
  left i := pack a k (r.next k 0 ((pack a k).symm i))
  right i := pack a k (r.next k 1 ((pack a k).symm i))
  span := Vector.ofFn fun i => duration (r.window k ((pack a k).symm i))

def labels (k : ℕ) (s : ℤ → Fin a) (i : ℕ) := pack a k (state k s i)
def around (k : ℕ) (s : ℤ → Fin a) (i : ℕ) : Window a k :=
  fun t => s ((i:ℤ) + t.val - 2^k)

private theorem off (k : ℕ) (i : ℤ) : ((offset k i).val:ℤ) = i % 2^k :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

namespace Fixed
variable {r} {s : ℤ → Fin a} (h : r.Fixed s)
include h

theorem transition (k : ℕ) (i b : ℤ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    state k s (2*i+b) = r.next k b (state k s i) := by
  let L : ℤ := 2^k
  have pos : 0 < L := by unfold L; positivity
  have hd := Int.emod_add_mul_ediv i L
  have hr := Int.emod_nonneg i pos.ne'
  have hu := Int.emod_lt_of_pos i pos
  let j := 2*(i%L)+b
  have he : j + L * (2*(i/L)) = 2*i+b := by unfold j; linarith only [hd]
  have hj : 0 ≤ j ∧ j < 2*L := by unfold j; omega
  have same : offset k (2*i+b) = offset k j := by
    apply Fin.ext
    change ((2*i+b)%L).toNat = (j%L).toNat
    rw [← he,Int.add_mul_emod_self_left]
  simp only [next,state,off]
  rw [same]
  split
  next small =>
    have eq := (Int.ediv_emod_unique (a:=2*i+b) (q:=2*(i/L)) (r:=j) pos).mpr
      ⟨he,hj.1,small⟩
    change (triple s ((2*i+b)/L),_) = _
    rw [eq.1]
    simp only [triple,show 2*(i/L)-1 = 2*(i/L-1)+1 by ring,h.odd,h.even]
    rfl
  next big =>
    have eq := (Int.ediv_emod_unique (a:=2*i+b) (q:=2*(i/L)+1) (r:=j-L) pos).mpr
      ⟨by linarith only [he],sub_nonneg.mpr (le_of_not_gt big),by omega⟩
    change (triple s ((2*i+b)/L),_) = _
    rw [eq.1]
    simp only [triple,add_sub_cancel_right,show 2*(i/L)+1+1 = 2*(i/L+1) by ring,h.odd,h.even]
    rfl

theorem block (k : ℕ) (i j : ℤ) (lo : 0 ≤ j) (hi : j < 2^k) :
    r.descend k (s i) j = s (2^k*i+j) := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero] at hi
    simp [descend,show j = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hi ⊢
    rw [descend,ih (j/2) (by omega) (by omega)]
    split
    · rw [← h.even]; congr 1; linarith only [show j = 2*(j/2) by omega]
    · rw [← h.odd]; congr 1; linarith only [show j = 2*(j/2)+1 by omega]

theorem decode (k i : ℕ) :
    r.window k ((pack a k).symm (labels k s i)) = around k s i := by
  funext t
  simp only [window,labels,Equiv.symm_apply_apply,state,triple,around,off]
  have pos : (0:ℤ) < 2^k := by positivity
  have hd := Int.emod_add_mul_ediv (i:ℤ) (2^k)
  have hr := Int.emod_nonneg (i:ℤ) pos.ne'
  have hu := Int.emod_lt_of_pos (i:ℤ) pos
  have ht : (t.val:ℤ) < 2*2^k+1 := by exact_mod_cast t.isLt
  split_ifs <;> rw [h.block k _ _ (by omega) (by omega)] <;>
    congr 1 <;> linarith only [hd]

theorem binaryStates (k : ℕ) : BinaryStates (state k s ∘ Nat.cast) := by
  intro i j e b hb
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at e ⊢
  rw [h.transition k _ b (by omega) (by omega),h.transition k _ b (by omega) (by omega),e]

/-- A phase gap defeats every fixed window, even if the rule and its
alphabet are allowed to change with the requested precision. -/
theorem windowGap {f : ℝ → ℝ} {step δ : ℝ} (gap : Gap f step δ) (k : ℕ) :
    ∃ i j : ℕ, around k s i = around k s j ∧ ∃ u ∈ Set.Icc (0:ℚ) 1,
      δ < |f (((i:ℝ)+u)*step) - f (((j:ℝ)+u)*step)| := by
  obtain ⟨i,j,e,hu⟩ := gap _ _ (h.binaryStates k)
  refine ⟨i,j,?_,hu⟩
  rw [← h.decode,← h.decode]
  simp only [Function.comp_apply] at e
  simp only [labels,e]

theorem tracks (k : ℕ) (duration : Window a k → ℚ) (hp : ∀ u, 0 < duration u)
    {τ : ℕ → ℝ} {ε : ℝ} (hz : τ 0 = 0) (hm : StrictMono τ)
    (he : ∀ i, |τ (i+1)-τ i-(duration (around k s i):ℝ)| ≤ ε) :
    (r.compile k (triple s 0) duration).Tracks (labels k s) τ ε := by
  refine ⟨?_,?_,?_,?_,hz,hm,?_⟩
  · intro i
    simp only [compile,Vector.getElem_ofFn]
    exact hp _
  · simp [labels,state,compile]
  · intro i
    simpa [compile,labels] using congrArg (pack a k) (h.transition k i 0 le_rfl (by decide))
  · intro i
    simpa [compile,labels] using congrArg (pack a k) (h.transition k i 1 (by decide) le_rfl)
  · intro i
    simpa only [compile,Vector.getElem_ofFn,Fin.eta,h.decode] using he i

end Fixed

/-- The radius can be rounded up to a power of two at a cost of at most
twice as many states as the unrounded width formula. -/
theorem size (a n : ℕ) (hn : 0 < n) :
    n < 2^(n.log2+1) ∧ width a (n.log2+1) ≤ a^3 * (2*n) := by
  refine ⟨Nat.lt_log2_self,?_⟩
  unfold width
  rw [pow_succ,show a*(a*a) = a^3 by ring,mul_comm (2^n.log2)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.log2_self_le hn.ne'))

def query (k d : ℕ) (seed : Triple a) (duration : Window a k → ℚ)
    (value : Window a k → ℚ → ℚ) (t : ℚ) : Option ℚ :=
  (r.compile k seed duration).jump d t fun i => value (r.window k ((pack a k).symm i))

private theorem budget (p d b : ℕ) :
    (1:ℝ)/2^(p+d+b+2) + 4*(2^b/4) * (2^d * (1/2^(p+d+b+2))) ≤ 1/2^(p+1) := by
  have h : (1:ℝ) ≤ 2^(d+b) := one_le_pow₀ (by norm_num)
  rw [pow_add] at h
  simp only [pow_add]
  field_simp
  linarith

/-- Conditional jump from a finite seed at launch. Only local windows
at the chosen resolution are needed. `d` buys 2^d segments, `b` bounds
the rate of the observable, and `p` is the requested absolute width. -/
theorem Fixed.forecast {r : Rule a} {s : ℤ → Fin a} (h : r.Fixed s)
    {τ : ℕ → ℝ} (hz : τ 0 = 0) (hm : StrictMono τ)
    {m : Body → ℝ} {x v : Path 3} (sol : Solves m (Set.Ici 0) x v)
    (i j : Body) (p d b k : ℕ)
    (speed : ∀ u ≥ 0, ∀ l c, |v u l c| ≤ 2^b/4)
    (duration : Window a k → ℚ) (value : Window a k → ℚ → ℚ)
    {μ t : ℚ} (pos : 0 < μ) (floor : ∀ z, μ ≤ duration z)
    (ht : 0 ≤ t) (hi : t ≤ 2^d*μ)
    (clock : ∀ n, |τ (n+1)-τ n-(duration (around k s n):ℝ)| ≤ 1/2^(p+d+b+2))
    (localError : ∀ n, ∀ u ∈ Set.Icc (0:ℚ) 1,
      let z := τ n + (u:ℝ)*(τ (n+1)-τ n)
      |(value (around k s n) u : ℝ) - separation (x z i) (x z j)| ≤ 1/2^(p+d+b+2)) :
    ∃ q, r.query k d (triple s 0) duration value t = some q ∧
      |(q:ℝ) - separation (x t i) (x t j)| ≤ 1/2^(p+1) := by
  let c := r.compile k (triple s 0) duration
  have bound : t ≤ (c.build d).time c.root := by
    apply hi.trans (c.coverage _ d _)
    intro l
    simp only [c,compile,Vector.getElem_ofFn]
    exact floor _
  have tr := h.tracks k duration (fun z => pos.trans_le (floor z)) hz hm clock
  obtain ⟨q,eq,err⟩ := tr.distance ht bound sol (by positivity : (0:ℝ) ≤ 2^b/4)
    speed i j (η:=1/2^(p+d+b+2))
    (readout:=fun l => value (r.window k ((pack a k).symm l)))
    (by simpa only [h.decode] using localError)
  exact ⟨q,eq,err.trans (budget p d b)⟩

end Rule
end ThreeBody.ReturnClock
