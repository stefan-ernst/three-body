module
public import ThreeBody.BlockBasis
public import ThreeBody.BlockArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-70. Launch-only control. Store height is intrinsic: subcalls
cannot modify the table being tested. The tree records *calls*, not the
implicit subtrees referenced by a hit. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockTrain.Net
abbrev Start := Coord → ℚ

def chop (p : ℕ) (x : ℚ) : ℚ := ⌊x * 2^p⌋ / (2:ℚ)^p
noncomputable def ulp (p : ℕ) : ℝ := 1/2^p

theorem chop_error (p : ℕ) (x : ℚ) : |(chop p x : ℝ) - x| ≤ ulp p := by
  have hd : (0:ℚ) < 2^p := by positivity
  have bd : |chop p x - x| ≤ 1/2^p := by
    rw [chop,abs_le,← neg_div]
    constructor
    · rw [le_sub_iff_add_le,div_add' _ _ _ hd.ne',div_le_div_iff_of_pos_right hd]
      linarith [Int.lt_floor_add_one (x*2^p)]
    · rw [sub_le_iff_le_add,div_add' _ _ _ hd.ne',div_le_div_iff_of_pos_right hd]
      linarith [Int.floor_le (x*2^p)]
  simpa [ulp] using (Rat.cast_le (K := ℝ)).mpr bd

variable {b : ℕ} {L : Type}

/-- Parameters of the local operations. Only a leaf sees a start;
the branch operations receive labels, never an oracle or the time index. -/
structure Plan (b : ℕ) (L : Type) where
  bits : ℕ
  features : Start → Row b
  zero : L
  leaf : Start → L
  finish : L → Start
  join : L → L → L
  hit : Row b → (Fin b → L) → L

inductive Tree (L : Type) where
  | stop (start : Start) (out : L) (edges : ℕ → ℚ)
  | fork (start : Start) (out : L) (slot : ℕ) (left right : Tree L)

def Tree.out : Tree L → L
  | .stop _ z _ | .fork _ z _ _ _ => z

def Tree.calls : Tree L → ℕ
  | .stop .. => 1
  | .fork _ _ _ l r => l.calls + r.calls + 1

/-- Track the implicit start index in the proof, without sampling it. -/
def Tree.every (P : ℕ → ℕ → Start → L → Prop) : ℕ → ℕ → Tree L → Prop
  | k,i,.stop x z _ => P k i x z
  | k,i,.fork x z _ l r => P k i x z ∧ every P (k-1) i l ∧ every P (k-1) (i+2^(k-1)) r

def Book (b : ℕ) (L : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Table b L × Book b L n

def fresh (a : ℕ) (z : L) : (n : ℕ) → Book b L n
  | 0 => ()
  | n+1 => (Table.initial a z,fresh a z n)

def spent : (n : ℕ) → Book b L n → ℕ
  | 0,_ => 0
  | n+1,(t,s) => t.used + spent n s

def All (P : ℕ → Table b L → Prop) : (n : ℕ) → Book b L n → Prop
  | 0,_ => True
  | n+1,(t,s) => P (n+1) t ∧ All P n s

theorem all_fresh (a : ℕ) (z : L) (P : ℕ → Table b L → Prop)
    (h : ∀ k, P (k+1) (Table.initial a z)) (n : ℕ) : All P n (fresh a z n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨h n,ih⟩

theorem unspent (a : ℕ) (z : L) (n : ℕ) : spent n (fresh (b := b) a z n) = 0 := by
  induction n <;> simp_all [fresh,spent,Table.initial]

def valid (a : ℕ) (_ : ℕ) (t : Table b L) := t.Valid a

theorem allowance {a : ℕ} (n : ℕ) (s : Book b L n) (v : All (valid a) n s) :
    spent n s ≤ n * (b*b + a*b) := by
  induction n with
  | zero => simp [spent]
  | succ n ih =>
    obtain ⟨t,s⟩ := s
    rw [All] at v
    rw [spent,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih s v.2) (Table.limit v.1)

namespace Plan
variable (p : Plan b L)

def row (x : Start) := unitRow (p.features x)
def middle (l : L) : Start := tabulate (fun i => chop p.bits (p.finish l i))
def blend (t : Table b L) (v : Row b) :=
  p.hit (tabulate fun j => chop p.bits (t.solve v j)) t.saved

/-- Hit edges point to immutable split numbers, even when their
dictionary slots are later reused. No edge points to another hit. -/
def edges (t : Table b L) (v : Row b) : ℕ → ℚ :=
  let x := t.solve v
  fun id => ∑ j, if t.stamp j = some id then chop p.bits (x j) else 0

def run : (n : ℕ) → Book b L n → Start → Tree L × Book b L n
  | 0,s,x => (.stop x (p.leaf x) 0,s)
  | n+1,(t,s),x =>
    let v := p.row x
    match pick (t.solve v) with
    | none => (.stop x (p.blend t v) (p.edges t v),(t,s))
    | some j =>
      let (l,s₁) := run n s x
      let (r,s₂) := run n s₁ (p.middle l.out)
      let z := p.join l.out r.out
      (.fork x z t.used l r,(t.replace v j z,s₂))

def learn (a n : ℕ) (x : Start) := (p.run n (fresh a p.zero n) x).1

theorem accounting (a n : ℕ) (s : Book b L n) (x : Start) (h : All (valid a) n s) :
    All (valid a) n (p.run n s x).2 ∧
    (p.run n s x).1.calls + 2 * spent n s = 1 + 2 * spent n (p.run n s x).2 := by
  induction n generalizing x with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    obtain ⟨t,s⟩ := s
    rw [All] at h
    rw [run]
    dsimp only
    cases e : pick (t.solve (p.row x)) with
    | none => exact ⟨h,rfl⟩
    | some j =>
      obtain ⟨hl,cl⟩ := ih s x h.2
      obtain ⟨hr,cr⟩ := ih _ (p.middle (p.run n s x).1.out) hl
      simp only [All,Tree.calls,spent]
      refine ⟨⟨Table.valid_replace _ h.1 (bounded _) e _,hr⟩,?_⟩
      simp only [Table.replace]
      omega

/-- Includes leaves, misses, hits and the initial invocation. No
approximation hypothesis or restriction on the proposed starts. -/
theorem call_bound (a n : ℕ) (x : Start) :
    (p.learn a n x).calls ≤ 1 + 2 * (n * (b*b + a*b)) := by
  obtain ⟨h,e⟩ := p.accounting a n (fresh a p.zero n) x
    (all_fresh _ _ _ (fun _ => Table.start _ _) _)
  rw [unspent,mul_zero,add_zero] at e
  rw [learn,e]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (allowance n _ h)) _

end Plan
end ThreeBody.BlockLearn
