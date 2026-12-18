module
public import ThreeBody.BlockSuccess
public import Mathlib.Data.Nat.Pairing

/-! TB-70. A single search on rational queries. Its result is the
first accepted certificate, not necessarily the one in the proof.
The schedule bound counts attempts only. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Search
open BlockCheck

def index (c : Setup) (k : ℕ) :=
  Nat.pair (Nat.pair (Nat.pair (Nat.pair c.n c.u) (Nat.pair c.depth c.box))
    (Nat.pair (Nat.pair c.d c.A) (Nat.pair c.l c.B))) k

def decode (i : ℕ) : Setup × ℕ :=
  let (s,k) := Nat.unpair i
  let (p,q) := Nat.unpair s
  let (a,b) := Nat.unpair p
  let (d,e) := Nat.unpair q
  let (n,u) := Nat.unpair a
  let (depth,box) := Nat.unpair b
  let (degree,A) := Nat.unpair d
  let (l,B) := Nat.unpair e
  (⟨n,u,depth,box,degree,A,l,B⟩,k)

theorem roundtrip (c : Setup) (k : ℕ) : decode (index c k) = (c,k) := by
  simp [decode,index]

def Within (c : Setup) (k W : ℕ) :=
  c.n ≤ W ∧ c.u ≤ W ∧ c.depth ≤ W ∧ c.box ≤ W ∧ c.d ≤ W ∧
    c.A ≤ W ∧ c.l ≤ W ∧ c.B ≤ W ∧ k ≤ W

theorem bounded (i : ℕ) : Within (decode i).1 (decode i).2 i := by
  simp only [Within,decode]
  have h (x : ℕ) (le : x ≤ i) : x.unpair.1 ≤ i ∧ x.unpair.2 ≤ i :=
    ⟨(Nat.unpair_left_le x).trans le,(Nat.unpair_right_le x).trans le⟩
  obtain ⟨a,k⟩ := h i le_rfl
  obtain ⟨b,d⟩ := h _ a
  obtain ⟨p,q⟩ := h _ b
  obtain ⟨r,s⟩ := h _ d
  exact ⟨(h _ p).1,(h _ p).2,(h _ q).1,(h _ q).2,
    (h _ r).1,(h _ r).2,(h _ s).1,(h _ s).2,k⟩

theorem pair_lt {x y D : ℕ} (a : x < D) (b : y < D) : Nat.pair x y < D^2 :=
  (Nat.pair_lt_max_add_one_sq x y).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_of_lt (max_lt a b)) 2)

theorem index_lt {c : Setup} {k W : ℕ} (h : Within c k W) : index c k < (W+1)^16 := by
  obtain ⟨a,b,d,e,f,g,l,m,r⟩ := h
  have p := pair_lt (pair_lt (Nat.lt_succ_of_le a) (Nat.lt_succ_of_le b))
    (pair_lt (Nat.lt_succ_of_le d) (Nat.lt_succ_of_le e))
  have q := pair_lt (pair_lt (Nat.lt_succ_of_le f) (Nat.lt_succ_of_le g))
    (pair_lt (Nat.lt_succ_of_le l) (Nat.lt_succ_of_le m))
  have u : k < (((W+1)^2)^2)^2 := (Nat.lt_succ_of_le r).trans_le
    ((Nat.le_self_pow (by decide) _).trans
      ((Nat.le_self_pow (by decide) _).trans (Nat.le_self_pow (by decide) _)))
  simpa only [index,← pow_mul] using pair_lt (pair_lt p q) u

def trial (q : Query) (i : ℕ) :=
  let (c,k) := decode i
  c.candidate q k

/-- Executable semidecision. No bound, polynomial, flow or precision
multiplier is supplied by the caller. -/
def scan (q : Query) (i : ℕ) : Option Candidate :=
  let a := trial q i
  match check q a with
  | some _ => some a
  | none => scan q (i+1)
partial_fixpoint

def run (q : Query) := scan q 0

structure First (q : Query) (i j : ℕ) : Prop where
  start : i ≤ j
  skipped : ∀ r, i ≤ r → r < j → check q (trial q r) = none
  accepted : check q (trial q j) = some (trial q j).answer
  output : scan q i = some (trial q j)

theorem reaches {q : Query} {stop : ℕ}
    (ok : check q (trial q stop) = some (trial q stop).answer) (i : ℕ) (hi : i ≤ stop) :
    ∃ j ≤ stop, First q i j := by
  cases e : check q (trial q i) with
  | some v =>
    have eq : v = (trial q i).answer := by
      unfold check at e
      split at e
      · exact (Option.some.inj e).symm
      · contradiction
    subst v
    exact ⟨i,hi,le_rfl,fun _ _ _ => by omega,e,by rw [scan,e]⟩
  | none =>
    have lt : i < stop := by
      apply lt_of_le_of_ne hi
      rintro rfl
      rw [e] at ok
      contradiction
    obtain ⟨j,hj,h⟩ := reaches ok (i+1) lt
    refine ⟨j,hj,le_trans (Nat.le_succ _) h.start,?_,by exact h.accepted,?_⟩
    · intro r hr hlt
      rcases hr.eq_or_lt with rfl|gt
      · exact e
      · exact h.skipped r gt hlt
    · rw [scan,e]; exact h.output
termination_by stop-i

theorem scheduled {c : Setup} {q : Query} {k W : ℕ} {F : c.Data}
    {V : Form.Variation c} {H : ℝ} (hw : Within c k W) (s : c.Scale q k)
    (h : F.Bounds q) (hv : F.Variation V) (loc : Form.Local F V q H)
    (fund : Form.Funding c k (Form.error F H) H)
    (positive : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    ∃ j < (W+1)^16, First q 0 j ∧ run q = some (trial q j) := by
  have good : check q (trial q (index c k)) = some (trial q (index c k)).answer := by
    rw [trial,roundtrip]
    exact Form.success s h hv loc fund positive apart
  obtain ⟨j,hj,first⟩ := reaches good 0 (Nat.zero_le _)
  exact ⟨j,hj.trans_lt (index_lt hw),first,first.output⟩

end ThreeBody.BlockLearn.Search
