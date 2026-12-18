module

public import ThreeBody.EndpointSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! R20a §3. Worst-case adaptive Boolean queries, including negative
answers. This counts neither bit operations nor the cost of one test. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck EndpointForms

/-- Decision depth. Only `ask` sees the oracle. `seq` branches on a
previous result, charging the second budget for every possible result.
All oracle-independent operations are free in this model. -/
inductive Questions : {α : Type} → ℕ → (Test → α) → Prop
  | pure {α : Type} (x : α) {k} : Questions k (fun _ => x)
  | ask (V : Source) (w : Option (List Poly)) (u : Tile) :
      Questions 1 (fun test => test V w u)
  | seq {α β : Type} {k l} {f : Test → α} (g : α → Test → β)
      (first : Questions k f)
      (thenQ : ∀ x ∈ Set.range f, Questions l (g x)) :
      Questions (k+l) (fun test => g (f test) test)
  | mono {α : Type} {k l} {f : Test → α} (h : Questions k f) (le : k ≤ l) :
      Questions l f

theorem Questions.map {α β : Type} {k} {f : Test → α} (h : Questions k f) (g : α → β) :
    Questions k (fun test => g (f test)) :=
  Questions.seq (l := 0) (fun x _ => g x) h (fun _ _ => .pure _)

abbrev Question := Source × Option (List Poly) × Tile

def reply (test : Test) (x : Question) := test x.1 x.2.1 x.2.2

/-- For each run the observed bits suffice to fix the entire output,
including against a different oracle on all unobserved questions. -/
theorem Questions.transcript {α : Type} {k} {f : Test → α} (h : Questions k f) (test : Test) :
    ∃ xs : List Question, xs.length ≤ k ∧
      ∀ other, (∀ x ∈ xs, reply other x = reply test x) → f other = f test := by
  induction h with
  | pure => exact ⟨[],Nat.zero_le _,fun _ _ => rfl⟩
  | ask V w u => exact ⟨[(V,w,u)],le_rfl,fun _ agree => agree (V,w,u) (by simp)⟩
  | @seq α β k l f g _ _ ih next =>
    obtain ⟨xs,hx,ex⟩ := ih
    obtain ⟨ys,hy,ey⟩ := next (f test) ⟨test,rfl⟩
    refine ⟨xs ++ ys,by rw [List.length_append]; exact Nat.add_le_add hx hy,?_⟩
    intro other agree
    dsimp only
    rw [ex other (fun x mem => agree x (List.mem_append_left _ mem))]
    exact ey other (fun x mem => agree x (List.mem_append_right _ mem))
  | mono _ le ih =>
    obtain ⟨xs,hx,e⟩ := ih
    exact ⟨xs,hx.trans le,e⟩

namespace Tile

private theorem search (V : Source) (w : Option (List Poly)) (us : List Tile) :
    Questions us.length (fun t => us.find? (t V w)) := by
  induction us with
  | nil => exact .pure _
  | cons u us ih =>
    simp only [List.find?_cons,List.length_cons,Nat.add_comm us.length 1]
    refine Questions.seq (fun b t => match b with
      | true => some u
      | false => us.find? (t V w)) (.ask V w u) ?_
    rintro (_|_) _
    · exact ih
    · exact .pure _

theorem queries (V : Source) (w : Option (List Poly)) (k : ℕ) (u : Tile) :
    Questions (k * 2^18) (fun t => bisect (t V w) k u) := by
  induction k generalizing u with
  | zero => exact .pure _
  | succ k ih =>
    have size : u.children.length = 2^18 := by
      simp [children,Physical,Body]
    rw [Nat.succ_mul,Nat.add_comm,← size]
    simp only [bisect]
    refine Questions.seq (fun (a : Option Tile) t => bisect (t V w) k (a.getD u))
      (search V w u.children) ?_
    intro a _
    rw [size]
    exact ih _

theorem inside (test : Tile → Bool) (k : ℕ) (u : Tile) :
    u.contains (EndpointForms.cast (bisect test k u)) := by
  induction k generalizing u with
  | zero => simp [bisect,contains,u.nonneg]
  | succ k ih =>
    rw [bisect]
    cases e : u.children.find? test with
    | none => exact ih _
    | some v =>
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
      exact u.nested s (ih _)

end Tile

namespace Features
variable {b a : ℕ} {t : Samples b}

theorem dual_bound (ok : t.Valid a) (i j : Fin b) :
    |t.dual i j| ≤ (2:ℚ)^(b*b+a*b) := by
  have bound : |(t.rows.updateRow j (Pi.single i 1)).det| ≤ (b.factorial:ℚ) := by
    apply BlockLearn.Table.det_unit
    intro r k
    rw [Matrix.updateRow_apply]
    split
    · simp only [Pi.single_apply]
      split <;> norm_num
    · exact ok.box _ _
  rw [← ok.duality i,BlockLearn.exchange,abs_mul] at bound
  have size : (b.factorial:ℚ) ≤ 2^(b*b) := by
    rw [pow_mul]
    exact_mod_cast (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le b)
  have one := (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)).trans ok.volume
  rw [pow_add]
  exact (le_mul_of_one_le_right (abs_nonneg _) one).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound.trans size) (by positivity))

theorem sum_bound (ok : t.Valid a) : sumDual t ≤ 2^(b+b+(b*b+a*b)) := by
  have n : (b:ℚ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  unfold sumDual
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => dual_bound ok j i).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [pow_add _ (b+b),pow_add _ b b,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) n) (by positivity)

def levels (b a s r j : ℕ) := r + (s + (j + (b+b+(b*b+a*b))) + 1) + 1

theorem depth_bound {f : Features b} {u : Tile} {r j : ℕ}
    (box : u.radius ≤ 2^r) (lip : f.J ≤ 2^j) (s : ℕ) (ok : t.Valid a) :
    f.depth u t s ≤ levels b a s r j := by
  let d := j + (b+b+(b*b+a*b))
  have bd : f.J * sumDual t ≤ 2^d := by
    unfold d
    rw [pow_add]
    exact mul_le_mul lip (sum_bound ok) (by unfold sumDual; positivity) (by positivity)
  have hi : (2:ℚ)^s + f.J * sumDual t ≤ 2^(s+d+1) := by
    rw [pow_succ,mul_two]
    exact add_le_add (pow_le_pow_right₀ (by norm_num) (by omega))
      (bd.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  apply Nat.size_le.mpr
  have le : ⌈u.radius * (2^s + f.J * sumDual t)⌉₊ ≤ 2^(r+(s+d+1)) := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [pow_add]
    exact mul_le_mul box hi (by have := f.nonneg; unfold sumDual; positivity) (by positivity)
  exact le.trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self _))

def price (b a s r j : ℕ) := 1 + levels b a s r j * 2^18

variable {f : Features b} {u : Tile} {r j : ℕ}

theorem selection (box : u.radius ≤ 2^r) (lip : f.J ≤ 2^j) (V : Source)
    (s : ℕ) (ok : t.Valid a) :
    Questions (price b a s r j) (fun test => f.select test V u s t) := by
  refine Questions.seq (fun (yes : Bool) test => if yes then some
      (Tile.bisect (test V (f.violations t)) (f.depth u t s) u) else none)
    (.ask V (f.violations t) u) ?_
  rintro (_|_) _
  · exact .pure _
  · exact ((Tile.queries V (f.violations t) (f.depth u t s) u).map some).mono
      (Nat.mul_le_mul_right _ (depth_bound box lip s ok))

theorem exchanges (box : u.radius ≤ 2^r) (lip : f.J ≤ 2^j) (reg : f.RegularOn u)
    (V : Source) (s n : ℕ) (ok : t.Valid a) :
    Questions (n * price b a s r j) (fun test => (f.patch test V u s a).loop n t) := by
  induction n generalizing t with
  | zero => exact .pure _
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    let next (z : Option Answer) (test : Test) :=
      match z with
      | none => t
      | some x => match BlockLearn.pick (t.solve (f.row x)) with
        | none => t
        | some i => (f.patch test V u s a).loop n (t.replace (f.row x) i (some x))
    simp only [Patch.loop]
    refine Questions.seq next (selection box lip V s ok) ?_
    rintro (_|x) ⟨test,hx⟩
    · exact .pure _
    · have unit (k) : |f.row x k| ≤ 1 := by
        change f.select test V u s t = some x at hx
        simp only [select] at hx
        split at hx
        · obtain rfl := Option.some.inj hx
          have le := reg.unit _ (Tile.inside (test V (f.violations t)) (f.depth u t s) u) k
          rw [← row_eq] at le
          exact_mod_cast le
        · contradiction
      unfold next
      simp only
      cases e : BlockLearn.pick (t.solve (f.row x)) with
      | none => exact .pure _
      | some i => exact ih (BlockLearn.Table.valid_replace _ ok unit e _)

end Features
end ThreeBody.EndpointDiscovery
