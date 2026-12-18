module

public import ThreeBody.EndpointRequestBound
public import ThreeBody.BlockMachine

/-! TB-108. Binary decision-tree cost. Charge the input tape, the one
answer bit, and a supplied price per solver invocation. No charge here
for local operations, including construction and length rejection. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Request
open BlockArc BlockCheck EndpointForms Storage BlockLearn.Binary Polynomial

def fee (pay : Tape → ℕ) (r : Packet) := wire.len r + 1 + pay (wire.put r)
def Rate (pay : Tape → ℕ) (P : ℕ[X]) :=
  ∀ r, pay (wire.put r) ≤ P.eval (wire.len r)
def allowance (P : ℕ[X]) (cap : ℕ) := cap + 1 + P.eval cap

/-- A solver can be observed only at a charged request. In `seq` the
continuation must meet its budget on every reachable first result. -/
inductive Paid (pay : Tape → ℕ) : {α : Type} → ℕ → (Solver → α) → Prop
  | pure {α : Type} (x : α) {k} : Paid pay k (fun _ => x)
  | ask (r : Packet) : Paid pay (fee pay r) (fun solve => solve (wire.put r))
  | seq {α β : Type} {k l} {f : Solver → α} (g : α → Solver → β)
      (first : Paid pay k f)
      (rest : ∀ x ∈ Set.range f, Paid pay l (g x)) :
      Paid pay (k+l) (fun solve => g (f solve) solve)
  | mono {α : Type} {k l} {f : Solver → α} (h : Paid pay k f) (le : k ≤ l) :
      Paid pay l f

variable {α β γ : Type} {k l cap : ℕ} {pay : Tape → ℕ} {P : ℕ[X]}

theorem Paid.map {f : Solver → α} (a : Paid pay k f) (g : α → β) :
    Paid pay k (fun solve => g (f solve)) :=
  Paid.seq (l := 0) (fun x _ => g x) a (fun _ _ => .pure _)

theorem Paid.pair {f : Solver → α} {g : Solver → β}
    (a : Paid pay k f) (b : Paid pay l g) (combine : α → β → γ) :
    Paid pay (k+l) (fun solve => combine (f solve) (g solve)) :=
  Paid.seq (fun x solve => combine x (g solve)) a (fun x _ => b.map (combine x))

theorem Paid.transcript {f : Solver → α} (a : Paid pay k f) (solve : Solver) :
    ∃ xs : List Packet, (xs.map (fee pay)).sum ≤ k ∧
      ∀ other, (∀ r ∈ xs, other (wire.put r) = solve (wire.put r)) → f other = f solve := by
  induction a with
  | pure => exact ⟨[],Nat.zero_le _,fun _ _ => rfl⟩
  | ask r => exact ⟨[r],by simp,fun _ h => h r (by simp)⟩
  | @seq α β k l f g _ _ ih next =>
    obtain ⟨xs,hx,ex⟩ := ih
    obtain ⟨ys,hy,ey⟩ := next (f solve) ⟨solve,rfl⟩
    refine ⟨xs ++ ys,by rw [List.map_append,List.sum_append]; exact Nat.add_le_add hx hy,?_⟩
    intro other agree
    dsimp only
    rw [ex other (fun r mem => agree r (List.mem_append_left _ mem))]
    exact ey other (fun r mem => agree r (List.mem_append_right _ mem))
  | mono _ le ih =>
    obtain ⟨xs,hx,e⟩ := ih
    exact ⟨xs,hx.trans le,e⟩

theorem charge (rate : Rate pay P) (cap : ℕ) {f : Test → α} (qs : Questions k f) :
    Paid pay (k * allowance P cap) (fun solve => f (limited cap solve)) := by
  induction qs with
  | pure => exact .pure _
  | ask V w u =>
    rw [one_mul]
    unfold limited
    by_cases small : (wire.put (packet V w u)).length ≤ cap
    · simp only [small,↓reduceIte]
      exact (Paid.ask _).mono (Nat.add_le_add (Nat.add_le_add_right small _)
        ((rate _).trans (Engine.monotone P small)))
    · simp only [small,↓reduceIte]
      exact .pure _
  | @seq α β k l f g _ _ ih next =>
    rw [Nat.add_mul]
    refine Paid.seq (fun x solve => g x (limited cap solve)) ih ?_
    rintro _ ⟨solve,rfl⟩
    exact next _ ⟨limited cap solve,rfl⟩
  | mono _ le ih => exact ih.mono (Nat.mul_le_mul_right _ le)

variable {b c n h : ℕ} {g : Grid b c n} {q : Query} {f : Monomials b}
  {u : Monomials c} {solve : Solver} {C W : Carriers} {A : Maps} {L : ℝ}

def build (g : Grid b c n) (q : Query) (cap : ℕ) (solve : Solver) :=
  g.record (limited cap solve) q (seed (launch q))

/-- Even off promise, including incorrect answers and oversized requests. -/
theorem paid (sz : Layout g q f u h) (rate : Rate pay P) (cap : ℕ) :
    Paid pay (g.cost h (f.D+u.D) * allowance P cap) (build g q cap) := by
  have bound {v w : ℕ} (le : v ≤ w) : (v:ℚ) ≤ 2^w := by
    exact_mod_cast (le.trans (Nat.lt_two_pow_self (n := w)).le)
  apply charge rate cap (f := fun test => g.record test q (seed (launch q)))
  exact g.questions (fun i => (le_abs_self _).trans (sz.tiles i).radius.mag)
    (by rw [sz.maps]; exact bound (Nat.le_add_right ..))
    (by rw [sz.guards]; exact bound (Nat.le_add_left ..))
    (fun i => by rw [sz.maps]; exact f.regular (sz.mapBox i))
    (fun i => by rw [sz.guards]; exact u.regular (sz.guardBox i)) q _

theorem correct (pr : g.Promise q C W A L) (sz : Layout g q f u h)
    (ok : Accurate solve cap) (le : ceiling g h f.D u.D ≤ cap)
    (initial : view (EndpointRelation.start q) ∈ C g.m) :
    let d := build g q cap solve
    recordWire.len d ≤ capacity g h f.D u.D ∧ EndpointDomain.Pass q d ∧
      Correct q.input q.T q.p (fun k => (d.answer k : ℝ)) := by
  unfold build
  rw [same pr sz ok le initial]
  exact certified pr sz truth_exact initial

end ThreeBody.EndpointDiscovery.Request
