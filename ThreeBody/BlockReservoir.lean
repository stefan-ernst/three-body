module
public import ThreeBody.BlockFrame

/-! TB-70. Uniform word space for height-local stores and compiled
prefixes. Stamps must be bounded as well as the rational entries. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Visit
open Wire Cache BlockArc

def stamps (c : Setup) (_ : ℕ) (t : Dict c) := ∀ i, tag (t.stamp i) ≤ c.cap
abbrev Records (c : Setup) (n : ℕ) := Book c.b c.Label n
structure Fit (c : Setup) (M n : ℕ) (s : Records c n) : Prop where
  grid : All (Table.OnGrid c.a c.rowScale) n s
  saved : All (c.Saved M) n s
  stamp : All (stamps c) n s

variable {c : Setup} {n M : ℕ}
theorem Fit.init (c : Setup) (M : ℕ) (z : c.Label) (zero : ∀ i, z i = 0) :
    Fit c M c.n (fresh c.a z c.n) :=
  ⟨all_fresh _ _ _ (fun _ => dummy_grid (Nat.le_add_right ..) _ _) _,
    all_fresh _ _ _ (fun _ _ _ => by rw [Table.initial]; dsimp only; rw [zero]; exact Grid.zero _ _) _,
    all_fresh _ _ _ (fun _ _ => Nat.zero_le _) _⟩

theorem Fit.tail {t : Dict c} {s : Records c n}
    (h : Fit c M (n+1) (t,s)) : Fit c M n s :=
  ⟨(show _ ∧ _ from h.grid).2,(show _ ∧ _ from h.saved).2,(show _ ∧ _ from h.stamp).2⟩

theorem stampRun (a : Seed) (n : ℕ) (s : Records a.c n) (z : Start)
    (h : All (Table.OnGrid a.c.a a.c.rowScale) n s) (ok : All (stamps a.c) n s)
    (dy : a.c.Dyadic z) : All (stamps a.c) n (a.plan.run n s z).2 := by
  induction n generalizing z with
  | zero => exact trivial
  | succ n ih =>
    obtain ⟨t,s⟩ := s
    rw [All] at ok h
    rw [Plan.run]; dsimp only
    cases e : pick (t.solve (a.plan.row z)) with
    | none => exact ok
    | some j =>
      have hl := ih s z h.2 ok.2 dy
      have grid := (a.c.run_grid a.x.2 n s z h.2 dy).2
      have mid : a.c.Dyadic (a.plan.middle (a.plan.run n s z).1.out) := (a.after _).dy
      refine ⟨fun i => ?_,ih _ _ grid hl mid⟩
      simp only [Table.replace,Function.update_apply]
      split
      · exact Nat.succ_le_succ (Table.limit h.1.1)
      · exact ok.1 i

theorem Fit.run (a : Seed) (n : ℕ) (s : Records a.c n)
    (h : Fit a.c (query.len a.x.2) n s) :
    a.c.CompiledGrid (query.len a.x.2) n (a.plan.run n s a.z).1 ∧
    Fit a.c (query.len a.x.2) n (a.plan.run n s a.z).2 := by
  obtain ⟨b,d⟩ := Setup.trace_grid (Trial.fields a.x.2).1.mass n s a.z h.saved a.dy
  exact ⟨b,(a.c.run_grid _ n s _ h.grid a.dy).2,d,stampRun a n s _ h.grid h.stamp a.dy⟩

def entrySize (c : Setup) (M : ℕ) := 4*(c.level M c.n + c.D)+7
def savedSize (c : Setup) (M : ℕ) := 21*entrySize c M
def storeSize (c : Setup) (M : ℕ) :=
  span c.b (span c.b (4*weightBits c.b c.rowScale+7)) +
    (span c.b (savedSize c M) + (span c.b (c.cap+1) + (c.cap+1)))
def bookSize (c : Setup) (M : ℕ) := span c.n (storeSize c M)
def graphSize (c : Setup) (M : ℕ) :=
  let row := span c.cap (entrySize c M)
  row + span c.n (2*(2*span c.cap row))

theorem rationalSize {q : ℚ} (hn : n ≤ c.n) (h : Grid (2^c.D) (c.level M n) q) :
    rat.len q ≤ entrySize c M := by
  have le : c.level M n ≤ c.level M c.n := Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _
  exact rat_bound ((h.weaken dvd_rfl le).bits (by positivity) le_rfl)

theorem storeBound {t : Dict c} (hn : n ≤ c.n) (g : Table.OnGrid c.a c.rowScale n t)
    (f : c.Saved M n t) (r : stamps c n t) : store.len (encode (c := c) t) ≤ storeSize c M := by
  simp only [store,labels,marks,encode,pair_len,storeSize]
  refine Nat.add_le_add ?_ (Nat.add_le_add ?_ (Nat.add_le_add ?_ ?_))
  · exact ofFn_bound le_rfl fun i => ofFn_bound le_rfl fun j => rat_bound (Table.dual_bits g i j)
  · exact ofFn_bound le_rfl fun i => index_bound number fun j =>
      rationalSize ((Nat.sub_le n 1).trans hn) (f i j)
  · exact ofFn_bound le_rfl fun i => (unary_len _).le.trans (Nat.succ_le_succ (r i))
  · rw [unary_len]
    exact Nat.succ_le_succ ((Table.limit g.1).trans (Nat.le_succ _))

theorem bookBound {s : Records c n} (hn : n ≤ c.n) (h : Fit c M n s) :
    store.list.len (books (c := c) n s) ≤ bookSize c M := by
  have b : (books (c := c) n s).length = n ∧
      ∀ t ∈ books (c := c) n s, store.len t ≤ storeSize c M := by
    induction n with
    | zero => simp [books]
    | succ n ih =>
      obtain ⟨t,s⟩ := s
      obtain ⟨k,l⟩ := ih ((Nat.le_succ n).trans hn) h.tail
      rw [books,List.length_cons,k]
      refine ⟨rfl,fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl|e
      · exact storeBound hn (show _ ∧ _ from h.grid).1 (show _ ∧ _ from h.saved).1
          (show _ ∧ _ from h.stamp).1
      · exact l u e
  refine (bound_list store b.2).trans ?_
  rw [b.1]; exact Nat.add_le_add (Nat.succ_le_succ hn) (Nat.mul_le_mul_right _ hn)

theorem graphBound {z : Tree c.Label} (hn : n ≤ c.n) (h : c.CompiledGrid M n z) (o : c.Output) :
    Graph.part.len (Graph.encode o n z) ≤ graphSize c M := by
  simp only [Graph.part,pair_len,Graph.encode,Graph.layersAt,Dense.rows,graphSize]
  apply Nat.add_le_add
  · apply ofFn_bound le_rfl; exact fun i => rationalSize hn (h.2.1 o i)
  · apply ofFn_bound hn; intro k
    apply tab_bound; intro u; apply tab_bound; intro b
    apply ofFn_bound le_rfl; intro j; apply ofFn_bound le_rfl; intro i
    exact rationalSize hn (h.2.2 o k.val j.val (decide (b = 1)) i)
end ThreeBody.BlockLearn.Binary.Visit
