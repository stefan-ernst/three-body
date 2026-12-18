module
public import ThreeBody.EndpointLeafRun

/-! TB-119. Carry one table from level to level. The preflight bound
applies to every reachable loop state, before the physical guard. -/
@[expose] public section
namespace ThreeBody.EndpointTensor.Machine
open BlockArc BlockLearn BlockLearn.Binary Wire Polynomial BlockCheck

def storage := unary.pair row.list
theorem scan : Scan storage := Scan.unary.pair rows.list
def level (m : Body → ℚ) (h : ℚ) (d e j : ℕ) :=
  (order d e j,pack (compile m h d e j))

def limit (b : ℕ) := b+1+span (width b) (21*(4*b+7)+21*(4*b+7))

theorem row_size {b : ℕ} {v : Pair} (h : Bounded b v) :
    row.len v ≤ 21*(4*b+7)+21*(4*b+7) := by
  rw [row,pair_len]
  exact Nat.add_le_add (index_bound number fun i => rat_bound (h.1 i))
    (index_bound number fun i => rat_bound (h.2 i))

private theorem store_len (D : ℕ) (l : List Pair) :
    storage.len (D,l) = D+1+row.list.len l := by
  simp only [storage,pair_len,unary_len]

theorem stored {D b : ℕ} (t : Table D) (deg : D ≤ b)
    (bits : ∀ k, Bounded b (t k)) :
    storage.len (D,pack t) ≤ limit b := by
  rw [store_len]
  have le : width D ≤ width b := Nat.pow_le_pow_left (Nat.succ_le_succ deg) 21
  have z := ofFn_bound (w := row) (f := fun k => t ((index D).symm k)) le
    (fun k => row_size (bits ((index D).symm k)))
  simp only [limit,pack]
  exact Nat.add_le_add (Nat.succ_le_succ deg) z

theorem level_size {m : Body → ℚ} {h : ℚ} {d e j b : ℕ} (unit : |h| ≤ 1)
    (room : meter (scale m h) d e j ≤ b) :
    storage.len (level m h d e j) ≤ limit b := by
  obtain ⟨deg,bits,_⟩ := covers (scale m h) d e j
  refine stored (compile m h d e j) (deg.trans room) fun k => ?_
  have v := compile_bits m h d e unit j k
  exact ⟨fun i => (v.1 i).mono (bits.trans room),fun i => (v.2 i).mono (bits.trans room)⟩

variable {ι : Type} {s : Scope ι} {d e n b : ι → ℕ} {q : ι → Query} {h : ι → ℚ}

theorem sample_run {D : ι → ℕ} (k : s.Has unary D) (f : ι → Start → Pair)
    (a : (s.each (fun i => width (D i))).Has row
      (fun p => f p.1 (site ((index (D p.1)).symm p.2)))) :
    s.Has row.list (fun i => pack (sample (D i) (f i))) := by
  refine ((k.map Fast.succ).pow 21).gen rows
    (a := fun i j => sample (D i) (f i) ((index (D i)).symm j)) ?_
  exact a.congr fun _ => (sample_eq ..).symm

theorem initial (a : s.Has query q) (u : s.Has rat h) (k : s.Has unary d)
    (c : s.Has unary e) (unit : ∀ i, |h i| ≤ 1) (cap : s.Has unary b)
    (room : ∀ i, meter (scale (q i).m (h i)) (d i) (e i) 0 ≤ b i) :
    s.Has storage (fun i => level (q i).m (h i) (d i) (e i) 0) := by
  have v := degree_run k c
  let N := fun i => width (order (d i) (e i) 0)
  have z := leaf_run (s := s.each N) (d := fun p => d p.1) (e := fun p => e p.1)
    (j := fun p => (index (order (d p.1) (e p.1) 0)).symm p.2) (a.up N) (u.up N)
    (k.up N) (c.up N) (sites v) (fun p => unit p.1) (cap.up N) (fun p => room p.1)
  exact (v.pair (sample_run v (fun i => leaf (q i).m (h i) (d i) (e i)) z)).congr
    fun i => by simp only [level,compile]

theorem double_run {D F : ι → ℕ} {t : ∀ i, Table (D i)}
    (a : s.Has row.list (fun i => pack (t i))) (v : s.Has unary D) (w : s.Has unary F) :
    s.Has row.list (fun i => pack (sample (F i) (twice (read (t i))))) := by
  let N := fun i => width (F i)
  exact sample_run w (fun i => twice (read (t i)))
    (twice_run (s := s.each N) (D := fun p => D p.1)
      (t := fun p => t p.1) (v.up N) (a.up N) (sites w))

theorem unpack {D : ι → ℕ} {l : ι → List Pair}
    (a : s.Has storage (fun i => (D i,l i))) :
    s.Has unary D ∧ s.Has row.list l :=
  ⟨a.head Scan.unary rows.list,a.tail Scan.unary⟩

theorem one_level {D F : ι → ℕ} {t : ∀ i, Table (D i)}
    (a : s.Has storage (fun i => (D i,pack (t i)))) (sq : ∀ i, D i * D i = F i) :
    s.Has storage (fun i => (F i,pack (sample (F i) (twice (read (t i)))))) := by
  obtain ⟨v,z⟩ := unpack a
  have w := (v.mul v).congr sq
  exact w.pair (double_run z v w)

private theorem level_succ (m : Body → ℚ) (h : ℚ) (d e n : ℕ) :
    (order d e (n+1),pack (sample (order d e (n+1)) (twice (read (compile m h d e n))))) =
    level m h d e (n+1) := by rw [level,compile]

theorem advance {m : ι → Body → ℚ}
    (a : s.Has storage (fun i => level (m i) (h i) (d i) (e i) (n i))) :
    s.Has storage (fun i => level (m i) (h i) (d i) (e i) (n i+1)) := by
  have z := one_level (D := fun i => order (d i) (e i) (n i))
    (F := fun i => order (d i) (e i) (n i+1))
    (t := fun i => compile (m i) (h i) (d i) (e i) (n i)) a (fun i => by rw [order])
  exact z.congr fun i => level_succ (m i) (h i) (d i) (e i) (n i)

theorem compile_run (a : s.Has query q) (u : s.Has rat h) (k : s.Has unary d)
    (c : s.Has unary e) (r : s.Has unary n) (unit : ∀ i, |h i| ≤ 1) (cap : s.Has unary b)
    (room : ∀ i, meter (scale (q i).m (h i)) (d i) (e i) (n i) ≤ b i) :
    s.Has storage (fun i => level (q i).m (h i) (d i) (e i) (n i)) := by
  let f (i : ι) := level (q i).m (h i) (d i) (e i)
  have w := (cap.map Fast.succ).pow 21
  have y := (s.constant unary 21).mul (((s.constant unary 4).mul cap).add (s.constant unary 7))
  obtain ⟨P,p⟩ := ((cap.map Fast.succ).add ((w.map Fast.succ).add (w.mul (y.add y)))).cost
  refine Scope.Has.iterate scan f r
    (initial a u k c unit cap (fun i => (earlier (Nat.zero_le _)).trans (room i))) ?_ P ?_
  · let t := s.stage n scan f
    exact advance (s := t) (m := fun p => (q p.1).m) (h := fun p => h p.1)
      (d := fun p => d p.1) (e := fun p => e p.1) (n := fun p => p.2.val)
      ((t.start.tail s.scan).tail Scan.unary)
  · intro i j le
    refine (level_size (unit i) ((earlier le).trans (room i))).trans ?_
    have z := p i
    rw [unary_len] at z
    exact (Nat.le_succ _).trans z

theorem count_run (r : s.Has unary n) (cap : s.Has unary b) (room : ∀ i, 2^n i ≤ b i) :
    s.Has unary (fun i => 2^n i) := by
  obtain ⟨P,p⟩ := cap.cost
  let f (_ : ι) (j : ℕ) := 2^j
  refine Scope.Has.iterate Scan.unary f r (s.constant unary 1) ?_ P ?_
  · let t := s.stage n Scan.unary f
    exact (((t.start.tail s.scan).tail Scan.unary).map (Fast.mulConst 2)).congr
      fun _ => (pow_succ ..).symm
  · intro i j le
    refine le_trans ?_ (p i)
    rw [unary_len,unary_len]
    exact Nat.succ_le_succ ((Nat.pow_le_pow_right (by decide) le).trans (room i))

end ThreeBody.EndpointTensor.Machine
