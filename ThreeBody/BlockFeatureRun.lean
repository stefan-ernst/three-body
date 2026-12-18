module
public import ThreeBody.BlockEach

/-! TB-70. Decode the positional exponents in Mathlib's actual
`finFunctionFinEquiv` order. Only polynomially bounded indices are unary. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Scope.Has
open Wire BlockArc
variable {ι : Type} {s : Scope ι} {m n : ι → ℕ} {x : ι → Trial.Data}

theorem le (a : s.Has unary n) (b : s.Has unary m) : s.Checks (fun i => n i ≤ m i) := by
  have h := (a.sub b).eq (s.constant unary 0)
  exact Has.congr h fun _ => decide_eq_decide.mpr Nat.sub_eq_zero_iff_le

theorem count (n m : ℕ) :
    ((List.ofFn fun j : Fin n => decide (j.val+1 ≤ m)).filter id).length = min n m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.filter_append,List.length_append]
    change ((List.ofFn fun j : Fin n => decide (j.val+1 ≤ m)).filter id).length + _ = _
    rw [ih]; by_cases e : n+1 ≤ m <;> simp [e] <;> omega

theorem div (a : s.Has unary n) (b : s.Has unary m) (pos : ∀ i, 0 < m i) :
    s.Has unary (fun i => n i / m i) := by
  have k := ((s.counter n).map Fast.succ).mul (b.up n)
  have h := a.gen Scan.bit (a := fun i j => decide ((j.val+1)*m i ≤ n i)) (k.le (a.up n))
  have l := h.map (Fast.filterList Scan.bit (Fast.identity bit))
  refine (l.map (Fast.length Scan.bit)).congr ?_
  intro i
  simp only [← Nat.le_div_iff_mul_le (pos i)]
  exact (count _ _).trans (min_eq_right (Nat.div_le_self _ _))

theorem rem (a : s.Has unary n) (b : s.Has unary m) (pos : ∀ i, 0 < m i) :
    s.Has unary (fun i => n i % m i) :=
  (a.sub (b.mul (a.div b pos))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

theorem params (a : s.Has Trial.data x) :
    s.Has Budget.four (fun i => let c := (x i).1.1; ((c.d,c.A),(c.l,c.B))) := by
  have v : Fast Budget.setup Budget.eight (fun c =>
      (((c.n,c.u),(c.depth,c.box)),((c.d,c.A),(c.l,c.B)))) := Fast.view fun _ => rfl
  exact ((a.map Trial.setup).map v).map (Fast.snd (Snapshot.two.pair Snapshot.two) Budget.four)

theorem box (a : s.Has Trial.data x) : s.Has unary (fun i => (x i).1.1.box) :=
  ((a.map Trial.pairFields).map (Fast.snd Snapshot.two Budget.two)).map (Fast.snd Scan.unary unary)

theorem degree (a : s.Has Trial.data x) : s.Has unary (fun i => (x i).1.1.deg) := by
  have d := (a.params.head Snapshot.two Snapshot.two).head Scan.unary Scan.unary
  have l := (a.params.tail Snapshot.two).head Scan.unary Scan.unary
  exact d.add (l.mul d)

theorem width (a : s.Has Trial.data x) : s.Has unary (fun i => (x i).1.1.b) :=
  (a.degree.map Fast.succ).pow 21

theorem dummy (a : s.Has Trial.data x) : s.Has unary (fun i => (x i).1.1.a) := by
  have p := a.params.head Snapshot.two Snapshot.two
  have q := a.params.tail Snapshot.two
  have d := p.head Scan.unary Scan.unary
  have A := p.tail Scan.unary
  have l := q.head Scan.unary Scan.unary
  have B := q.tail Scan.unary
  have over {n : ι → ℕ} (h : s.Has unary n) : s.Has unary (fun i => overhead (n i)) :=
    (s.constant unary 21).mul (h.map Fast.succ)
  exact (((A.add B).add (l.mul (A.add (over d)))).add (over l)).add
    ((s.constant unary 6).mul ((s.constant unary 2).mul (a.map Trial.precision)))

theorem cap (a : s.Has Trial.data x) : s.Has unary (fun i => (x i).1.1.cap) := by
  unfold Setup.cap
  exact ((a.width.mul a.width).add (a.dummy.mul a.width)).add (s.constant unary 1)

theorem coord {z : ι → Start} (a : s.Has state z) (j : Coord) :
    s.Has rat (fun i => z i j) := a.map (Fast.atIndex Scan.rat number j)

theorem row {z : ι → Start} (a : s.Has Trial.data x) (b : s.Has state z)
    (dy : ∀ i, (x i).1.1.Dyadic (z i)) :
    s.Has Dense.vec (fun i => List.ofFn (((x i).1.1.program (x i).2).row (z i))) := by
  let N (i : ι) := (x i).1.1.b
  have result (i : ι) : ((x i).1.1.program (x i).2).row (z i) =
      features (x i).1.1.box (x i).1.1.deg ((x i).1.1.clip (z i)) :=
    unitRow_eq (features _ _ _) (fun j => by simpa using ((x i).1.1.feature_grid (dy i) j).mag)
  simp_rw [result]
  apply gen Scan.rat a.width
  unfold features
  apply product; intro j
  have base := (a.degree.map Fast.succ).up N
  have power := base.pow (number j).val
  have digit := ((s.counter N).div power (fun _ => pow_pos (Nat.succ_pos _) _)).rem
    base (fun _ => Nat.succ_pos _)
  have value := (((a.apply₂ b Trial.clip).coord j).qdiv (a.box.map Fast.powTwo)).up N
  exact digit.apply₂ value Fraction.power
end ThreeBody.BlockLearn.Binary.Scope.Has
