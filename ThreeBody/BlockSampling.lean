module
public import ThreeBody.BlockSelect
public import ThreeBody.BlockObserve

/-! TB-70. Evaluate the state polynomials from expanded array data.
The argument can exceed the last cell on a failed trial. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dense
open Wire Fast BlockTrain BlockColumns BlockCheck BlockArc

theorem sum_fast : Fast vec rat List.sum := by
  have h : Fast (vec.pair rat) rat (fun p => p.1.foldr (·+·) p.2) := by
    refine foldRight Scan.rat Scan.rat Fraction.plus (4*Polynomial.X+7) ?_
    intro l y
    have height : Bits (rat.list.len l+rat.len y) (l.foldr (·+·) y) := by
      induction l with
      | nil => exact (Fraction.height y).mono (Nat.le_add_left ..)
      | cons a l ih =>
        rw [List.foldr_cons,cons_len]
        exact ((Fraction.height a).add ih).mono (by omega)
    simp only [pair_len,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_ofNat]
    exact rat_bound height
  refine (h.comp ((identity vec).pair (const vs rat 0) vs)).congr ?_
  intro l
  change l.foldr (·+·) 0 = l.sum
  induction l <;> simp_all

abbrev Terms := List (ℕ × Core)
abbrev Point := ℕ × ℚ
def terms := (unary.pair core).list
def point := nat.pair rat
theorem ts : Scan terms := (Scan.unary.pair cs).list
theorem pointScan : Scan point := Scan.nat.pair Scan.rat

def expandLine {n : ℕ} (l : Line n) : Terms := l.map (fun a => (a.1,expand a.2))
def term (x : (ℕ × Core) × Point) : ℚ := eval (x.1.2,x.2.1)*x.2.2^x.1.1
def value (x : Terms × Point) : ℚ := (x.1.map (fun a => term (a,x.2))).sum

theorem term_fast : Fast ((unary.pair core).pair point) rat term := by
  have s := Scan.unary.pair cs
  have t := s.pair pointScan
  have a := fst s pointScan
  have b := snd s point
  have c := (snd Scan.unary core).comp a
  have j := (fst Scan.nat Scan.rat).comp b
  have p := (fst Scan.unary cs).comp a
  have u := (snd Scan.nat rat).comp b
  exact ((eval_fast.comp (c.pair j t)).qmul (Fraction.power.comp (p.pair u t)) t).congr
    fun _ => rfl

theorem value_fast : Fast (terms.pair point) rat value :=
  (sum_fast.comp (mapWith (Scan.unary.pair cs) pointScan Scan.rat term_fast)).congr fun _ => rfl

theorem value_eq {n : ℕ} (l : Line n) (j : ℕ) (u : ℚ) :
    value (expandLine l,j,u) = Poly.atPoint (BlockColumns.line l) (word n 0 j 0) 0 u := by
  induction l with
  | nil => simp [value,expandLine,BlockColumns.line,Poly.atPoint]
  | cons a l ih =>
    rw [show value (expandLine (a::l),j,u) =
      eval (expand a.2,j)*u^a.1 + value (expandLine l,j,u) by
        simp [value,expandLine,term]]
    simp only [eval_eq,ih,BlockColumns.line,List.map_cons,Poly.atPoint,pow_zero,
      Pi.zero_apply,one_mul,Finset.prod_const_one,mul_one]

abbrev Sheet := Query × (ℕ × ℕ) × (Coord → Terms)
def states := terms.indexed number
def sheet := query.pair (Budget.two.pair states)
theorem stateScan : Scan states := indexed_scan ts number
theorem ss : Scan sheet := Scan.query.pair (Snapshot.two.pair stateScan)
theorem input : Fast sheet query Prod.fst := fst Scan.query (Snapshot.two.pair stateScan)
theorem header : Fast sheet Budget.two (fun x => x.2.1) :=
  (fst Snapshot.two stateScan).comp (snd Scan.query (Budget.two.pair states))
theorem table : Fast sheet states (fun x => x.2.2) :=
  (snd Snapshot.two states).comp (snd Scan.query (Budget.two.pair states))

def location (x : Sheet) (t : ℚ) : Point :=
  let s := t*2^x.2.1.2
  let j := min ⌊s⌋₊ (2^x.2.1.1-1)
  (j,s-j)

theorem locate {t : Sheet → ℚ} (h : Fast sheet rat t) :
    Fast sheet point (fun x => location x (t x)) := by
  have n := (fst Scan.unary Scan.unary).comp header
  have d := (snd Scan.unary unary).comp header
  have s := h.qmul (powTwo.comp d) ss
  have a := Fraction.floorNat.comp s
  have b := Mag.dec.comp ((shift (m := 1) (by decide)).comp n)
  have j : Fast sheet nat (fun x => min ⌊t x*2^x.2.1.2⌋₊ (2^x.2.1.1-1)) := by
    refine (Fast.ite ss (Mag.less.comp (a.pair b ss)) a b).congr ?_
    intro x; simp only [decide_eq_true_eq,one_mul]; split
    · exact (min_eq_left (le_of_lt (by assumption))).symm
    · exact (min_eq_right (le_of_not_gt (by assumption))).symm
  exact (j.pair (s.qsub (Fraction.natural.comp j) ss) ss).congr fun _ => rfl

def observe (x : Sheet) (t : ℚ) : Start := fun i => value (x.2.2 i,location x t)
def sample (x : Sheet) : Snapshot := (x.1,x.2.1,observe x 0,observe x |x.1.T|)
def ofCandidate (q : Query) (c : Candidate) : Sheet :=
  (q,(c.n,c.d),fun i => expandLine (c.cores.Y i))

theorem observe_fast {t : Sheet → ℚ} (h : Fast sheet rat t) :
    Fast sheet state (fun x => observe x (t x)) := by
  apply tabIndex ss number
  intro i
  exact (value_fast.comp (((atIndex ts number i).comp table).pair (locate h) ss)).congr
    fun _ => rfl

theorem sample_fast : Fast sheet snapshot sample := by
  have a := observe_fast (const ss rat 0)
  have b := observe_fast (Fraction.absolute.comp (Input.date.comp input))
  exact (input.pair (header.pair (a.pair b ss) ss) ss).congr fun _ => rfl

theorem sample_eq (q : Query) (c : Candidate) :
    sample (ofCandidate q c) = Snapshot.ofCandidate q c := by
  have h (t : ℚ) : observe (ofCandidate q c) t = c.sample t := by
    funext i
    exact value_eq (c.cores.Y i) _ _
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (h 0) (h |q.T|)))

end ThreeBody.BlockLearn.Binary.Dense
