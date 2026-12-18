module
public import ThreeBody.BlockUniform
public import Mathlib.Computability.TuringMachine.Computable

/-! TB-70. Self-delimiting binary data at the machine boundary.
Correctness is on valid encodings, with arbitrary trailing data. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open BlockCheck BlockArc BlockColumns

abbrev Tape := List Bool
structure Wire (α : Type) where
  put : α → Tape
  get : Tape → α × Tape
  parse : ∀ a tail, get (put a ++ tail) = (a,tail)

namespace Wire
variable {α β : Type} {n h : ℕ}

def encoding (w : Wire α) : Computability.Encoding α Bool where
  encode := w.put
  decode s := some (w.get s).1
  decode_encode a := by simpa using congrArg (fun p => some p.1) (w.parse a [])

def via (w : Wire α) (f : β → α) (g : α → β) (e : ∀ b, g (f b) = b) : Wire β where
  put b := w.put (f b)
  get s := let (a,t) := w.get s; (g a,t)
  parse b t := by simp only [w.parse,e]

def pair (u : Wire α) (v : Wire β) : Wire (α × β) where
  put a := u.put a.1 ++ v.put a.2
  get s :=
    let (a,s) := u.get s
    let (b,s) := v.get s
    ((a,b),s)
  parse a t := by simp only [List.append_assoc,u.parse,v.parse]

def readDep {β : α → Type} (v : ∀ i, Wire (β i)) (p : α × Tape) : Sigma β × Tape :=
  let (b,s) := (v p.1).get p.2
  (⟨p.1,b⟩,s)

def dependent (u : Wire α) {β : α → Type} (v : ∀ i, Wire (β i)) : Wire (Sigma β) where
  put a := u.put a.1 ++ (v a.1).put a.2
  get s := readDep v (u.get s)
  parse a t := by
    simp only [List.append_assoc,u.parse]
    simp only [readDep,parse]

def table (w : Wire α) : (n : ℕ) → Wire (Fin n → α)
  | 0 => ⟨fun _ => [],fun s => (Fin.elim0,s),fun a s => by
      exact Prod.ext (funext fun i => Fin.elim0 i) rfl⟩
  | n+1 => (w.pair (table w n)).via (fun a => (a 0,Fin.tail a))
      (fun p => Fin.cons p.1 p.2) Fin.cons_self_tail

def indexed (w : Wire α) (e : β ≃ Fin n) : Wire (β → α) :=
  (w.table n).via (fun f => f ∘ e.symm) (fun g => g ∘ e) (by intro; ext; simp)

def bit : Wire Bool :=
  ⟨fun b => [b],fun s => (s.headD false,s.tail),fun _ _ => rfl⟩

def count : Tape → ℕ × Tape
  | [] => (0,[])
  | false::t => (0,t)
  | true::t => let (n,s) := count t; (n+1,s)

def unary : Wire ℕ where
  put n := List.replicate n true ++ [false]
  get := count
  parse a t := by
    induction a with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.cons_append,count,ih]

def value : Tape → ℕ
  | [] => 0
  | b::s => Nat.bit b (value s)

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n e ih => rw [Nat.bits_append_bit _ _ e,value,ih]

def nat : Wire ℕ where
  put n := unary.put n.bits.length ++ n.bits
  get s :=
    let (k,s) := unary.get s
    (value (s.take k),s.drop k)
  parse n s := by simp only [List.append_assoc,unary.parse,List.take_left,List.drop_left,value_bits]

def int : Wire ℤ := (bit.pair nat).via (fun z => (decide (z<0),z.natAbs))
  (fun p => if p.1 then -(p.2:ℤ) else p.2) (by
    intro z
    simp only [decide_eq_true_eq,Int.natCast_natAbs]
    split
    · rename_i h; rw [abs_of_neg h,neg_neg]
    · rename_i h; rw [abs_of_nonneg (not_lt.mp h)])

def rat : Wire ℚ :=
  (int.pair nat).via (fun x => (x.num,x.den)) (fun p => Rat.divInt p.1 p.2) Rat.num_divInt_den

def list (w : Wire α) : Wire (List α) :=
  (unary.dependent (β := fun n => Fin n → α) w.table).via
    (fun l => ⟨l.length,l.get⟩) (fun p => List.ofFn p.2) List.ofFn_get

def len (w : Wire α) (x : α) := (w.put x).length

theorem via_len (w : Wire α) (f : β → α) (g : α → β) (e : ∀ b, g (f b) = b) (b : β) :
    (w.via f g e).len b = w.len (f b) := rfl
theorem pair_len (u : Wire α) (v : Wire β) (a : α × β) :
    (u.pair v).len a = u.len a.1 + v.len a.2 := List.length_append
theorem dep_len (u : Wire α) {β : α → Type} (v : ∀ i, Wire (β i)) (a : Sigma β) :
    (u.dependent v).len a = u.len a.1 + (v a.1).len a.2 := List.length_append
theorem unary_len (n : ℕ) : unary.len n = n+1 := by simp [len,unary]
theorem nat_len (n : ℕ) : nat.len n = n.size+1+n.size := by
  change (unary.put n.bits.length ++ n.bits).length = _
  rw [List.length_append,← len,unary_len,Nat.size_eq_bits_len]
theorem rat_len (x : ℚ) :
    rat.len x = 1+(x.num.natAbs.size+1+x.num.natAbs.size)+(x.den.size+1+x.den.size) := by
  simp only [rat,via_len,pair_len,int,nat_len]
  rfl
theorem rat_bound {x : ℚ} (a : Bits h x) : rat.len x ≤ 4*h+7 := by
  rw [rat_len]; have := a.binary; omega

theorem tab_len (w : Wire α) (f : Fin n → α) :
    (w.table n).len f = ∑ i, w.len (f i) := by
  induction n with
  | zero => simp [table,len]
  | succ n ih => rw [table,via_len,pair_len,Fin.sum_univ_succ,ih]; rfl

theorem tab_bound {w : Wire α} {f : Fin n → α} (a : ∀ i, w.len (f i) ≤ h) :
    (w.table n).len f ≤ n*h := by
  rw [tab_len]
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => w.len (f i)) h (fun i _ => a i)
theorem index_bound {w : Wire α} {f : β → α} (e : β ≃ Fin n) (a : ∀ i, w.len (f i) ≤ h) :
    (w.indexed e).len f ≤ n*h := tab_bound fun i => a (e.symm i)

theorem list_len (w : Wire α) (l : List α) :
    w.list.len l = l.length+1+(l.map w.len).sum := by
  rw [list,via_len,dep_len,unary_len,tab_len]
  simp only [← List.sum_ofFn]
  rw [← List.ofFn_get l]
  simp
end Wire

open Wire
def query : Wire Query :=
  let pts := (rat.table 3).table 3
  ((rat.table 3).pair (pts.pair (pts.pair (rat.pair unary)))).via
    (fun q => (q.m,q.x,q.v,q.T,q.p)) (fun (m,x,v,t,p) => ⟨m,x,v,t,p⟩) (fun _ => rfl)

def physicalIndex : Physical ≃ Fin 18 :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def column (n : ℕ) : Wire (Column n) :=
  (unary.dependent (β := fun w => Row w ×
    (Fin n → BlockTrain.Bit → BlockTrain.Bit → Fin w → Fin w → ℚ) × Row w)
    (fun w =>
      let row := rat.table w
      row.pair (((((row.table w).table 2).table 2).table n).pair row))).via
      (fun a => ⟨a.width,a.row,a.step,a.col⟩)
      (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩) (fun _ => rfl)

def line (n : ℕ) : Wire (Line n) := (unary.pair (column n)).list
def kernel (n : ℕ) : Wire (Pair n) := (unary.pair (unary.pair (column n))).list

def arrays (n : ℕ) : Wire (Arrays n) :=
  let y := (line n).indexed number
  let v := ((kernel n).indexed number).indexed number
  (y.pair ((y.indexed number).pair v)).via
    (fun a => (a.Y,a.A,a.K)) (fun (z,A,K) => ⟨z,A,K⟩) (fun _ => rfl)

def candidate : Wire Candidate :=
  let rest := rat.pair (rat.pair (rat.pair (rat.pair (rat.pair (rat.indexed physicalIndex)))))
  (unary.dependent (β := fun n => ℕ × Arrays n × ℚ × ℚ × ℚ × ℚ × ℚ × Answer)
    (fun n => unary.pair ((arrays n).pair rest))).via
    (fun a => ⟨a.n,a.d,a.cores,a.r,a.δ,a.M,a.ε,a.B,a.answer⟩)
    (fun ⟨n,d,c,r,δ,M,ε,B,v⟩ => ⟨n,d,c,r,δ,M,ε,B,v⟩) (fun _ => rfl)

def run (s : Tape) : Option Tape := (Search.run (query.get s).1).map candidate.put

theorem result {q : Query} {a : Candidate} (h : Search.run q = some a) :
    run (query.put q) = some (candidate.put a) ∧
    candidate.get (candidate.put a) = (a,[]) := by
  have input := query.parse q []
  rw [List.append_nil] at input
  exact ⟨by rw [run,input]; exact congrArg (Option.map candidate.put) h,
    by simpa using candidate.parse a []⟩

end ThreeBody.BlockLearn.Binary
