module

public import ThreeBody.EndpointSignInput

/-! TB-108. Compose bounds directly in the polynomial semiring.
The argument is the length of the input before integer expansion. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockArc BlockLearn.Binary Storage Polynomial
open BlockLearn (Bits)

def Sized (k : ℕ) (P : ℕ[X]) (a : Formula) := wire.len a ≤ P.eval k

namespace Sized
variable {k : ℕ} {P Q N : ℕ[X]} {a b : Formula}

theorem enlarge (h : Sized k P a) (le : P.eval k ≤ Q.eval k) : Sized k Q a := h.trans le

private theorem connective (u : Bool) : token.len (true,u,0) = 3 := by
  simp [token,Wire.pair_len,integer,Wire.via_len,Wire.list_len]
  rfl

def join (P Q : ℕ[X]) := P + Q + 4

theorem both (x : Sized k P a) (y : Sized k Q b) : Sized k (join P Q) (a.both b) := by
  rw [Sized,join,eval_add,eval_add,eval_ofNat]
  apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add x y) 4)
  simp only [wire,Wire.via_len,Wire.list_len,Signs.code,List.map_append,List.length_append,
    List.sum_append,List.map_singleton,List.length_singleton,List.sum_singleton,connective]
  omega

theorem neg (x : Sized k P a) : Sized k (P+4) a.neg := by
  rw [Sized,eval_add,eval_ofNat]
  apply le_trans _ (Nat.add_le_add_right x 4)
  simp only [wire,Wire.via_len,Wire.list_len,Signs.code,List.map_append,List.length_append,
    List.sum_append,List.map_singleton,List.length_singleton,List.sum_singleton,connective]
  omega

def arrow (P Q : ℕ[X]) := join P (Q+4) + 4
theorem imp (x : Sized k P a) (y : Sized k Q b) : Sized k (arrow P Q) (implies a b) :=
  (x.both y.neg).neg

def empty := C (wire.len (ge 0))
def allCost (N P : ℕ[X]) := empty + N*(P+4)
def someCost (N P : ℕ[X]) := allCost N (P+4) + 4

variable {α : Type} {f : α → Formula} {l : List α}

theorem all (count : l.length ≤ N.eval k) (small : ∀ x ∈ l, Sized k P (f x)) :
    Sized k (allCost N P) (every f l) := by
  rw [Sized,allCost,empty,eval_add,eval_C,eval_mul,eval_add,eval_ofNat]
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  clear count
  induction l with
  | nil => simp [every]
  | cons x l ih =>
    have first := small x List.mem_cons_self
    have rest := ih fun i hi => small i (List.mem_cons_of_mem _ hi)
    have h : Sized k (allCost (C l.length) P) (every f l) := by
      simpa only [Sized,allCost,empty,eval_add,eval_C,eval_mul,eval_ofNat] using rest
    have bound := first.both h
    simp only [Sized,join,allCost,empty,eval_add,eval_C,eval_mul,eval_ofNat] at bound
    rw [every,List.length_cons,Nat.succ_mul]
    omega

theorem any (count : l.length ≤ N.eval k) (small : ∀ x ∈ l, Sized k P (f x)) :
    Sized k (someCost N P) (someOf f l) :=
  (all (f := fun x => (f x).neg) count (fun x hx => (small x hx).neg)).neg

theorem univ [Fintype α] (small : ∀ x, Sized k P (f x)) :
    Sized k (allCost (C (Fintype.card α)) P) (each f) :=
  all (by simp) (fun x _ => small x)

def signCost (D H : ℕ[X]) :=
  let n := (D+1)^63
  4 + (n+1+n*(63*(D+1)+(2*(H*n)+4)))

theorem sign {p : Poly} {D H : ℕ[X]} (s : Short (D.eval k) (H.eval k) p) :
    Sized k (signCost D H) (ge p) := by
  have count : p.support.card ≤ (D.eval k+1)^63 := by
    simpa [Fintype.card_congr indices] using s.count
  simp only [Sized,signCost,eval_add,eval_mul,eval_pow,eval_one,eval_ofNat]
  exact atom_size s count

def boxCost (D H R : ℕ[X]) :=
  join (signCost D (R+H+1)) (signCost D (H+R+1))

theorem box {p : Poly} {r : ℚ} {D H R : ℕ[X]}
    (s : Short (D.eval k) (H.eval k) p) (t : Bits (R.eval k) r) :
    Sized k (boxCost D H R) (within p r) := by
  apply both <;> apply sign <;> simp only [eval_add,eval_one]
  · exact (Short.const t).sub s
  · exact s.add (Short.const t)

def deg : ℕ[X] := 42*X
def height : ℕ[X] := X*(X+1)
def rowCost := allCost X (signCost deg height)
def tableCost := someCost X rowCost

private theorem paired {p : SignPoly} (le : polyWire.len p ≤ k) (u v : Slot) :
    Short (deg.eval k) (height.eval k) (pair u v p) := by
  simpa only [deg,height,eval_mul,eval_add,eval_one,eval_X,eval_ofNat] using pair_short le u v

theorem row {r : List SignPoly} (le : polyWire.list.len r ≤ k) (u v : Slot) :
    Sized k rowCost (every (fun p => ge (pair u v p)) r) := by
  have h := unpack le
  exact all (N := X) (by simpa using h.1) fun p hp => sign (paired (h.2 p hp) u v)

theorem form {r : EndpointRelation.Form} (le : formWire.len r ≤ k) (u v : Slot) :
    Sized k tableCost (table u v r) := by
  have h := unpack (w := polyWire.list) le
  exact any (N := X) (by simpa using h.1) fun _ hx => row (h.2 _ hx) u v

def questionCost :=
  join (join (tableCost+4) (tableCost+4) + 4)
    (join rowCost (someCost X (boxCost deg height 2 + 4)))

theorem discovery (r : Request.Packet) (le : Request.wire.len r ≤ k) :
    Sized k questionCost (question r) := by
  simp only [Request.wire,Request.originWire,Wire.pair_len] at le
  have x := form (k := k) (r := r.1.1) (by omega) 1 1
  have y := form (k := k) (r := r.1.2) (by omega) 0 1
  have z := row (k := k) (r := r.2.1) (by omega) 1 1
  have h := unpack (w := polyWire) (xs := r.2.2) (k := k) (by omega)
  apply (x.neg.both y.neg).neg.both
  apply z.both
  apply any (by simpa using h.1)
  intro p hp
  apply neg
  apply box (paired (h.2 p hp) 1 1)
  rw [eval_ofNat]
  exact ⟨by decide,by decide⟩

end Sized
end ThreeBody.EndpointDiscovery.Signs
