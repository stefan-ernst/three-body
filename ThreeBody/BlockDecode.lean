module
public import ThreeBody.BlockLoop

/-! TB-70. Decode the actual nine budgets on the bit stacks.
Only the scheduler index and the small budgets use unary arithmetic. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire

namespace Fast
variable {α β γ δ : Type} {w : Wire α} {v : Wire β} {y : Wire γ} {z : Wire δ}
  {f : α → γ} {g : β → δ}

theorem parallel (h : Fast w y f) (k : Fast v z g) (s : Scan w) :
    Fast (w.pair v) (y.pair z) (fun x => (f x.1,g x.2)) :=
  (h.left z).comp (k.right s)

theorem lt {m n : α → ℕ} (s : Scan w) (h : Fast w unary m) (k : Fast w unary n) :
    Fast w bit (fun x => decide (m x < n x)) :=
  (positive.comp (sub.comp (h.pair k s))).congr fun x => by simp

theorem recode {j : α → δ} (h : Fast w y f) (e : ∀ x, y.put (f x) = z.put (j x)) :
    Fast w z j := by
  obtain ⟨a,p,r⟩ := h
  refine ⟨a,p,fun x => ?_⟩
  rw [len,← e]
  exact r x

end Fast

namespace Budget

def step (p : ℕ × ℕ) :=
  let (x,y) := p
  if x < y then
    if x+1 < y then (x+1,y) else (y,0)
  else if y < x then (x,y+1) else (0,x+1)

theorem increment (x y : ℕ) :
    Nat.pair (step (x,y)).1 (step (x,y)).2 = Nat.pair x y + 1 := by
  unfold step
  dsimp only
  split_ifs with h k l
  · simp [Nat.pair,h,k,add_assoc]
  · have e : y = x+1 := by omega
    subst y
    simp [Nat.pair,add_assoc]
  · simp [Nat.pair,h,show ¬x < y+1 by omega,add_assoc]
  · have e : y = x := by omega
    subst y
    simp [Nat.pair]
    ring

theorem advance (i : ℕ) : step i.unpair = (i+1).unpair := by
  have e := increment i.unpair.1 i.unpair.2
  rw [Nat.pair_unpair] at e
  rw [← e,Nat.unpair_pair]

def two := unary.pair unary
def four := two.pair two
def eight := four.pair four

theorem step_fast : Fast two two step := by
  have s := Scan.unary.pair Scan.unary
  have x := Fast.fst Scan.unary Scan.unary
  have y := Fast.snd Scan.unary unary
  have z := Fast.const s unary 0
  have X := Fast.succ.comp x
  have Y := Fast.succ.comp y
  have a := Fast.ite s (Fast.lt s X y) (X.pair y s) (y.pair z s)
  have b := Fast.ite s (Fast.lt s y x) (x.pair Y s) (z.pair X s)
  exact (Fast.ite s (Fast.lt s x y) a b).congr fun ⟨x,y⟩ => by simp [step]

theorem unpair : Fast unary two Nat.unpair := by
  have init := (Fast.identity unary).pair (Fast.const Scan.unary two (Nat.unpair 0)) Scan.unary
  refine Fast.iterate (N := fun n => n) (fun _ i => Nat.unpair i)
    init step_fast (fun _ i _ => advance i) (2*Polynomial.X) ?_
  intro x i h
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,two,pair_len,
    unary_len,unary_len,unary_len]
  have := Nat.unpair_left_le i
  have := Nat.unpair_right_le i
  omega

def setup : Wire Setup := eight.via
  (fun c => (((c.n,c.u),(c.depth,c.box)),((c.d,c.A),(c.l,c.B))))
  (fun (((n,u),(depth,box)),((d,A),(l,B))) => ⟨n,u,depth,box,d,A,l,B⟩) (fun _ => rfl)

theorem setup_scan : Scan setup := by
  have s := Scan.unary.pair Scan.unary
  exact ((s.pair s).pair (s.pair s)).via _ _ _

theorem decode : Fast unary (setup.pair unary) Search.decode := by
  have h := (unpair.parallel unpair Scan.unary).comp unpair
  have k := (h.parallel h Scan.unary).comp unpair
  refine ((k.left unary).comp unpair).recode ?_
  intro i
  simp only [Search.decode,setup,eight,four,two,via,Wire.pair]

theorem input : Fast (unary.pair query) ((setup.pair unary).pair query)
    (fun p => (Search.decode p.1,p.2)) := decode.left query

end Budget
end ThreeBody.BlockLearn.Binary
