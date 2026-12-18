module
public import ThreeBody.BlockTestBits
public import ThreeBody.BlockSchedule

/-! TB-70. Readout on an arbitrary attempted horizon. The signed date
may lie far outside a bad trial's horizon, so the local evaluation point
cannot be assumed to have absolute value at most one. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Heights
open BlockArc BlockCheck BlockTrain BlockColumns
variable {n h k W : ℕ}

def readSize (n h k W : ℕ) := W*(Fold.bound n W h + k*h + 1)

theorem read {p : Line n} (ok : LineOK h p) (le : Size.cost p ≤ W)
    {v : ℚ} (hv : Bits k v) (w : Word n) :
    Bits (readSize n h k W) (Poly.atPoint (line p) w 0 v) := by
  have all : Bits (p.length*(Fold.bound n W h + k*h + 1)) (Poly.atPoint (line p) w 0 v) := by
    induction p with
    | nil => exact Bits.zero _
    | cons a p ih =>
      rw [Size.cons] at le
      obtain ⟨deg,e⟩ := ok a (by simp)
      have rest := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)) (by omega)
      have term := e.map (fun d => (0,d.2.1,0))
      have width : Fintype.card (a.2.net.map (fun d => (0,d.2.1,0))).ι ≤ W :=
        (Fintype.card_fin _).le.trans (by omega)
      have first := ((term.atWord w).mono (bound_mono width)).mul
        ((hv.pow a.1).mono (Nat.mul_le_mul_left k deg))
      simp only [line,List.map_cons,Poly.atPoint,Pi.zero_apply,pow_zero,one_mul,
        Finset.prod_const_one,mul_one,List.length_cons,Nat.succ_mul]
      exact (first.add rest).mono (by omega)
  refine all.mono (Nat.mul_le_mul_right _ (le_trans ?_ le))
  clear all ok le
  induction p with
  | nil => exact le_rfl
  | cons a p ih => rw [List.length_cons,Size.cons]; omega

theorem sample {a : Candidate} {t : ℚ} (ht : Bits k t) (i : Coord)
    (ok : LineOK h (a.cores.Y i)) (le : Size.cost (a.cores.Y i) ≤ W) :
    Bits (readSize a.n h (k+a.d+a.n+1) W) (a.sample t i) := by
  have s : Bits (k+a.d) (t*a.rate) := ht.mul (Bits.two _)
  have j : min ⌊t*a.rate⌋₊ (2^a.n-1) ≤ 2^a.n := (min_le_right _ _).trans (Nat.sub_le ..)
  exact read ok le (s.sub (Bits.nat j)) _

def outputSize (c : Setup) (h : ℕ) :=
  readSize c.n (size c h) (h+c.depth+c.n+1) (Size.base c)

theorem readout (c : Setup) {q : Query} (m : InputBits q h) (k : ℕ) :
    let a := c.candidate q k
    (∀ i, Bits (outputSize c h) (a.sample 0 i)) ∧
    (∀ i, Bits (outputSize c h) (a.sample |q.T| i)) ∧
    (∀ i, Bits (outputSize c h+1+(q.p+4)) (a.answer i)) := by
  have y := (arrays (c := c) m).1
  have a (t : ℚ) (ht : Bits h t) (i : Coord) :
      Bits (outputSize c h) ((c.candidate q k).sample t i) :=
    sample (a := c.candidate q k) ht i (y i) (Size.states (c.batch q) i)
  exact ⟨a _ (Bits.zero _),a _ m.date.absolute,fun i => (a _ m.date.absolute (.inl i)).chopped _⟩

/-- Uniform over rejected as well as accepted trials, without a flow or
accuracy assumption. The height formulas are polynomial in the nine
decoded parameters, input heights, and requested precision. -/
theorem trial {q : Query} (m : InputBits q h) (j : ℕ) :
    let (c,k) := Search.decode j
    Search.Within c k j ∧ Tests (Search.trial q j) q (budget c h k) (Size.base c) ∧
    ∀ i, Bits (outputSize c h+1+(q.p+4)) ((Search.trial q j).answer i) :=
  ⟨Search.bounded _,verifier _ m _,(readout _ m _).2.2⟩

end ThreeBody.BlockLearn.Heights
