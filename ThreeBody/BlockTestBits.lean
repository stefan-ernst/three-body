module
public import ThreeBody.BlockArrayBits
public import ThreeBody.BlockCheckWidth
import Mathlib.Tactic.GCongr

/-! TB-70. Heights at the six sites of `Arrays.passes`. In particular
bound the comparison after collecting, masking, taking the tensor square
and contracting, even for incorrect guesses of all the budgets. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Heights
open BlockArc BlockCheck BlockTrain BlockColumns Fold
variable {n h k W : ℕ} {p q : Poly n}

def PolyOK (h : ℕ) (p : Poly n) :=
  ∀ a ∈ p, a.1.1+a.1.2.1 ≤ h ∧ (∀ i, a.1.2.2 i ≤ h) ∧ Entries a.2 h

namespace PolyOK
theorem mono (e : PolyOK h p) (le : h ≤ k) : PolyOK k p :=
  fun a ha => ⟨(e a ha).1.trans le,fun i => ((e a ha).2.1 i).trans le,(e a ha).2.2.mono le⟩
theorem line {l : Line n} (e : LineOK h l) : PolyOK h (BlockColumns.line l) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact ⟨by simpa using (e _ ht).1,fun _ => Nat.zero_le _,(e _ ht).2.map _⟩
theorem pair {l : Pair n} (e : PairOK h l) : PolyOK h (BlockColumns.pair l) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact ⟨(e _ ht).1,fun _ => Nat.zero_le _,(e _ ht).2.map _⟩
theorem const {x : ℚ} (e : Bits h x) : PolyOK h (Poly.const (n := n) x) := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _,Entries.single e⟩
theorem var (i : Coord) : PolyOK 1 (Poly.varX (n := n) i) := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  refine ⟨Nat.zero_le _,fun j => ?_,Entries.single (Bits.one _)⟩
  simp [Pi.single_apply]
  split <;> decide
theorem plus (e : PolyOK h p) (f : PolyOK h q) : PolyOK h (p ++ q) :=
  fun a ha => (List.mem_append.mp ha).elim (e a) (f a)
theorem mul (e : PolyOK h p) (f : PolyOK k q) : PolyOK (h+k) (Poly.mul p q) := by
  intro a ha
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  refine ⟨?_,fun i => Nat.add_le_add ((e _ hb).2.1 i) ((f _ hc).2.1 i),
    (e _ hb).2.2.times (f _ hc).2.2⟩
  simp only [Prod.fst_add,Prod.snd_add]
  rw [add_add_add_comm]
  exact Nat.add_le_add (e _ hb).1 (f _ hc).1
theorem scale {x : ℚ} (e : PolyOK h p) (hx : Bits k x) : PolyOK (k+h) (Poly.scale x p) :=
  (const hx).mul e
theorem sub (e : PolyOK h p) (f : PolyOK h q) : PolyOK h (Poly.sub p q) :=
  e.plus ((f.scale (Bits.one 0).neg).mono (by omega))
theorem deriv (e : PolyOK h p) : PolyOK (h+h) (Poly.derivV p) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  obtain ⟨d,b,r⟩ := e t (List.mem_filter.mp ht).1
  exact ⟨show t.1.1+(t.1.2.1-1) ≤ h+h by omega,
    fun i => (b i).trans (Nat.le_add_right ..),
    (Entries.single (Bits.nat ((show t.1.2.1 ≤ h by omega).trans Nat.lt_two_pow_self.le))).times r⟩
theorem diag (e : PolyOK h p) : PolyOK h (Poly.diag p) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact ⟨by simpa using (e _ ht).1,(e _ ht).2.1,(e _ ht).2.2.map _⟩
theorem boundary (e : PolyOK h p) (old : Bool) : PolyOK h (Poly.boundary p old) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  have b : Bits 0 ((if old then 1 else 0 : ℚ)^t.1.2.1) := by
    have a : Bits 0 (if old then 1 else 0 : ℚ) := by
      split
      · exact Bits.one _
      · exact Bits.zero _
    simpa using a.pow t.1.2.1
  exact ⟨(Nat.add_le_add_left (Nat.zero_le _) _).trans (e _ ht).1,(e _ ht).2.1,
    ((Entries.single b).times ((e _ ht).2.2.map _)).mono (by omega)⟩
theorem three {f : Body → Poly n} (e : ∀ i, PolyOK h (f i)) : PolyOK h (sum3 f) :=
  ((e 0).plus (e 1)).plus (e 2)
theorem coords {f : Coord → Poly n} (e : ∀ i, PolyOK h (f i)) : PolyOK h (sumZ f) :=
  ((three fun _ => three fun _ => e _).plus (three fun _ => three fun _ => e _)).plus
    (three fun _ => e _)
theorem field {m : Body → ℚ} {z : Coord → Poly n} (hm : ∀ i, Bits h (m i))
    (e : ∀ i, PolyOK h (z i)) (l : Coord) : PolyOK (5*h) (rhs m z l) := by
  have c (i) := ((e i).mul (e i)).mul (e i)
  rcases l with (⟨i,j⟩|⟨i,j⟩)|r
  · exact (e _).mono (by omega)
  · rw [rhs]
    refine three fun b => ?_
    split
    · exact const (Bits.zero _)
    · exact ((((e _).sub (e _)).scale (hm b)).mul (c _)).mono (by omega)
  · rw [rhs]
    exact (((c _).scale (Bits.one 0).neg).mul
      (three fun _ => ((e _).sub (e _)).mul ((e _).sub (e _)))).mono (by omega)

theorem coeff (e : PolyOK h p) (d : Power) : Entries (Poly.coeff d p) h := by
  induction p with
  | nil => exact Entries.single (Bits.zero _)
  | cons t p ih =>
    have tail := ih fun b hb => e b (List.mem_cons_of_mem _ hb)
    rw [Poly.coeff]
    split
    · exact (e t (by simp)).2.2.plus tail
    · exact tail
end PolyOK

theorem bound_mono {w v : ℕ} (le : w ≤ v) : bound n w h ≤ bound n v h := by
  unfold bound cost count
  gcongr

def testSize (n h W : ℕ) := W*2+bound n ((4*(W+1))^2) (h+h)
def Test (mask : Net n) (p : Poly n) (h W : ℕ) :=
  PolyOK h p ∧ Size.Fits mask p W ∧ ∀ e,
    Bits (testSize n h W) (((Poly.keys p).card:ℚ)^2 * (mask.times (Poly.coeff e p)).energy)

theorem test {mask : Net n} (a : Entries mask 0) (e : PolyOK h p)
    (s : Size.Fits mask p W) : Test mask p h W := by
  refine ⟨e,s,fun d => ?_⟩
  have m := (a.times (e.coeff d)).mono (show 0+h ≤ h by omega)
  have le := s.2.2 d
  dsimp only at le
  rw [Size.prod] at le
  exact ((Bits.nat (s.2.1.trans Nat.lt_two_pow_self.le)).pow 2).mul
    (m.energy.mono (bound_mono le))

theorem ordered : Entries (order (n := n)) 0 := by
  refine Entries.machine (fun t i j => ?_) _
  unfold leStep
  split_ifs <;> first | exact Bits.one _ | exact Bits.zero _

def seam (p : Poly n) := Poly.sub (Poly.boundary p true) (Poly.boundary p false)
theorem joined (e : PolyOK h p) (s : Size.Fits neighbor (seam p) W) :
    Test neighbor (seam p) h W :=
  test (ordered.times Entries.next) ((e.boundary true).sub (e.boundary false)) s

structure Tests (a : Candidate) (q : Query) (h W : ℕ) : Prop where
  stateJoin : ∀ i, Test neighbor (seam (line (a.cores.Y i))) h (W+W)
  kernelJoin : ∀ i j, Test neighbor (seam (pair (a.cores.K i j))) h
    (Size.kernelSize W+Size.kernelSize W)
  state : ∀ i, Test order (a.cores.defect q.m q.σ a.rate a.r i) (5*h) (Size.defectSize W)
  kernel : ∀ i j, Test order (pair (a.cores.K i j)) h (Size.kernelSize W)
  backward : ∀ i j, Test order (a.cores.backward a.rate i j) (3*h) (Size.backwardSize W)
  diagonal : ∀ i j, Test order (a.cores.diagonal i j) h (2+Size.kernelSize W)

theorem sites {a : Candidate} {q : Query} (s : Size.Sites a q W)
    (hm : ∀ i, Bits h (q.m i)) (ha : Bits h a.rate) (hr : Bits (h-1) a.r) (hp : 1 ≤ h)
    (y : ∀ i, LineOK h (a.cores.Y i)) (A : ∀ i j, LineOK h (a.cores.A i j))
    (K : ∀ i j, PairOK h (a.cores.K i j)) : Tests a q h W := by
  have z (i) := PolyOK.line (y i)
  have f (i j) := PolyOK.line (A i j)
  have g (i j) := PolyOK.pair (K i j)
  have err (i : Coord) : PolyOK h (Poly.scale a.r (Poly.varX (n := a.n) i)) :=
    ((PolyOK.var i).scale hr).mono (by omega)
  refine ⟨fun i => joined (z i) (s.stateJoin i),fun i j => joined (g i j) (s.kernelJoin i j),
    fun i => test ordered ?_ (s.state i),fun i j => test ordered (g i j) (s.kernel i j),
    fun i j => test ordered ?_ (s.backward i j),fun i j => test ordered ?_ (s.diagonal i j)⟩
  · have trial (b) : PolyOK h (a.cores.trial a.r b) := (z b).plus (err b)
    exact ((((PolyOK.field hm trial i).scale (InputBits.sign _)).mono (by omega)).sub
      (((z i).deriv.scale ha).mono (by omega))).sub
      (PolyOK.coords fun b => ((f i b).mul (err b)).mono (by omega))
  · exact (((g i j).deriv.scale ha).mono (by omega)).plus
      (PolyOK.coords fun b => ((g i b).mul (f b j)).mono (by omega))
  · refine (PolyOK.const ?_).sub (g i j).diag
    split
    · exact Bits.one _
    · exact Bits.zero _

def budget (c : Setup) (h k : ℕ) := 58*size c h+6*size c h+2+h+c.depth+k*4+1

theorem verifier (c : Setup) {q : Query} (m : InputBits q h) (k : ℕ) :
    Tests (c.candidate q k) q (budget c h k) (Size.base c) := by
  obtain ⟨y,A,K⟩ := arrays (c := c) m
  refine sites (Size.verifier c q k) (fun i => (m.mass i).mono (by unfold budget; omega))
    ((Bits.two c.depth).mono (by unfold budget; omega)) ?_ (by unfold budget; omega)
    (fun i => (y i).mono (by unfold budget; omega))
    (fun i j => (A i j).mono (by unfold budget; omega)) ?_
  · exact ((Bits.one 0).div ((Bits.two k).pow 4)).mono (by unfold budget; omega)
  · intro i j a ha
    have le : 58*size c h ≤ budget c h k := by unfold budget; omega
    exact ⟨(K i j a ha).1.trans le,(K i j a ha).2.mono le⟩

end ThreeBody.BlockLearn.Heights
