module
public import ThreeBody.BlockCofactor
import Mathlib.Tactic.Ring

/-! TB-70. Build all three arrays of the undamped test from one batch.
Repair the two one-time factors *before* applying the cofactor formula. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockCheck BlockColumns BlockTrain

namespace Flat
variable {n : ℕ}

def basis (b i : Coord) : Line n := fixed (if i = b then 1 else 0)
def diff (z : State n) (i j k : Body) := minus (pos z j k) (pos z i k)
def speed (z : State n) (i j k : Body) := minus (vel z j k) (vel z i k)
def dcube (p q : Line n) := factor 3 (times (times p p) q)

/-- Exact polynomial directional derivative in direction `d`. -/
def linear (m : Body → ℚ) (z d : State n) : State n
  | .inl (.inl (i,k)) => vel d i k
  | .inl (.inr (i,k)) => sumFin fun j => if i = j then [] else
    let e : Coord := .inr (edgeId i j)
    factor (m j) (times (diff d i j k) (triple (z e)) ++
      times (diff z i j k) (dcube (z e) (d e)))
  | .inr e =>
    let i := left e
    let j := right e
    factor (-1) (times (dcube (z (.inr e)) (d (.inr e)))
      (sumFin fun k => times (diff z i j k) (speed z i j k)) ++
      times (triple (z (.inr e))) (sumFin fun k =>
        times (diff d i j k) (speed z i j k) ++ times (diff z i j k) (speed d i j k)))

def jacobian (q : Query) (z : State n) : Rows n :=
  fun i j => factor q.σ (linear q.m z (basis j) i)

def directional {R : Type} [CommRing R] (m : Body → R) (z d : Coord → R) : Coord → R
  | .inl (.inl (i,k)) => vel d i k
  | .inl (.inr (i,k)) => ∑ j, if i = j then 0 else
    let e : Coord := .inr (edgeId i j)
    m j * ((pos d j k - pos d i k) * z e ^ 3 +
      (pos z j k - pos z i k) * (3 * (z e * z e * d e)))
  | .inr e =>
    let i := left e
    let j := right e
    Neg.neg (3 * (z (.inr e) * z (.inr e) * d (.inr e)) *
      (∑ k, (pos z j k - pos z i k) * (vel z j k - vel z i k)) +
      z (.inr e)^3 * ∑ k, ((pos d j k - pos d i k) * (vel z j k - vel z i k) +
        (pos z j k - pos z i k) * (vel d j k - vel d i k)))

theorem Subst.linear_eq {R : Type} [CommRing R] {f : Line n → R} {ρ : ℚ →+* R}
    (h : Subst f ρ) (m : Body → ℚ) (z d : State n) (i : Coord) :
    f (linear m z d i) = directional (ρ ∘ m) (f ∘ z) (f ∘ d) i := by
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e
  · rfl
  · rw [linear,directional,h.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp [h.nil,h.scalar,h.mul,h.plus,h.sub,diff,dcube,triple,pos,pow_succ,map_ofNat]
  · simp [linear,directional,h.scalar,h.mul,h.plus,h.sub,h.sum,diff,speed,
      dcube,triple,pos,vel,pow_succ,map_ofNat]

theorem Subst.jacobian_eq {R : Type} [CommRing R] {f : Line n → R} {ρ : ℚ →+* R}
    (h : Subst f ρ) (q : Query) (z : State n) (i j : Coord) :
    f (jacobian q z i j) =
      ρ q.σ * directional (ρ ∘ q.m) (f ∘ z) (Pi.single j 1) i := by
  have eq : f ∘ basis (n := n) j = Pi.single j 1 := by
    funext b
    by_cases e : b = j <;> simp [basis,e,h.unit]
  rw [jacobian,h.scalar,h.linear_eq,eq]

def series {d : ℕ} (s : Fin d → Column n) : Line n :=
  List.ofFn fun k => (k.val,s k)

theorem eval_series {d : ℕ} (s : Fin d → Column n) (i : ℕ) (t : ℚ) :
    eval i t (series s) = ∑ k, val (s k) 0 i * t^k.val := by
  have gen (l : Line n) : eval i t l =
      (l.map fun a => val a.2 0 i * t^a.1).sum := by
    induction l <;> simp_all [eval]
  rw [gen,series,List.map_ofFn,List.sum_ofFn]
  rfl

theorem at_point (p : Line n) (j : ℕ) (t : ℚ) :
    Poly.atPoint (line p) (word n 0 j 0) 0 t = eval j t p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [line,List.map_cons,Poly.atPoint,← line,ih,eval,Net.atWord_eq,Net.read_map]
    have eq : (fun d : Digit => (0,d.2.1,0)) ∘ word n 0 j 0 = word n 0 j 0 := by
      funext k; simp [word,zero_bit]
    simp [eq,val]

end Flat

namespace Setup
open Flat
variable {c : Setup}

def Batch.slopeColumn (a : c.Batch) (o : c.Output) (j : Coord) :=
  scale c.increment⁻¹ (add (column o (a.shifted j)) (scale (-1) (column o a.center)))

theorem slope_eq (q : Query) (o : c.Output) (j : Coord) (i : ℕ) :
    val ((c.batch q).slopeColumn o j) 0 i =
      (c.batch q).slope (address c.n i,some o.1,o.2) j := by
  rw [Batch.slopeColumn,val_scale,val_add,val_scale,Batch.slope]
  simp only [batch,val,compiled]
  ring

theorem tangent_column {F : c.Data} {q : Query} (h : F.Bounds q) (hu : 0 < c.u)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) {V : c.Key → Coord → ℝ → ℝ}
    (hv : F.Variation V) (o : c.Output) (j : Coord) (i : ℕ) :
    |(val ((c.batch q).slopeColumn o j) 0 i:ℝ) - V (address c.n i,some o.1,o.2) j 0| ≤
      4 * ulp (10*c.u) / c.stepSize + F.J * c.stepSize := by
  rw [slope_eq]
  exact Data.tangent h hu apart hv _ _

def Batch.states (a : c.Batch) : State c.n :=
  fun i => repair (series fun k => column (k,i) a.center)

def Batch.tangents (a : c.Batch) : Rows c.n :=
  fun i j => repair (series fun k => a.slopeColumn (k,i) j)

def arrays (c : Setup) (q : Query) : Arrays c.n :=
  let a := c.batch q
  let z := a.states
  let u := a.tangents
  ⟨z,jacobian q z,kernel u (inverse (launch q c.D) z u)⟩

theorem matched (c : Setup) (q : Query) :
    (∀ i, Match (line ((c.arrays q).Y i))) ∧
    (∀ i j, Match (pair ((c.arrays q).K i j))) := by
  simp only [arrays]
  have hz (i) : Joined ((c.batch q).states i) := joined _
  have hu (i j) : Joined ((c.batch q).tangents i j) := joined _
  exact ⟨fun i => line_match (hz i),kernel_match _ _ (joined_inverse _ hz hu)⟩

theorem launch_value {F : c.Data} {q : Query} (h : F.Bounds q) (hu : 0 < c.u)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) (i : Coord) :
    |(eval 0 0 ((c.arrays q).Y i):ℝ) - graph q.input.p q.input.v i| ≤ 2 * ulp (10*c.u) := by
  have ht : F.tube 0 (F.mesh 0) := by
    rw [Data.tube,sub_self,norm_zero]; exact (ulp_pos _).le
  obtain ⟨z,ez,eq⟩ := h.cell 0 (by positivity) _ ht
  have start := (eq 0 i).symm.trans (ez.start i)
  have bd := state_column h hu apart (0,i) 0 (by positivity)
  change |(eval 0 0 (repair (series fun k => column (k,i) (c.batch q).center)):ℝ) - _| ≤ _
  rw [Flat.initial,eval_series,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,zero_pow (Nat.succ_ne_zero _),
    mul_zero,Finset.sum_const_zero,add_zero,← h.initial,← start]
  exact bd

end Setup
end ThreeBody.BlockLearn
