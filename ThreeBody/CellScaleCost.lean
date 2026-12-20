module
public import ThreeBody.CellScaleGate
public import ThreeBody.PredictionCost
import Mathlib.Tactic.Positivity

/-! TB-156. Dense wires for a whole-cell record. Compose a single
trial body (including rejection) and a separate exact readout body.
The bodies themselves are implementation obligations. -/
@[expose] public section
namespace ThreeBody.BoxCheck.Build
open PredictionTarget BlockLearn Binary Binary.Wire Polynomial Turing

def request : Wire (BoxCheck.Cell × ℕ) :=
  (rat.pair ((rat.table 12).pair (unary.pair (unary.pair unary)))).via
    (fun (q,b) => (q.μ,q.corner,q.B,q.p,b))
    (fun (μ,y,B,p,b) => (⟨μ,y,B,p⟩,b)) (fun _ => rfl)

def columns (n : ℕ) : Wire (Data n) :=
  let key := unary.table 12
  let y := (key.pair (Binary.line n)).list.indexed number
  let k := ((key.pair (Binary.kernel n)).list.indexed number).indexed number
  (y.pair ((y.indexed number).pair k)).via
    (fun a => (a.Y,a.A,a.K)) (fun (z,A,K) => ⟨z,A,K⟩) (fun _ => rfl)

def record : Wire Certificate :=
  let rest := rat.pair (rat.pair (rat.pair (rat.pair (rat.pair rat))))
  (unary.dependent (β := fun n => ℕ × Data n × Data n × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ)
    (fun n => unary.pair ((columns n).pair ((columns n).pair rest)))).via
    (fun c => ⟨c.n,c.d,c.data false,c.data true,c.r,c.δ,c.M,c.ε,c.defect,c.floor⟩)
    (fun ⟨n,d,f,g,r,δ,M,ε,B,s⟩ => ⟨n,d,fun rev => if rev then g else f,r,δ,M,ε,B,s⟩)
    (by
      rintro ⟨n,d,data,r,δ,M,ε,B,s⟩
      exact congrArg (fun f => Certificate.mk n d f r δ M ε B s)
        (show (fun rev => if rev then data true else data false) = data by
          funext rev; cases rev <;> rfl))

def address := (rat.table 12).pair rat
def result := rat.indexed physicalIndex

/-- No grid, analytic or training hypothesis is available to either
body. On rejection `Engine` increments the unary counter. -/
structure Bodies where
  train : Engine
  reader : Engine
  P : ℕ[X]
  D : ℕ[X]
  attempt : ∀ q b j,
    let c := trial q j
    let s := request.put (q,b)
    let cost := P.eval (s.length+j)
    record.len c ≤ cost ∧
    train.Steps (train.frame s j (some train.start))
      (if checkAt q c (window b q.B) then haltList train.machine (record.put c)
       else train.frame s j none) cost
  read : ∀ c z T,
    let s := (record.pair address).put (c,z,T)
    let v := result.put (readout c z T)
    ∃ t, Nonempty (TM2OutputsInTime reader.machine s (some v) t) ∧
      t + v.length ≤ D.eval s.length

noncomputable section
variable (A : Bodies) {q : BoxCheck.Cell} {b j : ℕ}

def Charged (q : BoxCheck.Cell) (b j : ℕ) (P D : ℕ[X]) :=
  let c := trial q j
  let s := request.put (q,b)
  let N := q.B+q.p+1
  (∃ t, Nonempty (TM2OutputsInTime A.train.machine s (some (record.put c)) t) ∧
    t + s.length + (∑ i ∈ Finset.range (j+1), record.len (trial q i)) ≤ P.eval N) ∧
  ∀ z T, let u := (record.pair address).put (c,z,T)
         let v := result.put (readout c z T)
         ∃ t, Nonempty (TM2OutputsInTime A.reader.machine u (some v) t) ∧
           t + v.length + u.length ≤ D.eval (N + address.len (z,T))

def trials : ℕ[X] := (((X+15)^2)^4+((X+15)^2)^9+1)^16

theorem compose (μ : ℚ) (a : Anchor) (b : ℕ) :
    ∃ P D : ℕ[X], ∀ B (i : Address B) p, let q : BoxCheck.Cell := ⟨μ,point a B i,B,p⟩
      ∀ j < limit q, (∀ u < j, checkAt q (trial q u) (window b B) = false) →
      checkAt q (trial q j) (window b B) = true → Charged A q b j P D := by
  obtain ⟨h,fix⟩ := fixed μ a
  let W : ℕ[X] := C (4*h+7) + 12*(4*(C h+X)+7) + X + C (b+2)
  let M := A.P.comp (W+trials)
  refine ⟨M + trials*(1+M) + W + trials*M,A.D.comp (M+X)+(M+X),?_⟩
  intro B i p q j hj before pass
  let N := B+p+1
  let s := request.put (q,b)
  have wire : s.length ≤ W.eval N := by
    obtain ⟨inside,grid⟩ := (mem_mesh a B (point a B i)).mp
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have corners := tab_bound (fun k => rat_bound (fix.relative_bits inside grid k))
    change request.len (q,b) ≤ _
    simp only [request,q,via_len,pair_len,unary_len,W,eval_add,eval_C,eval_mul,
      eval_ofNat,eval_X,N]
    have := rat_bound fix.scale
    omega
  have steps : j+1 ≤ trials.eval N := by
    simpa only [trials,eval_pow,eval_add,eval_ofNat,eval_one,eval_X,N,
      limit,order,q,show B+p+1+15 = B+p+16 by omega] using Nat.succ_le_of_lt hj
  have price (u) (hu : u ≤ j) : A.P.eval (s.length+u) ≤ M.eval N := by
    rw [show M = _ from rfl,eval_comp,eval_add]
    exact Engine.monotone _ (Nat.add_le_add wire (by omega))
  have size (u) (hu : u ≤ j) : record.len (trial q u) ≤ M.eval N :=
    (A.attempt q b u).1.trans (price u hu)
  constructor
  · have run := A.train.execute s (record.put (trial q j)) j (M.eval N)
    have cost := Finset.sum_le_card_nsmul (Finset.range (j+1))
      (fun u => record.len (trial q u)) (M.eval N)
      (fun u hu => size u (Nat.le_of_lt_succ (Finset.mem_range.mp hu)))
    rw [Finset.card_range,smul_eq_mul] at cost
    refine ⟨_,run ?_ ?_,?_⟩
    · intro u hu
      have r := (A.attempt q b u).2
      rw [before u hu] at r
      exact r.mono (price u hu.le)
    · have r := (A.attempt q b j).2
      rw [pass] at r
      exact r.mono (price j le_rfl)
    · rw [eval_add,eval_mul,eval_add,eval_add,eval_mul,eval_add,eval_one]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show j ≤ trials.eval N by omega)) _) wire)
        (cost.trans (Nat.mul_le_mul_right _ steps))
  · intro z T u v
    obtain ⟨t,run,cost⟩ := A.read (trial q j) z T
    have len : u.length ≤ (M+X).eval (N+address.len (z,T)) := by
      change (record.pair address).len _ ≤ _
      rw [pair_len,eval_add,eval_X]
      exact Nat.add_le_add ((size j le_rfl).trans (Engine.monotone M (Nat.le_add_right ..)))
        (Nat.le_add_left ..)
    rw [eval_add,eval_comp]
    exact ⟨t,run,Nat.add_le_add (cost.trans (Engine.monotone A.D len)) len⟩

open Filter Spatial Spatial.Clip BlockArc Set in
theorem certified (bounds : Transfer) (μ : ℚ) (mass : 0 < μ) (a : Anchor) (b : ℕ) :
    ∃ P D : ℕ[X], ∀ᶠ B : ℕ in atTop, ∀ i : Address B,
      CellScale.Prepared μ b B (embed (point a B i)) → ∀ p,
      let q : BoxCheck.Cell := ⟨μ,point a B i,B,p⟩
      let H : ℚ := window b B
      ∃ j < limit q, let c := trial q j
        construct q b = some c ∧ (∀ u < j, checkAt q (trial q u) H = false) ∧
        checkAt q c H = true ∧ Charged A q b j P D ∧
        ∀ z, ‖z‖ ≤ 1 →
          let x₀ := input q z
          ∃ x v, Solves x₀.m (Icc (-(H:ℝ)) H) x v ∧ x 0 = x₀.p ∧ v 0 = x₀.v ∧
            ∀ t ∈ Icc (-(H:ℝ)) H, ‖physical (x t) (v t)‖ ≤ cap b ∧
              (∀ l r, l ≠ r → 1/cap b ≤ separation (x t l) (x t r)) ∧
              distance (x t) (v t) (answer c z t) ≤ 1/2^p := by
  obtain ⟨P,D,cost⟩ := compose A μ a b
  refine ⟨P,D,?_⟩
  filter_upwards [eventually_ge_atTop b,bounds μ mass b] with B large est
  intro i ready p q H
  obtain ⟨j,hj,common⟩ := schedule (q := q) ready large
  have pass := accepted mass common (est _ p j common)
  obtain ⟨r,hr,out,skip,ok⟩ := first pass (limit q) 0 (Nat.zero_le _) (by omega)
  have earlier := fun u => skip u (Nat.zero_le _)
  refine ⟨r,hr.trans_lt hj,out,earlier,ok,cost B i p r (hr.trans_lt hj) earlier ok,?_⟩
  intro z hz x₀
  obtain ⟨x,v,sol,hx,hv,stay⟩ := ordinary (q := q) mass ready z hz
  refine ⟨x,v,sol,hx,hv,fun t ht => ⟨(stay t ht).1,(stay t ht).2,?_⟩⟩
  obtain ⟨_,_,_,uniq,err⟩ := approximate_at ok hz t (abs_le.mpr ht)
    (out := answer (trial q r) z t) (fun _ => by rw [sub_self,abs_zero]; positivity)
  have pos : 0 ≤ (H:ℝ) := by unfold H window; positivity
  have sub : uIcc 0 t ⊆ Icc (-(H:ℝ)) H :=
    Icc_subset_Icc (le_min (neg_nonpos.mpr pos) ht.1) (max_le pos ht.2)
  obtain ⟨ex,ev⟩ := uniq x v (restrict_motion sol hx hv sub) t right_mem_uIcc
  rwa [ex,ev] at err

end
end ThreeBody.BoxCheck.Build
