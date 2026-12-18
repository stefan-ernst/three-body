module

public import ThreeBody.EndpointExchange
public import ThreeBody.BlockAccuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-108. R20a §3 recursive labels. Tables persist between siblings;
the result contains an answer and a call count, not a trajectory. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck BlockLearn
open EndpointForms (State)

structure Learner (b n : ℕ) where
  a : ℕ
  bits : ℕ
  index : Answer → Fin n
  features : Answer → Row b
  leaf : Answer → Answer

namespace Learner
variable {b n : ℕ} (p : Learner b n)

abbrev Shelf (b n : ℕ) := Fin n → Table b Answer

def Bank (b n : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => Shelf b n × Bank b n k

def fresh : (k : ℕ) → Bank b n k
  | 0 => ()
  | k+1 => (fun _ => Table.initial p.a 0,fresh k)

def spent : (k : ℕ) → Bank b n k → ℕ
  | 0,_ => 0
  | k+1,(s,r) => (∑ i, (s i).used) + spent k r

def row (x : Answer) := unitRow (p.features x)
def blend (t : Table b Answer) (v : Row b) : Answer :=
  fun k => chop p.bits (∑ i, t.solve v i * t.saved i k)

def run : (k : ℕ) → Bank b n k → Answer → (Answer × ℕ) × Bank b n k
  | 0,r,x => ((p.leaf x,1),r)
  | k+1,(s,r),x =>
    let i := p.index x
    let t := s i
    let v := p.row x
    match pick (t.solve v) with
    | none => ((p.blend t v,1),s,r)
    | some j =>
      let ((y,l),r₁) := run k r x
      let ((z,u),r₂) := run k r₁ y
      ((z,l+u+1),Function.update s i (t.replace v j z),r₂)

def learn (k : ℕ) (x : Answer) := (p.run k (p.fresh k) x).1

private theorem increment (s : Shelf b n) (i : Fin n) (v : Row b) (j : Fin b) (z : Answer) :
    (∑ l, (Function.update s i ((s i).replace v j z) l).used) = (∑ l, (s l).used)+1 := by
  have eq (l : Fin n) : (Function.update s i ((s i).replace v j z) l).used =
      (s l).used + if l = i then 1 else 0 := by
    by_cases h : l = i <;> simp [h,Table.replace]
  simp [eq,Finset.sum_add_distrib]

theorem accounting (k : ℕ) (r : Bank b n k) (x : Answer) :
    (p.run k r x).1.2 + 2 * spent k r = 1 + 2 * spent k (p.run k r x).2 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    obtain ⟨s,r⟩ := r
    rw [run]
    dsimp only
    cases pivot : pick ((s (p.index x)).solve (p.row x)) with
    | none => rfl
    | some j =>
      have left := ih r x
      have right := ih (p.run k r x).2 (p.run k r x).1.1
      simp only [spent,increment]
      linarith only [left,right]

structure Model (b n : ℕ) where
  m : ℕ
  A : Maps
  W : Carriers
  F : ℕ → Fin n → Physical → Functional b
  E : ℕ → ℝ
  τ : ℝ
  L : ℝ

variable (M : Model b n)

def split (j : ℕ) := (1+M.L)*M.E j

structure Spec : Prop where
  base : ∀ x, EndpointForms.cast x ∈ M.W 0 →
    dist (EndpointForms.cast (p.leaf x)) (M.A 0 (EndpointForms.cast x)) ≤ M.E 0
  nest : ∀ j < M.m, M.W (j+1) ⊆ M.W j
  middle : ∀ j < M.m, ∀ x ∈ M.W (j+1), ∀ y, dist y (M.A j x) ≤ M.E j →
    y ∈ M.W j ∧ dist (M.A j y) (M.A j (M.A j x)) ≤ M.L * M.E j
  flow : ∀ j < M.m, ∀ x ∈ M.W (j+1), M.A (j+1) x = M.A j (M.A j x)
  fit : ∀ j < M.m, ∀ x, EndpointForms.cast x ∈ M.W (j+1) → ∀ k,
    |M.F j (p.index x) k (realRow (p.row x)) - M.A (j+1) (EndpointForms.cast x) k| ≤ M.τ
  dummy : ∀ j < M.m, ∀ i k l,
    |M.F j i k (realRow ((Table.initial p.a (0 : Answer)).rows l))| ≤ split M j + M.τ
  split_le : ∀ j < M.m, split M j ≤ M.E (j+1)
  hit_le : ∀ j < M.m, ulp p.bits + (b * (2 * (split M j + M.τ)) + M.τ) ≤ M.E (j+1)
  pos : ∀ j ≤ M.m, 0 ≤ M.E j

def Stored (j : ℕ) (i : Fin n) (t : Table b Answer) :=
  t.Valid p.a ∧ ∀ k l,
    |(t.saved l k : ℝ) - M.F j i k (realRow (t.rows l))| ≤ split M j + M.τ

def Good : (k : ℕ) → Bank b n k → Prop
  | 0,_ => True
  | k+1,(s,r) => (∀ i, Stored p M k i (s i)) ∧ Good k r

variable {p M}

theorem allowance {k : ℕ} {r : Bank b n k} (ok : p.Good M k r) :
    spent k r ≤ k * (n * (b*b + p.a*b)) := by
  induction k with
  | zero => simp [spent]
  | succ k ih =>
    obtain ⟨s,r⟩ := r
    rw [Good] at ok
    rw [spent,Nat.succ_mul,add_comm]
    refine Nat.add_le_add (ih ok.2) ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => Table.limit (ok.1 i).1

variable (h : p.Spec M)
include h

theorem initial {k : ℕ} (hk : k ≤ M.m) :
    p.Good M k (p.fresh k) ∧ spent k (p.fresh k) = 0 := by
  induction k with
  | zero => exact ⟨True.intro,rfl⟩
  | succ k ih =>
    obtain ⟨prev,empty⟩ := ih (by omega)
    refine ⟨⟨fun i => ⟨Table.start _ _,fun j l => ?_⟩,prev⟩,?_⟩
    · simpa [Table.initial] using h.dummy k hk i j l
    · simp [fresh,spent,Table.initial,empty]

theorem correct {k : ℕ} (hk : k ≤ M.m) (r : Bank b n k) (ok : p.Good M k r)
    (x : Answer) (hx : EndpointForms.cast x ∈ M.W k) :
    p.Good M k (p.run k r x).2 ∧
    dist (EndpointForms.cast (p.run k r x).1.1) (M.A k (EndpointForms.cast x)) ≤ M.E k := by
  induction k generalizing x with
  | zero => exact ⟨ok,h.base x hx⟩
  | succ k ih =>
    obtain ⟨s,r⟩ := r
    rw [Good] at ok
    rw [run]
    dsimp only
    let i := p.index x
    let t := s i
    let v := p.row x
    have stored : p.Stored M k i t := ok.1 i
    cases pivot : pick ((s (p.index x)).solve (p.row x)) with
    | none =>
      refine ⟨ok,(dist_pi_le_iff (h.pos _ hk)).mpr fun u => ?_⟩
      have hit := BitBlocks.predict (fun l => realRow (t.rows l))
        (realRow (t.solve v)) (fun l => (t.saved l u : ℝ)) (M.F k i u)
        (y := M.A (k+1) (EndpointForms.cast x) u) (δ := M.τ) (ε := split M k + M.τ)
        (by
          change |M.F k i u (∑ l, (t.solve v l : ℝ) • realRow (t.rows l)) - _| ≤ _
          rw [BlockLearn.reconstruct stored.1]
          exact h.fit k hk x hx u)
        (stored.2 u) (fun l => by unfold realRow; exact_mod_cast small pivot l)
      rw [Fintype.card_fin] at hit
      rw [Real.dist_eq]
      apply (abs_sub_le _ ((∑ l, t.solve v l * t.saved l u : ℚ) : ℝ) _).trans
      apply le_trans _ (h.hit_le k hk)
      refine add_le_add (chop_error _ _) ?_
      push_cast
      exact hit
    | some j =>
      obtain ⟨left,dy⟩ := ih (by omega) r ok.2 x (h.nest k hk hx)
      let y := (p.run k r x).1.1
      obtain ⟨hy,gain⟩ := h.middle k hk _ hx (EndpointForms.cast y) dy
      obtain ⟨right,dz⟩ := ih (by omega) _ left y hy
      let z := (p.run k (p.run k r x).2 y).1.1
      have close : dist (EndpointForms.cast z) (M.A (k+1) (EndpointForms.cast x)) ≤ split M k := by
        rw [h.flow k hk _ hx]
        apply (dist_triangle _ (M.A k (EndpointForms.cast y)) _).trans
        exact (add_le_add dz gain).trans (by unfold split; linarith)
      refine ⟨⟨?_,right⟩,close.trans (h.split_le k hk)⟩
      intro l
      change p.Stored M k l (Function.update s i (t.replace v j z) l)
      by_cases eq : l = i
      · subst l
        rw [Function.update_self]
        refine ⟨Table.valid_replace _ stored.1 (bounded _) pivot _,?_⟩
        intro u w
        by_cases e : w = j
        · subst w
          simp only [Table.replace,Function.update_self,Matrix.updateRow_self]
          have err := (dist_le_pi_dist _ _ u).trans close
          rw [Real.dist_eq] at err
          apply (abs_sub_le _ (M.A (k+1) (EndpointForms.cast x) u) _).trans
          exact add_le_add err (by rw [abs_sub_comm]; exact h.fit k hk x hx u)
        · simpa only [Table.replace,Function.update_of_ne e,Matrix.updateRow_ne e] using stored.2 u w
      · rw [Function.update_of_ne eq]
        exact ok.1 l

theorem label {k : ℕ} (hk : k ≤ M.m) (x : Answer) (hx : EndpointForms.cast x ∈ M.W k) :
    dist (EndpointForms.cast (p.learn k x).1) (M.A k (EndpointForms.cast x)) ≤ M.E k ∧
    (p.learn k x).2 ≤ 1 + 2 * (k * (n * (b*b + p.a*b))) := by
  obtain ⟨ok,empty⟩ := initial h hk
  obtain ⟨bank,err⟩ := correct h hk _ ok x hx
  have calls := p.accounting k (p.fresh k) x
  rw [empty,mul_zero,add_zero] at calls
  refine ⟨err,?_⟩
  rw [learn,calls]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (allowance bank)) _

end Learner

namespace Recipe
variable {b c n : ℕ}

def trained (a : Recipe b c) (p : Learner b n) : Recipe b c :=
  { a with label := fun j x => (p.learn j x).1 }

/-- One common approximant on exact and rounded starts. Membership
in W is a proof obligation, not a check performed by the learner. -/
def Training (a : Recipe b c) (C : Carriers) (M : Learner.Model b n) :=
  ∀ j ≤ a.m, ∀ D, (EndpointForms.region D ⊆ C j ∨
      (j < a.m ∧ EndpointForms.region D ⊆ C (j+1))) →
    cover (a.maps j D) (EndpointForms.region D) ∧ ∀ u ∈ a.maps j D, ∃ ξ,
      u.Selects (EndpointForms.region D) ξ ∧
      (∀ z, u.near (EndpointForms.region D) ξ z → EndpointForms.cast z ∈ M.W j) ∧
      u.Approx (EndpointForms.region D) (M.A j) ξ M.τ ∧
      b * (3 * (M.E j + M.τ)) + M.τ ≤ a.trial.r 0 / 8

theorem Training.inputs {a : Recipe b c} {p : Learner b n} {M : Learner.Model b n}
    {C : Carriers} (training : a.Training C M) (depth : a.m ≤ M.m) (spec : p.Spec M) :
    (a.trained p).MapInputs C M.A := by
  intro j hj D hd
  obtain ⟨all,each⟩ := training j hj D hd
  refine ⟨all,?_⟩
  intro u hu
  obtain ⟨ξ,sel,near,approx,budget⟩ := each u hu
  have le : j ≤ M.m := Nat.le_trans hj depth
  exact ⟨ξ,M.E j,M.τ,sel,⟨spec.pos j le,fun z hz =>
    (Learner.label spec le z (near z hz)).1,approx⟩,budget⟩

theorem discover {a : Recipe b c} {p : Learner b n} {M : Learner.Model b n}
    {q : Query} {C : Carriers} {root : EndpointForms.Mask}
    (depth : a.m ≤ M.m) (g : Margins q (a.trained p).trial C M.A M.L) (spec : p.Spec M)
    (training : a.Training C M) (guards : a.GuardInputs C M.A)
    (seeded : EndpointForms.region root ⊆ C a.m)
    (initial : EndpointForms.view (EndpointRelation.start q) ∈ EndpointForms.region root) :
    EndpointDomain.Pass q ((a.trained p).trial.build q root) :=
  accepted g (training.inputs depth spec) guards seeded initial

end Recipe
end ThreeBody.EndpointDiscovery
