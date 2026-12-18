module
public import ThreeBody.BlockRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. First-bad-start argument for the actual recursion.
The label interpretation can read any one scalar of an implicit block.
All approximation witnesses and true mesh points are proof data. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockTrain.Net
variable {b : ℕ} {L I : Type}

noncomputable def realRow (x : Row b) : Fin b → ℝ := fun j => x j

theorem reconstruct {a : ℕ} {t : Table b L} (h : t.Valid a) (v : Row b) :
    ∑ j, (t.solve v j : ℝ) • realRow (t.rows j) = realRow v := by
  funext i
  have e := congrFun (Table.exact_solve v h) i
  rw [mix_apply] at e
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,realRow]
  exact_mod_cast e

theorem weight_loss (p : ℕ) (x : Row b) (y : Fin b → ℝ) {M : ℝ}
    (size : ∀ j, |y j| ≤ M) :
    |(∑ j, (chop p (x j) : ℝ) * y j) - ∑ j, (x j:ℝ) * y j| ≤ b * (ulp p * M) := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (g := fun _ => ulp p * M) ?_).trans
  · simp
  intro j _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul (chop_error p _) (size j) (abs_nonneg _) (by unfold ulp; positivity)

noncomputable def hitCost (b bits : ℕ) (τ δ M : ℝ) :=
  ulp bits + b * (ulp bits * M) + (b * (2 * (δ+τ)) + τ)

/-- Scalar semantics of interpolation. Only endpoint scalars need
rounding here; the combination on an array is just a set of edges. -/
def interpolate (bits : ℕ) (scalar : I → Bool) (x : Row b) (s : Fin b → I → ℚ) (u : I) : ℚ :=
  let v := ∑ j, x j * s j u
  if scalar u then chop bits v else v

theorem interpolate_error (bits : ℕ) (scalar : I → Bool) (x : Row b) (s : Fin b → I → ℚ) (u : I) :
    |(interpolate bits scalar x s u:ℝ) - ∑ j, (x j:ℝ) * (s j u:ℝ)| ≤ ulp bits := by
  unfold interpolate
  dsimp only
  split
  · simpa using chop_error bits (∑ j, x j * s j u)
  · simp [ulp]

/-- Local numerical contracts, separately from the recursive control.
`split k` is the error for an actual split, `err k` also allows hits.
The midpoint and join estimates quantify over arbitrary nearby inputs
and arbitrary child values; they have no recursion or dictionary premise. -/
structure Model (p : Plan b L) (I : Type) where
  a : ℕ
  n : ℕ
  mesh : ℕ → Z
  view : L → I → ℝ
  endpoint : Coord → I
  finish : ∀ l j, (p.finish l j : ℝ) = view l (endpoint j)
  dummy : ∀ u, view p.zero u = 0
  rounding : ∀ x s u, |view (p.hit x s) u - ∑ j, (x j:ℝ) * view (s j) u| ≤ ulp p.bits
  ideal : ℕ → Start → I → ℝ
  approx : ℕ → I → ((Fin b → ℝ) →ₗ[ℝ] ℝ)
  τ : ℝ
  M : ℝ
  J : ℝ
  radius : ℕ → ℝ
  err : ℕ → ℝ
  split : ℕ → ℝ

namespace Model
variable {p : Plan b L} (m : Model p I)

def Near (k i : ℕ) (x : Start) :=
  i + 2^k ≤ 2^m.n ∧ ∀ j, |(x j:ℝ) - m.mesh i j| ≤ m.radius k

def Close (k : ℕ) (x : Start) (z : L) (e : ℝ) :=
  ∀ u, |m.view z u - m.ideal k x u| ≤ e

def Good (k i : ℕ) (x : Start) (z : L) := m.Near k i x ∧ m.Close k x z (m.err k)

def Stored (k : ℕ) (t : Table b L) :=
  t.Valid m.a ∧ ∀ j u,
    |m.view (t.saved j) u - m.approx k u (realRow (t.rows j))| ≤ m.split k + m.τ ∧
    |m.view (t.saved j) u| ≤ m.M

structure Local : Prop where
  nonneg : 0 ≤ m.M
  coefficients : ∀ k u j,
    |m.approx (k+1) u (Pi.single j 1)| / 2^m.a ≤ m.split (k+1) + m.τ
  fit : ∀ k i x, m.Near (k+1) i x → ∀ u,
    |m.approx (k+1) u (realRow (p.row x)) - m.ideal (k+1) x u| ≤ m.τ
  size : ∀ k i x, m.Near (k+1) i x → ∀ u,
    |m.ideal (k+1) x u| + m.split (k+1) ≤ m.M
  cell : ∀ i x, m.Near 0 i x → m.Close 0 x (p.leaf x) (m.err 0)
  transport : ∀ k i x, m.Near (k+1) i x → ∀ j,
    |m.ideal k x (m.endpoint j) - m.mesh (i+2^k) j| ≤ m.J * m.radius (k+1)
  merge : ∀ k i x y l r, m.Near (k+1) i x → m.Near k (i+2^k) y →
    (∀ j, |(y j:ℝ) - m.ideal k x (m.endpoint j)| ≤ ulp p.bits + m.err k) →
    m.Close k x l (m.err k) → m.Close k y r (m.err k) →
    m.Close (k+1) x (p.join l r) (m.split (k+1))
  descend : ∀ k < m.n, m.radius (k+1) ≤ m.radius k
  room : ∀ k < m.n, ulp p.bits + m.err k + m.J * m.radius (k+1) ≤ m.radius k
  split_le : ∀ k < m.n, m.split (k+1) ≤ m.err (k+1)
  hit_le : ∀ k < m.n, hitCost b p.bits m.τ (m.split (k+1)) m.M ≤ m.err (k+1)

variable {m} (h : m.Local)
include h

theorem initial (k : ℕ) : m.Stored (k+1) (Table.initial m.a p.zero) := by
  refine ⟨Table.start _ _,fun j u => ?_⟩
  have z : (Table.initial (b := b) m.a p.zero).saved j = p.zero := rfl
  rw [z,m.dummy,abs_zero]
  refine ⟨?_,h.nonneg⟩
  have e : realRow ((Table.initial (b := b) m.a p.zero).rows j) =
      ((2:ℝ)^m.a)⁻¹ • (Pi.single j (1:ℝ)) := by
    funext i
    by_cases eq : i = j <;> simp [realRow,Table.initial,eq,Ne.symm]
  rw [e,zero_sub,abs_neg,map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity),
    inv_mul_eq_div]
  exact h.coefficients _ _ _

theorem forecast {k i : ℕ} {x : Start} {t : Table b L}
    (hk : k < m.n) (near : m.Near (k+1) i x) (save : m.Stored (k+1) t)
    (hit : pick (t.solve (p.row x)) = none) :
    m.Close (k+1) x (p.blend t (p.row x)) (m.err (k+1)) := by
  intro u
  let v := p.row x
  let y := fun j => m.view (t.saved j) u
  have exactHit := BitBlocks.predict (fun j => realRow (t.rows j))
    (realRow (t.solve v)) y (m.approx (k+1) u)
    (y := m.ideal (k+1) x u) (δ := m.τ) (ε := m.split (k+1) + m.τ)
    (by unfold realRow; rw [show (∑ j, (t.solve v j:ℝ) • fun l => (t.rows j l:ℝ)) =
        realRow v from reconstruct save.1 v]; exact h.fit _ _ _ near u)
    (fun j => (save.2 j u).1) (fun j => by unfold realRow; exact_mod_cast small hit j)
  rw [Fintype.card_fin] at exactHit
  have w := weight_loss p.bits (t.solve v) y (fun j => (save.2 j u).2)
  rw [Plan.blend,tabulate_eq]
  refine le_trans ?_ (h.hit_le k hk)
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add (m.rounding _ _ _) w)) exactHit)

theorem train {k i : ℕ} {x : Start} {t : Table b L} {j : Fin b} {z : L}
    (near : m.Near (k+1) i x) (save : m.Stored (k+1) t)
    (miss : pick (t.solve (p.row x)) = some j) (good : m.Close (k+1) x z (m.split (k+1))) :
    m.Stored (k+1) (t.replace (p.row x) j z) := by
  refine ⟨Table.valid_replace _ save.1 (bounded _) miss z,fun l u => ?_⟩
  by_cases e : l = j
  · subst l
    simp only [Table.replace,Function.update_self,Matrix.updateRow_self]
    constructor
    · exact (abs_sub_le _ _ _).trans (add_le_add (good u)
        (by rw [abs_sub_comm]; exact h.fit _ _ _ near u))
    · have sz := h.size _ _ _ near u
      linarith [abs_sub_abs_le_abs_sub (m.view z u) (m.ideal (k+1) x u),good u]
  · simp only [Table.replace,Function.update_of_ne e,Matrix.updateRow_ne e]
    exact save.2 l u

theorem recurse (k : ℕ) (s : Book b L k) (i : ℕ) (x : Start)
    (hk : k ≤ m.n) (near : m.Near k i x) (save : All m.Stored k s) :
    let result := p.run k s x
    All m.Stored k result.2 ∧ m.Close k x result.1.out (m.err k) ∧
      result.1.every m.Good k i := by
  induction k generalizing i x with
  | zero => exact ⟨save,h.cell _ _ near,near,h.cell _ _ near⟩
  | succ k ih =>
    obtain ⟨t,s⟩ := s
    rw [All] at save
    dsimp only
    rw [Plan.run]
    dsimp only
    cases e : pick (t.solve (p.row x)) with
    | none =>
      have hit := forecast h hk near save.1 e
      exact ⟨save,hit,near,hit⟩
    | some j =>
      have len := near.1
      rw [pow_succ] at len
      have left : m.Near k i x := ⟨by omega,fun l => (near.2 l).trans (h.descend k hk)⟩
      obtain ⟨sl,cl,al⟩ := ih s i x (by omega) left save.2
      let l := (p.run k s x).1.out
      have mid (u) : |(p.middle l u:ℝ) - m.ideal k x (m.endpoint u)| ≤ ulp p.bits + m.err k := by
        rw [Plan.middle,tabulate_eq]
        have bound := chop_error p.bits (p.finish l u)
        rw [m.finish] at bound
        exact (abs_sub_le _ _ _).trans (add_le_add bound (cl _))
      have right : m.Near k (i+2^k) (p.middle l) :=
        ⟨by omega,fun u => (abs_sub_le _ _ _).trans
          ((add_le_add (mid u) (h.transport _ _ _ near u)).trans (h.room k hk))⟩
      obtain ⟨sr,cr,ar⟩ := ih _ _ _ (by omega) right sl
      have merged := h.merge _ _ _ _ _ _ near right mid cl cr
      have done := fun u => (merged u).trans (h.split_le k hk)
      exact ⟨⟨train h near save.1 e merged,sr⟩,done,⟨near,done⟩,al,ar⟩

/-- Joint statement for *all* visited starts and completed calls.
No assumption about the accuracy of a learned block. -/
theorem certified (x : Start) (launch : ∀ j, |(x j:ℝ) - m.mesh 0 j| ≤ m.radius m.n) :
    let t := p.learn m.a m.n x
    t.calls ≤ 1 + 2 * (m.n * (b*b + m.a*b)) ∧
    m.Close m.n x t.out (m.err m.n) ∧ t.every m.Good m.n 0 := by
  exact ⟨p.call_bound _ _ _,(recurse h _ _ _ _ le_rfl ⟨by simp,launch⟩
    (all_fresh _ _ _ (initial h) _)).2⟩

end Model
end ThreeBody.BlockLearn
