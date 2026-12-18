module

public import ThreeBody.EndpointQueries
public import ThreeBody.EndpointMargins
import Mathlib.Tactic.Positivity

/-! R20a §4. Compose the worst-case test depth for the whole sign
record, charging the repeated descents in `Trial.build` separately. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockCheck EndpointForms

theorem Questions.pair {α β γ : Type} {k l} {f : Test → α} {g : Test → β}
    (hf : Questions k f) (hg : Questions l g) (h : α → β → γ) :
    Questions (k+l) (fun test => h (f test) (g test)) :=
  Questions.seq (fun x t => h x (g t)) hf fun x _ => hg.map (h x)

theorem Questions.ofFn {α : Type} {k n : ℕ} (f : Fin n → Test → α)
    (h : ∀ i, Questions k (f i)) :
    Questions (n*k) (fun t => List.ofFn fun i => f i t) := by
  induction n with
  | zero => simp only [List.ofFn_zero]; exact .pure _
  | succ n ih =>
    simp only [List.ofFn_succ,Nat.succ_mul,Nat.add_comm (n*k)]
    exact (h 0).pair (ih (fun i => f i.succ) (fun i => h _)) List.cons

def Features.panel (b a s r j : ℕ) := 1 + (b*b+a*b) * Features.price b a s r j

theorem Features.collect {α : Type} {b n r j : ℕ} {f : Features b}
    {u : Fin n → Tile} (box : ∀ i, (u i).radius ≤ 2^r) (lip : f.J ≤ 2^j)
    (reg : ∀ i, f.RegularOn (u i)) (V : Source) (s a : ℕ)
    (emit : Fin n → Samples b → α) (is : List (Fin n)) :
    Questions (is.length * Features.panel b a s r j) (fun test =>
      (is.filter fun i => test V none (u i)).map fun i =>
        emit i (f.patch test V (u i) s a).result) := by
  induction is with
  | nil => exact .pure _
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp only [List.filter_cons]
    unfold Features.panel
    rw [Nat.add_assoc]
    refine Questions.seq (fun (yes : Bool) test =>
      (if yes then i :: is.filter (fun l => test V none (u l))
        else is.filter (fun l => test V none (u l))).map fun l =>
          emit l (f.patch test V (u l) s a).result) (.ask V none (u i)) ?_
    rintro (_|_) _
    · exact ih.mono (Nat.le_add_left ..)
    · have ex := Features.exchanges (box i) lip (reg i) V s (b*b+a*b)
        (BlockLearn.Table.start a (none : Option Answer))
      exact (ex.map (emit i)).pair ih List.cons

namespace Grid
variable {b c n : ℕ} (g : Grid b c n)

def mapCost (r j : ℕ) := (n+1) * Features.panel b (g.F+g.bits) g.bits r j
def guardCost (r j : ℕ) := (n+1) * Features.panel c g.H g.guardBits r j

def cost (r j : ℕ) :=
  (g.m+1) * (g.m * (g.mapCost r j + g.guardCost r j) + g.mapCost r j) + g.mapCost r j

theorem guard_precision {j : ℕ} (lip : g.guards.J ≤ 2^j) :
    g.guardBits ≤ c+j+g.H+1 := by
  apply Nat.size_le.mpr
  have le : ⌈(c:ℚ) * g.guards.J * 2^g.H⌉₊ ≤ 2^(c+j+g.H) := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [pow_add,pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (by exact_mod_cast (Nat.lt_two_pow_self (n := c)).le) lip g.guards.nonneg
      (by positivity)) (by positivity)
  exact le.trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self _))

theorem questions {r j : ℕ} (box : ∀ i, (g.tile i).radius ≤ 2^r)
    (maps : g.maps.J ≤ 2^j) (guards : g.guards.J ≤ 2^j)
    (mapUnit : ∀ i, g.maps.RegularOn (g.tile i))
    (guardUnit : ∀ i, g.guards.RegularOn (g.tile i))
    (q : Query) (root : Mask) :
    Questions (g.cost r j) (fun test => g.record test q root) := by
  let t (test : Test) := ((g.recipe test).trained (g.learner q)).trial
  have fits (k : ℕ) (D : Mask) :
      Questions (g.mapCost r j) (fun test => (t test).fit k D) := by
    let label := fun x => ((g.learner q).learn k x).1
    let emit (i) (z : Samples b) : Piece :=
      ⟨(g.tile i).guard,fun l => ∑ a, g.maps.weights z a *
        MvPolynomial.C (Patch.labelAt label z a l)⟩
    have h := Features.collect box maps mapUnit (.mask D) g.bits (g.F+g.bits) emit
      (List.finRange (n+1))
    rw [List.length_finRange] at h
    simp only [t,Recipe.trial,Recipe.trained,recipe,List.map_map]
    exact h
  have encloses (k : ℕ) (D : Mask) (ps : List Piece) (s : ℚ) :
      Questions (g.guardCost r j) (fun test => (t test).enclose k D ps s) := by
    let emit (i) (z : Samples c) :=
      (g.tile i).guard ++ EndpointForms.box 3 (g.guards.weights z)
    have h := Features.collect box guards guardUnit (.band D ps s) g.guardBits g.H emit
      (List.finRange (n+1))
    rw [List.length_finRange] at h
    simp only [t,Recipe.trial,Recipe.trained,recipe,List.map_map]
    exact h
  have down (l : ℕ) : Questions (l * (g.mapCost r j + g.guardCost r j))
      (fun test => (t test).down root l) := by
    induction l with
    | zero => exact .pure _
    | succ l ih =>
      rw [Nat.succ_mul]
      let k := g.m-(l+1)
      exact Questions.seq (fun D test => (t test).lower k D) ih fun D _ =>
        Questions.seq (fun ps test => (t test).enclose k D ps (2*g.radius k))
          (fits k D) fun ps _ => encloses k D ps _
  let stages (i : Fin (g.m+1)) (test : Test) :=
    (t test).stage i ((t test).atLevel root i)
  have each (i) : Questions (g.m * (g.mapCost r j + g.guardCost r j) + g.mapCost r j)
      (stages i) :=
    Questions.seq (fun D test => (t test).stage i D)
      ((down (g.m-i.val)).mono (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
      fun D _ => (fits i D).map fun ps => (maskForm D,relation D ps (g.radius i))
  exact (Questions.ofFn stages each).pair (fits g.m root)
    (fun xs ps => EndpointDomain.Data.mk g.R g.order xs (readout ps (launch q)))

end Grid
end ThreeBody.EndpointDiscovery
