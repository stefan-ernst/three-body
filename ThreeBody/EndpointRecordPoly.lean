module

public import ThreeBody.EndpointRequestCost

/-! TB-108. A single polynomial for every public grid, including the
feature counts and the derived guard precision. The argument is the sum
of public budgets, not the length of the orbit or a hidden witness. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Storage
open BlockArc BlockCheck EndpointForms Polynomial

theorem feature_count {b : ℕ} (f : Monomials b) : b ≤ (f.D+1)^18 := by
  let code : Fin b → Physical → Fin (f.D+1) := fun i k =>
    ⟨f.power i k,Nat.lt_succ_of_le ((Finsupp.le_degree k _).trans (f.degree i))⟩
  have inj : Function.Injective code := fun _ _ eq =>
    f.distinct (Finsupp.ext fun i => congrArg Fin.val (congrFun eq i))
  simpa [Physical,Body] using Fintype.card_le_of_injective code inj

def budget {b c n : ℕ} (g : Grid b c n) (h d e : ℕ) :=
  h+d+e+n+g.m+g.order+g.B+g.bits+g.F+g.H

private structure Case where
  b : ℕ
  c : ℕ
  n : ℕ
  g : Grid b c n
  h : ℕ
  f : Monomials b
  u : Monomials c
  guard : g.guards = u.features

private def Bound (v : Case → ℕ) :=
  ∃ P : ℕ[X], ∀ i, v i ≤ P.eval (budget i.g i.h i.f.D i.u.D)

namespace Bound

private theorem small {v : Case → ℕ} (le : ∀ i, v i ≤ budget i.g i.h i.f.D i.u.D) :
    Bound v := ⟨X,fun i => by rw [eval_X]; exact le i⟩
private theorem fixed (n : ℕ) : Bound (fun _ => n) := ⟨C n,by simp⟩
private theorem mono {v w : Case → ℕ} (a : Bound v) (le : ∀ i, w i ≤ v i) : Bound w := by
  obtain ⟨P,h⟩ := a
  exact ⟨P,fun i => (le i).trans (h i)⟩
private theorem add {v w : Case → ℕ} (a : Bound v) (b : Bound w) : Bound (fun i => v i + w i) := by
  obtain ⟨P,h⟩ := a
  obtain ⟨Q,k⟩ := b
  exact ⟨P+Q,fun i => by rw [eval_add]; exact Nat.add_le_add (h i) (k i)⟩
private theorem mul {v w : Case → ℕ} (a : Bound v) (b : Bound w) : Bound (fun i => v i * w i) := by
  obtain ⟨P,h⟩ := a
  obtain ⟨Q,k⟩ := b
  exact ⟨P*Q,fun i => by rw [eval_mul]; exact Nat.mul_le_mul (h i) (k i)⟩
private theorem pow {v : Case → ℕ} (a : Bound v) (k : ℕ) : Bound (fun i => v i ^ k) := by
  obtain ⟨P,h⟩ := a
  exact ⟨P^k,fun i => by rw [eval_pow]; exact Nat.pow_le_pow_left (h i) k⟩
private theorem list {v w : Case → ℕ} (a : Bound v) (b : Bound w) :
    Bound (fun i => listCost (v i) (w i)) :=
  (a.add (fixed 1)).add (a.mul b)
private theorem rat {v : Case → ℕ} (a : Bound v) : Bound (fun i => 4*v i+7) :=
  ((fixed 4).mul a).add (fixed 7)

private theorem depth {B A S H D : Case → ℕ}
    (b : Bound B) (a : Bound A) (s : Bound S) (h : Bound H) (d : Bound D) :
    Bound (fun i => Features.levels (B i) (A i) (S i) (H i) (D i)) :=
  (h.add ((s.add (d.add ((b.add b).add ((b.mul b).add (a.mul b))))).add (fixed 1))).add (fixed 1)

private theorem weights {B A S H D : Case → ℕ}
    (b : Bound B) (a : Bound A) (s : Bound S) (h : Bound H) (d : Bound D) :
    Bound (fun i => weightHeight (B i) (A i) (S i) (H i) (D i)) := by
  have sample := (h.add (fixed 1)).add ((h.add h).add (depth b a s h d))
  have term := sample.mul d
  have row := a.add (term.add ((fixed 18).mul term))
  have det := (b.mul b).add ((row.mul (b.mul b)).mul b)
  exact b.mul (((h.mul d).add (det.add det)).add (fixed 1))

private theorem poly {D H : Case → ℕ} (d : Bound D) (h : Bound H) :
    Bound (fun i => polyCost (D i) (H i)) :=
  ((d.add (fixed 1)).pow 42).list (((fixed 42).mul (d.add (fixed 1))).add h.rat)

private theorem panel {B A S H D : Case → ℕ}
    (b : Bound B) (a : Bound A) (s : Bound S) (h : Bound H) (d : Bound D) :
    Bound (fun i => Request.panel (B i) (A i) (S i) (H i) (D i)) := by
  have l := depth b a s h d
  have child := (h.add l).add (l.mul ((h.add l).add (fixed 2)))
  have tile := (child.add (((fixed 0).add child).add (fixed 1))).add (fixed 1)
  exact ((fixed 36).list (poly (fixed 1) tile)).add
    ((b.add (fixed 1)).list (poly d ((fixed 2).add (weights b a s h d))))

private theorem calls {B A S H D : Case → ℕ}
    (b : Bound B) (a : Bound A) (s : Bound S) (h : Bound H) (d : Bound D) :
    Bound (fun i => Features.panel (B i) (A i) (S i) (H i) (D i)) :=
  (fixed 1).add (((b.mul b).add (a.mul b)).mul
    ((fixed 1).add ((depth b a s h d).mul (fixed (2^18)))))

private theorem cap :
    Bound (fun i => capacity i.g i.h i.f.D i.u.D) ∧
    Bound (fun i => Request.ceiling i.g i.h i.f.D i.u.D) ∧
    Bound (fun i => i.g.cost i.h (i.f.D+i.u.D)) := by
  have h : Bound (fun i => i.h) := small (by intro i; unfold budget; omega)
  have d : Bound (fun i => i.f.D) := small (by intro i; unfold budget; omega)
  have e : Bound (fun i => i.u.D) := small (by intro i; unfold budget; omega)
  have n : Bound (fun i => i.n) := small (by intro i; unfold budget; omega)
  have m : Bound (fun i => i.g.m) := small (by intro i; unfold budget; omega)
  have order : Bound (fun i => i.g.order) := small (by intro i; unfold budget; omega)
  have B : Bound (fun i => i.g.B) := small (by intro i; unfold budget; omega)
  have bits : Bound (fun i => i.g.bits) := small (by intro i; unfold budget; omega)
  have F : Bound (fun i => i.g.F) := small (by intro i; unfold budget; omega)
  have H : Bound (fun i => i.g.H) := small (by intro i; unfold budget; omega)
  have b : Bound Case.b := ((d.add (fixed 1)).pow 18).mono fun i => feature_count i.f
  have c : Bound Case.c := ((e.add (fixed 1)).pow 18).mono fun i => feature_count i.u
  have guard : Bound (fun i => i.g.guardBits) :=
    (((c.add e).add H).add (fixed 1)).mono fun i => i.g.guard_precision (by
      rw [i.guard]; change (i.u.D:ℚ) ≤ _; exact_mod_cast (Nat.lt_two_pow_self (n := i.u.D)).le)
  have leaf := (bits.add B).add (fixed 2)
  have label := (B.add (fixed 1)).add ((leaf.add leaf).add (fixed 4))
  have center := b.mul (((weights b (F.add bits) bits h d).add label).add (fixed 1))
  have band {v} (a : Bound v) := (h.add (((fixed 0).add a).add (fixed 1))).add (fixed 1)
  have mask := ((fixed 2).add (weights c H guard h e)).add (fixed 1)
  have height := ((h.add (band h)).add mask).add (band center)
  have deg := (d.add e).add (fixed 1)
  have axis := deg.add (fixed 1)
  have answer := (axis.pow 18).mul ((center.add ((fixed 18).mul (h.mul deg))).add (fixed 1))
  have sign := poly deg height
  have domain := (fixed 36).add (c.mul (fixed 2))
  have width := (domain.add (fixed 36)).add (fixed 36)
  have tiles := n.add (fixed 1)
  have form := (tiles.mul tiles).list (width.list sign)
  have stages := (m.add (fixed 1)).list (form.add form)
  have source := (tiles.list (domain.list sign)).add form
  have maps := tiles.mul (calls b (F.add bits) bits h (d.add e))
  have guards := tiles.mul (calls c H guard h (d.add e))
  exact ⟨height.rat.add ((order.add (fixed 1)).add (stages.add ((fixed 18).mul answer.rat))),
    (source.add (panel b (F.add bits) bits h d)).add (panel c H guard h e),
    ((m.add (fixed 1)).mul ((m.mul (maps.add guards)).add maps)).add maps⟩

private theorem solver (P : ℕ[X]) :
    Bound (fun i => i.g.cost i.h (i.f.D+i.u.D) *
      Request.allowance P (Request.ceiling i.g i.h i.f.D i.u.D)) := by
  obtain ⟨_,size,count⟩ := cap
  have price : Bound (fun i => P.eval (Request.ceiling i.g i.h i.f.D i.u.D)) := by
    obtain ⟨Q,hQ⟩ := size
    exact ⟨P.comp Q,fun i => by rw [eval_comp]; exact BlockLearn.Binary.Engine.monotone P (hQ i)⟩
  exact count.mul ((size.add (fixed 1)).add price)
end Bound

theorem request_polynomial :
    ∃ Q : ℕ[X], ∀ {b c n h : ℕ} {g : Grid b c n} {q : Query} {f : Monomials b}
      {u : Monomials c}, Layout g q f u h →
      Request.ceiling g h f.D u.D ≤ Q.eval (budget g h f.D u.D) := by
  obtain ⟨Q,hQ⟩ := Bound.cap.2.1
  exact ⟨Q,fun {b c n h g _ f u} sz => hQ ⟨b,c,n,g,h,f,u,sz.guards⟩⟩

open Request BlockLearn.Binary in
theorem solver_polynomial (P : ℕ[X]) :
    ∃ Q : ℕ[X], ∀ {b c n h : ℕ} {g : Grid b c n} {q : Query} {f : Monomials b}
      {u : Monomials c} {pay : Tape → ℕ}, Layout g q f u h → Rate pay P →
      Paid pay (Q.eval (budget g h f.D u.D)) (build g q (ceiling g h f.D u.D)) := by
  obtain ⟨Q,hQ⟩ := Bound.solver P
  refine ⟨Q,?_⟩
  intro b c n h g q f u pay sz rate
  exact (paid sz rate _).mono (hQ ⟨b,c,n,g,h,f,u,sz.guards⟩)

/-- The quantifier over the polynomial precedes even the choice of masses.
The wire also parses with an arbitrary following record. -/
theorem polynomial :
    ∃ P : ℕ[X], ∀ {b c n h : ℕ} {g : Grid b c n} {q : Query} {f : Monomials b}
      {u : Monomials c} {C W : Carriers} {A : Maps} {L : ℝ} {test : Test},
      g.Promise q C W A L → Layout g q f u h → Exact test →
      view (EndpointRelation.start q) ∈ C g.m →
      let data := g.record test q (seed (launch q))
      (recordWire.put data).length ≤ P.eval (budget g h f.D u.D) ∧
      (∀ tail, recordWire.get (recordWire.put data ++ tail) = (data,tail)) ∧
      EndpointDomain.Pass q data ∧ Correct q.input q.T q.p (fun k => (data.answer k : ℝ)) := by
  obtain ⟨P,hP⟩ := Bound.cap.1
  refine ⟨P,?_⟩
  intro b c n h g q f u C W A L test pr sz ok initial
  obtain ⟨small,pass,out⟩ := certified pr sz ok initial
  exact ⟨small.trans (hP ⟨b,c,n,g,h,f,u,sz.guards⟩),recordWire.parse _,pass,out⟩

end ThreeBody.EndpointDiscovery.Storage
