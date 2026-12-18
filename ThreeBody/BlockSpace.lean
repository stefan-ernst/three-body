module

public import ThreeBody.BlockMachine

/-! TB-108. Charge all binary stacks of a fixed engine at every step.
A single TM2 statement may contain more than one push. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Engine
open Turing StateTransition

private theorem statement {K Λ V : Type} [DecidableEq K]
    (a : TM2.Stmt (fun _ : K => Bool) Λ V) :
    ∃ b : ℕ, ∀ v S k, ((TM2.stepAux a v S).stk k).length ≤ (S k).length + b := by
  induction a with
  | push j f a ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+1,fun v S k => (h v (Function.update S j (f v :: S j)) k).trans ?_⟩
    by_cases eq : k = j
    · subst k
      rw [Function.update_self,List.length_cons]; omega
    · rw [Function.update_of_ne eq]; omega
  | pop j f a ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b,fun v S k => (h (f v (S j).head?) (Function.update S j (S j).tail) k).trans ?_⟩
    by_cases eq : k = j
    · subst k
      rw [Function.update_self,List.length_tail]; omega
    · rw [Function.update_of_ne eq]
  | peek j f a ih =>
    obtain ⟨b,h⟩ := ih
    exact ⟨b,fun v S k => h (f v (S j).head?) S k⟩
  | load f a ih =>
    obtain ⟨b,h⟩ := ih
    exact ⟨b,fun v S k => h (f v) S k⟩
  | branch f a c ha hc =>
    obtain ⟨b,h⟩ := ha
    obtain ⟨d,g⟩ := hc
    refine ⟨max b d,fun v S k => ?_⟩
    rw [TM2.stepAux]
    cases f v
    · exact (g v S k).trans (Nat.add_le_add_left (le_max_right ..) _)
    · exact (h v S k).trans (Nat.add_le_add_left (le_max_left ..) _)
  | goto | halt => exact ⟨0,fun _ _ _ => le_rfl⟩

theorem space (e : Engine) : ∃ b : ℕ, ∀ (s : Tape) (z : e.machine.Cfg)
    (r : EvalsTo e.machine.step (initList e.machine s) (some z)),
    ∑ k : e.K, (z.stk k).length ≤ Fintype.card e.K * (s.length + r.steps*b) := by
  choose c h using fun l : Option e.L => statement (K := e.K) (e.machine.m l)
  let b := Finset.univ.sup c
  refine ⟨b,fun s z r => ?_⟩
  have growing (n : ℕ) (y : e.machine.Cfg)
      (ev : (flip bind e.machine.step)^[n] (some (initList e.machine s)) = some y)
      (k : e.K) : (y.stk k).length ≤ s.length + n*b := by
    induction n generalizing y with
    | zero =>
      obtain rfl := Option.some.inj ev
      rw [e.init]
      change (if k = e.counter then ([] : Tape) else if k = e.input then s else []).length ≤ _
      split_ifs <;> simp
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at ev
      cases prev : (flip bind e.machine.step)^[n] (some (initList e.machine s)) with
      | none => rw [prev] at ev; contradiction
      | some x =>
        rw [prev] at ev
        change e.machine.step x = some y at ev
        have old := ih x prev
        rcases x with ⟨_|l,v,S⟩
        · contradiction
        change some (TM2.stepAux (e.machine.m l) v S) = some y at ev
        obtain rfl := Option.some.inj ev
        rw [Nat.succ_mul,← Nat.add_assoc]
        have le : c l ≤ b := Finset.le_sup (s := (Finset.univ : Finset (Option e.L)))
          (f := c) (Finset.mem_univ _)
        exact (h l v S k).trans (Nat.add_le_add old le)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => growing _ z r.evals_in_steps k)

end ThreeBody.BlockLearn.Binary.Engine
