import Certificate
import ThreeBody.PredictionTarget
import Mathlib.Tactic.FinCases

/- This is a specification check of the open proposition. It does not supply
   a proof of R16c. The machine, polynomial and fraction all precede B. -/
namespace Review
open ThreeBody PredictionTarget BlockLearn Filter Set

-- Counting distinct grid points only matters if they encode distinct launches.
theorem distinct (μ T : ℚ) (p : ℕ) : Function.Injective (fun y => query μ y T p) := by
  intro x y h
  have he (b : Fin 2) : centered μ x b = centered μ y b := by
    fin_cases b
    · exact congrArg BlockCheck.Query.x h
    · exact congrArg BlockCheck.Query.v h
  funext j
  obtain ⟨⟨⟨b,i⟩,k⟩,rfl⟩ := index.surjective j
  rw [← relative μ x b i k, ← relative μ y b i k, he]

theorem target (h : R16c) :
    ∃ μ : ℚ, 0 < μ ∧ ∃ (a : Fin 12 → ℤ) (η : ℝ), 0 < η ∧
    ∃ (engine : Binary.Engine) (Q : Polynomial ℕ), ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset (Fin 12 → ℚ), η * (((2:ℕ)^B)^12 : ℕ) ≤ (G.card:ℝ) ∧
      ∀ y ∈ G,
        (∀ i, (y i:ℝ) ∈ Ico (a i:ℝ) (a i + 1)) ∧
        (∀ i, ∃ z : ℤ, y i = z / (2:ℚ)^B) ∧
        ∃ x v, newton ![1, (μ:ℝ), (μ:ℝ)]
            (Icc (-(↑((2:ℚ)^(B/5)):ℝ)) (↑((2:ℚ)^(B/5)):ℝ)) x v ∧
          x 0 = (fun i k => (centered μ y 0 i k:ℝ)) ∧
          v 0 = (fun i k => (centered μ y 1 i k:ℝ)) ∧
          ∀ T : ℚ, |T| ≤ 2^(B/5) → ∀ p : ℕ, ∃ c : BlockCheck.Candidate,
            BlockCheck.check (query μ y T p) c = some c.answer ∧
            accurate (x T) (v T) c.answer p ∧
            ∃ steps : ℕ, steps ≤ Q.eval (B + (T.num.natAbs.size + T.den.size + 1) + p + 1) ∧
              Nonempty (Turing.TM2OutputsInTime engine.machine (Binary.query.put (query μ y T p))
                (some (Binary.candidate.put c)) steps) := by
  obtain ⟨μ,hm,a,_,η,M,δ,hη,_,_,A,Q,ev⟩ := h
  refine ⟨μ,hm,a,η,hη,A.engine,Q,ev.mono fun B hb => ?_⟩
  obtain ⟨mesh,G,all,card,sub,size,g⟩ := hb
  rw [card] at size
  refine ⟨G,size,fun y hy => ?_⟩
  obtain ⟨boxy,den⟩ := (all y).mp (sub hy)
  obtain ⟨x,v,s,x0,v0,_,dates⟩ := g y hy
  have mass : (query μ y 0 0).input.m = ![1, (μ:ℝ), (μ:ℝ)] := by
    funext i
    fin_cases i <;> simp [query,BlockCheck.Query.input,masses]
  unfold query at mass
  rw [mass] at s
  refine ⟨fun i => boxy i trivial,den,x,v,(equations ..).mp s,x0,v0,fun T ht p => ?_⟩
  obtain ⟨c,⟨ok,_,t,_,_,run,cost⟩,err⟩ := dates T ht p
  exact ⟨c,ok,(readout ..).mp err,t,
    (Nat.le_add_right t _).trans ((Nat.le_add_right _ _).trans cost),run⟩

end Review
