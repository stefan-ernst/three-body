import Grid
import Direct
import Prediction

-- Grid.target independently specifies the observable consequences.
-- The optional build must supply its premise with no additional hypotheses.
namespace Review
open ThreeBody.PredictionTarget

theorem verified : R16c := r16c
#check target verified

open ThreeBody Filter Set

theorem combined :
    ∃ e, Direct.direct e ∧
    ∃ μ : ℚ, 0 < μ ∧ ∃ (a : Fin 12 → ℤ) (η : ℝ), 0 < η ∧
    ∃ Q : Polynomial ℕ, ∀ᶠ B : ℕ in atTop, ∃ G : Finset (Fin 12 → ℚ),
      η * (((2:ℕ)^B)^12 : ℕ) ≤ (G.card:ℝ) ∧ ∀ y ∈ G,
      (∀ i, (y i:ℝ) ∈ Ico (a i:ℝ) (a i + 1)) ∧
      (∀ i, ∃ z : ℤ, y i = z / (2:ℚ)^B) ∧
      ∀ T : ℚ, |T| ≤ 2^(B/5) → ∀ p : ℕ, Direct.timed e (query μ y T p)
        (Q.eval (B+(T.num.natAbs.size+T.den.size+1)+p+1)) := by
  obtain ⟨e,_,h,μ,hm,a,η,pos,Q,ev⟩ := full_grid
  refine ⟨e,Direct.contract h,μ,hm,a,η,pos,Q,ev.mono fun B hb => ?_⟩
  obtain ⟨G,size,all⟩ := hb
  refine ⟨G,size,fun y hy => ?_⟩
  obtain ⟨inside,dy,dates⟩ := all y hy
  exact ⟨fun i => inside i trivial,dy,fun T ht p => Direct.result (dates T ht p)⟩

namespace Inverse
open BlockLearn BlockCheck

-- Spell out the relative-to-centered input. Only the rational point,
-- date and precision vary on the tape; there is no scale field.
def center (μ : ℚ) (y : Fin 12 → ℚ) (b : Fin 2) :=
  let r := fun (i : Fin 2) (k : Fin 3) => y (finProdFinEquiv (finProdFinEquiv (b,i),k))
  let s := fun k => -μ * (r 0 k + r 1 k) / (1 + 2*μ)
  ![s, r 0 + s, r 1 + s]

def input (μ : ℚ) (y : Fin 12 → ℚ) (T : ℚ) (p : ℕ) : Query :=
  ⟨![1,μ,μ],center μ y 0,center μ y 1,T,p⟩

theorem input_eq (μ : ℚ) (y : Fin 12 → ℚ) (T : ℚ) (p : ℕ) :
    input μ y T p = query μ y T p := rfl

def charged (e : Binary.Engine) (q : Query) (cost : ℕ) (x v : State) (p : ℕ) :=
  ∃ (c : Candidate) (j t : ℕ), c = Search.trial q j ∧
    (∀ i < j, check q (Search.trial q i) = none) ∧
    check q c = some c.answer ∧ accurate x v c.answer p ∧
    Nonempty (Turing.TM2OutputsInTime e.machine (Binary.query.put q)
      (some (Binary.candidate.put c)) t) ∧
    t + (Binary.query.put q).length +
      (∑ i ∈ Finset.range (j+1), (Binary.candidate.put (Search.trial q i)).length) ≤ cost

theorem charge {A Q B μ y T p c x v} (h : Paid A Q B μ y T p c)
    (err : accurate x v c.answer p) :
    charged A.engine (input μ y T p) (Q.eval (B+(T.num.natAbs.size+T.den.size+1)+p+1)) x v p := by
  rw [input_eq]
  obtain ⟨ok,j,t,first,eq,run,cost⟩ := h
  exact ⟨c,j,t,eq,fun i hi => first.skipped i (Nat.zero_le _) hi,ok,err,run,cost⟩

-- Closed, including all real times for confinement, and the sum of
-- the candidate wire lengths up through the first accepted trial.
theorem checked :
    ∃ (b₀ : ℕ) (μ : ℚ), 0 < μ ∧ ∃ (a : Fin 12 → ℤ) (η M δ : ℝ),
    0 < η ∧ 0 < M ∧ 0 < δ ∧ ∃ (e : Binary.Engine) (Q : Polynomial ℕ),
    ∀ᶠ B : ℕ in atTop, ∃ mesh G : Finset (Fin 12 → ℚ),
      (∀ y, y ∈ mesh ↔ (∀ i, (y i:ℝ) ∈ Ico (a i:ℝ) (a i+1)) ∧
        (∀ i, ∃ z : ℤ, y i = z / (2:ℚ)^B)) ∧
      mesh.card = (2^B)^12 ∧ G ⊆ mesh ∧ η * mesh.card ≤ G.card ∧ ∀ y ∈ G,
      let H : ℝ := ((2:ℚ)^(B-b₀) : ℚ)
      ∃ x v, newton ![1,(μ:ℝ),(μ:ℝ)] (Icc (-H) H) x v ∧
        x 0 = (fun i k => (center μ y 0 i k:ℝ)) ∧ v 0 = (fun i k => (center μ y 1 i k:ℝ)) ∧
        (∀ t ∈ Icc (-H) H, (∀ i k, |x t i k| ≤ M ∧ |v t i k| ≤ M) ∧
          ∀ i j, i ≠ j → δ ≤ distance (x t i) (x t j)) ∧
        ∀ T : ℚ, |T| ≤ 2^(B-b₀) → ∀ p : ℕ,
          charged e (input μ y T p) (Q.eval (B+(T.num.natAbs.size+T.den.size+1)+p+1))
            (x T) (v T) p := by
  obtain ⟨b,μ,hm,a,_,η,M,δ,hη,hM,hδ,A,Q,ev⟩ := inverse_grid
  refine ⟨b,μ,hm,a,η,M,δ,hη,hM,hδ,A.engine,Q,ev.mono fun B hb => ?_⟩
  obtain ⟨mesh,G,all,card,sub,size,g⟩ := hb
  refine ⟨mesh,G,fun y => ?_,card,sub,size,fun y hy => ?_⟩
  · rw [all]
    exact and_congr_left' ⟨fun h i => h i trivial,fun h i _ => h i⟩
  obtain ⟨x,v,s,x0,v0,stay,dates⟩ := g y hy
  have mass : (query μ y 0 0).input.m = ![1, (μ:ℝ), (μ:ℝ)] := by
    funext i
    fin_cases i <;> simp [query,Query.input,masses]
  unfold query at mass
  rw [mass] at s
  refine ⟨x,v,(equations ..).mp s,x0,v0,fun t ht => ⟨?_,(stay t ht).2⟩,?_⟩
  · intro i k
    have bd (l) := (norm_le_pi_norm (BlockArc.physical (x t) (v t)) l).trans (stay t ht).1
    simp only [Real.norm_eq_abs] at bd
    exact ⟨bd (.inl (i,k)),bd (.inr (i,k))⟩
  intro T ht p
  obtain ⟨c,paid,err⟩ := dates T ht p
  exact charge paid ((readout ..).mp err)

theorem ordinary :
    ∃ (b₀ : ℕ) (e : Binary.Engine), Direct.direct e ∧
    ∃ μ : ℚ, 0 < μ ∧ ∃ (a : Fin 12 → ℤ) (η : ℝ), 0 < η ∧
    ∃ Q : Polynomial ℕ, ∀ᶠ B : ℕ in atTop, ∃ G : Finset (Fin 12 → ℚ),
      η * (((2:ℕ)^B)^12 : ℕ) ≤ (G.card:ℝ) ∧ ∀ y ∈ G,
      (∀ i, (y i:ℝ) ∈ Ico (a i:ℝ) (a i + 1)) ∧
      (∀ i, ∃ z : ℤ, y i = z / (2:ℚ)^B) ∧
      ∀ T : ℚ, |T| ≤ 2^(B-b₀) → ∀ p : ℕ, Direct.timed e (input μ y T p)
        (Q.eval (B+(T.num.natAbs.size+T.den.size+1)+p+1)) := by
  obtain ⟨b,e,_,h,μ,hm,a,η,pos,Q,ev⟩ := full_inverse_grid
  refine ⟨b,e,Direct.contract h,μ,hm,a,η,pos,Q,ev.mono fun B hb => ?_⟩
  obtain ⟨G,size,all⟩ := hb
  refine ⟨G,size,fun y hy => ?_⟩
  obtain ⟨inside,dy,dates⟩ := all y hy
  exact ⟨fun i => inside i trivial,dy,fun T ht p => Direct.result (dates T ht p)⟩

end Inverse
end Review
