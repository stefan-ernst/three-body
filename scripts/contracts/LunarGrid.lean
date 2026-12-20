import Certificate
import ThreeBody.LunarGrid

namespace Review.LunarGrid
open ThreeBody PredictionTarget BlockCheck BlockLearn Filter Set MeasureTheory

def center {F : Type} [Field F] (m : Fin 3 → F) (y : Fin 12 → F) (b : Fin 2) :=
  let r := fun (i : Fin 2) (k : Fin 3) => y (finProdFinEquiv (finProdFinEquiv (b,i),k))
  let s := fun k => -(m 1 * r 0 k + m 2 * r 1 k) / (m 0 + m 1 + m 2)
  ![s,r 0 + s,r 1 + s]

theorem distinct (m : Fin 3 → ℚ) (T : ℚ) (p : ℕ) :
    Function.Injective (fun y => (⟨m,center m y 0,center m y 1,T,p⟩ : Query)) := by
  intro x y h
  have eq (b : Fin 2) : center m x b = center m y b := by
    fin_cases b
    · exact congrArg Query.x h
    · exact congrArg Query.v h
  funext j
  obtain ⟨⟨⟨b,i⟩,k⟩,rfl⟩ := index.surjective j
  have recover (u : Fin 12 → ℚ) :
      center m u b i.succ k - center m u b 0 k = u (index ((b,i),k)) := by
    fin_cases i <;> simp [center,PredictionTarget.index]
  rw [← recover x,← recover y,eq]

def paid (e : Binary.Engine) (q : Query) (x v : State) (cost : ℕ) :=
  ∃ (c : Candidate) (j t : ℕ), c = Search.trial q j ∧
    (∀ i < j, check q (Search.trial q i) = none) ∧
    check q c = some c.answer ∧ accurate x v c.answer q.p ∧
    Nonempty (Turing.TM2OutputsInTime e.machine (Binary.query.put q)
      (some (Binary.candidate.put c)) t) ∧
    t + (Binary.query.put q).length +
      (∑ i ∈ Finset.range (j+1), (Binary.candidate.put (Search.trial q i)).length) ≤ cost

theorem charge {A Q B q c x v} (h : PaidQuery A Q B q c)
    (err : accurate x v c.answer q.p) :
    paid A.engine q x v (Q.eval (B+(q.T.num.natAbs.size+q.T.den.size+1)+q.p+1)) := by
  obtain ⟨ok,j,t,first,eq,out,cost⟩ := h
  exact ⟨c,j,t,eq,fun i hi => first.skipped i (Nat.zero_le _) hi,ok,err,out,cost⟩

-- The only paper premise is ambient volume and stability at the
-- references. No grid launches, nearby solutions or cost in this premise.
theorem checked :
    ∃ e : Binary.Engine, ∀ m : Fin 3 → ℚ, (∀ i, 0 < m i) →
    (∃ S : Set (Fin 12 → ℝ), 0 < volume S ∧ ∀ z ∈ S,
      let u := center (fun i => (m i:ℝ)) z
      (∀ i j, i ≠ j → 0 < distance (u 0 i) (u 0 j)) ∧
      StableGraph m (BlockArc.graph (u 0) (u 1))) →
    ∃ (a : Fin 12 → ℤ) (η M δ : ℝ), 0 < η ∧ 0 < M ∧ 0 < δ ∧
    ∃ Q : Polynomial ℕ, ∀ᶠ B : ℕ in atTop, ∃ mesh G : Finset (Fin 12 → ℚ),
      (∀ y, y ∈ mesh ↔ (∀ i, (y i:ℝ) ∈ Ico (a i:ℝ) (a i+1)) ∧
        (∀ i, ∃ z : ℤ, y i = z / (2:ℚ)^B)) ∧
      mesh.card = (2^B)^12 ∧ G ⊆ mesh ∧ η * mesh.card ≤ G.card ∧ ∀ y ∈ G,
      let H : ℝ := ((2:ℚ)^(B/5) : ℚ)
      ∃ x v, newton (fun i => (m i:ℝ)) (Icc (-H) H) x v ∧
        x 0 = (fun i k => ((center m y 0 i k : ℚ):ℝ)) ∧
        v 0 = (fun i k => ((center m y 1 i k : ℚ):ℝ)) ∧
        (∀ t ∈ Icc (-H) H, (∀ i k, |x t i k| ≤ M ∧ |v t i k| ≤ M) ∧
          ∀ i j, i ≠ j → δ ≤ distance (x t i) (x t j)) ∧
        ∀ T : ℚ, |T| ≤ 2^(B/5) → ∀ p : ℕ,
          let q : Query := ⟨m,center m y 0,center m y 1,T,p⟩
          paid e q (x T) (v T) (Q.eval (B+(T.num.natAbs.size+T.den.size+1)+p+1)) := by
  rw [show @center ℚ _ = @Lunar.center ℚ _ from rfl,
    show @center ℝ _ = @Lunar.center ℝ _ from rfl]
  obtain ⟨A,run⟩ := Lunar.machine
  refine ⟨A.engine,fun m hm family => ?_⟩
  obtain ⟨a,_,η,M,δ,hη,hM,hδ,Q,ev⟩ := run m hm family
  refine ⟨a,η,M,δ,hη,hM,hδ,Q,ev.mono fun B hb => ?_⟩
  obtain ⟨mesh,G,all,card,sub,size,g⟩ := hb
  refine ⟨mesh,G,fun y => ?_,card,sub,size,fun y hy => ?_⟩
  · rw [all]
    exact and_congr_left' ⟨fun h i => h i trivial,fun h i _ => h i⟩
  obtain ⟨x,v,s,x0,v0,stay,dates⟩ := g y hy
  refine ⟨x,v,(equations ..).mp s,x0,v0,fun t ht => ⟨?_,(stay t ht).2⟩,?_⟩
  · intro i k
    have bd (l) := (norm_le_pi_norm (BlockArc.physical (x t) (v t)) l).trans (stay t ht).1
    simp only [Real.norm_eq_abs] at bd
    exact ⟨bd (.inl (i,k)),bd (.inr (i,k))⟩
  intro T ht p
  obtain ⟨c,cost,err⟩ := dates T ht p
  exact charge cost ((readout ..).mp err)

end Review.LunarGrid
