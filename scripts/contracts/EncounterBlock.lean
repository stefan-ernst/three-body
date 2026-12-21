import ThreeBody.EncounterBlock

namespace Review.EncounterBlock
open ThreeBody.EncounterWord ThreeBody.EncounterBlock

theorem columns (σ : Env) (f φ : Formula) (hf : truth σ f = false) :
    ∀ k ∈ ({0,2} : Finset ℕ), ∃ p s, bits (compile σ (.or f φ)) false =
      p ++ bits (compile σ φ) false ++ s ∧ run p = ⟨1,0,-(k:ℚ)/6,1⟩ :=
  pair σ f φ hf

theorem detect (t a b c d h l : ℝ) (ht : 1 < t) (unit : a*d-b*c = 1)
    (turn : 1/2 ≤ |l|) (v : Bool) (z : Fin 4 → ℝ) :
    let x := b-t*a
    let y := d-t*c
    let u := (1+t/3)*b-t*a
    let w := (1+t/3)*d-t*c
    (∀ i, |z i - (if v then ![y,w,y-l*(x+h*y),w-l*(u+h*w)] i else 0)| ≤ 1/16) →
      ((∃ i, 1/8 < |z i|) ↔ v = true) :=
  visible v _ _ _ _ h l (area ht unit) turn z

-- The formula depends only on the names, even when all choices vary.
def bind (φ : Formula) (a : List (ℕ × Bool)) :=
  (a.map Prod.fst).foldr Formula.all (.and (.lit false) φ)

theorem reading (σ : Env) (φ : Formula) (a : List (ℕ × Bool)) {t : ℝ} (ht : 1 < t) :
    let final := a.foldl (fun env ib => Function.update env ib.1 ib.2) σ
    let k : ℕ := 2 + (a.map (fun ib => if ib.2 then 2 else 1)).sum
    ∃ p s, bits (compile σ (bind φ a)) false = p ++ s ∧
      ∀ z : ℝ, |z - contrast t (run p)| ≤ 1/32 →
        (1/12 < z - (-t-(1+t*k/6)) ↔ truth final φ = true) := by
  have form : bind φ a = program φ a := by
    unfold bind
    induction a <;> simp_all [program]
  have env : a.foldl (fun env ib => Function.update env ib.1 ib.2) σ = assign σ a := by
    clear form
    induction a generalizing σ <;> simp_all [assign]
  have count : 2 + (a.map (fun ib => if ib.2 then 2 else 1)).sum = depth a := by
    clear form env
    induction a with
    | nil => rfl
    | cons ib a ih => simp only [List.map_cons,List.sum_cons,depth,← ih]; omega
  obtain ⟨p,s,eq,h⟩ := cut σ φ a
  dsimp only
  rw [form,env,count]
  refine ⟨p,s,eq,fun z hz => ?_⟩
  rw [h] at hz
  have base : -t-(1+t*(depth a)/6) = contrast t (lower (depth a)) := by
    simp [contrast,lower]
    ring
  rw [base]
  exact decode ht _ _ hz

theorem residual {ι α : Type} (op : (ι → Bool) → Bool) (idem : ∀ b, op (fun _ => b) = b)
    (R : (α → Bool) → Bool → Prop)
    (step : ∀ (x : ι → α → Bool) (y : ι → Bool), (∀ i, R (x i) (y i)) →
      R (fun a => op (fun i => x i a)) (op y))
    (x : ι → α → Bool) :
    ((∀ i, ∃ b, R (x i) b) → ∃ b, R (fun a => op (fun i => x i a)) b) ∧
    ((∀ i b, R (x i) b) → ∀ b, R (fun a => op (fun i => x i a)) b) :=
  ⟨(eliminate op idem R step).1 x,(eliminate op idem R step).2 x⟩

end Review.EncounterBlock
