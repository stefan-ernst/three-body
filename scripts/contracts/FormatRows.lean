import VerifiedGrid

noncomputable section
namespace Review.Formats
open ThreeBody PredictionTarget FormatGrid Filter Set MvPolynomial

-- Use all iterated Lie derivatives in the same ambient coordinates,
-- not a free choice of the initial parameters for each derivative.
def matchesRow {s : ℕ} (f : Problem s) (x : Fin 12 → ℂ) :=
  ∃ z : Fin s → ℂ, (∀ j, z (f.launch j) = x j) ∧
    (∀ p ∈ f.initial, eval z p = 0) ∧
    ∀ k : ℕ, eval z ((mkDerivation ℂ f.field)^[k] f.output) = 0

theorem jets {s : ℕ} (f : Problem s) (k : ℕ) :
    f.jet k = (mkDerivation ℂ f.field)^[k] f.output := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Problem.jet,ih,Function.iterate_succ_apply']

theorem agree {s : ℕ} (f : Problem s) : matchesRow f = f.hits := by
  funext x
  simp only [matchesRow,Problem.hits,jets,funext_iff,Function.comp_apply]

-- Expose the two quantitative inputs independently of the names
-- and abbreviations used in the implementation.
def finiteOrder :=
  ∀ {s : ℕ} (f : Problem s) (z : Fin s → ℂ), (∃ i, eval z (f.field i) ≠ 0) →
    ∀ k, (∀ j < k, eval z ((mkDerivation ℂ f.field)^[j] f.output) = 0) →
      eval z ((mkDerivation ℂ f.field)^[k] f.output) ≠ 0 →
        k ≤ 2^(s+1)*(s+s*s^2)^s

def projection :=
  ∀ {s D : ℕ}, 0 < D → ∀ (π : Fin 12 → Fin s) (E : Finset (MvPolynomial (Fin s) ℂ)),
    (∀ p ∈ E, p.totalDegree ≤ D) →
    (∃ p : MvPolynomial (Fin 12) ℂ, p ≠ 0 ∧
      ∀ z, (∀ q ∈ E, eval z q = 0) → eval (z ∘ π) p = 0) →
    ∃ p : MvPolynomial (Fin 12) ℂ, p ≠ 0 ∧ p.totalDegree ≤ D^s ∧
      ∀ z, (∀ q ∈ E, eval z q = 0) → eval (z ∘ π) p = 0

theorem estimates (h : finiteOrder) (g : projection) : Contact ∧ Eliminate := by
  constructor
  · intro s f z nz k zero ne
    apply h f z nz k
    · simpa only [jets] using zero
    · simpa only [jets] using ne
  intro s D pos π E bd proper
  obtain ⟨q,hq,vanish⟩ := proper
  obtain ⟨p,ne,deg,ok⟩ := g pos π E bd ⟨q,hq,fun z hz => vanish _ ⟨z,rfl,hz⟩⟩
  refine ⟨p,ne,deg,?_⟩
  rintro _ ⟨z,rfl,hz⟩
  exact ok z hz

def sparse {s : ℕ} (F : Finset (Problem s)) :=
  ∀ f ∈ F, ∃ p : MvPolynomial (Fin 12) ℂ, p ≠ 0 ∧
    ∀ x, matchesRow f x → eval x p = 0

theorem envelope (h : finiteOrder) (g : projection) {s : ℕ} (F : Finset (Problem s))
    (codes : F.card ≤ 2^s) (small : sparse F) :
    ∃ p : MvPolynomial (Fin 12) ℂ, p ≠ 0 ∧ p.totalDegree ≤ (s+1)^(9*s^2) ∧
      ∀ f ∈ F, ∀ x, matchesRow f x → eval x p = 0 := by
  obtain ⟨contact,elim⟩ := estimates h g
  simp only [sparse,agree] at small ⊢
  exact exceptional contact elim F codes small

def size (B : ℕ) := Nat.sqrt (B / (18*(B.log2+1)))
theorem rate (B : ℕ) : B < (size B+1)^2*(18*(B.log2+1)) := threshold_size B

def corner (a : Fin 12 → ℤ) (B : ℕ) (i : Fin 12 → Fin (2^B)) :=
  fun j => (a j : ℚ) + (i j).val / (2:ℚ)^B

-- The fixed polynomial bound is unconditional. The growth comparison
-- must refer to the same corner, depth, G and mass as the machine.
theorem checked :
    ∃ μ : ℚ, 0 < μ ∧ (μ:ℝ) < 1/3 ∧
    (let m : ℝ := μ; let l := (4+8*m)/(4+m)
     1 < l ∧ l < (5/4)^2 ∧
       2*PlanetaryReturn.cross l - 2*PlanetaryReturn.square l (1+2*m) - 3 =
         -(279*m*(4+m))/(32*(12+31*m)) ∧
       -(279*m*(4+m))/(32*(12+31*m)) < 0) ∧
    ∃ (a : Fin 12 → ℤ) (b : ℕ) (η : ℝ) (e : BlockLearn.Binary.Engine) (Q : Polynomial ℕ),
      0 < η ∧ ∀ᶠ B : ℕ in atTop, ∃ G : Finset (Fin 12 → Fin (2^B)),
      η * ((2:ℝ)^B)^12 ≤ G.card ∧
      (∀ i ∈ G, let y := corner a B i; let H : ℝ := ((2:ℚ)^(B-b) : ℚ);
        ∃ x v, newton ![1,(μ:ℝ),(μ:ℝ)] (Icc (-H) H) x v ∧
          x 0 = (fun l t => (Inverse.center μ y 0 l t:ℝ)) ∧
          v 0 = (fun l t => (Inverse.center μ y 1 l t:ℝ)) ∧
          ∀ T : ℚ, |T| ≤ 2^(B-b) → ∀ p : ℕ,
            Inverse.charged e (Inverse.input μ y T p)
              (Q.eval (B+(T.num.natAbs.size+T.den.size+1)+p+1)) (x T) (v T) p) ∧
      (∀ p : MvPolynomial (Fin 12) ℂ, p ≠ 0 → ∀ H ⊆ G,
        (∀ i ∈ H, eval (fun j => (corner a B i j:ℂ)) p = 0) →
        η * 2^B * H.card ≤ (p.totalDegree:ℝ) * G.card) ∧
      (finiteOrder → projection → ∀ F : Finset (Problem (size B)),
        F.card ≤ 2^size B → sparse F →
        ∃ H ⊆ G, η * 2^(B-B/2) * H.card ≤ (G.card:ℝ) ∧
          ∀ i ∈ G, i ∉ H → ∀ f ∈ F, ¬ matchesRow f (fun j => (corner a B i j:ℂ))) := by
  obtain ⟨μ,hm,lt,a,b,η,_,_,A,Q,hη,_,_,ev⟩ := fast_rows
  have pos : 0 < (μ:ℝ) := by exact_mod_cast hm
  obtain ⟨lo,hi⟩ := PlanetaryReturn.interval pos lt
  obtain ⟨eq,neg⟩ := PlanetaryReturn.twist pos
  refine ⟨μ,hm,lt,⟨lo,hi,eq,eq ▸ neg⟩,a,b,η,A.engine,Q,hη,ev.mono fun B h => ?_⟩
  obtain ⟨G,big,run,fixed,growing⟩ := h
  refine ⟨G,big,?_,fixed,?_⟩
  · intro i hi y H
    obtain ⟨x,v,sol,x0,v0,_,dates⟩ := run i hi
    have mass : (query μ (point a B i) 0 0).input.m = ![1,(μ:ℝ),(μ:ℝ)] := by
      funext l; fin_cases l <;> simp [query,BlockCheck.Query.input,masses]
    unfold query at mass
    rw [mass] at sol
    refine ⟨x,v,(equations ..).mp sol,x0,v0,?_⟩
    intro T ht p
    obtain ⟨_,paid,err⟩ := dates T ht p
    exact Inverse.charge paid ((readout ..).mp err)
  intro h g F codes small
  obtain ⟨contact,elim⟩ := estimates h g
  simp only [sparse,agree] at small ⊢
  exact growing contact elim F codes small

end Review.Formats
