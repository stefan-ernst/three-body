module

public import ThreeBody.EndpointBufferRules
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-121. Splice a fixed number of finer levels below *any* passing
record. A link transports every old-cell reference that it meets. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Buffer
open BlockArc BlockCheck BlockLearn EndpointDomain PredictionTarget Set
open EndpointRelation (start)

structure Track (q : Query) (d : Data) (l : ℕ) (f : ℕ → Z) : Prop where
  finish : f (2^l) = realStep q.m (step q d) (f 0)
  size : ∀ k ≤ 2^l, ‖f k‖ ≤ (d.R:ℝ)
  arc : ∀ k < 2^l, Cell.Arc q.m (q.T/2^(top d+l)) d.R (f k) (f (k+1))

variable {q : Query} {d : Data} {l j : ℕ} {x y : Z} {b : ℕ → ℝ}

theorem track (h : Pass q d) (hx : domain d 0 x) (l : ℕ) :
    ∃ f, Track q d l f ∧ f 0 = x := by
  obtain ⟨z,init,fin,dz⟩ := (h.robust.center hx).1
  have part (k : ℕ) (hk : k ≤ 2^l) : (k:ℝ)/2^l ∈ Icc (0:ℝ) 1 := by
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast hk)⟩
  refine ⟨fun k => z (k/2^l),⟨?_,fun k hk => (dz _ (part k hk)).1,?_⟩,by simpa using init⟩
  · simpa [init] using fin
  intro k hk
  refine ⟨fun u => z (((k:ℝ)+u)/2^l),by simp,by simp,?_⟩
  intro u hu
  have sub : ((k:ℝ)+u)/2^l ∈ Icc (0:ℝ) 1 := by
    have le : (k:ℝ)+1 ≤ 2^l := by exact_mod_cast hk
    exact ⟨div_nonneg (add_nonneg (by positivity) hu.1) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith [hu.2])⟩
  refine ⟨(dz _ sub).1,?_⟩
  rw [pow_add,div_mul_eq_div_div,← show step q d = q.T / 2^top d from rfl]
  rw [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  simpa only [smul_smul,div_eq_inv_mul,mul_one] using!
    (dz _ sub).2.scomp u (((hasDerivAt_id' u).const_add (k:ℝ)).div_const ((2:ℝ)^l))

def starts (q : Query) (d : Data) (l : ℕ) (b : ℕ → ℝ) : Domains := fun j x =>
  if j < l then valid x ∧ ∃ f, Track q d l f ∧ ∃ k, k + 2^j ≤ 2^l ∧ dist x (f k) ≤ b k
  else domain d (j-l) x

def follows (q : Query) (d : Data) (l : ℕ) (b : ℕ → ℝ) (j : ℕ) (x y : Z) :=
  valid y ∧ ∀ f, Track q d l f → ∀ k, k + 2^j ≤ 2^l → dist x (f k) ≤ b k →
    dist y (f (k+2^j)) ≤ b (k+2^j)

def stops (q : Query) (d : Data) (l : ℕ) (b : ℕ → ℝ) : Links := fun j x y =>
  if j < l then follows q d l b j x y else link d (j-l) x y

private theorem anchor (h : Pass q d) (pos : 0 ≤ b 0) (hj : j ≤ l)
    (hx : starts q d l b j x) :
    valid x ∧ ∃ f, Track q d l f ∧ ∃ k, k + 2^j ≤ 2^l ∧ dist x (f k) ≤ b k := by
  by_cases lt : j < l
  · simpa [starts,lt] using hx
  obtain rfl := le_antisymm hj (not_lt.mp lt)
  simp only [starts,lt,↓reduceIte,Nat.sub_self] at hx
  obtain ⟨f,hf,init⟩ := track h hx j
  exact ⟨hx.1,f,hf,0,by simp,by simpa [init] using pos⟩

private theorem exit (h : Pass q d) (pos : 0 ≤ b 0) (small : b (2^l) ≤ noise d)
    (hj : j ≤ l) (hx : starts q d l b j x) (hy : follows q d l b j x y) :
    stops q d l b j x y := by
  by_cases lt : j < l
  · simpa [stops,lt] using hy
  obtain rfl := le_antisymm hj (not_lt.mp lt)
  simp only [starts,stops,lt,↓reduceIte,Nat.sub_self] at hx ⊢
  obtain ⟨f,hf,init⟩ := track h hx j
  have e := hy.2 f hf 0 (by simp) (by simpa [init] using pos)
  rw [zero_add,hf.finish,init,dist_comm] at e
  exact h.robust.ball x y hx hy.1 (e.trans small)

theorem splice (h : Pass q d) (pos : 0 ≤ b 0) (small : b (2^l) ≤ noise d) :
    Chain q d.answer (top d+l) (starts q d l b) (stops q d l b) := by
  have half (i : ℕ) : (2:ℕ)^(i+1) = 2^i+2^i := by ring
  have high (i) (lo : l ≤ i) (hi : i < top d+l) : i-l < top d ∧ i+1-l = i-l+1 :=
    ⟨by omega,by omega⟩
  refine ⟨by simpa [starts] using h.launch,?_,?_,?_,by simpa [stops,readout] using h.last⟩
  · intro i hi u hu
    by_cases lt : i < l
    · obtain ⟨vu,f,hf,k,hk,e⟩ := anchor h pos lt hu
      rw [half,← add_assoc] at hk
      rw [starts,ite_eq_left lt]
      exact ⟨vu,f,hf,k,(Nat.le_add_right ..).trans hk,e⟩
    obtain ⟨le,eq⟩ := high i (not_lt.mp lt) hi
    simp only [starts,lt,show ¬ i+1 < l by omega,↓reduceIte,eq] at hu ⊢
    exact h.nest _ le u hu
  · intro i hi u v hu hv
    by_cases lt : i < l
    · obtain ⟨_,f,hf,k,hk,e⟩ := anchor h pos lt hu
      rw [half,← add_assoc] at hk
      rw [stops,ite_eq_left lt] at hv
      rw [starts,ite_eq_left lt]
      exact ⟨hv.1,f,hf,k+2^i,hk,hv.2 f hf k ((Nat.le_add_right ..).trans hk) e⟩
    obtain ⟨le,eq⟩ := high i (not_lt.mp lt) hi
    simp only [starts,stops,lt,show ¬ i+1 < l by omega,↓reduceIte,eq] at hu hv ⊢
    exact h.middle _ le u v hu hv
  · intro i hi u v w hu hv hw
    by_cases lt : i < l
    · rw [stops,ite_eq_left lt] at hv hw
      refine exit h pos small lt hu ⟨hw.1,?_⟩
      intro f hf k hk e
      rw [half,← add_assoc] at hk ⊢
      exact hw.2 f hf _ hk (hv.2 f hf k ((Nat.le_add_right ..).trans hk) e)
    obtain ⟨le,eq⟩ := high i (not_lt.mp lt) hi
    simp only [starts,stops,lt,show ¬ i+1 < l by omega,↓reduceIte,eq] at hu hv hw ⊢
    exact h.double _ le u v w hu hv hw

end ThreeBody.EndpointDiscovery.Buffer
