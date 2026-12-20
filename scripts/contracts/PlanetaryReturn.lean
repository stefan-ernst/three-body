import ThreeBody.PlanetaryReturn

noncomputable section
namespace Review.PlanetaryReturn
open ThreeBody.PlanetaryReturn Filter Topology

-- The same two generators must work for all derivations of the
-- indicated oscillator and cubic, before restricting the mass ratio.
theorem generators {K : Type} [Field K] [CharZero K] (l h : K)
    (hl : l ≠ 0) (hd : 4*l-1 ≠ 0) (x p z w : K) :
    ∃ S U : K, ∀ D B : Derivation ℤ K K,
      D l = 0 → D h = 0 → B l = 0 →
      D x = p → D p = -x → D z = w → D w = -l*z →
      B x = 0 → B p = -3*x^2-3*l*z^2/2 → B z = 0 → B w = -3*l*x*z →
      D S/(6*(4*l-1)) = -x^3-3*l*x*z^2/2 ∧
      (let X := (x^2+p^2)/2; let Y := (l*z^2+w^2)/2
       3*x^4/2 + 3*l*x^2*z^2 - 3*l*h*z^4/8 +
         B S/(12*(4*l-1)) - D U/(64*l*(4*l-1)) =
         -(3*X^2/2 + 3*(7*l-1)/(2*(4*l-1))*X*Y +
           9*(h*(4*l-1)+l*(8*l-3))/(16*l*(4*l-1))*Y^2)) := by
  refine ⟨cubic l x p z w,quartic l h x p z w,?_⟩
  intro D B dl dh bl dx dp dz dw bx bp bz bw
  exact ⟨third D l x p z w hd dl dx dp dz dw,
    fourth D B l h x p z w hl hd dl dh bl dx dp dz dw bx bp bz bw⟩

def L (m : ℝ) := (4+8*m)/(4+m)
def change (m : ℝ) :=
  let l := L m
  2*(3*(7*l-1)/(2*(4*l-1))) -
    2*(9*((1+2*m)*(4*l-1)+l*(8*l-3))/(16*l*(4*l-1))) - 3

theorem coefficients (m : ℝ) (hm : 0 < m) :
    change m = -(279*m*(4+m))/(32*(12+31*m)) ∧ change m < 0 :=
  twist hm

theorem control : L 10 = 6 ∧ change 10 = -1395/368 := reference

theorem polar (m e a W : ℝ) (hm : 0 < m) (he : 0 < e) (lt : e < 1)
    (ha : 0 < a) (hw : 2*a ≤ W)
    (S : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (bracket : ∀ X ∈ S, ∀ Y ∈ S, X * Y - Y * X ∈ S) :
    let c := -2 * (Real.pi:ℂ) * Complex.I * ↑((L m-1)/Real.sqrt (1-e^2)) * W
    c ≠ 0 ∧ (!![0,c;0,0] ∈ S → !![0,0;c,0] ∈ S → ∀ x y z : ℂ, !![x,y;z,-x] ∈ S) :=
  shears hm he lt ha hw S bracket

theorem angle (a b ω : ℝ) (X : ℝ → ℝ) (zero : X 0 = 0) (dx : HasDerivAt X (-ω) 0) :
    HasDerivAt (fun i => 2*Real.pi*ω*((1-a*X i-2*b*(ω*i))/(1-3*X i-a*(ω*i))))
      (2*Real.pi*ω^2*(2*a-2*b-3)) 0 :=
  radial a b ω X zero dx

-- A rational frequency is allowed. The analytic estimates come
-- before the nonzero conclusion, and the cubic change is arbitrary.
theorem tested (m : ℝ) (hm : 0 < m) (small : m < 1/3) (ρ c : ℝ → ℂ) :
    let r := Complex.exp ((Real.sqrt (L m):ℂ) * (2 * Real.pi * Complex.I))
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 → r^k ≠ 1) ∧
    (Tendsto ρ (𝓝[>] 0) (𝓝 r) →
     Tendsto (fun ε => c ε / (ε:ℂ)) (𝓝[>] 0)
       (𝓝 (Complex.I*r*↑(2*Real.pi*L m*change m))) →
     ∀ᶠ ε in 𝓝[>] (0:ℝ), (∀ k : ℕ, 1 ≤ k → k ≤ 4 → ρ ε ^ k ≠ 1) ∧
       ∀ u : ℂ, c ε + (ρ ε ^ 2 * (ρ ε)⁻¹ - ρ ε)*u ≠ 0) := by
  refine ⟨fun k lo hi => orders hm small k (Finset.mem_Icc.mpr ⟨lo,hi⟩),?_⟩
  intro lin cub
  exact (survives hm small (c := c) lin cub).mono fun _ h =>
    ⟨fun k lo hi => h.1 k (Finset.mem_Icc.mpr ⟨lo,hi⟩),h.2⟩

end Review.PlanetaryReturn
