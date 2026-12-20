import ThreeBody.EightSuspension
import ThreeBody.EightTilt

namespace Review.Eight
open MeasureTheory Filter ThreeBody.EightSuspension

-- TB-150. The section is parametrized in turns. Require a single chart
-- covering the physical image and carrying both actions, even for β = 0.
theorem suspension {X : Type*} (F R : ℝ → X → X)
    (S : (Fin 2 → ℝ) → ℝ → ℝ → X) (ω : Fin 2 → ℝ) (τ β : ℝ) (ht : 0 < τ)
    (r a u v : (Fin 2 → ℝ) → ℝ)
    (flow : ∀ q s b t, F t (S q s b) = S q (s+t) b)
    (rot : ∀ q s b c, R c (S q s b) = S q s (b+c))
    (turn : ∀ q s b, S q s (b+1) = S q s b)
    (base : ∀ q s b (m : Fin 2 → ℤ), S (q + fun i => (m i : ℝ)) s b = S q s b)
    (seam : ∀ q s b, S q (s + r q) b = S (q + ω) s (b + a q))
    (roof : ∀ q, r q = τ + u (q + ω) - u q)
    (spin : ∀ q, a q = β + v (q + ω) - v q)
    (pu : ∀ q (m : Fin 2 → ℤ), u (q + fun i => (m i : ℝ)) = u q)
    (pv : ∀ q (m : Fin 2 → ℤ), v (q + fun i => (m i : ℝ)) = v q) :
    ∃ K : (Fin 2 → ℝ) → ℝ → ℝ → X,
      (∀ x y z (m : Fin 2 → ℤ), K (x + fun i => (m i : ℝ)) y z = K x y z) ∧
      (∀ x y z, K x (y+1) z = K x y z) ∧
      (∀ x y z, K x y (z+1) = K x y z) ∧
      (∀ x y z t b, R b (F t (K x y z)) =
        K (x + (t/τ) • ω) (y+t/τ) (z+β*(t/τ)+b)) ∧
      (∀ q s b, ∃ x y z, K x y z = S q s b) := by
  exact ⟨_, straighten S ω τ β u v F R ht flow rot turn base r a seam roof spin pu pv⟩

theorem aperiodic {X : Type*} (f : ℝ → X) (τ w : ℝ) (ht : 0 < τ)
    (irr : ∀ k m : ℤ, k ≠ 0 → w * k ≠ m)
    (finite : {p : ℝ × ℝ | ∃ t, f t = f 0 ∧
      p = (Int.fract (t/τ), Int.fract (w*(t/τ)))}.Finite) :
    ∀ T : ℝ, T ≠ 0 → ¬ Function.Periodic f T :=
  fun _ h => no_period f ht irr finite h

theorem oracleAllowance (E H M L δ η ε r : ℝ) (big : 1 ≤ E)
    (hh : 0 ≤ H) (hH : H ≤ E) (hm : 0 ≤ M) (hM : M ≤ E) (hL : L ≤ E)
    (hr : 0 < r) (small : 16 * E^4 * r ≤ 1)
    (init : δ ≤ r^2) (res : η ≤ r^2) (kernel : ε ≤ r^2) :
    2 * (M*δ + H*(ε*r + M*(η + L*r^2))) < r :=
  margin big hh hH hm hM hL hr small init res kernel

-- Local estimates, including all precision and cost obligations, are
-- external. Check that the SAME budget and compact set work at all depths.
theorem common (L A : Set (Fin 2 → ℝ)) (I : (Fin 2 → ℝ) → Set (Fin 4 → ℝ))
    (f : (Fin 2 → ℝ) × (Fin 4 → ℝ) × (Fin 2 → ℝ) → (Fin 8 → ℝ))
    (S : ℕ → Set (Fin 8 → ℝ)) (a : ℕ → Fin 8 → ℤ)
    (hl : 0 < volume L) (ha : 0 < volume A) (hi : ∀ l ∈ L, 0 < volume (I l))
    (change : ∀ U, volume U = 0 → volume (f ⁻¹' U) = 0)
    (cover : ∀ l ∈ L, ∀ q ∈ I l, ∀ b ∈ A, ∃ j, f (l,q,b) ∈ S j)
    (compact : ∀ j, IsCompact (S j))
    (box : ∀ j, ∀ x ∈ S j, ∀ i, (a j i : ℝ) ≤ x i ∧ x i < a j i + (1:ℝ))
    (RealDates : ℕ → (Fin 8 → ℝ) → Prop)
    (GridDates : ℕ → ℕ → (Fin 8 → ℝ) → Prop)
    (localReal : ∀ j, ∀ x ∈ S j, RealDates j x)
    (near : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S j, ∀ B : ℕ, ∀ y,
      ((2:ℝ)^(B/5))^4 * ‖x-y‖ < ε → GridDates j B y) :
    ∃ j, IsCompact (S j) ∧ 0 < volume (S j) ∧ (∀ x ∈ S j, RealDates j x) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop,
        ∃ G : Finset (Fin 8 → Fin (2^B)), η * ((2:ℝ)^B)^8 ≤ G.card ∧
          ∀ i ∈ G, GridDates j B (fun k => (a j k : ℝ) + (i k).val * (1/2^B)) := by
  obtain ⟨j,hj⟩ := uniform L A I f S hl ha hi change cover
  obtain ⟨ε,he,h⟩ := near j
  exact ⟨j, compact j, hj, localReal j, grid (a := fun i => a j i)
    (fun x hx i _ => box j x hx i) hj he (GridDates j) h⟩

end Review.Eight

namespace Review.SpatialEight
open ThreeBody.EightSuspension MeasureTheory Filter

-- TB-171. Use the wider full-return brackets of Maissouradze §12.4.
-- Signs refer to the transverse Hessian determinant, not the action index.
theorem poles {x y z s p q r : ℝ}
    (first : x < -223/1000) (second : 603/1000 < y)
    (third : -62/1000 < z ∧ z < -61/1000)
    (scale : 0 < s) (rank : p*r - q^2 ≠ 0) :
    let a := s/x
    let b := s/y
    let c := s/z
    (b-a)*(c-a) < 0 ∧ 0 < (a-b)*(c-b) ∧ 0 < (a-c)*(b-c) ∧
      Matrix.det !![p,q,0; q,r,0; 0,0,-((a-b)+(c-b))/2] ≠ 0 ∧
      Matrix.det !![p,q,0; q,r,0; 0,0,-((a-c)+(b-c))/2] ≠ 0 := by
  obtain ⟨h,i,j,_⟩ := ThreeBody.EightTilt.axes (x := x) (y := y) (z := z)
    (by linarith) (by linarith) (by linarith) scale
  simp only [div_eq_mul_inv s]
  exact ⟨h,i,j,ThreeBody.EightTilt.twist rank i,ThreeBody.EightTilt.twist rank j⟩

theorem no_mixed (a b c : ℝ)
    (invariant : ∀ x y z : ℝ,
      a*x+b*y+c*z = a*(-x)+b*(-y)+c*z ∧ a*x+b*y+c*z = a*x+b*(-y)+c*(-z)) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  ThreeBody.EightTilt.mixed (fun x y z => (invariant x y z).1)
    (fun x y z => (invariant x y z).2)

theorem oscillator (a b ν u v : ℝ) (hu : ν*u = b) (hv : ν*v = a)
    (X Y : ℝ → ℝ) (dx : ∀ t, HasDerivAt X (Y t) t)
    (dy : ∀ t, HasDerivAt Y (-X t) t) :
    ∃ F : ℝ → ℝ → ℝ, ∀ t, HasDerivAt (fun s => F (X s) (Y s))
      (-ν/8 * (X t^2 + Y t^2) * (u*X t^2 + v*Y t^2) -
        (-((a+b)/2)/2) * ((X t^2 + Y t^2)/2)^2) t :=
  ⟨fun x y => (b-a)/16 * (x^2+y^2) * (x*y),
    fun t => ThreeBody.EightTilt.quartic hu hv (dx t) (dy t)⟩

-- Levels (energy and spin magnitude), six section coordinates, time,
-- axial angle and two spin directions. The local analytic inputs are explicit.
theorem common (L : Set (Fin 2 → ℝ)) (A : Set (Fin 4 → ℝ))
    (I : (Fin 2 → ℝ) → Set (Fin 6 → ℝ))
    (f : (Fin 2 → ℝ) × (Fin 6 → ℝ) × (Fin 4 → ℝ) → (Fin 12 → ℝ))
    (S : ℕ → Set (Fin 12 → ℝ)) (a : ℕ → Fin 12 → ℤ)
    (hl : 0 < volume L) (ha : 0 < volume A) (hi : ∀ l ∈ L, 0 < volume (I l))
    (change : ∀ U, volume U = 0 → volume (f ⁻¹' U) = 0)
    (cover : ∀ l ∈ L, ∀ q ∈ I l, ∀ b ∈ A, ∃ j, f (l,q,b) ∈ S j)
    (compact : ∀ j, IsCompact (S j))
    (box : ∀ j, ∀ x ∈ S j, ∀ i, (a j i : ℝ) ≤ x i ∧ x i < a j i + (1:ℝ))
    (RealDates : ℕ → (Fin 12 → ℝ) → Prop)
    (GridDates : ℕ → ℕ → (Fin 12 → ℝ) → Prop)
    (localReal : ∀ j, ∀ x ∈ S j, RealDates j x)
    (near : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S j, ∀ B : ℕ, ∀ y,
      ((2:ℝ)^(B/5))^4 * ‖x-y‖ < ε → GridDates j B y) :
    ∃ j, IsCompact (S j) ∧ 0 < volume (S j) ∧ (∀ x ∈ S j, RealDates j x) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop,
        ∃ G : Finset (Fin 12 → Fin (2^B)), η * ((2:ℝ)^B)^12 ≤ G.card ∧
          ∀ i ∈ G, GridDates j B (fun k => (a j k : ℝ) + (i k).val * (1/2^B)) := by
  obtain ⟨j,hj⟩ := uniform L A I f S hl ha hi change cover
  obtain ⟨ε,he,h⟩ := near j
  exact ⟨j, compact j, hj, localReal j, grid (a := fun i => a j i)
    (fun x hx i _ => box j x hx i) hj he (GridDates j) h⟩

end Review.SpatialEight
