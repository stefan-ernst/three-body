import ThreeBody.RadialTransport

namespace Review.RadialTransport
open ThreeBody ThreeBody.LaunchVariation ThreeBody.RadialTransport Matrix

variable {m : Body → ℝ} {I : Set ℝ} {x v u w y z : Path 3} {s t : ℝ}

noncomputable def term (m : Body → ℝ) (p u : Triple) (a b : Fin 3) (i j : Body) :=
  3*m i*m j*(p j a-p i a)*(p j b-p i b)*dot (p j-p i) (u j-u i) /
    separation (p i) (p j)^5

theorem newton (H : Solves m I x v) (A : Tangent m I x u w)
    (ht : t ∈ I) (a b : Fin 3) :
    HasDerivAt (fun r => ∑ i, m i * (x r i a*w r i b - v r i a*u r i b))
      (term m (x t) (u t) a b 0 1 + term m (x t) (u t) a b 0 2 +
       term m (x t) (u t) a b 1 2) t :=
  mixed_rate H A ht a b

theorem transverse (F Y : Matrix (Fin 4) (Fin 3) ℝ)
    (J : Matrix (Fin 4) (Fin 4) ℝ) (hj : Jᵀ = -J) :
    Y * (Fᵀ * J * F) = (Y * Fᵀ + F * Yᵀ) * J * F + F * (Fᵀ * J * Y)ᵀ :=
  (spin_image F Y J hj).symm

theorem kernel {d : ℕ} (F Y : Matrix (Fin 4) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin 4) ℝ) (ha : A * F = 1) :
    Y * Fᵀ + F * Yᵀ = 0 ↔
      ∃ R : Matrix (Fin d) (Fin d) ℝ, Rᵀ = -R ∧ Y = F * R :=
  gram_kernel F Y A ha

theorem axis (q h : Fin 4 → ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : ∀ i j, S i j = h i*q j + q i*h j) (hq : q ⬝ᵥ q ≠ 0) (i : Fin 4) :
    h i = (S.mulVec q i - q i * (q ⬝ᵥ S.mulVec q) / (2*(q ⬝ᵥ q))) / (q ⬝ᵥ q) :=
  axial q h S hs hq i

theorem blind (p a : Triple) (hp : ∀ i, p i 2 = 0)
    (ha : ∀ i, a i 0 = 0 ∧ a i 1 = 0) (i j : Body) :
    dot (p j-p i) (a j-a i) = 0 :=
  vertical_blind p a hp ha i j

noncomputable def impulse (m : Body → ℝ) (p : Triple) (i j : Body) : Triple := fun l k =>
  (if l = j then (p j k-p i k)/m j else 0) - (if l = i then (p j k-p i k)/m i else 0)

theorem dual (H : Solves m I x v) (A : Tangent m I x u w) (B : Tangent m I x y z)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (i j : Body) (hy : y s = 0) (hz : z s = impulse m (x s) i j) :
    pair m (u t) (z t) - pair m (w t) (y t) = dot (x s j-x s i) (u s j-u s i) :=
  kick_dual H A B ho hc hs ht i j hy hz

theorem exchange (H : Solves m I x v) (A : Tangent m I x u w) (B : Tangent m I x y z)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (i j k l : Body) (hy : y s = 0) (hz : z s = impulse m (x s) i j)
    (hu : u t = 0) (hw : w t = impulse m (x t) k l) :
    radial (x t) (y t) k l = -radial (x s) (u s) i j :=
  reciprocity H A B ho hc hs ht i j k l hy hz hu hw

theorem scaling (H : Solves m I x v) :
    Tangent m I x (fun r i k => 2*x r i k - 3*r*v r i k)
      (fun r i k => -v r i k - 3*r*accel m (x r) i k) :=
  similarity H

end Review.RadialTransport
