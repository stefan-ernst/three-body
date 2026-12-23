import ThreeBody.GramNormal

namespace Review.GramNormal
open Matrix ThreeBody ThreeBody.GramNormal

open LaunchVariation in
theorem curvature {m : Body → ℝ} {I : Set ℝ} {x v : Path 3}
    (h : Solves m I x v) (s : ℝ) (hs : s ∈ I) :
    HasDerivAt (fun r => pair m (x r) (x r)) (2 * pair m (x s) (v s)) s ∧
    HasDerivAt (fun r => 2 * pair m (x r) (v r))
      (4 * energy m (x s) (v s) +
        2 * (binding m (x s) 0 1 + binding m (x s) 0 2 + binding m (x s) 1 2)) s :=
  moment h hs

variable {d k : ℕ} {t : ℝ}

def derivative {m n : ℕ} (x : ℝ → Mat m n) (v : Mat m n) (s : ℝ) :=
  ∀ i j, HasDerivAt (fun u => x u i j) (v i j) s

theorem frame (J L : Mat 4 4) (F : ℝ → Mat 4 d) (Z : Mat d k)
    (ham : J * L = -(Lᵀ * J)) (ker : (F t)ᵀ * J * F t * Z = 0)
    (f : derivative F (L * F t) t) :
    (F t)ᵀ * (J * F t * Z) = 0 ∧
    derivative (fun s => J * F s * Z) (-(Lᵀ * (J * F t * Z))) t :=
  adjoint J L F Z ham ker f

theorem frozen (L A : Mat 4 4) (F : Mat 4 d) (N : ℝ → Mat 4 k) (E : ℝ → Mat 4 4)
    (ann : Fᵀ * N t = 0) (n : derivative N (-(Lᵀ * N t)) t)
    (e : derivative E (L * E t + E t * Lᵀ + A * (F * Fᵀ) + F * Fᵀ * Aᵀ) t) (i j : Fin k) :
    HasDerivAt (fun s => ((N s)ᵀ * E s * N s) i j) 0 t :=
  invariant L A F N E ann n e i j

theorem initial (F : Mat 4 d) (D : Mat d 4) (N M : Mat 4 k) (E : Mat 4 4)
    (basis : M * Nᵀ = 1 - F * D) (sym : Eᵀ = E) :
    let Y := E * Dᵀ - (1/2 : ℝ) • (F * D * E * Dᵀ)
    E = Y * Fᵀ + F * Yᵀ + M * (Nᵀ * E * N) * Mᵀ :=
  ThreeBody.GramNormal.split F D N M E basis sym

theorem forcing (F : Mat 4 d) (D : Mat d 4) (N M : Mat 4 k)
    (L : Mat 4 4) (V : Mat 4 k) (basis : M * Nᵀ = 1 - F * D)
    (dual : (-(Lᵀ * N))ᵀ * M + Nᵀ * V = 0) :
    V = L * M - F * (D * (L * M - V)) :=
  defect F D N M L V basis dual

theorem ambient (F Y : ℝ → Mat 4 d) (M : ℝ → Mat 4 k) (B : Mat d k)
    (C : Mat k k) (L A : Mat 4 4) (sym : Cᵀ = C)
    (f : derivative F (L * F t) t) (m : derivative M (L * M t - F t * B) t)
    (y : derivative Y (L * Y t + A * F t + M t * C * Bᵀ) t) :
    let E := fun s => Y s * (F s)ᵀ + F s * (Y s)ᵀ + M s * C * (M s)ᵀ
    derivative E (L * E t + E t * Lᵀ + A * (F t * (F t)ᵀ) + F t * (F t)ᵀ * Aᵀ) t :=
  reconstitute F Y M B C L A sym f m y

end Review.GramNormal
