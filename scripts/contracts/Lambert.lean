import Newton
import ThreeBody.Lambert

/- R23. Unpack the physical and analytic inputs to the obstruction.
In particular the comparison at the complex scale is a premise, not
a claim that the kernel derived the short branch from the equations. -/
noncomputable section
namespace Review.Lambert
open ThreeBody Filter Topology

abbrev E := State × State
abbrev R := Fin 9 → ℝ

def flight (m : Fin 3 → ℝ) (q : E) (T : ℝ) (x v : History) :=
  0 < T ∧ (∃ I, IsOpen I ∧ IsPreconnected I ∧ 0 ∈ I ∧ T ∈ I ∧ newton m I x v) ∧
  (∀ k, ∑ i, m i * v 0 i k = 0) ∧
  (∃ a, ∀ i, q.1 i = x 0 i + a) ∧ (∃ b, ∀ i, q.2 i = x T i + b)

private theorem arc (m q T x v) : flight m q T x v ↔ ThreeBody.Lambert.Arc m q T x v := by
  simp only [flight, ThreeBody.Lambert.Arc, equations, weighted, funext_iff, Pi.zero_apply]

def pairing (m : Fin 3 → ℝ) (v u : State) := ∑ i, m i * ∑ k, v i k * u i k

def minor (J : R →ₗ[ℝ] E) (L : E →ₗ[ℝ] R) :=
  (LinearMap.toMatrix' (L.comp J)).det

-- Independent binomial computation in research/lambert.py, rather than
-- the differential recurrence of LambertJet. Fix the normalization too.
def reference : List (List ℚ) :=
  [[0, 0, 0, 3, 0, 1, 0, 0, 0],
   [2, 1/4, 0, -7/6, -13/3, -11/12, -3/8, 10/3, 1/2],
   [1/4, 1/16, -1/12, -1/20, -9/20, -2/45, -13/240, 1/4, 3/40],
   [17/160, 1/40, -3/80, -769/40320, -1249/6720, -73/6720, -227/13440, 3/32, 27/1120],
   [487/8960, 457/35840, -177/8960, -22069/2419200, -6281/67200, -1861/403200,
    -4093/537600, 719/16128, 599/53760],
   [2243/71680, 263/35840, -207/17920, -12289/2433024, -3780047/70963200,
    -221/92160, -287929/70963200, 58117/2365440, 11939/1971200],
   [87207/4505600, 572629/126156800, -45503/6307840, -558833/183456000,
    -325155961/9934848000, -67283473/48432384000, -136643993/57401344000,
    242133/16400384, 45531/12615680],
   [123616063/9840230400, 1035467/351436800, -7728657/1640038400, -8027329853/4132896768000,
    -8737786979/413289676800, -10175059/11808276480, -18905063/12716605440,
    215541661/22960537600, 261966057/114802688000],
   [7751531771/918421504000, 50862207/25690112000, -3756206843/1180827648000,
    -110802573263/86031728640000, -310774443389/21956014080000, -393450318013/702592450560000,
    -2725771087967/2810369802240000, 213129841/34314649600, 46953426873/31226331136000]]

set_option maxHeartbeats 4000000 in
theorem agreement : reference = LambertJet.table := by decide +kernel

theorem obstruction (m : Fin 3 → ℝ) {U V : Set E} (C : E → E →ₗ[ℝ] R)
    (conn : IsPreconnected U) (op : IsOpen V) (sub : V ⊆ U)
    (free : ∀ p ∈ V, Function.Injective (fun z : V3 × V3 × V3 =>
      ((fun i => cross z.1 (p.1 i) + z.2.1), (fun i => cross z.1 (p.2 i) + z.2.2))))
    (short : ∀ p ∈ V, ∃ F : ℝ → E → ℝ,
      (∀ᶠ t in 𝓝[>] 0, ∃ x v, flight m p (2*t) x v ∧ ∀ u,
        F t u = t * (pairing m (v (2*t)) u.2 - pairing m (v 0) u.1)) ∧
      ∀ u (i : Fin 9), Tendsto (fun t =>
        (F t u - ∑ j ∈ Finset.Iio i, t^(2*j.val) * C p u j) / t^(2*i.val))
        (𝓝[>] 0) (𝓝 (C p u i)))
    (analytic : ∀ J, AnalyticOnNhd ℝ (fun p => minor J (C p)) U)
    {D : Set ℂ} {e : ℂ} (hc : IsPreconnected D) (he : e ∈ D) (hz : 0 ∈ D)
    (A : ℂ → Matrix (Fin 9) (Fin 9) ℂ)
    (ha : AnalyticOnNhd ℂ (fun z => (A z).det) D)
    (limit : A 0 = (Rat.castHom ℂ).mapMatrix (LambertJet.matrix reference))
    (slice : ∃ᶠ z in 𝓝[≠] e, ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H Set.univ ∧
      H Complex.I = (A z).det ∧ ∀ r : ℝ, ∃ (p : ℝ → E) (J : R →ₗ[ℝ] E) (b : ℂ),
        (∀ᶠ δ in 𝓝[>] 0, p δ ∈ U) ∧
        Tendsto (fun δ : ℝ => b * ↑(minor J (C (p δ)) / δ^6)) (𝓝[>] 0) (𝓝 (H r)))
    (X : E → E) (cont : ContinuousOn X V)
    (field : ∀ p ∈ V, ∀ T x v, flight m p T x v →
      pairing m (v 0) (X p).1 = pairing m (v T) (X p).2)
    (q : E) (hq : q ∈ V) (i j : Fin 3) :
    (∑ k, (q.1 j k - q.1 i k) * ((X q).1 j k - (X q).1 i k)) = 0 ∧
    (∑ k, (q.2 j k - q.2 i k) * ((X q).2 j k - (X q).2 i k)) = 0 := by
  simp only [arc] at short field
  rw [agreement] at limit
  obtain ⟨J,w⟩ := ThreeBody.Lambert.real_minor (U := U) (C := C) hc he hz A ha limit slice
  exact ThreeBody.Lambert.no_shape (m := m) (C := C) (J := J)
    conn op sub free short (analytic J) w cont field hq i j

theorem size {k : ℕ} (J : R →ₗ[ℝ] E) (L : E →ₗ[ℝ] R)
    (S : E →ₗ[ℝ] Fin k → ℝ) (factor : ∀ v, S v = 0 → L v = 0)
    (nz : minor J L ≠ 0) : 9 ≤ k :=
  ThreeBody.Lambert.scalars S factor nz

end Review.Lambert
