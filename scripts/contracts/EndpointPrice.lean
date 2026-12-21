import Endpoints
import ThreeBody.EndpointPrice

namespace Review.Price
open ThreeBody BlockCheck BlockArc EndpointDomain EndpointPrice
open EndpointRelation (start)

-- Every premise concerns just the launch, the lifted field and at
-- most three test states. No existence promise or supplied itinerary.
theorem flight (q : Query) (c : Data) (K : Z → Prop) (B : Prefix) (U : Pair)
    (d b : ℕ) (mass : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (safe : BlockLearn.Cell.Safe q.m (step q c) c.R)
    (init : valid (start q) ∧ ‖start q‖ ≤ (c.R:ℝ))
    (cover : ∀ x, valid x → ‖x‖ ≤ (c.R:ℝ) → EndpointDiscovery.Equations.guard q c d b x → K x)
    (root : 1 ≤ B (top c) (start q))
    (rim : ∀ x, K x → (c.R:ℝ) ≤ ‖x‖ + 1 → B 0 x ≤ 0)
    (cell : ∀ x y, K x → K y →
      (∀ i, |jet q c x i - y i| ≤ (c.R:ℝ) * (1/2^c.order)) → U 0 x y ≤ 0)
    (left : ∀ j < top c, ∀ x, K x → B (j+1) x ≤ B j x)
    (right : ∀ j < top c, ∀ x y, K x → K y → B (j+1) x ≤ U j x y + B j y)
    (join : ∀ j < top c, ∀ x y z, K x → K y → K z →
      U (j+1) x z ≤ U j x y + U j y z)
    (last : ∀ y, K y → ∀ i, |y (.inl i) - (c.answer i : ℝ)| ≤
      1/(10*2^q.p) + U (top c) (start q) y) : predicts q c.answer := by
  have tests : Rules q c K B U (1/(10*2^q.p)) 0 := by
    constructor <;> simp only [add_zero] <;> assumption
  obtain ⟨x,v,h,unique,err⟩ := EndpointPrice.sound mass apart safe init cover tests
  exact ⟨x,v,(arc ..).mp h,fun y u g => unique y u ((arc ..).mpr g),(readout ..).mp err⟩

theorem margin (q : Query) (c : Data) (K : Z → Prop) (B : Prefix) (U : Pair)
    (τ e : ℝ) (base : Rules q c K B U τ 0) (pos : 0 < e)
    (room : 1 + 2 * 2^(top c) * e ≤ B (top c) (start q)) :
    ∃ F G, Rules q c K F G (τ + 2 * 2^(top c) * e) e :=
  ⟨_,_,tighten base pos.le room⟩

theorem orientation (u w y a t : ℝ) (accepted : u+w ≤ 0)
    (same : |y-a| ≤ t+(u+w)) (opposite : |-y-a| ≤ t+(u-w)) :
    w ≤ t - |y| := by
  linarith [sign_cost accepted same opposite]

theorem shadow (u v w y z a t L ε : ℝ) (δ : ℝ)
    (first : u ≤ 0) (second : v ≤ 0) (read : |y-a| ≤ t+u) (test : |z-a| ≤ t+w)
    (change : w-v ≤ L*ε) (gap : 2*t+δ ≤ |y-z|) : δ ≤ L*ε := by
  linarith [separation first second read test change]

theorem exact_join (a b L z w r : ℝ) (nz : 0 ≤ z) (est : z ≤ a+L*b)
    (hw : 0 ≤ w) (gain : 1 ≤ L^2) :
    w*z^2 - 2*r ≤ (3*w*L^2*b^2-r) + (3*w*L^2*a^2-r) := by
  apply square_join (e := 0) (L := L) nz (by simpa) hw _ le_rfl (by simp)
  exact le_mul_of_one_le_right (by positivity) gain

theorem middle (u v L b w r s : ℝ) (pos : 0 < w)
    (pay : L^2 ≤ 4*w*s) (err : u ≤ v+L*b-r-s) :
    u ≤ (w*b^2-r)+v := square_right pos pay err

end Review.Price
