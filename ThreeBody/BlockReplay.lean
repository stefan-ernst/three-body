module
public import ThreeBody.BlockCollect

/-! TB-85. The collected replay is extensionally the original checker on
every depth-zero candidate, including repeated powers and nonunit widths. -/
@[expose] public section
namespace ThreeBody.BlockCheck.Collect
open BlockTrain BlockArc BlockColumns

abbrev Models (s : Terms) (p : Poly 0) := Same s (raw p)
variable {s t : Terms} {p q : Poly 0}

theorem add_ok (a : Models s p) (b : Models t q) : Models (s ++ t) (p ++ q) := by
  simpa only [Models,raw,List.map_append] using a.append b

theorem mul_ok (a : Models s p) (b : Models t q) : Models (mul s t) (Poly.mul p q) := by
  rw [Models,raw_mul,mul_eq]
  exact (collected _).trans (a.cross b)

def scale (r : ℚ) (s : Terms) := mul (raw (Poly.const r)) s
def sub (s t : Terms) := s ++ scale (-1) t
def cube (s : Terms) := mul (mul s s) s
def three (f : Body → Terms) := f 0 ++ f 1 ++ f 2
def coords (f : Coord → Terms) :=
  three (fun i => three fun k => f (.inl (.inl (i,k)))) ++
  three (fun i => three fun k => f (.inl (.inr (i,k)))) ++
  three (fun i => f (.inr i))

theorem scale_ok (r : ℚ) (a : Models s p) : Models (scale r s) (Poly.scale r p) :=
  mul_ok (Same.refl _) a
theorem sub_ok (a : Models s p) (b : Models t q) : Models (sub s t) (Poly.sub p q) :=
  add_ok a (scale_ok _ b)
theorem cube_ok (a : Models s p) : Models (cube s) (BlockColumns.cube p) :=
  mul_ok (mul_ok a a) a
theorem three_ok {f : Body → Terms} {g : Body → Poly 0} (h : ∀ i, Models (f i) (g i)) :
    Models (three f) (sum3 g) := add_ok (add_ok (h _) (h _)) (h _)
theorem coords_ok {f : Coord → Terms} {g : Coord → Poly 0} (h : ∀ i, Models (f i) (g i)) :
    Models (coords f) (sumZ g) :=
  add_ok (add_ok (three_ok fun i => three_ok fun j => h (.inl (.inl (i,j))))
    (three_ok fun i => three_ok fun j => h (.inl (.inr (i,j))))) (three_ok fun i => h (.inr i))

def fieldTerms (m : Body → ℚ) (z : Coord → Terms) : Coord → Terms
  | .inl (.inl (i,k)) => vel z i k
  | .inl (.inr (i,k)) => three fun j => if i = j then raw (Poly.const 0) else
      mul (scale (m j) (sub (pos z j k) (pos z i k))) (cube (z (.inr (edgeId i j))))
  | .inr e => mul (scale (-1) (cube (z (.inr e)))) (three fun k =>
      mul (sub (pos z (right e) k) (pos z (left e) k))
        (sub (vel z (right e) k) (vel z (left e) k)))

theorem field_ok (m : Body → ℚ) (z : Coord → Poly 0) (i : Coord) :
    Models (fieldTerms m (fun j => raw (z j)) i) (rhs m z i) := by
  rcases i with ((⟨i,k⟩|⟨i,k⟩)|e)
  · exact Same.refl _
  · rw [fieldTerms,rhs]
    apply three_ok
    intro j
    split
    · exact Same.refl _
    · exact mul_ok (scale_ok _ (sub_ok (Same.refl _) (Same.refl _))) (cube_ok (Same.refl _))
  · rw [fieldTerms,rhs]
    exact mul_ok (scale_ok _ (cube_ok (Same.refl _))) (three_ok fun k =>
      mul_ok (sub_ok (Same.refl _) (Same.refl _)) (sub_ok (Same.refl _) (Same.refl _)))

variable (a : Arrays 0)

def defect (m : Body → ℚ) (σ rate r : ℚ) (l : Coord) :=
  sub (sub (scale σ (fieldTerms m (fun i => raw (a.trial r i)) l))
    (raw (Poly.scale rate (Poly.derivV (line (a.Y l))))))
    (raw (sumZ fun b => Poly.mul (line (a.A l b)) (Poly.scale r (Poly.varX b))))

theorem defect_ok (m : Body → ℚ) (σ rate r : ℚ) (l : Coord) :
    Models (defect a m σ rate r l) (a.defect m σ rate r l) :=
  sub_ok (sub_ok (scale_ok _ (field_ok _ _ _)) (Same.refl _)) (Same.refl _)

def backward (rate : ℚ) (l b : Coord) :=
  raw (Poly.scale rate (Poly.derivV (pair (a.K l b)))) ++
    coords fun j => mul (raw (pair (a.K l j))) (raw (line (a.A j b)))

theorem backward_ok (rate : ℚ) (l b : Coord) :
    Models (backward a rate l b) (a.backward rate l b) :=
  add_ok (Same.refl _) (coords_ok fun _ => mul_ok (Same.refl _) (Same.refl _))

def passes (q : Query) (rate r M ε B : ℚ) : Prop :=
  (∀ l, inspect (defect a q.m q.σ rate r l) B = true) ∧
  (∀ l b, inspect (raw (pair (a.K l b))) (M/21) = true) ∧
  (∀ l b, inspect (backward a rate l b) (ε/21) = true) ∧
  (∀ l b, inspect (raw (a.diagonal l b)) (1/2/21) = true)

instance (q : Query) (rate r M ε B : ℚ) : Decidable (passes a q rate r M ε B) := by
  unfold passes; infer_instance

theorem passes_iff (q : Query) (rate r M ε B : ℚ) :
    passes a q rate r M ε B ↔ a.passes q.m q.σ rate r M ε B := by
  have test (p : Poly 0) (b : ℚ) :
      inspect (raw p) b = true ↔ Poly.test order p b = true := same_test (Same.refl _) _
  have joins_ok (p : Poly 0) : joins p = true := (Start.no_joins p).tested
  simp only [passes,Arrays.passes,joins_ok,implies_true,true_and,
    same_test (defect_ok a _ _ _ _ _),same_test (backward_ok a _ _ _),test]

def replay (q : Query) (d : ℕ) (r δ M ε B : ℚ) (answer : Answer) : Option Answer :=
  let c : Candidate := ⟨0,d,a,r,δ,M,ε,B,answer⟩
  if budget q c ∧ launchTest q c ∧ rounding q c ∧ passes a q c.rate r M ε B then
    some answer else none

theorem replay_eq (q : Query) (d : ℕ) (r δ M ε B : ℚ) (answer : Answer) :
    replay a q d r δ M ε B answer = check q ⟨0,d,a,r,δ,M,ε,B,answer⟩ := by
  simp only [replay,check,passes_iff]

end ThreeBody.BlockCheck.Collect

namespace ThreeBody.BlockCheck

/-- Retarget a checked block. The new physical state may be different;
the launch and reciprocal tests decide whether it is close enough. -/
def retarget (c : Candidate) (q : Query) (δ : ℚ) : Candidate :=
  let scale : ℚ := 2^(q.p+4)
  { c with δ, answer := fun i => (⌊c.sample |q.T| (.inl i) * scale⌋ : ℤ) / scale }

def reuse (base : Query) (c : Candidate) (q : Query) (δ : ℚ) : Option Answer :=
  let next := retarget c q δ
  if (∀ i, base.m i = q.m i) ∧ base.σ = q.σ ∧
      budget q next ∧ launchTest q next ∧ rounding q next then
    some next.answer else none

/-- After one acceptance, a successful fast readout implies acceptance
of the modified candidate by the original checker, at any address depth. -/
theorem reuse_checked {base q : Query} {c : Candidate} {a b : Answer} {δ : ℚ}
    (initial : check base c = some a) (next : reuse base c q δ = some b) :
    check q (retarget c q δ) = some b := by
  unfold check at initial
  split at initial
  · rename_i h
    unfold reuse at next
    dsimp only at next
    split at next
    · rename_i ok
      obtain ⟨mass,sign,bd,start,out⟩ := ok
      have tests := h.2.2.2
      rw [funext mass,sign] at tests
      unfold check
      rw [ite_eq_left ⟨bd,start,out,tests⟩]
      exact next
    · contradiction
  · contradiction

end ThreeBody.BlockCheck
