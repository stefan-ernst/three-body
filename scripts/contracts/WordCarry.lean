import ThreeBody.WordCarry

noncomputable section
namespace Review.WordCarry
open ThreeBody Submodule Module Finset

theorem unique (s : ℤ) (z c z' c' : ℚ) (hz : z = 0 ∨ z = 1)
    (hz' : z' = 0 ∨ z' = 1) (hc : ∃ a : ℤ, c = a) (hc' : ∃ a : ℤ, c' = a)
    (eq : z + 2*c = s) (eq' : z' + 2*c' = s) : z = z' ∧ c = c' := by
  have h := WordCarry.force s z c (by rcases hz with h|h <;> simp [h]) hc eq
  have g := WordCarry.force s z' c' (by rcases hz' with h|h <;> simp [h]) hc' eq'
  exact ⟨h.1.trans g.1.symm,h.2.trans g.2.symm⟩

theorem suffixes {n : ℕ} (A B : Type) (v : A → Fin n → ℚ) (w : B → Fin n → ℚ)
    (r : (Fin n → ℚ) →ₗ[ℚ] ℚ) (gen : span ℤ (Set.range v) = span ℤ (Set.range w))
    (test : ∀ j, ∃ a : ℤ, r (w j) = a) (i : A) : ∃ a : ℤ, r (v i) = a := by
  apply (WordCarry.integral r _ _ gen).mpr _ _ (Set.mem_range_self i)
  rintro _ ⟨j,rfl⟩
  exact test j

theorem multiply {w : ℕ} (x y : Fin w → ℚ) (z c : ℕ → ℚ)
    (start : c 0 = 0) (finish : c (2*w) = 0)
    (ok : ∀ j < 2*w, z j + 2*c (j+1) =
      (∑ u : Fin w, ∑ v : Fin w, if u.val + v.val = j then x u * y v else 0) + c j) :
    (∑ j ∈ range (2*w), (2:ℚ)^j * z j) =
      (∑ u : Fin w, 2^u.val * x u) * (∑ v : Fin w, 2^v.val * y v) := by
  simpa [finish] using (WordCarry.product x y z c start ok).symm

/-- Split the tilted column at stride B. Both sides of the cut may
also contain other indices. Here A is raw column minus output bit. -/
theorem geometric {N M H B : ℕ} (A : Fin N × Fin H → Fin M × Fin B → ℚ)
    (C : Fin N × Fin H → Fin M × Fin B → ℚ)
    (scan : ∀ i h j l, C (i,h) (j,l) =
      (∑ a ∈ univ.filter (· < h), ((2:ℚ)^(a.val*B) / 2^(h.val*B)) *
        ∑ b, (2^b.val / 2^(l.val+1)) * A (i,a) (j,b)) +
      ∑ b ∈ univ.filter (· ≤ l), (2^b.val / 2^(l.val+1)) * A (i,h) (j,b))
    (r : ℕ) (small : finrank ℚ (span ℚ (Set.range A)) ≤ r) :
    finrank ℚ (span ℚ (Set.range C)) ≤ 2*r :=
  (WordCarry.scan A C (fun h a => 2^(a.val*B) / 2^(h.val*B))
    (fun l b => 2^b.val / 2^(l.val+1)) scan).trans (Nat.mul_le_mul_left _ small)

end Review.WordCarry
