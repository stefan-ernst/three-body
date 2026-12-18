module

public import ThreeBody.EndpointSignBits
public import ThreeBody.BlockLeafRun
public import ThreeBody.BlockDispatch

/-! TB-108. Write the actual sparse wire of an affine box. Its
constant coefficient can cancel. The support order is fixed only
after testing that coefficient for zero. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Storage.Affine
open BlockArc BlockCheck BlockLearn.Binary Wire MvPolynomial

theorem exp_scan : Scan exponentWire := by
  unfold exponentWire
  exact (Fast.indexed_scan Scan.unary coords).via _ _ _

theorem poly_scan : Scan polyWire := by
  unfold polyWire
  exact (exp_scan.pair Scan.rat).list.via _ _ _

theorem form_scan : Scan formWire := poly_scan.list.list

variable {ι : Type} {s : Scope ι} {p : ι → SignPoly}

private theorem entries (c : ∀ e, s.Has rat (fun i => (p i).coeff e))
    (l : List (Vars →₀ ℕ)) :
    s.Has (exponentWire.pair rat).list (fun i => l.map fun e => (e,(p i).coeff e)) := by
  induction l with
  | nil => exact s.constant _ []
  | cons e l ih =>
    exact ((s.constant exponentWire e).pair (c e)).apply₂ ih (Fast.cons (exp_scan.pair Scan.rat))

private theorem sparse (j : Vars) (c : ∀ e, s.Has rat (fun i => (p i).coeff e))
    (nz : ∀ i e, e ≠ 0 → ((p i).coeff e ≠ 0 ↔ e = Finsupp.single j 1)) :
    s.Has polyWire p := by
  classical
  let v := Finsupp.single j (1:ℕ)
  have test := (c 0).apply₂ (s.constant rat 0) Fraction.equal
  have choose := Scope.Has.ifThen (exp_scan.pair Scan.rat).list test
    (entries c ({v} : Finset _).toList) (entries c ({(0 : Vars →₀ ℕ),v} : Finset _).toList)
  refine Pass.congr choose (fun _ => rfl) ?_
  intro i
  change (exponentWire.pair rat).list.put _ =
    (exponentWire.pair rat).list.put ((p i).support.toList.map fun e => (e,(p i).coeff e))
  have eq : (p i).support = if (p i).coeff 0 = 0 then {v} else {(0 : Vars →₀ ℕ),v} := by
    ext e
    rw [mem_support_iff]
    by_cases zero : e = 0
    · subst e
      have ne : v ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      by_cases z : (p i).coeff 0 = 0 <;> simp [z,ne.symm]
    · rw [nz i e zero]
      split <;> simp [zero,v]
  rw [eq]
  by_cases z : (p i).coeff 0 = 0 <;> simp only [z,↓reduceIte]

private theorem constant {a : ι → ℚ} (x : s.Has rat a) (e : Vars →₀ ℕ) :
    s.Has rat (fun i => (C (a i) : SignPoly).coeff e) := by
  simp only [coeff_C]
  by_cases h : 0 = e
  · simpa only [h,↓reduceIte] using x
  · simp only [h,↓reduceIte]
    exact s.constant rat 0

theorem box {r : ι → ℚ} {a : ι → Answer} (j : Physical → Vars)
    (t : s.Has rat r) (x : ∀ k, s.Has rat (fun i => a i k)) :
    s.Has formWire (fun i =>
      [EndpointForms.box (r i) fun k => X (j k) - C (a i k)]) := by
  have row (l : List Physical) : s.Has polyWire.list (fun i => l.flatMap fun k =>
      [C (r i) - (X (j k) - C (a i k)), C (r i) + (X (j k) - C (a i k))]) := by
    induction l with
    | nil => exact s.constant _ []
    | cons k l ih =>
      have d (e) := (s.constant rat ((X (j k) : SignPoly).coeff e)).qsub (constant (x k) e)
      have low : s.Has polyWire (fun i => C (r i) - (X (j k) - C (a i k))) := by
        apply sparse (j k)
        · intro e
          simpa only [coeff_sub] using (constant t e).qsub (d e)
        · intro i e ne
          simp [coeff_C,coeff_X,Ne.symm ne,eq_comm]
      have high : s.Has polyWire (fun i => C (r i) + (X (j k) - C (a i k))) := by
        apply sparse (j k)
        · intro e
          simpa [coeff_sub] using (constant t e).qadd (d e)
        · intro i e ne
          simp [coeff_C,coeff_X,Ne.symm ne,eq_comm]
      exact low.apply₂ (high.apply₂ ih (Fast.cons poly_scan)) (Fast.cons poly_scan)
  exact (row Finset.univ.toList).singleton poly_scan.list

end ThreeBody.EndpointDiscovery.Storage.Affine
