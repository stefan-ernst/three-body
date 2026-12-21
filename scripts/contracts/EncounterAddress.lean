import ThreeBody.EncounterAddress

namespace Review.EncounterAddress
open ThreeBody EncounterWord EncounterAddress

-- The word is fixed before choosing w. Reading its index needs only
-- the two formula sizes in signed slots and the assignment bits.
theorem all_addresses (σ : Env) (f x : Formula) (hf : truth σ f = false)
    (n : ℕ) :
    let a := bits (compile σ (.or f (tree 0 n x))) false
    run a = one ∧ ∀ w : List Bool, w.length = n →
      let j := 64 * (22*slots f + 8*span (slots x) n + 32 + offset (slots x) w)
      (∃ t, a = a.take j ++ bits .id false ++ t) ∧
      run (a.take j) = if truth (fill σ 0 w) x then ⟨2/3,1/2,4/9,11/6⟩ else ⟨1,0,2/3,1⟩ := by
  constructor
  · have h := (EncounterAddress.read σ 0 f x hf (List.replicate n false)).2.2
    simpa only [List.length_replicate] using h
  · intro w hw
    subst n
    exact ⟨(EncounterAddress.read σ 0 f x hf w).1,(EncounterAddress.read σ 0 f x hf w).2.1⟩

theorem earlier (f x : Formula) (p u v : List Bool) (eq : u.length = v.length) :
    index f x (p ++ true :: u) < index f x (p ++ false :: v) := by
  have lt := EncounterAddress.order (slots x) p u v eq
  simp only [index,List.length_append,List.length_cons,eq]
  omega

theorem threshold (b : Bool) {θ scale score y : ℝ}
    (lo : 1 < θ) (hi : θ < 11/10) (large : 1000 ≤ scale)
    (model : |score - scale*(signal θ b - (signal θ false + signal θ true)/2)/2| ≤ scale/100)
    (obs : |y-score| ≤ 2) :
    (y < -1 ↔ b = true) ∧ (1 < y ↔ b = false) :=
  decision b lo hi large model obs

end Review.EncounterAddress
