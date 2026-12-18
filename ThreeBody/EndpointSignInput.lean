module

public import ThreeBody.EndpointSignSearch
import ThreeBody.BlockRoot
import ThreeBody.BlockSpine

/-! TB-108. Recover bounds from the actual rational messages, even
for arbitrary unsuccessful records. Identifying the two arguments of
a sign can merge monomials: sum the coefficients on the old support. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockArc BlockCheck EndpointDomain BlockLearn.Binary Storage MvPolynomial
open BlockLearn (Bits InputBits)

variable {k : ℕ}

private theorem indexed {α β : Type} {n : ℕ} (w : Wire α) (e : β ≃ Fin n)
    (f : β → α) (i : β) : w.len (f i) ≤ (w.indexed e).len f := by
  simpa only [Wire.indexed,Wire.via_len,Function.comp_apply,Equiv.symm_apply_apply] using
    BlockLearn.Binary.Trial.field w (f ∘ e.symm) (e i)

theorem unpack {α : Type} {w : Wire α} {xs : List α} (le : w.list.len xs ≤ k) :
    Many k (fun x => w.len x ≤ k) xs :=
  ⟨(w.count_le xs).trans le,fun _ hx => (w.member hx).trans le⟩

theorem pair_short {p : SignPoly} (le : polyWire.len p ≤ k) (a b : Slot) :
    Short (42*k) (k*(k+1)) (pair a b p) := by
  rw [polyWire,Wire.via_len] at le
  have data := unpack le
  have count : p.support.card ≤ k := by simpa using data.1
  have entry (e) (he : e ∈ p.support) : exponentWire.len e + Wire.rat.len (p.coeff e) ≤ k := by
    have h := data.2 (e,p.coeff e) (List.mem_map_of_mem (Finset.mem_toList.mpr he))
    simpa only [Wire.pair_len] using h
  constructor
  · apply (totalDegree_rename_le ..).trans
    refine Finset.sup_le fun e he => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    apply (Finset.sum_le_card_nsmul _ _ k ?_).trans
    · simp [Fintype.card_congr coords]
    · intro i _
      have he' : Wire.unary.len (e i) ≤ exponentWire.len e := indexed Wire.unary coords e i
      rw [Wire.unary_len] at he'
      exact (Nat.le_succ _).trans (he'.trans ((Nat.le_add_right ..).trans (entry e he)))
  · intro u
    unfold pair
    conv_rhs => rw [p.as_sum,map_sum,coeff_sum]
    refine (Bits.sum _ _ (h := k) ?_).mono (Nat.mul_le_mul_right _ count)
    intro e he
    rw [rename_monomial,coeff_monomial]
    split
    · exact (Fraction.height _).mono ((Nat.le_add_left ..).trans (entry e he))
    · exact Bits.zero _

structure Record (q : Query) (d : Data) (k : ℕ) : Prop where
  input : InputBits q k
  precision : q.p ≤ k
  radius : Bits k d.R
  order : d.order ≤ k
  depth : top d ≤ k
  stages : ∀ j : ℕ, formWire.len (d.stages[j]?.getD ([],[])).1 ≤ k ∧
    formWire.len (d.stages[j]?.getD ([],[])).2 ≤ k
  answer : ∀ i, Bits k (d.answer i)

theorem record_input {q : Query} {d : Data} (le : Request.checkWire.len (q,d) ≤ k) :
    Record q d k := by
  rw [Request.checkWire,Wire.pair_len] at le
  have qle : query.len q ≤ k := (Nat.le_add_right ..).trans le
  have dle : recordWire.len d ≤ k := (Nat.le_add_left ..).trans le
  obtain ⟨inp,prec⟩ := BlockLearn.Binary.Trial.fields q
  simp only [recordWire,Wire.via_len,Wire.pair_len,Wire.unary_len] at dle
  have stages := unpack (w := formWire.pair formWire) (xs := d.stages) (k := k) (by omega)
  refine ⟨⟨fun i => (inp.mass i).mono qle,fun i j => (inp.pos i j).mono qle,
    fun i j => (inp.vel i j).mono qle,inp.date.mono qle⟩,prec.trans qle,
    (Fraction.height _).mono (by omega),by omega,(Nat.sub_le ..).trans stages.1,?_,?_⟩
  · intro j
    cases eq : d.stages[j]? with
    | some r =>
      have b := stages.2 r (List.mem_of_getElem? eq)
      simp only [Wire.pair_len] at b
      exact ⟨(Nat.le_add_right ..).trans b,(Nat.le_add_left ..).trans b⟩
    | none =>
      have empty : formWire.len [] = 1 := by simp [formWire,Wire.list_len]
      simp only [Option.getD_none,empty]
      omega
  · intro i
    exact (Fraction.height _).mono ((indexed Wire.rat Storage.physical d.answer i).trans (by omega))

end ThreeBody.EndpointDiscovery.Signs
