module

public import ThreeBody.EndpointSigns

/-! TB-108. A self-delimiting postfix sign formula. Each instruction
has a two-bit tag and an integer polynomial (zero for connectives).
Write all 63 exponents, and pay for repeated signs each time. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockArc MvPolynomial BlockLearn.Binary Storage

def indices : Var ≃ Fin 63 := Fintype.equivFinOfCardEq (by simp [Var,Slot,Coord,Physical,Body])
def powers : Wire (Var →₀ ℕ) :=
  (Wire.unary.indexed indices).via Finsupp.equivFunOnFinite Finsupp.equivFunOnFinite.symm
    Finsupp.equivFunOnFinite.symm_apply_apply

def integer : Wire (MvPolynomial Var ℤ) :=
  (powers.pair Wire.int).list.via
    (fun p => p.support.toList.map fun e => (e,p.coeff e))
    (fun xs => (xs.map fun z => monomial z.1 z.2).sum) (by
      intro p
      rw [List.map_map,Finset.sum_map_toList]
      exact p.as_sum.symm)

abbrev Token := Bool × Bool × MvPolynomial Var ℤ
def token : Wire Token := Wire.bit.pair (Wire.bit.pair integer)

def code : Formula → List Token
  | .atom p => [(false,false,p)]
  | .both a b => code a ++ code b ++ [(true,false,0)]
  | .neg a => code a ++ [(true,true,0)]

def push : List Formula → Token → List Formula
  | s, (false,_,p) => .atom p :: s
  | b::a::s, (true,false,_) => a.both b :: s
  | a::s, (true,true,_) => a.neg :: s
  | _, _ => []

theorem decode (a : Formula) (s : List Formula) : (code a).foldl push s = a::s := by
  induction a generalizing s <;> simp [code,List.foldl_append, *,push]

def wire := token.list.via code (fun l => (l.foldl push []).headD (.atom 0))
  (by intro a; rw [decode]; rfl)

def atomCost (n D h : ℕ) := 4 + listCost n (63*(D+1)+(2*(h*n)+4))

theorem atom_size {p : Poly} {D h n : ℕ} (a : Short D h p) (count : p.support.card ≤ n) :
    wire.len (ge p) ≤ atomCost n D h := by
  have size : Many n (fun z : (Var →₀ ℕ) × ℤ =>
      z.1 ∈ p.support ∧ z.2 = (clear p).coeff z.1)
      ((clear p).support.toList.map fun e => (e,(clear p).coeff e)) := by
    refine ⟨by simpa [support_clear] using count,?_⟩
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    rw [Finset.mem_toList,support_clear] at he
    exact ⟨he,rfl⟩
  have bound : integer.len (clear p) ≤ listCost n (63*(D+1)+(2*(h*n)+4)) := by
    apply size.len (powers.pair Wire.int)
    rintro ⟨e,c⟩ ⟨he,eq⟩
    change c = (clear p).coeff e at eq
    subst c
    rw [Wire.pair_len]
    apply Nat.add_le_add
    · exact Wire.index_bound indices fun i => by
        rw [Wire.unary_len]
        exact Nat.add_le_add_right (a.exponent he i) _
    · have le : ((clear p).coeff e).natAbs.size ≤ h*n+1 := by
        apply Nat.size_le.mpr
        exact (clear_size p a.coeff e).trans_lt
          (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_left h count)))
      rw [Wire.int,Wire.via_len,Wire.pair_len,Wire.nat_len]
      change 1 + (((clear p).coeff e).natAbs.size + 1 + ((clear p).coeff e).natAbs.size) ≤ _
      omega
  simp only [wire,Wire.via_len,ge,code,Wire.list_len,List.map_singleton,List.sum_singleton,
    List.length_singleton,token,Wire.pair_len,atomCost]
  change 1+1+(1+(1+integer.len (clear p))) ≤ _
  omega

end ThreeBody.EndpointDiscovery.Signs
