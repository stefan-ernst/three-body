module

public import ThreeBody.EndpointDomain

/-! TB-108. Exact rational counterparts of the two real-polynomial
operations in the acceptance predicate. Collect before measuring mass. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockLearn BlockCheck BlockArc EndpointDomain MvPolynomial

abbrev LocalPoly := MvPolynomial Coord ℚ
def raw (m : Body → ℚ) : Coord → LocalPoly := field (fun i => C (m i)) X
def scale (m : Body → ℚ) := ∑ i, ∑ e ∈ (raw m i).support, |(raw m i).coeff e|

theorem raw_eq (m : Body → ℚ) (i : Coord) :
    (raw m i).map (algebraMap ℚ ℝ) = Cell.raw m i := by
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e <;>
    simp [raw,Cell.raw,field,pos,vel,apply_ite (map _)]

theorem scale_eq (m : Body → ℚ) : (scale m : ℝ) = Cell.scale m := by
  have inj : Function.Injective (algebraMap ℚ ℝ) := Rat.cast_injective
  simp [scale,Cell.scale,Chart.mass,← raw_eq,support_map_of_injective _ inj,coeff_map]

def vector (m : Body → ℚ) (h : ℚ) (i : Coord) := C h * raw m i

private theorem transport (m : Body → ℚ) (h : ℚ) (p : LocalPoly) :
    (mkDerivation ℚ (vector m h) p).map (algebraMap ℚ ℝ) =
      mkDerivation ℝ (Cell.vector m h) (p.map (algebraMap ℚ ℝ)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i ih =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,map_X,mkDerivation_X,ih]
    simp [vector,Cell.vector,raw_eq]

def term (m : Body → ℚ) (h : ℚ) (i : Coord) : ℕ → LocalPoly
  | 0 => X i
  | j+1 => C ((j:ℚ)+1)⁻¹ * mkDerivation ℚ (vector m h) (term m h i j)

theorem term_eq (m : Body → ℚ) (h : ℚ) (i : Coord) (j : ℕ) :
    (term m h i j).map (algebraMap ℚ ℝ) = Cell.poly m h j i := by
  induction j with
  | zero => simp [term,Cell.poly]
  | succ j ih =>
    rw [term,map_mul,map_C,transport,ih]
    simp [Cell.poly,CellLie.term_succ,smul_eq_C_mul]

def series (q : Query) (d : Data) (i : Coord) :=
  ∑ j ∈ Finset.range (d.order+1), term q.m (step q d) i j

theorem series_eq (q : Query) (d : Data) (i : Coord) (x : Z) :
    eval x ((series q d i).map (algebraMap ℚ ℝ)) = jet q d x i := by
  simp only [series,map_sum,term_eq,jet]

end ThreeBody.EndpointDiscovery.Signs
