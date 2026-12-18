module

public import ThreeBody.EndpointRecordPoly
public import ThreeBody.EndpointTrials
import Mathlib.Tactic.Positivity

/-! TB-108. A public length limit for each uniform mesh. Every ordinary
query has a promised trial under its limit. The limit is independent of
the trajectory used to prove existence. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Mesh
open BlockArc BlockCheck EndpointForms Storage
open BlockLearn (Bits)

def constantBasis (h : ℕ) : Monomials 1 where
  K := 2^(h+1)
  one := one_le_pow₀ (by norm_num)
  D := 0
  power _ := 0
  distinct := fun _ _ _ => Subsingleton.elim ..
  degree _ := by simp
  cover e he := ⟨0,((Finsupp.degree_eq_zero_iff e).mp (Nat.eq_zero_of_le_zero he)).symm⟩

theorem basis_eq (h : ℕ) : unit = (constantBasis h).features := by
  simp [unit,constantBasis,Monomials.features,MvPolynomial.monomial_zero']

def digits (x : ℚ) := x.num.natAbs.size + x.den.size

private theorem digits_bound (x : ℚ) : Bits (digits x) x :=
  ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))⟩

def height (q : Query) (R : ℚ) (m e a N l : ℕ) :=
  (Finset.univ.sup fun i => digits (launch q i)) + digits R + (e+a*m) + (N.size+2+l)

private theorem tile_size (N l : ℕ) (i : Fin (count N+1)) : TileSize (N.size+2+l) (tile N l i) := by
  constructor
  · intro k
    let z := (numbering N).symm i k
    have val : z.val.natAbs ≤ N := by
      obtain ⟨lo,hi⟩ := z.property
      omega
    have sz : Bits N.size (z.val:ℚ) :=
      ⟨by rw [Rat.num_intCast]; exact val.trans (Nat.lt_size_self N).le,
        by rw [Rat.den_intCast]; exact Nat.one_le_two_pow⟩
    have two : Bits 1 2 := by simpa using Bits.two 1
    exact (((two.mul sz).add (Bits.one 0)).div (Bits.two l)).mono (by omega)
  · exact ((Bits.one 0).div (Bits.two l)).mono (by omega)

private theorem cube {h : ℕ} {u : Tile} (size : TileSize h u) (x : State) (hx : u.contains x) :
    ‖x‖ ≤ ((constantBasis h).K:ℝ) := by
  have center : ‖EndpointForms.cast u.center‖ ≤ (2:ℝ)^h := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    change |(u.center i : ℝ)| ≤ _
    exact_mod_cast (size.center i).mag
  have radius : (u.radius:ℝ) ≤ 2^h := by
    exact_mod_cast (le_abs_self _).trans size.radius.mag
  have le := dist_triangle x (EndpointForms.cast u.center) 0
  rw [dist_zero_right,dist_zero_right] at le
  simp only [constantBasis]
  push_cast
  rw [pow_succ,mul_two]
  exact le.trans (add_le_add (hx.trans radius) center)

theorem layout (q : Query) (m : ℕ) (R : ℚ) (B d e a p N l : ℕ) :
    let h := height q R m e a N l
    Layout (grid m R B d e a p N l) q (constantBasis h) (constantBasis h) (h+1) := by
  let h := height q R m e a N l
  have sizes (i) : TileSize h (tile N l i) := by
    have s := tile_size N l i
    have le : N.size+2+l ≤ h := Nat.le_add_left ..
    exact ⟨fun k => (s.center k).mono le,s.radius.mono le⟩
  refine ⟨basis_eq h,basis_eq h,Bits.two _,Bits.two _,fun i =>
    ⟨fun k => ((sizes i).center k).mono (Nat.le_succ _),(sizes i).radius.mono (Nat.le_succ _)⟩,
    fun i => cube (sizes i),fun i => cube (sizes i),?_,?_,?_⟩
  · intro i
    have le := Finset.le_sup (f := fun j => digits (launch q j)) (Finset.mem_univ i)
    exact (digits_bound _).mono (by unfold height; omega)
  · intro j _
    have le := Nat.mul_le_mul_left a (Nat.sub_le m j)
    exact ((Bits.one 0).div (Bits.two (e+a*(m-j)))).mono (by unfold height; omega)
  · exact (digits_bound R).mono (by unfold height; omega)

def limit (q : Query) (i : ℕ) :=
  let (m,R,B,d,e,a,p,N,l) := (Encodable.decode (α := Params) i).getD default
  capacity (grid m R B d e a p N l) (height q R m e a N l+1) 0 0

private theorem promised_size {q : Query} {test : Test} (ok : Exact test)
    (t : Track q) {B d e a p N l : ℕ}
    (pr : (grid t.m t.R B d e a p N l).Promise q t.C t.W t.A t.L) :
    let g := grid t.m t.R B d e a p N l
    (recordWire.put (g.record test q (seed (launch q)))).length ≤
      capacity g (height q t.R t.m e a N l+1) 0 0 := by
  have bound := serialized pr (layout q t.m t.R B d e a p N l) ok t.start
  exact bound

theorem fits {q : Query} {test : Test} (ok : Exact test)
    (ordinary : (q.T:ℝ) ∈ Spatial.Clip.domain q.input) :
    ∃ i, (recordWire.put (trial test q i)).length ≤ limit q i ∧
      EndpointDomain.Pass q (trial test q i) := by
  obtain ⟨_,_,arc⟩ := ordinary
  obtain ⟨t,B,d,e,a,p,N,l,pr⟩ := promised arc
  let u : Params := (t.m,t.R,B,d,e,a,p,N,l)
  refine ⟨Encodable.encode u,?_⟩
  rw [limit,trial,Encodable.encodek,Option.getD_some]
  exact ⟨promised_size ok t pr,pr.single ok t.start⟩

end ThreeBody.EndpointDiscovery.Mesh
