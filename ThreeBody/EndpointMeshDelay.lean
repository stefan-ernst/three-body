module

public import ThreeBody.EndpointSignSearch
import Mathlib.Tactic.Linarith

/-! TB-108. A necessary counter value in the sequential completeness
search. This concerns the actual decoder, including its failed parses.
The obstruction arises before any question about the price of signs. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Mesh
open BlockArc BlockCheck EndpointDomain Encodable BlockLearn.Binary

private theorem int_le (z : ℤ) : z.natAbs ≤ Equiv.intEquivNat z := by
  cases z with
  | ofNat n => change n ≤ 2*n; omega
  | negSucc n => change n+1 ≤ 2*n+1; omega

private theorem rat_le {i : ℕ} {r : ℚ} (h : decode i = some r) : r ≤ (i:ℚ) := by
  rw [← Rat.num_div_den r]
  rw [Rat.instEncodable,decode_ofEquiv,decode_sigma_val] at h
  obtain ⟨_,hz,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [Int.encodable,decode_ofEquiv,decode_nat,Option.map_some,Option.some.injEq] at ha
  have bound : a.natAbs ≤ i := (int_le a).trans (by
    rw [← ha,Equiv.apply_symm_apply]
    exact Nat.unpair_left_le i)
  change (a:ℚ) / (b.val:ℚ) ≤ i
  have one : (1:ℚ) ≤ b.val := by exact_mod_cast b.property.1
  exact (div_le_iff₀ (zero_lt_one.trans_le one)).mpr
    ((by exact_mod_cast Int.le_natAbs.trans (Int.ofNat_le.mpr bound) : (a:ℚ) ≤ i).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) one))

private theorem radius (test : Test) (q : Query) (i : ℕ) : (trial test q i).R ≤ i := by
  change ((decode (α := Params) i).getD default).2.1 ≤ (i:ℚ)
  cases h : decode (α := Params) i with
  | none => exact Nat.cast_nonneg _
  | some u =>
    rw [decode_prod_val] at h
    obtain ⟨m,_,hm⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hm
    rw [decode_prod_val] at hv
    obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp rest
    exact (rat_le hr).trans (Nat.cast_le.mpr ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _)))

theorem room {q : Query} {d : Data} (pass : Pass q d) (a b : Body) (ne : a ≠ b) :
    (separation (q.input.p a) (q.input.p b))⁻¹ + 1 ≤ (d.R:ℝ) := by
  have down (j) (le : j ≤ top d) (atj : domain d j (EndpointRelation.start q)) :
      domain d 0 (EndpointRelation.start q) := by
    induction j with
    | zero => exact atj
    | succ j ih => exact ih (Nat.le_of_succ_le le) (pass.nest j le _ atj)
  have h := pass.room _ (down _ le_rfl pass.launch)
  have le := norm_le_pi_norm (graph q.input.p q.input.v) (.inr (edgeId a b))
  rw [reciprocal _ _ _ _ ne,Real.norm_eq_abs] at le
  exact (add_le_add_left ((le_abs_self _).trans le) _).trans h

theorem delay {q : Query} {i : ℕ} {test : Test} (pass : Pass q (trial test q i))
    (a b : Body) (ne : a ≠ b) :
    (separation (q.input.p a) (q.input.p b))⁻¹ + 1 ≤ (i:ℝ) :=
  (room pass a b ne).trans (by exact_mod_cast radius test q i)

/-- Any returned hit contains an actual earlier accepted slot. Even
rejected slots with no retained record cost a list entry in this wire. -/
theorem scan_delay {q : Query} {n : ℕ} {solve check : Request.Solver} {d : Data}
    (ok : Request.Checker check) (hit : Request.scan q n solve check = some d)
    (a b : Body) (ne : a ≠ b) :
    (separation (q.input.p a) (q.input.p b))⁻¹ + 1 < (n:ℝ) ∧
      n ≤ Storage.recordWire.list.list.len (Request.log q n solve) := by
  have pass := (ok q d).mp (List.find?_some hit)
  obtain ⟨xs,hx,hd⟩ := List.mem_flatten.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  unfold retain at hd
  split at hd
  · obtain rfl := List.mem_singleton.mp hd
    refine ⟨(delay pass a b ne).trans_lt (by exact_mod_cast List.mem_range.mp hi),?_⟩
    rw [Wire.list_len]
    simp only [Request.log,logOf,List.length_map,List.length_range]
    omega
  · nomatch hd

end ThreeBody.EndpointDiscovery.Mesh
