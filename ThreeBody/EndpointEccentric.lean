module

public import ThreeBody.EndpointPhase
import ThreeBody.BlockSolveBits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-125. The four sparse rational polynomials for eccentricity 3/5.
Only the two outer-body position coordinates occur at either end. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Phase.Eccentric
open BlockArc Storage Hull Restricted Complex
open BlockLearn (ulp ulp_pos)
open MvPolynomial (X C)

def anomaly (x : Z) : ℂ := ⟨pos x 2 0 + 3/5,5/4 * pos x 2 1⟩
def clock (x : Z) := mean (3/5) (anomaly x)

abbrev Pair := SignPoly × SignPoly

def term (ι : Coord → Vars) : ℕ → Pair
  | 0 => (C (1/2) * (X (ι (.inl (.inl (2,0)))) + C (3/5)),
      C (5/8) * X (ι (.inl (.inl (2,1)))))
  | k+1 =>
    let h := C ((-3/4:ℚ)/(k+1)) * X (ι (.inl (.inl (2,1))))
    let p := term ι k
    (-h*p.2,h*p.1)

def pair (ι : Coord → Vars) (t : ℕ) : Pair := ∑ k ∈ Finset.range (t+2), term ι k

def features (t : ℕ) : Family 4 :=
  ![(pair .inl t).1,(pair .inl t).2,(pair .inr t).1,(pair .inr t).2]

def value (v : Vars → ℝ) (p : Pair) : ℂ :=
  ⟨MvPolynomial.eval v (p.1.map (algebraMap ℚ ℝ)),
    MvPolynomial.eval v (p.2.map (algebraMap ℚ ℝ))⟩

def argAt (x : Z) := I * ((-(3/5)* (anomaly x).im : ℝ) : ℂ)

variable {v : Vars → ℝ} {ι : Coord → Vars} {x : Z}

theorem eval_term (sel : ∀ i, v (ι i) = x i) (k : ℕ) :
    value v (term ι k) = anomaly x / 2 * (argAt x ^ k / k.factorial) := by
  induction k with
  | zero =>
    apply Complex.ext <;> norm_num [value,term,anomaly,pos,sel,div_eq_mul_inv] <;> ring
  | succ k ih =>
    have eq : value v (term ι (k+1)) = value v (term ι k) * argAt x / (k+1) := by
      apply Complex.ext <;>
        simp [term,value,argAt,anomaly,pos,sel,div_eq_mul_inv,
          ← ofReal_natCast,← ofReal_one,← ofReal_add] <;> field_simp
    rw [eq,ih,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    simp only [div_eq_mul_inv,mul_inv]
    ring

theorem fit (sel : ∀ i, v (ι i) = x i) (unit : ‖anomaly x‖ = 1) (t : ℕ) :
    ‖value v (pair ι t) - clock x / 2‖ ≤ ulp t := by
  have lin : value v (pair ι t) = ∑ k ∈ Finset.range (t+2), value v (term ι k) := by
    apply Complex.ext <;> simp [pair,value,Prod.fst_sum,Prod.snd_sum]
  rw [lin]
  simp_rw [eval_term sel]
  rw [← Finset.mul_sum,show clock x / 2 = anomaly x / 2 * exp (argAt x) by
    unfold clock mean argAt; ring,← mul_sub,norm_mul,norm_div,unit,norm_ofNat,norm_sub_rev]
  have small : ‖argAt x‖ ≤ 1 := by
    simp only [argAt,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_neg]
    norm_num
    linarith [(abs_im_le_norm _).trans_eq unit]
  have tail := Complex.exp_bound' (x := argAt x) (n := t+2) (by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) t)])
  have fact : (2:ℝ)^t ≤ (↑(t+2).factorial : ℝ) := by
    have h : 2^t ≤ (t+1).factorial := by
      simpa [add_comm] using (Nat.factorial_mul_pow_le_factorial (m := 1) (n := t))
    exact_mod_cast h.trans (Nat.factorial_le (by omega : t+1 ≤ t+2))
  have cost : ‖argAt x‖^(t+2) / (t+2).factorial ≤ ulp t := by
    unfold ulp
    gcongr
    exact pow_le_one₀ (norm_nonneg _) small
  linarith

theorem model {K : Z → Prop} (circle : ∀ x, onSet K x → ‖anomaly x‖ = 1)
    {t : ℕ} (ht : 1 ≤ t) : Model K clock (ulp t) (features t) := by
  refine ⟨ulp_pos _,BlockLearn.ulp_anti ht |>.trans (by norm_num [ulp]),?_,?_,?_⟩
  · intro x hx
    rw [clock,mean,norm_mul,circle _ hx,mul_comm I,norm_exp_ofReal_mul_I,one_mul]
  · intro x y hx _
    exact fit (ι := Sum.inl) (v := Sum.elim x y) (fun _ => rfl) (circle _ hx) t
  · intro x y _ hy
    exact fit (ι := Sum.inr) (v := Sum.elim x y) (fun _ => rfl) (circle _ hy) t

theorem comparison {x y : Z} (hy : ‖anomaly y‖ = 1) :
    ‖anomaly x - anomaly y‖ ≤ 5/2 * ‖clock x - clock y‖ ∧
    ‖clock x - clock y‖ ≤ 8 * dist x y := by
  have h := chord (x := anomaly x) hy (3/5)
  norm_num at h
  have d (i) : |pos x 2 i - pos y 2 i| ≤ dist x y :=
    by simpa [Real.dist_eq,pos] using (dist_le_pi_dist x y (.inl (.inl (2,i))))
  have a : ‖anomaly x - anomaly y‖ ≤ 9/4 * dist x y := by
    apply (norm_le_abs_re_add_abs_im _).trans
    simp only [anomaly,sub_re,sub_im,add_sub_add_right_eq_sub,← mul_sub,abs_mul]
    norm_num
    linarith [d 0,d 1]
  unfold clock
  constructor <;> linarith [h.1,h.2,dist_nonneg (x := x) (y := y)]

open BlockCheck EndpointDomain
open EndpointRelation (start)

private theorem short {x : ℝ} (hx : |x| ≤ 3) (p : ℕ) :
    ∃ z : ℚ, BlockLearn.Bits (p+2) z ∧ |x - (z:ℝ)| ≤ ulp p := by
  let z : ℚ := (⌊x*2^p⌋ : ℤ) / (2:ℚ)^p
  have hd : (0:ℝ) < 2^p := by positivity
  have e : |x - (z:ℝ)| ≤ ulp p := by
    rw [abs_sub_comm,ulp]
    unfold z
    push_cast
    rw [abs_le,← neg_div]
    constructor
    · rw [le_sub_iff_add_le,div_add' _ _ _ hd.ne',div_le_div_iff_of_pos_right hd]
      linarith [Int.lt_floor_add_one (x*2^p)]
    · rw [sub_le_iff_le_add,div_add' _ _ _ hd.ne',div_le_div_iff_of_pos_right hd]
      linarith [Int.floor_le (x*2^p)]
  have bd : |(z:ℝ)| ≤ 2^2 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hx,abs_le.mp e,BlockLearn.ulp_le_one p]
  have grid : BlockLearn.Grid (2^p) 2 z := ⟨BlockLearn.div_dyadic _ _,by exact_mod_cast bd⟩
  exact ⟨z,(grid.bits (by positivity) (le_refl _)).mono (by omega),e⟩

/-- The physical and algebraic instantiation supplies a leaf and a single
cell rotation on it. No doubled relations or membership tests are inputs. -/
theorem recover {K : Z → Prop} {U : ℕ → ℂ} {m d : ℕ} {q : Query}
    (sub : ∀ x, zone q d x → K x)
    (mass : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (safe : BlockLearn.Cell.Safe q.m (q.T/2^m) 4)
    (init : onSet K (start q)) (room : ∀ x, onSet K x → ‖x‖+1 ≤ 4)
    (circle : ∀ x, onSet K x → ‖anomaly x‖ = 1)
    (unit : ∀ j, ‖U j‖ = 1) (sq : ∀ j < m, U (j+1) = U j ^ 2)
    (cell : ∀ x, onSet K x → ∃ y, onSet K y ∧ clock y = U 0 * clock x ∧
      BlockLearn.Cell.Arc q.m (q.T/2^m) 4 x y)
    (decode : ∀ x y, onSet K x → onSet K y → ∀ i : Physical,
      |x (.inl i) - y (.inl i)| ≤ 8 * ‖anomaly x - anomaly y‖)
    {o : Request.Solver} (ok : Signs.Answers o) :
    let t := q.p+8*m+32
    ∃ e, Hull.trial (job m t (features t)) q (q.p+8) (restrict (mask q d) o) = some e ∧
      Equations.Relative q e (zone q d) ∧ Correct q.input q.T q.p (fun i => (e.answer i:ℝ)) := by
  intro t
  have inv (x y) (hx : onSet K x) (hy : onSet K y) (i : Physical) :
      |x (.inl i) - y (.inl i)| ≤ 32 * ‖clock x - clock y‖ := by
    linarith [decode x y hx hy i,(comparison (x := x) (circle y hy)).1,norm_nonneg (clock x-clock y)]
  have reach (j : ℕ) (hj : j ≤ m) (x) (hx : onSet K x) :
      ∃ y, onSet K y ∧ clock y = U j * clock x := by
    induction j generalizing x with
    | zero =>
      obtain ⟨y,hy,eq,_⟩ := cell x hx
      exact ⟨y,hy,eq⟩
    | succ j ih =>
      obtain ⟨y,hy,eq⟩ := ih (by omega) x hx
      obtain ⟨w,hw,ew⟩ := ih (by omega) y hy
      exact ⟨w,hw,by rw [ew,eq,sq j hj,pow_two,mul_assoc]⟩
  obtain ⟨y,hy,eq⟩ := reach m le_rfl _ init
  have cap (i : Physical) : |y (.inl i)| ≤ 3 :=
    (norm_le_pi_norm y (.inl i)).trans (by linarith [room y hy])
  choose z bits err using fun i => short (cap i) (q.p+6)
  have b := bounds (z := z) (model circle (show 1 ≤ t by unfold t; omega)) mass apart safe init room
    unit sq cell (fun x y _ hy => (comparison (x := x) (circle y hy)).2) inv ⟨y,hy,eq,err⟩ le_rfl
  obtain ⟨e,hit⟩ := b.recover sub ok (h := q.p+8) bits
  refine ⟨e,hit,?_⟩
  unfold Hull.trial at hit
  split at hit
  · simp only [Hull.run] at hit
    split at hit
    · contradiction
    rename_i no
    obtain rfl := Option.some.inj hit
    have pass := (accepts ok q d _).mp no
    exact ⟨pass,(Equations.certified (strengthen pass)).sound⟩
  · contradiction

end ThreeBody.EndpointDiscovery.Phase.Eccentric
