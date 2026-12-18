module
public import ThreeBody.ReturnArc
public import ThreeBody.BlockMesh
public import ThreeBody.BlockBits
public import ThreeBody.BlockWire
public import ThreeBody.BlockTraceBits

/-! TB-58. Guarded binary squaring for the terminal string. The
exponent used in the proof of the guard is never evaluated by it. -/
@[expose] public section
namespace ThreeBody.ReturnPower
open BlockArc BlockMesh BlockLearn BlockTrain.Net ReturnTower List

abbrev Q := Coord × Coord → ℚ

def square (a : Q) : Q := fun (i,j) => ∑ k, a (i,k) * a (k,j)

def store (w : ℕ) (a : Q) : Q := tabulate fun ij => chop w (a ij)

def gate (h w : ℕ) (a : Q) : Option Q :=
  let b := store w a
  if ∀ ij, |b ij| ≤ 2^(h+1) then some b else none

/-- One materialized table per level, including the initial rounding. -/
def run (h w : ℕ) (a : Q) : ℕ → Option Q
  | 0 => gate h w a
  | n+1 => (run h w a n).bind fun b => gate h w (square b)

theorem accepted {h w : ℕ} {a b : Q} :
    gate h w a = some b ↔ store w a = b ∧ ∀ ij, |b ij| ≤ 2^(h+1) := by
  unfold gate
  dsimp only
  split
  · rename_i h
    exact ⟨fun e => ⟨Option.some.inj e,Option.some.inj e ▸ h⟩,fun e => congrArg some e.1⟩
  · rename_i h
    exact ⟨by simp,by rintro ⟨rfl,g⟩; exact (h g).elim⟩

theorem stored {h w n : ℕ} {a b : Q} (ok : run h w a n = some b) (ij) :
    Grid (2^w) (h+1) (b ij) := by
  have aux {c : Q} (g : gate h w c = some b) : Grid (2^w) (h+1) (b ij) := by
    obtain ⟨rfl,bd⟩ := accepted.mp g
    exact ⟨by rw [store,tabulate_eq]; exact Grid.chop_den ..,bd ij⟩
  cases n with
  | zero => exact aux ok
  | succ n =>
    obtain ⟨_,_,g⟩ := Option.bind_eq_some_iff.mp ok
    exact aux g

/-- Every dot product, even a partial sum on a rejected square, has
bounded height. The initial rational input is charged separately. -/
theorem dot_bits {h w n : ℕ} {a b : Q} (ok : run h w a n = some b)
    (i j : Coord) (s : Finset Coord) :
    Bits (21+(h+1+(h+1))+(w+w)) (∑ k ∈ s, b (i,k)*b (k,j)) := by
  have card : s.card ≤ 21 := by
    simpa [Coord,Physical,Body] using Finset.card_le_univ s
  have m := Grid.sum s (fun k => b (i,k)*b (k,j))
    (fun k _ => (stored ok (i,k)).mul (stored ok (k,j)))
  exact (m.bits (by positivity) (by rw [pow_add] : 2^w*2^w ≤ 2^(w+w))).mono (by omega)

open Binary

def index : Coord ≃ Fin 21 :=
  (Equiv.sumCongr physicalIndex (Equiv.refl _)).trans finSumFinEquiv

def wire : Wire Q :=
  Wire.rat.indexed ((Equiv.prodCongr index index).trans finProdFinEquiv)

/-- The matrix presented to the magnitude test, even if it fails. -/
def trial (h w : ℕ) (a : Q) : ℕ → Option Q
  | 0 => some (store w a)
  | n+1 => (run h w a n).map (fun b => store w (square b))

def volume (h w : ℕ) (a : Q) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), ((trial h w a j).map wire.len).getD 0

/-- Total serialized size of the rounded matrices in one run.
The sum includes the first rejection and charges zero after it. -/
theorem volume_le (h w n u : ℕ) (a : Q) (input : ∀ ij, Bits u (a ij)) :
    volume h w a n ≤ (n+1)*(441*(4*(u+24+2*h+3*w)+7)) := by
  let H := u+24+2*h+3*w
  have table (c : Q) (fine : ∀ ij, Bits H (c ij)) : wire.len c ≤ 441*(4*H+7) :=
    Wire.index_bound _ fun ij => Wire.rat_bound (fine ij)
  have size {v : ℕ} {c : Q} (hc : ∀ ij, Bits v (c ij)) (le : v+1+w ≤ H) :
      wire.len (store w c) ≤ 441*(4*H+7) := by
    apply table
    intro ij
    rw [store,tabulate_eq]
    exact ((chop_grid (hc ij).mag w).bits (by positivity) le_rfl).mono le
  unfold volume
  apply le_trans (Finset.sum_le_card_nsmul _ _ (441*(4*H+7)) ?_)
  · simp [H]
  intro j _
  cases j with
  | zero => exact size input (by unfold H; omega)
  | succ j =>
    rw [trial]
    cases ok : run h w a j with
    | none => exact Nat.zero_le _
    | some b =>
      simp only [Option.map_some,Option.getD_some]
      refine size (v := 21+(h+1+(h+1))+(w+w)) ?_ (by unfold H; omega)
      rintro ⟨i,j⟩
      exact dot_bits ok i j Finset.univ

noncomputable section

def real (a : Q) := op fun i j => a (i,j)

theorem real_square (a : Q) : real (square a) = real a * real a := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp]
  let u : Matrix Coord Coord ℝ := Matrix.of (fun i j => (a (i,j):ℝ))
  have eq : (fun i j => ((square a (i,j)):ℝ)) = (u*u : Matrix Coord Coord ℝ) := by
    funext i j
    simp [square,u,Matrix.mul_apply]
  unfold real
  rw [eq]
  exact (Matrix.mulVec_mulVec x u u).symm

theorem entry (a : Q) (ij : Coord × Coord) : |(a ij:ℝ)| ≤ ‖real a‖ := by
  obtain ⟨i,j⟩ := ij
  let e : Z := Pi.single j 1
  have one : ‖e‖ = 1 := by simp [e,Pi.norm_single]
  have h := (norm_le_pi_norm (real a e) i).trans ((real a).le_opNorm e)
  rw [one,mul_one,Real.norm_eq_abs,real,apply_op] at h
  simpa [real,e,Pi.single_apply] using h

theorem rounded (w : ℕ) (a : Q) :
    ‖real (store w a) - real a‖ ≤ 21*ulp w := by
  unfold real
  rw [← map_sub]
  apply matrix_bound _ _ (by unfold ulp; positivity)
  intro i j
  simp only [Pi.sub_apply,store,tabulate_eq]
  linarith [chop_error w (a (i,j))]

variable {a b : Q} {h w n : ℕ}

theorem cap (ok : run h w a n = some b) : ‖real b‖ ≤ 42*2^h := by
  apply matrix_bound _ _ (by positivity)
  intro i j
  have bd : |(b (i,j):ℝ)| ≤ 2^(h+1) := by exact_mod_cast (stored ok (i,j)).mag
  rw [pow_succ] at bd
  linarith

def err (h w n : ℕ) := 2^((h+8)*n) * (21*ulp w)

theorem fine {p : ℕ} (hw : (h+8)*n + p + 5 ≤ w) : err h w n ≤ ulp p := by
  have le : (2:ℝ)^((h+8)*n + p + 5) ≤ 2^w := pow_le_pow_right₀ (by norm_num) hw
  rw [pow_add,pow_add] at le
  unfold err ulp
  field_simp
  nlinarith [show 0 ≤ (2:ℝ)^((h+8)*n)*2^p by positivity]

private theorem unit (hw : (h+8)*n + 5 ≤ w) : err h w n ≤ 1 := by
  simpa [ulp] using fine (p := 0) hw

private theorem advance (x : Op) (ok : run h w a n = some b)
    (hw : (h+8)*n + 5 ≤ w) (cl : ‖real b - x‖ ≤ err h w n) :
    ‖real (store w (square b)) - x*x‖ ≤ err h w (n+1) := by
  have small := cl.trans (unit hw)
  have hb := cap ok
  have one : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have hx : ‖x‖ ≤ 43*2^h := by
    rw [norm_sub_rev] at small
    linarith [norm_le_norm_sub_add x (real b)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (real (square b)) _).trans ?_
  have d : ‖real (square b) - x*x‖ ≤ 42*2^h*err h w n + err h w n*(43*2^h) := by
    rw [real_square,show real b*real b-x*x = real b*(real b-x)+(real b-x)*x by
      rw [mul_sub,sub_mul]; abel]
    exact (norm_add_le ..).trans (add_le_add
      ((norm_mul_le ..).trans (mul_le_mul hb cl (norm_nonneg _) (by positivity)))
      ((norm_mul_le ..).trans (mul_le_mul cl hx (norm_nonneg _) ((norm_nonneg _).trans cl))))
  refine (add_le_add (rounded ..) d).trans ?_
  have nn : 0 ≤ 21*ulp w := by unfold ulp; positivity
  have ge : 21*ulp w ≤ err h w n := le_mul_of_one_le_left nn (one_le_pow₀ (by norm_num))
  rw [show err h w (n+1) = 256 * 2^h * err h w n by
    unfold err; rw [Nat.mul_succ,pow_add,pow_add]; ring]
  nlinarith [mul_le_mul_of_nonneg_right one (nn.trans ge)]

/-- The rounded output itself is accurate on every accepting run,
without any stability hypothesis on the true powers. -/
theorem accuracy (hw : (h+8)*n + 5 ≤ w) (ok : run h w a n = some b) :
    ‖real b - (real a)^(2^n)‖ ≤ err h w n := by
  induction n generalizing b with
  | zero =>
    obtain ⟨rfl,_⟩ := accepted.mp ok
    simpa [err] using rounded w a
  | succ n ih =>
    rw [Nat.mul_succ] at hw
    obtain ⟨c,hc,hb⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,_⟩ := accepted.mp hb
    rw [pow_succ,pow_mul,sq]
    exact advance _ hc (by omega) (ih (by omega) hc)

private theorem passes {x : Op} (hw : (h+8)*n + 5 ≤ w)
    (bd : ‖x‖ ≤ 2^h) (cl : ‖real (store w a) - x‖ ≤ err h w n) :
    gate h w a = some (store w a) := by
  refine accepted.mpr ⟨rfl,fun ij => ?_⟩
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  refine (entry ..).trans ?_
  rw [pow_succ]
  linarith [cl.trans (unit hw),norm_le_norm_sub_add (real (store w a)) x,
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := h)]

theorem succeeds (hw : (h+8)*n + 5 ≤ w)
    (stable : ∀ j ≤ n, ‖(real a)^(2^j)‖ ≤ 2^h) :
    ∃ b, run h w a n = some b := by
  induction n with
  | zero =>
    refine ⟨_,passes (n := 0) hw (stable 0 le_rfl) ?_⟩
    simpa [err] using rounded w a
  | succ n ih =>
    have prev : (h+8)*n + 5 ≤ w := by rw [Nat.mul_succ] at hw; omega
    obtain ⟨c,hc⟩ := ih prev (fun j hj => stable j (by omega))
    rw [run,hc,Option.bind_some]
    refine ⟨_,passes hw (stable _ le_rfl) ?_⟩
    rw [pow_succ,pow_mul,sq]
    exact advance _ hc prev (accuracy prev hc)

private theorem powers (hw : (h+8)*n + 5 ≤ w) (ok : run h w a n = some b) :
    ∀ j ≤ n, ‖(real a)^(2^j)‖ ≤ 2^(h+6) := by
  intro j hj
  have prev : ∃ c, run h w a j = some c := by
    clear hw
    induction n generalizing b with
    | zero => exact ⟨b,by rwa [show j = 0 by omega]⟩
    | succ n ih =>
      rcases hj.eq_or_lt with rfl|lt
      · exact ⟨b,ok⟩
      obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp ok
      exact ih hc (by omega)
  obtain ⟨c,hc⟩ := prev
  have hw' : (h+8)*j + 5 ≤ w := le_trans (by gcongr) hw
  have d := (accuracy hw' hc).trans (unit hw')
  rw [norm_sub_rev] at d
  rw [pow_add]
  linarith [cap hc,norm_le_norm_sub_add ((real a)^(2^j)) (real c),
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := h)]

private theorem binary (A : Op) {M : ℝ} (hm : 1 ≤ M)
    (stable : ∀ j ≤ n, ‖A^(2^j)‖ ≤ M) (m : ℕ) (le : m ≤ 2^n) :
    ‖A^m‖ ≤ M^(n+1) := by
  induction n generalizing m with
  | zero =>
    have : m = 0 ∨ m = 1 := by simp at le; omega
    rcases this with rfl|rfl
    · simpa using hm
    · simpa using stable 0 le_rfl
  | succ n ih =>
    have prev := ih (fun j hj => stable j (by omega))
    rw [pow_succ] at le
    rcases le_total m (2^n) with lo|hi
    · exact (prev m lo).trans (pow_le_pow_right₀ hm (by omega))
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [pow_add,pow_succ' M (n+1)]
    exact (norm_mul_le ..).trans (mul_le_mul (stable n (by omega)) (prev r (by omega))
      (norm_nonneg _) (by linarith))

def bound (h n : ℕ) : ℝ := 2^((h+6)*(n+1))

theorem bound_one (h n : ℕ) : 1 ≤ bound h n := one_le_pow₀ (by norm_num)

/-- Binary decomposition controls *all* powers, including exponents
not visited by the program. The logarithm of the loss is bilinear. -/
theorem sound (hw : (h+8)*n + 5 ≤ w) (ok : run h w a n = some b)
    {d : ℕ} (le : d ≤ 2^n) : Runs (bound h n) (replicate d (real a)) := by
  intro u hu
  obtain ⟨len,eq⟩ := infix_replicate_iff.mp hu
  rw [eq,prod_replicate,bound,pow_mul]
  exact binary _ (one_le_pow₀ (by norm_num)) (powers hw ok) _ (len.trans le)

variable {A : ℝ → Op} {B J β L δ η ε r : ℝ} {q d : ℕ}

/-- Compare the whole string with one matrix using only the box,
a bound for the *single* return at phase zero and the phase drift.
The cost of shear is charged via the two child subproduct bounds. -/
theorem freeze (tower : Box A β q r B) (per : Function.Periodic A 1)
    (hj : 1 ≤ J) (ha : ∀ x, ‖A x‖ ≤ J) (p : ℤ)
    (lip : ∀ x y, ‖A x - A y‖ ≤ L*|x-y|) (hl : 0 ≤ L)
    (start : ‖real a - (word A β 0 q).prod‖ ≤ η)
    (hd : 0 ≤ δ) (drift : d*|(q:ℝ)*β-p| ≤ δ) (room : δ ≤ r)
    (small : 2*q*B^2*(L*δ) ≤ 1) :
    Forall₂ (fun x y => ‖x-y‖ ≤ η + 2*q*(B^2)^2*(L*δ))
      (replicate d (real a)) ((tiles A β 0 (replicate d q)).map prod) := by
  obtain ⟨hb,children⟩ := tower.sound per hj ha
  have init := (children 0 (by simpa using hd.trans room)).inside
  have approx (x : ℝ) (hx : |x| ≤ δ) :
      ‖real a - (word A β x q).prod‖ ≤ η + 2*q*(B^2)^2*(L*δ) := by
    have step : Forall₂ (fun u v => ‖u-v‖ ≤ L*δ) (word A β 0 q) (word A β x q) := by
      rw [word,word,forall₂_map_left_iff,forall₂_map_right_iff,forall₂_same]
      intro k _
      refine (lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hl)
      simpa using hx
    have e := (init.perturb (one_le_pow₀ hb) (mul_nonneg hl hd) step
      (by simpa using small)).2
    rw [length_word] at e
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add start e)
  clear children
  induction d with
  | zero => simp [tiles]
  | succ d ih =>
    have prev : d*|(q:ℝ)*β-p| ≤ δ := by
      push_cast at drift
      linarith [abs_nonneg ((q:ℝ)*β-p)]
    rw [replicate_succ,replicate_succ,tiles,map_cons]
    refine .cons ?_ (ih prev)
    rw [sum_replicate,smul_eq_mul,← periodic A β per _ _ (d*p)]
    apply approx
    rw [show 0+↑(d*q)*β-↑((d:ℤ)*p) = d*((q:ℝ)*β-p) by push_cast; ring,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    exact prev

/-- Success direction for a nonconstant string. The power bound is
derived from stability of the actual products and the freezing error. -/
theorem succeeds_near {l : List Op} {K : ℝ}
    (hw : (h+8)*n + 5 ≤ w) (hk : 1 ≤ K) (cap : 2*K ≤ 2^h)
    (stable : Runs K l) (he : 0 ≤ ε)
    (close : Forall₂ (fun x y => ‖x-y‖ ≤ ε) (replicate (2^n) (real a)) l)
    (small : 2*(2:ℝ)^n*K*ε ≤ 1) : ∃ b, run h w a n = some b := by
  have len : l.length = 2^n := by simpa using close.length_eq.symm
  have rev : Forall₂ (fun x y => ‖x-y‖ ≤ ε) l (replicate (2^n) (real a)) :=
    Forall₂.flip (close.imp fun x y h => by simpa [flip,norm_sub_rev] using h)
  have powers := (stable.perturb hk he rev (by simpa [len] using small)).1
  apply succeeds hw
  intro j hj
  rw [← prod_replicate]
  exact (powers _ (infix_replicate_iff.mpr (by simp [Nat.pow_le_pow_right (by decide : 0 < 2) hj]))).trans cap

/-- Precision schedule for a power-of-two string. `g` is the log
budget for the *accepted* powers, not a growth promise. -/
def g (h n : ℕ) := (h+6)*(n+1)
def tolerance (h n p : ℕ) := n+2*g h n+p+2
def precision (h n p : ℕ) := (h+8)*n+(p+1)+5

private theorem costs (h n p : ℕ) :
    2*2^n*bound h n*ulp (tolerance h n p) ≤ 1 ∧
    2*2^n*(bound h n)^2*ulp (tolerance h n p) = ulp (p+1) := by
  have eq : 2*2^n*(bound h n)^2*ulp (tolerance h n p) = ulp (p+1) := by
    change 2*2^n*((2:ℝ)^g h n)^2*ulp (n+2*g h n+p+2) = ulp (p+1)
    unfold ulp
    rw [pow_add,pow_add,pow_add,mul_comm 2 (g h n),pow_mul,pow_succ]
    field_simp
    ring
  refine ⟨le_trans ?_ (eq.le.trans (ulp_le_one _)),eq⟩
  have b := bound_one h n
  have he : 0 ≤ ulp (tolerance h n p) := by unfold ulp; positivity
  gcongr
  nlinarith

/-- Precision, success and acceptance are separate. In particular
an accepted output controls the true product and every subproduct
even if the original growth estimate used to choose h was wrong. -/
theorem certified {p : ℕ} {l : List Op}
    (close : Forall₂ (fun x y => ‖x-y‖ ≤ ulp (tolerance h n p))
      (replicate (2^n) (real a)) l)
    (ok : run h (precision h n p) a n = some b) :
    Runs (2*bound h n) l ∧ ‖real b - l.prod‖ ≤ ulp p := by
  have hw : (h+8)*n + 5 ≤ precision h n p := by unfold precision; omega
  obtain ⟨small,eq⟩ := costs h n p
  have he : 0 ≤ ulp (tolerance h n p) := by unfold ulp; positivity
  obtain ⟨runs,err⟩ := (sound hw ok le_rfl).perturb (bound_one ..) he close
    (by simpa using small)
  rw [prod_replicate,length_replicate,Nat.cast_pow,Nat.cast_ofNat,eq] at err
  have first := (accuracy hw ok).trans (fine (p := p+1) le_rfl)
  refine ⟨runs,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add first err).trans_eq ?_)⟩
  unfold ulp
  rw [pow_succ]
  ring

/-- A polynomial real subproduct promise gives a linear magnitude
budget in the exponent length. No eigenvector conditioning test. -/
theorem polynomial_growth {c k p : ℕ} {l : List Op}
    (growth : ∀ u, u <:+: l → ‖u.prod‖ ≤ 2^c*(1+u.length:ℝ)^k)
    (close : Forall₂ (fun x y => ‖x-y‖ ≤ ulp (tolerance (c+(n+1)*k+1) n p))
      (replicate (2^n) (real a)) l) :
    ∃ b, run (c+(n+1)*k+1) (precision (c+(n+1)*k+1) n p) a n = some b ∧
      ‖real b - l.prod‖ ≤ ulp p := by
  let H := c+(n+1)*k
  have len : l.length = 2^n := by simpa using close.length_eq.symm
  have stable : Runs (2^H) l := by
    intro u hu
    have le : (u.length:ℝ) ≤ 2^n := by exact_mod_cast hu.length_le.trans_eq len
    have hi : (1+u.length:ℝ) ≤ 2^(n+1) := by
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
    unfold H
    rw [pow_add,pow_mul]
    exact (growth _ hu).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hi _) (by positivity))
  have he : 0 ≤ ulp (tolerance (H+1) n p) := by unfold ulp; positivity
  have le : (2:ℝ)^H ≤ bound (H+1) n := by
    unfold bound
    apply pow_le_pow_right₀ (by norm_num)
    rw [Nat.mul_succ]
    omega
  have small : 2*2^n*2^H*ulp (tolerance (H+1) n p) ≤ 1 := by
    refine le_trans ?_ (costs (H+1) n p).1
    gcongr
  obtain ⟨b,ok⟩ := succeeds_near (h := H+1) (w := precision (H+1) n p)
    (by unfold precision; omega) (one_le_pow₀ (by norm_num)) (by rw [pow_succ'])
    stable he close small
  exact ⟨b,ok,(certified close ok).2⟩

/-- No check over the expanded final digit. Exact resonance uses
δ = 0, with any certified single-block rounding error η. -/
theorem terminal {N : ℕ} (tower : Box A β q r B) (per : Function.Periodic A 1)
    (hj : 1 ≤ J) (ha : ∀ x, ‖A x‖ ≤ J) (p : ℤ)
    (lip : ∀ x y, ‖A x - A y‖ ≤ L*|x-y|) (hl : 0 ≤ L)
    (start : ‖real a - (word A β 0 q).prod‖ ≤ η)
    (hd : 0 ≤ δ) (drift : d*|(q:ℝ)*β-p| ≤ δ) (room : δ ≤ r)
    (child : 2*q*B^2*(L*δ) ≤ 1)
    (string : 2*d*bound h n*(η + 2*q*(B^2)^2*(L*δ)) ≤ 1)
    (enough : N ≤ d*q) (le : d ≤ 2^n) (hw : (h+8)*n + 5 ≤ w)
    (ok : run h w a n = some b) :
    Runs (B^2*(2*bound h n)) (word A β 0 N) := by
  have close := freeze tower per hj ha p lip hl start hd drift room child
  have ge := bound_one h n
  have he := (norm_nonneg _).trans start
  exact tower.finish_runs per hj ha p (drift.trans room) enough (by linarith)
    ((sound hw ok le).perturb ge (by positivity) close (by simpa using string)).1

/-- A single rational turn matrix may include shear. The local test
already charges its error against the physical kernel. Neither the
true orbit nor a list of turn products is supplied here. -/
theorem periodic_signed {input : Spatial.Input} {p N : ℕ} {answer : Physical → ℝ}
    {Y : ℝ → Z} {T H P : ℝ}
    (data : ReturnArc.Local input (decide (T < 0)) H r Y (fun _ => real a) 0 P)
    (mass : ∀ i, 0 < input.m i)
    (apart : ∀ i j, i ≠ j → 0 < separation (input.p i) (input.p j))
    (date : |T| ≤ H) (clock : H ≤ N*P) (le : N ≤ 2^n)
    (hw : (h+8)*n + 5 ≤ w) (ok : run h w a n = some b)
    (test : ReturnArc.budget data (bound h n) N < r) (read : r ≤ 1/(10*2^p))
    (out : ∀ i, |Y |T| (.inl i) - answer i| ≤ 1/(10*2^p)) :
    Correct input T p answer := by
  refine ReturnArc.signed data mass apart date clock ?_ test read out
  have eq : word (fun _ => real a) 0 0 N = replicate N (real a) := by
    simp [word,map_const']
  rw [eq]
  exact sound hw ok le

end
end ThreeBody.ReturnPower
