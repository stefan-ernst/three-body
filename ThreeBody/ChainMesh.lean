module

public import ThreeBody.ChainCheck

/-! Mesh length only, independent of whether a polynomial proposal
passes inspection. One tick is 1/40 unit of physical time. -/
@[expose] public section
namespace ThreeBody.Spatial.Cert.Chain.Mesh

-- Unclipped endpoint. The last step in each block is cut at the target.
def advance (n : Nat) := n + (40+5*n)/40

def after (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => advance (after n k)

def Hits (start target steps : Nat) :=
  (∀ k < steps, after start k < target) ∧ target ≤ after start steps

theorem first : Hits 0 40 19 := by
  constructor
  · intro k hk
    have h : ∀ j : Fin 19, after 0 j < 40 := by decide
    exact h ⟨k,hk⟩
  · decide

theorem doubling {n : Nat} (h : 40 ≤ n) : Hits n (2*n) 6 := by
  have bound (k : Nat) :
      9*after n k ≤ 8*after n (k+1) ∧ 8*after n (k+1) ≤ 9*after n k+8 := by
    rw [after,advance]
    omega
  have a := bound 0
  have b := bound 1
  have c := bound 2
  have d := bound 3
  have e := bound 4
  have f := bound 5
  simp only [Nat.reduceAdd] at a b c d e f
  have z : after n 0 = n := rfl
  constructor
  · intro k hk
    have m : after n k ≤ after n 5 := by
      have mono (i j : Nat) (hij : i ≤ j) : after n i ≤ after n j := by
        induction hij with
        | refl => exact Nat.le_refl _
        | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
      exact mono _ _ (by omega)
    omega
  · omega

/-- Number of steps up to T=2^j, with clipping at 1,2,4,... -/
inductive Reaches : Nat → Nat → Prop
  | start {k} : Hits 0 40 k → Reaches 40 k
  | more {n r k} : Reaches n r → Hits n (2*n) k → Reaches (2*n) (r+k)

theorem horizon (j : Nat) : Reaches (40*2^j) (19+6*j) := by
  induction j with
  | zero => simpa using Reaches.start first
  | succ j ih =>
    have h := Reaches.more ih (doubling (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_succ,← Nat.add_assoc]
    exact h

end ThreeBody.Spatial.Cert.Chain.Mesh
