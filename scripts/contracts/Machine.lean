import ThreeBody.BlockNetworks

namespace Review
open ThreeBody BlockLearn BlockCheck Binary StateTransition

-- Runs quantifies over compatible callers. Construct one, with a separate
-- exit label, so an impossible linking condition cannot certify a program.
def linked (a : Code) : Option a.L → Instr (Option a.L)
  | some l => a.emit some none l
  | none => .halt

def blank (w : List Bool) : Bank := ⟨w,[],[],[],[],[]⟩

theorem concrete {a : Code} {u v : List Bool} {t : ℕ} (h : Acts a u v t) :
    Nonempty (EvalsToInTime (Turing.TM2.step (linked a))
      (Code.cfg (some a.start) (blank u)) (some (Code.cfg none (blank v))) t) := by
  have run := h ⟨[],[],[],[]⟩ [] [] (Option a.L) (linked a) some none (fun _ => rfl)
  rw [List.append_nil, List.append_nil] at run
  exact run

theorem verifier :
    ∃ (a : Code) (P : Polynomial ℕ), ∀ (x : (Setup × ℕ) × Query),
      let c := x.1.1.candidate x.2 x.1.2
      Nonempty (EvalsToInTime (Turing.TM2.step (linked a))
        (Code.cfg (some a.start) (blank (query.put x.2 ++ candidate.put c)))
        (some (Code.cfg none (blank [(check x.2 c).isSome])))
        (P.eval (Trial.data.put x).length)) := by
  obtain ⟨a,P,runs⟩ := Trial.checked_program
  refine ⟨a,P,fun x => ?_⟩
  have hr := concrete (runs x)
  have hb (b : Bool) : Wire.bit.put b = [b] := rfl
  rw [hb] at hr
  unfold Trial.build Wire.len at hr
  exact hr

-- A different claim: constructing the arrays is an explicit premise.
theorem constructor_cost (cols : Trial.Columns) :
    ∃ e : Engine, ∀ r d : ℕ, ∃ P : Polynomial ℕ, ∀ B q, Uniform.Promised r d B q →
      ∃ c : Candidate, check q c = some c.answer ∧
        Nonempty (Turing.TM2OutputsInTime e.machine (query.put q) (some (candidate.put c))
          (P.eval (B + (q.T.num.natAbs.size + q.T.den.size + 1) + q.p + 1))) := by
  obtain ⟨e,p,body⟩ := Trial.from_columns cols
  refine ⟨e, fun r d => ?_⟩
  obtain ⟨P,h⟩ := e.compose body r d
  refine ⟨P, fun B q hq => ?_⟩
  obtain ⟨j,result,run⟩ := h B q hq
  exact ⟨_,result.1.accepted,run⟩

end Review
