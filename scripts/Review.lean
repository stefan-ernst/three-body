import Lean

/- Loaded after the modules under review. This is syntactic triage of elaborated
   statements, not a decision procedure for the consistency of hypotheses. -/
namespace StatementReview
open Lean Meta

private partial def conjuncts (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    #[e] ++ conjuncts e.appFn!.appArg! ++ conjuncts e.appArg!
  else #[e]

private def opposite (p q : Expr) : Bool :=
  p.not? == some q ||
    (p.isAppOfArity ``Ne 3 && q.isAppOfArity ``Eq 3 && p.getAppArgs == q.getAppArgs) ||
    (p.isAppOfArity ``LT.lt 4 && q.isAppOfArity ``LE.le 4 &&
      p.appArg! == q.appFn!.appArg! && p.appFn!.appArg! == q.appArg!)

private def reflexive (p : Expr) (head : Name) : Bool :=
  p.isAppOf head && p.getAppNumArgs ≥ 2 && p.appArg! == p.appFn!.appArg!

-- Look through one named predicate, without normalizing arbitrary mathematics.
private def exposePredicate (e : Expr) : MetaM Expr := do
  let some n := e.getAppFn.constName? | return e
  let some (.defnInfo _) := (← getEnv).find? n | return e
  return (← unfoldDefinition? e (ignoreTransparency := true)).getD e

private def inspect (mod : Name) (decl : ConstantInfo) : MetaM Json := do
  let env ← getEnv
  let statement := (← ppExpr decl.type).pretty 110
  forallTelescope decl.type fun xs goal => do
    let goal := goal.consumeMData
    let mut hyps := #[]
    let mut records := #[]
    let mut fields : Array String := #[]
    let mut projected := #[]
    let mut count := 0
    for x in xs do
      let t ← inferType x
      if ← isProp t then
        hyps := hyps ++ conjuncts t
        let expanded ← exposePredicate t
        if expanded != t then hyps := hyps ++ conjuncts expanded
        count := count + 1
      -- A Type-valued input can carry the hard part of the theorem too.
      let body ← forallTelescope t fun _ body => pure body.getAppFn.constName?
      if let some n := body then
        if isStructure env n && !isClass env n then
          records := records.push n.toString
          if !t.isForall then
            for f in getStructureFields env n do
              let some proj := getProjFnForField? env n f | continue
              if ← isProp (← getConstInfo proj).type then
                fields := fields.push proj.toString
                let fieldType ← inferType (← mkProjection x f)
                projected := projected ++ conjuncts fieldType
    let mut flags : Array String := #[]
    if hyps.contains goal then flags := flags.push "conclusion-in-premises"
    if projected.contains goal && !fields.contains decl.name.toString then
      flags := flags.push "conclusion-in-field"
    if (← exposePredicate goal).isConstOf ``True || reflexive goal ``Eq || reflexive goal ``Iff then
      flags := flags.push "trivial-conclusion"
    hyps := hyps ++ projected
    if hyps.any fun p => p.isConstOf ``False || reflexive p ``Ne || reflexive p ``LT.lt then
      flags := flags.push "impossible-premise"
    if hyps.any fun p => hyps.any (opposite p) then
      flags := flags.push "opposed-premises"
    return Json.mkObj [
      ("module", toJson mod.toString), ("name", toJson decl.name.toString),
      ("private", toJson (isPrivateName decl.name)), ("statement", toJson statement),
      ("premises", toJson count), ("structures", toJson records),
      ("proof_fields", toJson fields), ("flags", toJson flags)]

def report (modules : String) : Elab.Command.CommandElabM Unit := Elab.Command.liftTermElabM do
  let env ← getEnv
  for mod in modules.splitOn " " do
    let some idx := env.getModuleIdx? mod.toName | throwError "missing module {mod}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      if c.isTheorem then
        let row ← Core.withCurrHeartbeats <| inspect mod.toName c
        IO.println ("STATEMENT " ++ row.compress)

end StatementReview
