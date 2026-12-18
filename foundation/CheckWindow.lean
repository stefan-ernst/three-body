import WindowReturn
import WindowDelay
import Lean.Util.CollectAxioms

open ThreeBody.Window

#print axioms ThreeBody.Window.sound
#print axioms Future.unique
#print axioms last_mono
#print axioms Delay.direct
#print axioms Delay.delay
#print Result
#check verify_sound
#print axioms verify_sound

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← collectAxioms ``ThreeBody.Window.verify_sound).filter fun ax => !allowed.contains ax
  unless extra.isEmpty do throwError "Unapproved escape proof dependencies: {extra}"
