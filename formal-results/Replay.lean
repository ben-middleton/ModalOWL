import Lean
import Lean.Replay
/-! Replay each project module against its own imports. A fresh environment
per module keeps private declarations scoped to the file that introduced them.
The kernel replay API covers safe, total declarations. Audit.lean checks the
transitive axiom dependencies of the stated results separately. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ModalEL}] {} (trustLevel := 0)
  let mut total := 0
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if !(`ModalEL).isPrefixOf m then continue
    let base ← importModules data.imports {} (trustLevel := 0)
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial || base.contains ci.name then continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Unexpected axiom {ci.name}")
      cs := cs.insert ci.name ci
    let checked ← base.replay cs
    for (n, _) in cs do
      unless checked.contains n do throw (IO.userError s!"Missing {n}")
    total := total + cs.size
    IO.println s!"{m}: replayed {cs.size} declarations."
  if total == 0 then throw (IO.userError "No ModalEL declarations found")
  IO.println s!"Replayed {total} safe, total declarations, no project axioms among them."
