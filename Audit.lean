import Equilibrium
import Lean.Util.CollectAxioms

/-! Inspect transitive dependencies of every theorem in every local module,
including private helpers. Run after building the whole library. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut st : CollectAxioms.State := {}
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Equilibrium).isPrefixOf mod then
      modules := modules + 1
      for c in data.constants do
        if let .thmInfo info := c then
          count := count + 1
          let (_, newSt) := ((CollectAxioms.collect info.name).run env).run st
          st := newSt
  if count == 0 then throwError "No local declarations inspected"
  for a in st.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"Scanned {modules} project modules and {count} theorem declarations (including generated helpers)."
  logInfo m!"Axioms used: {st.axioms}"
