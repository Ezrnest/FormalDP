import FormalDP
import Lean

/- Inspect the compiled library without importing its audit commands. Use
   module ownership rather than declaration names to include generated and
   private theorem declarations, even when their names start outside FormalDP. -/
open Lean

set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let mut modules : Array (String × Array String) := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if !(`FormalDP).isPrefixOf mod then continue
    let deps := env.header.moduleData[i]!.imports.map (·.module)
    let internalDeps := deps.filter fun dep => (`FormalDP).isPrefixOf dep
    modules := modules.push (mod.toString, internalDeps.map Name.toString)
  let mut theorems : Array (String × Array String) := #[]
  for (n, ci) in env.constants do
    if !ci.isTheorem then continue
    let some idx := env.getModuleIdxFor? n | continue
    if !(`FormalDP).isPrefixOf env.header.moduleNames[idx.toNat]! then continue
    let ax ← Lean.collectAxioms n
    theorems := theorems.push (n.toString, ax.map Name.toString)
  let report := Json.mkObj [("modules", toJson modules), ("theorems", toJson theorems)]
  IO.println ("FormalDP.environment " ++ report.compress)
