import Lean

/- Read compiled declarations, including opaque proof bodies. This executable is
   tooling only: it is deliberately outside the mathematical library and audits. -/
open Lean

namespace FormalDP.ProofGraph

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.header.mainModule

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"

def names (s : NameSet) : Json := toJson (s.toArray.map Name.toString)

def exportGraph : MetaM Json := do
  let env ← getEnv
  let mut nodes : Array Json := #[]
  let mut externals : NameSet := {}
  for (n, ci) in env.constants do
    let mod := moduleOf env n
    if !(`FormalDP).isPrefixOf mod then continue
    let typeDeps := ci.type.getUsedConstantsAsSet
    let valueDeps := (ci.value? true).map Expr.getUsedConstantsAsSet |>.getD {}
    for d in typeDeps.toArray ++ valueDeps.toArray do
      if !(`FormalDP).isPrefixOf (moduleOf env d) then
        externals := externals.insert d
    let ranges ← findDeclarationRanges? n
    let statement ← try
      pure (← Meta.ppExpr ci.type).pretty
    catch _ => pure "[Pretty-print unavailable; see source.]"
    let doc ← findDocString? env n
    nodes := nodes.push <| Json.mkObj [
      ("id", toJson n.toString), ("module", toJson mod.toString),
      ("kind", toJson (kind ci)), ("internal", toJson n.isInternal),
      ("line", toJson (ranges.map (·.selectionRange.pos.line))),
      ("endLine", toJson (ranges.map (·.range.endPos.line))),
      ("statement", toJson statement), ("doc", toJson (doc.getD "")),
      ("typeDeps", names typeDeps), ("valueDeps", names valueDeps)]
  let mut externalNodes : Array Json := #[]
  for n in externals do
    externalNodes := externalNodes.push <| Json.mkObj [
      ("id", toJson n.toString), ("module", toJson (moduleOf env n).toString)]
  let mut modules : Array Json := #[]
  for i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]!
    if (`FormalDP).isPrefixOf n then
      modules := modules.push <| Json.mkObj [
        ("id", toJson n.toString),
        ("imports", toJson (env.header.moduleData[i]!.imports.map (·.module.toString)))]
  return Json.mkObj [("nodes", toJson nodes), ("externals", toJson externalNodes),
    ("modules", toJson modules)]

end FormalDP.ProofGraph

unsafe def main (args : List String) : IO Unit := do
  let [output] := args | throw <| IO.userError "Usage: ExportProofGraph.lean OUTPUT.json"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := ({} : Options).set `maxRecDepth (10000 : Nat) |>.set `maxHeartbeats (0 : Nat)
  let env ← importModules #[{ module := `FormalDP }] opts (loadExts := true)
  let (data, _, _) ← FormalDP.ProofGraph.exportGraph.toIO
    { fileName := "proof-graph", fileMap := default, options := opts } { env }
  IO.FS.writeFile output data.compress
