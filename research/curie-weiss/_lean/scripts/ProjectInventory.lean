module
public import Lean
public section
open Lean

/-- Read actual complete compiled project declarations, not erased import signatures.
This is evidence extraction. Proof checking is separately performed by KernelReplayBatch. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut all : Std.HashMap Name (Name × ConstantInfo) := {}
  for arg in args do
    let m := arg.toName
    let f ← findOLean m
    let parts ← readModuleDataParts #[f,OLeanLevel.server.adjustFileName f,
      OLeanLevel.private.adjustFileName f]
    let some last := parts[2]? | throw <| IO.userError s!"Missing full module {m}"
    unless last.1.constNames.size == last.1.constants.size do
      throw <| IO.userError s!"Bad full declaration table {m}"
    IO.println <| (Json.mkObj [("category",toJson "MODULE"),
      ("module",toJson m.toString),("names",toJson (last.1.constNames.map Name.toString))]).compress
    for n in last.1.constNames, ci in last.1.constants do
      unless n == ci.name do throw <| IO.userError "Name/table mismatch"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unauthorized project declaration {n}"
      if let some prior := all[n]? then
        unless prior.2 == ci && ci.isTheorem do
          throw <| IO.userError s!"Nonidentical cached declaration {n}"
      else
        all := all.insert n (m,ci)
  for (n,(m,ci)) in all.toList do
    let valueDeps := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => #[]
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quotient"
      | .axiomInfo _ => "axiom"
    IO.println <| (Json.mkObj [("category",toJson "CONSTANT"),
      ("name",toJson n.toString),("owner",toJson m.toString),("kind",toJson kind),
      ("level_params",toJson (ci.levelParams.map Name.toString)),
      ("type",toJson (reprStr ci.type)),
      ("type_dependencies",toJson (ci.type.getUsedConstants.map Name.toString)),
      ("value_dependencies",toJson (valueDeps.map Name.toString)),
      ("all_dependencies",toJson (ci.getUsedConstantsAsSet.toList.map Name.toString))]).compress
  return 0
