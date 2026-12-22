module
public import Lean.CoreM
public import Lean.Replay
public section
open Lean

/-- Replay every constant owned by the explicit module set into a base that contains
only their external imports. Refuse any target constant already trusted by the base.
The actual checker is the unmodified stock Kernel.Environment.replay. -/
unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then throw <| IO.userError "Explicit module set required"
  initSearchPath (← findSysroot)
  let modules := args.map String.toName
  if modules.any Name.isAnonymous then throw <| IO.userError "Invalid target module"
  if modules.eraseDups.length != modules.length then
    throw <| IO.userError "Duplicate target modules"
  let owned : NameSet := modules.foldl (fun s n => s.insert n) {}
  let mut external : Array Import := #[]
  let mut imported : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut counts : Array (Name × Nat) := #[]
  for module in modules do
    let mFile ← findOLean module
    let mut files := #[mFile]
    let server := OLeanLevel.server.adjustFileName mFile
    let privateFile := OLeanLevel.private.adjustFileName mFile
    unless (← server.pathExists) && (← privateFile.pathExists) do
      throw <| IO.userError s!"Incomplete module parts: {module}"
    files := files.push server |>.push privateFile
    let parts ← readModuleDataParts files
    unless parts.size == 3 do throw <| IO.userError s!"Expected all three module parts: {module}"
    let some first := parts[0]? | throw <| IO.userError s!"Missing exported data: {module}"
    for imp in first.1.imports do
      unless owned.contains imp.module || imported.contains imp.module do
        imported := imported.insert imp.module
        external := external.push imp
    let some lastPair := parts[2]? | throw <| IO.userError s!"Missing private data: {module}"
    let last := lastPair.1
    unless last.constNames.size == last.constants.size do
      throw <| IO.userError s!"Mismatched constant arrays: {module}"
    let mut count := 0
    for name in last.constNames, ci in last.constants do
      unless name == ci.name do throw <| IO.userError s!"Constant/name mismatch: {module}"
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unsafe or partial target would be skipped: {name}"
      if ci.isAxiom then throw <| IO.userError s!"Unauthorized target axiom: {name}"
      if let some previous := constants[name]? then
        unless previous == ci && ci.isTheorem do
          throw <| IO.userError s!"Nonidentical duplicate target constant: {name}"
        IO.println s!"identical cached theorem occurrence {name} in {module}"
      else
        constants := constants.insert name ci
      count := count + 1
    counts := counts.push (module, count)
  let (_, state) ← importModulesCore external |>.run
  let env ← finalizeImport state external {} 0 false false (isModule := true)
  for (name, _) in constants.toList do
    if (env.toKernelEnv.find? name).isSome then
      throw <| IO.userError s!"Target already present in trusted base: {name}"
  IO.println s!"replaying {constants.size} fresh constants from {modules.length} explicit modules"
  (← IO.getStdout).flush
  discard <| env.toKernelEnv.replay constants
  for (module, count) in counts do
    IO.println s!"kernel accepted explicit {module} ({count} fresh owned constants)"
  (← IO.getStdout).flush
  return 0
