import LeanChecker.Replay
import Lean.CoreM

/-!
# One-pass replay of every Release007 theorem and logical declaration against unmodified public libraries

It is expensive to load all of mathlib afresh once per project file. This driver
uses the `Environment.replay'` API of Lean's stock `leanchecker`, supplying
the **whole project at once**, in dependency order, to a base containing *no*
Release007 module or declaration. The base is the pinned external dependencies.
A separate pass checks their axiom whitelist; this is not a second implementation
of Lean's kernel. Run with `lake env lean --run KernelReplay.lean`.
-/

open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let rootName := `Release007
  withImportModules #[{module := rootName}] {} fun full => do
    let mut parts : Std.HashMap Name ConstantInfo := {}
    let mut proved := 0
    let mut runtime : NameSet := {}
    let mut mods : NameSet := {}
    for (n, c) in full.constants.toList do
      let some idx := full.getModuleIdxFor? n | continue
      let mod := full.header.moduleNames[idx.toNat]!
      unless rootName.isPrefixOf mod do continue
      mods := mods.insert mod
      if c.isUnsafe || c.isPartial then
        if c matches .thmInfo _ then throw <| IO.userError s!"Unsafe or partial theorem: {n}"
        runtime := runtime.insert n
        continue
      match c with
      | .axiomInfo _ => throw <| IO.userError s!"Project-local axiom: {n}"
      | .thmInfo _ => proved := proved + 1
      | _ => pure ()
      parts := parts.insert n c
    for required in [`Release007.positive_quantum_catalysis,
        `Release007.Graded.selected_quantum_catalysis,
        `Release007.StrictRaw.FFHT.finite_large_sample] do
      unless parts.contains required do throw <| IO.userError s!"Missing required endpoint {required}"
    let mut libraries : Array Import := #[]
    for n in full.header.moduleNames do
      if !rootName.isPrefixOf n then libraries := libraries.push { module := n }
    IO.println s!"Selected {parts.size} Release007 declarations ({proved} theorem declarations, {mods.toList.length} declaring modules)."
    for (n, c) in parts.toList do
      for dep in c.getUsedConstantsAsSet do
        if runtime.contains dep then throw <| IO.userError s!"Logical declaration {n} refers to runtime-only entry {dep}"
    IO.println s!"Excluded {runtime.toList.length} runtime-only, non-theorem entries; no logical declaration refers to any of them."
    for n in runtime.toList do IO.println s!"  runtime-only: {n}"
    (← IO.getStdout).flush
    withImportModules libraries {} fun base => do
      for n in base.header.moduleNames do
        if rootName.isPrefixOf n then throw <| IO.userError s!"Project module preloaded in external base: {n}"
      for (n, _) in parts.toList do
        if base.contains n then throw <| IO.userError s!"Project declaration preloaded in external base: {n}"
      IO.println s!"External-only environment: {base.header.moduleNames.size} modules; zero project constants present. Replaying."
      (← IO.getStdout).flush
      let checked ← base.replay' parts
      for (n, _) in parts.toList do
        unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Declaration missing after kernel replay: {n}"
      IO.println s!"Whole-project kernel replay PASS: {parts.size} declarations, {proved} theorem declarations, {mods.toList.length} project modules; all theorem declarations included; runtime-only entries reported separately."
