import Release007
import Lean
/-! Fail-closed audit of declarations from every imported Release007 module,
including private names and generated support declarations. No local axioms,
admissions, native-evaluation trusts, or other nonstandard dependencies may
appear. This measures proof trust, not coverage or accuracy of statements. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut decls := 0
  let mut targets : Array Name := #[]
  let mut thms := 0
  let mut mods : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Release007).isPrefixOf mod do continue
    mods := mods.insert mod
    decls := decls + 1
    match info with
    | .axiomInfo _ => throwError "Project declares a new axiom: {name} (module {mod})"
    | .thmInfo _ => thms := thms + 1
    | _ => pure ()
    targets := targets.push name
  -- Reuse the visited-name set across roots; this is Lean's own stock
  -- #print axioms traversal, not a textual parser or a counting heuristic.
  let walk : CollectAxioms.M Unit := targets.forM CollectAxioms.collect
  let (_, result) := (walk.run env).run {}
  for ax in result.axioms do
    unless allowed.contains ax do
      for name in targets do
        if (← collectAxioms name).contains ax then
          throwError "Unexpected axiom {ax} reachable from {name}"
      throwError "Unexpected axiom {ax}"
  if thms = 0 then throwError "No Release007 theorems found: incomplete audit"
  logInfo m!"Axiom whitelist PASS: {decls} declarations, including {thms} theorem declarations, in {mods.toList.length} loaded project modules. Only propext, Classical.choice, Quot.sound allowed."

