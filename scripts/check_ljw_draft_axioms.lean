import PositiveInvariantSubspace.LJW
import Lean.Util.CollectAxioms

/-! Audit all imported LJW declarations, including the terminal proofs.
    This must actually run successfully; a source listing is not an audit. -/
open Lean in
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := names[index]!
    unless (`PositiveInvariantSubspace.LJW).isPrefixOf moduleName do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses the unexpected axiom {ax}"
  logInfo m!"LJW axiom audit: {count} declarations."
