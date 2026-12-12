import PositiveInvariantSubspace.BipartiteBand
import Lean.Util.CollectAxioms

/-! Inspect the main results and check the foundations of every declaration
from the twelve modules of the formalization, including private helpers. -/

#synth BanachLattice PositiveInvariantSubspace.HR

#print axioms PositiveInvariantSubspace.companion_polynomial
#print axioms PositiveInvariantSubspace.two_copies_step
#print axioms PositiveInvariantSubspace.exists_stages
#print axioms PositiveInvariantSubspace.limit_quasinilpotent
#print axioms PositiveInvariantSubspace.limit_cyclic
#print axioms PositiveInvariantSubspace.Atomic.cycle_bound
#print axioms PositiveInvariantSubspace.constructedOperator_spec
#print axioms PositiveInvariantSubspace.positive_cyclic_contraction
#print axioms PositiveInvariantSubspace.real_restriction_corollary
#print axioms PositiveInvariantSubspace.invariant_subspace_counterexamples

#print axioms PositiveInvariantSubspace.positive_transitive_bipartite_contraction
#print axioms PositiveInvariantSubspace.positive_square_counterexample

#print axioms PositiveInvariantSubspace.positive_transitive_bipartite_order_contraction
#print axioms PositiveInvariantSubspace.positive_real_square_band_counterexample
#print axioms PositiveInvariantSubspace.realEvenBand_nontrivial

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for (name, _) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index]!
    unless (`PositiveInvariantSubspace).isPrefixOf moduleName do continue
    modules := modules.insert moduleName
    count := count + 1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses the unexpected axiom {ax}"
  unless modules.size == 12 do
    throwError "Expected twelve project modules, found {modules.size}"
  logInfo m!"Checked {count} declarations in {modules.size} project modules."
