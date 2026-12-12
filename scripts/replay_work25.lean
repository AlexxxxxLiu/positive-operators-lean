import Lean

/- Recheck both work25 targets from .olean declarations.
   Only Mathlib and BanLat are imported into the starting environment.
   The project uses non-module Lean files with one .olean part per file. -/
open Lean

def projectModules : Array Name := #[
  `PositiveInvariantSubspace.Basic, `PositiveInvariantSubspace.Finite,
  `PositiveInvariantSubspace.Step, `PositiveInvariantSubspace.Levels,
  `PositiveInvariantSubspace.Limit, `PositiveInvariantSubspace.Cyclicity,
  `PositiveInvariantSubspace.Background, `PositiveInvariantSubspace,
  `PositiveInvariantSubspace.BipartiteLimit, `PositiveInvariantSubspace.BipartiteOrder,
  `PositiveInvariantSubspace.BipartiteSquare, `PositiveInvariantSubspace.BipartiteBand,
  `PositiveInvariantSubspace.LJW.ChainCore, `PositiveInvariantSubspace.LJW.Consequences,
  `PositiveInvariantSubspace.LJW.FiniteTransfer, `PositiveInvariantSubspace.LJW.InfiniteReach,
  `PositiveInvariantSubspace.LJW.ReachMass, `PositiveInvariantSubspace.LJW.SeriesBounds,
  `PositiveInvariantSubspace.LJW.Targets, `PositiveInvariantSubspace.LJW.WeightedEndpoint,
  `PositiveInvariantSubspace.LJW]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut generated := 0
  for mod in projectModules do
    let path ← findOLean mod
    let parts ← readModuleDataParts #[path]
    if h : parts.size = 0 then throw <| IO.userError s!"missing module {mod}" else
    let data := parts[0].1
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        unless ci.name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"unexpected non-kernel declaration {ci.name}"
        IO.println s!"Generated helper outside replay (unsafe={ci.isUnsafe}, partial={ci.isPartial}): {ci.name}"
        generated := generated + 1
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {ci.name}"
      if decls.contains ci.name then throw <| IO.userError s!"duplicate declaration {ci.name}"
      decls := decls.insert ci.name ci
    IO.println s!"{mod}  {data.constants.size}"
  let deps : Array Import := #[{module := `Mathlib}, {module := `BanLat.Examples.Lp.Basic},
    {module := `BanLat.Operators.Positive}, {module := `BanLat.Substructures.Band.BandProjection.Basic}]
  let env ← importModules deps {} (leakEnv := true)
  for n in env.header.moduleNames do
    if (`PositiveInvariantSubspace).isPrefixOf n then throw <| IO.userError s!"unexpected import {n}"
  let checked ← env.toKernelEnv.replay decls
  for n in #[`PositiveInvariantSubspace.LJW.common_graded_powers,
             `PositiveInvariantSubspace.LJW.common_formal_series] do
    let some (.thmInfo _) := checked.find? n | throw <| IO.userError s!"theorem missing: {n}"
    IO.println s!"Kernel accepted {n}"
  IO.println s!"Compiler-generated helpers outside replay: {generated}"
  IO.println s!"Kernel replay OK: {decls.size} declarations in {projectModules.size} project modules."
