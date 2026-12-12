#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for tool in lean lake; do
  command -v "$tool" >/dev/null || { echo "ERROR: $tool not installed" >&2; exit 127; }
done
lean --version
lake exe cache get
lake build PositiveInvariantSubspace.BipartiteBand PositiveInvariantSubspace.LJW
lake env lean scripts/check_bipartite_band_axioms.lean
lake env lean scripts/check_ljw_draft_axioms.lean
lake env lean scripts/check_ljw_release.lean
