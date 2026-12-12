#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version
if [ "${WORK25_FETCH_CACHE:-1}" = 1 ]; then
  lake exe cache get
fi
lake build PositiveInvariantSubspace.BipartiteBand PositiveInvariantSubspace.LJW
lake env lean scripts/check_ljw_release.lean
lake env lean scripts/check_ljw_draft_axioms.lean
lake env lean scripts/check_bipartite_band_axioms.lean
lake env lean --run scripts/replay_work25.lean
