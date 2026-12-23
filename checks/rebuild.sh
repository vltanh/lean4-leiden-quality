#!/usr/bin/env bash
# Run via "lake env bash checks/rebuild.sh" after the Mathlib cache is ready.
# A fresh output directory prevents stale project objects from hiding errors.
set -euo pipefail
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/LeidenQuality"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for module in Base Lower CPM Grid Examples Realization Traps Leaves Orders Moves Regular Insertion Margin Cuts Envelope Sparsity Star Matching Four Pools Extensions Incidence Aggregate Visits HubGrid Deterministic Extremal Cells Resolution; do
  echo "Checking LeidenQuality.$module"
  lean -DwarningAsError=true -o "$out/LeidenQuality/$module.olean" "LeidenQuality/$module.lean"
done
lean -DwarningAsError=true -o "$out/LeidenQuality.olean" LeidenQuality.lean
lean -DwarningAsError=true checks/Audit.lean
