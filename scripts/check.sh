#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for test in deterministic general verify strict; do
  python3 -B "scripts/$test.py"
done
