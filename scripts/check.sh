#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/sources.py
case "${1:-core}" in
  core)
    lake build OpenRecursion Checks
    lake env lean -DwarningAsError=true Examples.lean
    ;;
  certificates)
    export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
    lake build Certificates
    ;;
  math)
    cd math
    mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' OpenRecursionMath/*.lean | sort -u)
    lake exe cache get "${modules[@]}"
    lake build OpenRecursionMath
    lake env lean -DwarningAsError=true Examples.lean
    ;;
  *) echo 'Usage: bash scripts/check.sh [core|certificates|math]' >&2; exit 2 ;;
esac
