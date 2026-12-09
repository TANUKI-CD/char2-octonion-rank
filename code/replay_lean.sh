#!/usr/bin/env bash
# Rebuild a root and its imports. The full library replay also checks the axiom audit.
set -euo pipefail
repo="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
root="${1:-OctonionRank}"
roots=("$root")
if [[ "$root" == OctonionRank ]]; then
  roots+=(Audit)
fi
modules=$(python3 "$repo/code/module_order.py" "${roots[@]}")
export OCTONION_BUILD_DIR="${OCTONION_BUILD_DIR:-$repo/.work/replay}"
rm -rf "$OCTONION_BUILD_DIR"
mkdir -p "$OCTONION_BUILD_DIR"
while IFS= read -r module; do
  printf 'Checking %s\n' "$module"
  mkdir -p "$(dirname -- "$OCTONION_BUILD_DIR/$module.olean")"
  bash "$repo/code/check_lean.sh" -o "$OCTONION_BUILD_DIR/$module.olean" "$repo/lean/$module.lean"
done <<< "$modules"
printf 'Replay of %s finished\n' "$root"
