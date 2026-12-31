#!/usr/bin/env bash
# Build the library, rerun the checks and compare them with verification/.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake build
for f in Audit CheckUniform Statements Corollary2; do
  lake env lean "$f.lean" > "$out/$f.txt"
  diff "verification/$f.txt" "$out/$f.txt"
  echo "$f: matches verification/$f.txt"
done
