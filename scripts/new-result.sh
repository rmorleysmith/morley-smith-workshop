#!/usr/bin/env bash
# Usage: scripts/new-result.sh Name
# Creates Workshop/Name/ with Basic, Challenge, Solution, comparator.json and
# formalization.yaml from the template, ready to fill in.
set -euo pipefail
cd "$(dirname "$0")/.."
name="${1:?usage: scripts/new-result.sh Name}"
[[ "$name" =~ ^[A-Z][A-Za-z0-9]*$ ]] || { echo "Name must be UpperCamelCase"; exit 1; }
dir="Workshop/$name"
[ -e "$dir" ] && { echo "$dir already exists"; exit 1; }
mkdir -p "$dir"
for f in template/*; do
  sed "s/__NAME__/$name/g" "$f" > "$dir/$(basename "$f")"
done
printf 'public import Workshop.%s.Basic\npublic import Workshop.%s.Solution\n' "$name" "$name" >> Workshop.lean
echo "Created $dir. Next: state the result in Challenge.lean, prove it in Basic.lean,"
echo "restate it in Solution.lean, list the names in comparator.json, then run scripts/check.sh."
