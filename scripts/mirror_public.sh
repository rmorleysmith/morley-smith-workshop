#!/usr/bin/env bash
# Mirror the workshop's main branch to the public repository, without the private paths.
#
# The filter is deterministic: rerunning it on a longer history reproduces the same rewritten
# commits for the shared part, so each run is a fast-forward of the public main.
#
# Usage: scripts/mirror_public.sh [--dry-run]
# Needs git-filter-repo (in ~/Math/.venv/bin) and push access to PUBLIC_URL.
set -euo pipefail

PUBLIC_URL="${PUBLIC_URL:-https://github.com/rmorleysmith/morley-smith-workshop.git}"
EXCLUDE=(docs/private/ docs/GOING-PUBLIC.md)
SRC="$(git -C "$(dirname "$0")/.." rev-parse --show-toplevel)"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

git clone -q --no-local --single-branch --branch main "$SRC" "$WORK/mirror"
args=()
for p in "${EXCLUDE[@]}"; do args+=(--path "$p"); done
PATH="$HOME/Math/.venv/bin:$PATH" git -C "$WORK/mirror" filter-repo --force --quiet --invert-paths "${args[@]}"

left=$(git -C "$WORK/mirror" log --all --name-only --format= | grep -c -E '^(docs/private/|docs/GOING-PUBLIC.md)' || true)
if [ "$left" != "0" ]; then echo "private paths still present ($left); aborting" >&2; exit 1; fi

echo "commits: $(git -C "$WORK/mirror" rev-list --count HEAD), head: $(git -C "$WORK/mirror" log -1 --format='%h %ad' --date=short)"
if [ "${1:-}" = "--dry-run" ]; then echo "dry run: not pushed"; exit 0; fi
git -C "$WORK/mirror" push -q "$PUBLIC_URL" main:main
echo "pushed to $PUBLIC_URL"
