#!/usr/bin/env bash
# Check that the BSD statements of TauTrack/BSDBridge/Statements.lean are those of
# google-deepmind/formal-conjectures at a pinned commit.
#
#   tau-track/upstream-check/check.sh [commit]
#
# Steps:
#   1. fetch the upstream files at the commit;
#   2. verify that upstream's copy of Mathlib's ContCohomology/Sha.lean has the same code as the
#      file in this repository's Mathlib, and let the import resolve to Mathlib's file;
#   3. compile upstream's six definition files, unchanged, with this repository's Lean and Mathlib;
#   4. compile Bridge.lean against them: it proves each restated definition equal to upstream's;
#   5. verify that each declaration copied into Bridge.lean occurs in the upstream file it names.
#
# Needs curl, python3 and a built TauTrack.BSDBridge.Statements (step 0 builds it). Each Lean
# process uses a few GB of memory; run the script under a memory cap if the machine is small.
set -euo pipefail

COMMIT="${1:-eba4bb653e77d345ced35adab1a25d20ca460701}"
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
RAW="https://raw.githubusercontent.com/google-deepmind/formal-conjectures/$COMMIT"
FM=FormalConjecturesForMathlib
EC=$FM/AlgebraicGeometry/EllipticCurve
SHA=$FM/RepresentationTheory/Homological/ContCohomology/Sha
DEFS=("$EC/MinimalDiscriminant" "$EC/GlobalPeriod" "$EC/Regulator" "$EC/Tamagawa" "$SHA" "$EC/TateShafarevich")
TEXT=("FormalConjectures/Wikipedia/HasseWeil" "FormalConjectures/Millennium/BSD")

echo "0. build TauTrack.BSDBridge.Statements"
cd "$ROOT"
lake build TauTrack.BSDBridge.Statements > "$WORK/build.log" 2>&1 || { tail -5 "$WORK/build.log"; exit 1; }
LEAN="$(lake env which lean)"
LP="$WORK/lib:$(lake env printenv LEAN_PATH)"
echo "   lean: $("$LEAN" --version)"

echo "1. fetch upstream at $COMMIT"
for f in "${DEFS[@]}" "${TEXT[@]}"; do
  mkdir -p "$WORK/src/$(dirname "$f")" "$WORK/lib/$(dirname "$f")"
  curl -fsSL "$RAW/$f.lean" -o "$WORK/src/$f.lean"
  echo "   $(sha256sum "$WORK/src/$f.lean" | cut -c1-16)  $f.lean"
done

echo "2. upstream's copy of ContCohomology/Sha.lean against Mathlib's"
MATHLIB_SHA="$ROOT/.lake/packages/mathlib/Mathlib/RepresentationTheory/Homological/ContCohomology/Sha.lean"
body() { sed -n '/^namespace ContinuousCohomology/,$p' "$1"; }
diff <(body "$WORK/src/$SHA.lean") <(body "$MATHLIB_SHA") > /dev/null \
  || { echo "   FAIL: the two files differ after 'namespace ContinuousCohomology'"; exit 1; }
echo "   identical from 'namespace ContinuousCohomology' to the end ($(body "$MATHLIB_SHA" | wc -l) lines)"
printf 'module\n\npublic import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha\n' > "$WORK/src/$SHA.lean"

echo "3. compile upstream's definition files, unchanged"
cd "$WORK/src"
for f in "${DEFS[@]}"; do
  LEAN_PATH="$LP" "$LEAN" -o "$WORK/lib/$f.olean" "$f.lean" || { echo "   FAIL: $f.lean"; exit 1; }
  echo "   ok  $f.lean"
done

echo "4. compile Bridge.lean"
cp "$HERE/Bridge.lean" "$WORK/src/Bridge.lean"
LEAN_PATH="$LP" "$LEAN" Bridge.lean > "$WORK/bridge.out" 2>&1 || { cat "$WORK/bridge.out"; echo "   FAIL"; exit 1; }
sed 's/^/   /' "$WORK/bridge.out"
grep -q "error\|sorry" "$WORK/bridge.out" && { echo "   FAIL"; exit 1; }

echo "5. the declarations copied into Bridge.lean occur in the upstream files"
python3 - "$HERE/Bridge.lean" "$WORK/src" <<'PY'
import re, sys, pathlib
bridge, src = pathlib.Path(sys.argv[1]).read_text(), pathlib.Path(sys.argv[2])
norm = lambda t: " ".join(t.split())
ok = True
for path, block in re.findall(r"-- BEGIN upstream (\S+)\n(.*?)-- END", bridge, flags=re.S):
    upstream = norm((src / path).read_text())
    for decl in filter(None, (d.strip() for d in block.split("\n\n"))):
        found = norm(decl) in upstream
        ok &= found
        print(f"   {'ok ' if found else 'FAIL'} {path}: {decl.splitlines()[0]}")
sys.exit(0 if ok else 1)
PY
echo "all checks passed at upstream commit $COMMIT"
