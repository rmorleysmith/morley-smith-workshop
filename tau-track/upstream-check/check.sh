#!/usr/bin/env bash
# Check that the BSD statements of TauTrack/BSDBridge/Statements.lean are those of
# google-deepmind/formal-conjectures at a pinned commit.
#
#   tau-track/upstream-check/check.sh [commit]
#
# Steps:
#   0. build TauTrack.BSDBridge.Statements with lake;
#   1. fetch thirteen upstream files at the commit;
#   2. make the two substitutions described below;
#   3. compile the other eleven upstream files, unchanged, with this repository's Lean and
#      Mathlib, ending with FormalConjectures/Millennium/BSD.lean;
#   4. compile Bridge.lean against them and against the compiled Statements.lean.
#
# The two substitutions.
#   a. Upstream's FormalConjecturesForMathlib/RepresentationTheory/Homological/ContCohomology/
#      Sha.lean is a copy of a Mathlib file that upstream's older Mathlib lacks. This repository's
#      Mathlib has that file, and Lean does not import the same declaration twice. The script
#      verifies that the two files have the same code and replaces upstream's copy by an import
#      of Mathlib's file.
#   b. Upstream's FormalConjecturesUtil.lean imports all of Mathlib, all of
#      FormalConjecturesForMathlib and eleven linters. The script replaces it by a file importing
#      all of Mathlib, the six elliptic-curve definition files of FormalConjecturesForMathlib and
#      upstream's attribute file, which is what the three statement files use.
#
# Needs curl and a few GB of memory for each Lean process; run it under a memory cap on a
# small machine.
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
UTIL=FormalConjecturesUtil
FETCH=("$EC/MinimalDiscriminant" "$EC/GlobalPeriod" "$EC/Regulator" "$EC/Tamagawa" "$SHA"
  "$EC/TateShafarevich" "$EC/LocalEulerDenominator" "$UTIL/Attributes/AMS" "$UTIL/Attributes/Basic"
  "FormalConjectures/Wikipedia/HasseWeil" "FormalConjectures/Wikipedia/EllipticCurveRank"
  "FormalConjectures/Millennium/BSD")
ORDER=("$EC/MinimalDiscriminant" "$EC/GlobalPeriod" "$EC/Regulator" "$EC/Tamagawa" "$SHA"
  "$EC/TateShafarevich" "$EC/LocalEulerDenominator" "$UTIL/Attributes/AMS" "$UTIL/Attributes/Basic"
  "$UTIL" "FormalConjectures/Wikipedia/HasseWeil" "FormalConjectures/Wikipedia/EllipticCurveRank"
  "FormalConjectures/Millennium/BSD")

echo "0. build TauTrack.BSDBridge.Statements"
cd "$ROOT"
lake build TauTrack.BSDBridge.Statements > "$WORK/build.log" 2>&1 || { tail -5 "$WORK/build.log"; exit 1; }
LEAN="$(lake env which lean)"
LP="$WORK/lib:$(lake env printenv LEAN_PATH)"
echo "   $("$LEAN" --version)"

echo "1. fetch upstream at $COMMIT"
mkdir -p "$WORK/src" "$WORK/lib"
for f in "${FETCH[@]}" "$UTIL"; do
  mkdir -p "$WORK/src/$(dirname "$f")" "$WORK/lib/$(dirname "$f")"
  curl -fsSL "$RAW/$f.lean" -o "$WORK/src/$f.lean"
  echo "   $(sha256sum "$WORK/src/$f.lean" | cut -c1-16)  $f.lean"
done

echo "2a. upstream's copy of ContCohomology/Sha.lean against Mathlib's"
MATHLIB_SHA="$ROOT/.lake/packages/mathlib/Mathlib/RepresentationTheory/Homological/ContCohomology/Sha.lean"
body() { sed -n '/^namespace ContinuousCohomology/,$p' "$1"; }
diff <(body "$WORK/src/$SHA.lean") <(body "$MATHLIB_SHA") > /dev/null \
  || { echo "   FAIL: the two files differ after 'namespace ContinuousCohomology'"; exit 1; }
echo "   identical from 'namespace ContinuousCohomology' to the end ($(body "$MATHLIB_SHA" | wc -l) lines)"
printf 'module\n\npublic import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha\n' > "$WORK/src/$SHA.lean"

echo "2b. a reduced FormalConjecturesUtil.lean"
echo "   upstream's has $(grep -c 'import' "$WORK/src/$UTIL.lean") import lines"
cat > "$WORK/src/$UTIL.lean" <<'UTILEOF'
module

public import Mathlib
public import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.GlobalPeriod
public import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.LocalEulerDenominator
public import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.MinimalDiscriminant
public import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.Regulator
public import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.Tamagawa
public import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich
public import FormalConjecturesUtil.Attributes.Basic
UTILEOF

echo "3. compile the upstream files"
cd "$WORK/src"
for f in "${ORDER[@]}"; do
  LEAN_PATH="$LP" "$LEAN" -o "$WORK/lib/$f.olean" "$f.lean" > "$WORK/out.txt" 2>&1 \
    || { cat "$WORK/out.txt"; echo "   FAIL: $f.lean"; exit 1; }
  n="$(grep -c "declaration uses \`sorry\`" "$WORK/out.txt" || true)"
  if [ "$n" -gt 0 ]; then echo "   ok  $f.lean  ($n statements left open by upstream with sorry)"
  else echo "   ok  $f.lean"; fi
done

echo "4. compile Bridge.lean"
cp "$HERE/Bridge.lean" "$WORK/src/Bridge.lean"
LEAN_PATH="$LP" "$LEAN" Bridge.lean > "$WORK/bridge.out" 2>&1 || { cat "$WORK/bridge.out"; echo "   FAIL"; exit 1; }
sed 's/^/   /' "$WORK/bridge.out"
if grep -q "error\|sorry\|warning" "$WORK/bridge.out"; then echo "   FAIL"; exit 1; fi
[ "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$WORK/bridge.out")" = 3 ] \
  || { echo "   FAIL: unexpected axioms"; exit 1; }
echo "all checks passed at upstream commit $COMMIT"
