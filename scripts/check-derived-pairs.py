"""Exact conductor-pair checks using the workshop CM orbit enumerator.

Run with the workshop Python environment (NumPy, cypari2). Run scripts/check-derived-pairs.py --deep to include mod 9. All signs
are chosen to match Lean's level-17 weighted vector [3,-1]. Compare
probe/rank-beyond-three-2, derived_regulator.py by the rank ladder team.
No analytic Sha inputs. Both Hecke marginals are checked on every fibre.
"""
from pathlib import Path
import argparse
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent / "numerics" / "rank_ladder"))
import cm_points
import gross_data


def rotation(a, b):
    """The two base ideals may differ by a cyclic translation."""
    return any(np.array_equal(a, np.roll(b, i)) for i in range(len(a)))


def reflected(rows):
    """Match each reversed row bijectively to a translate in the same orbit."""
    remaining = list(rows)
    for row in rows:
        for j, other in enumerate(remaining):
            if rotation(row[::-1], other):
                remaining.pop(j)
                break
        else:
            return False
    return True


def grid_rotation(a, b):
    """Try every translation matching the first row, then compare the whole grid."""
    # Entries are bytes encoding the two labels, so matches are always aligned.
    target = a[0].tobytes()
    for i, row in enumerate(b):
        doubled = row.tobytes() * 2
        j = doubled.find(target)
        while 0 <= j < len(row):
            if np.array_equal(a, np.roll(b, (-i, -j), axis=(0, 1))):
                return True
            j = doubled.find(target, j + 1)
    return False


def centrally_reflected(grids):
    """Check a bijection with simultaneous reflection up to two cyclic shifts."""
    remaining = list(grids)
    for grid in grids:
        for i, other in enumerate(remaining):
            if grid_rotation(grid[::-1, ::-1], other):
                remaining.pop(i)
                break
        else:
            return False
    return True


def check_differences(counts, value, p):
    """The (p-2)nd difference on each axis reads the moment at every origin."""
    diff = counts.copy()
    for _ in range(p - 2):
        for axis in (0, 1):
            diff -= np.roll(diff, -1, axis=axis)
    # The weighted function at 17 is four times the exceptional indicator minus one.
    assert np.all((4 * diff - value) % p == 0)


def test_pair(L, D, p, a, b, expected=None):
    orbit = cm_points.CMOrbit(L, D)
    assert a != b and p in (3, 5) and D % p
    assert int(gross_data.pari.kronecker(D, 17)) == -1
    assert int(gross_data.pari.isfundamental(D)) and D < -4
    assert set(L.F) in ({-3, 1}, {3, -1})
    sign = 1 if 3 in L.F else -1
    B = sign * orbit.check_orbit(L.theta_counts(-D)) // 2
    modulus = 1
    for c in (a, b):
        assert c != 17 and gross_data.pari.isprime(c)
        assert int(gross_data.pari.kronecker(D, c)) == -1
    while all((c + 1) % (p*modulus) == L.a(c) % (p*modulus) == 0 for c in (a, b)):
        modulus *= p
    assert modulus > 1
    gens = [orbit.generators(cs) for cs in ([a], [b], [a, b])]
    rows, cols, grids = [], [], []
    moment = sx = sy = 0
    counts = np.zeros((p, p), dtype=np.int64)
    for pt, v in zip(orbit.points, orbit.F):
        x, y, z = [sign * orbit.fibre(pt, cs, g)
                   for cs, g in zip(([a], [b], [a, b]), gens)]
        assert x.sum() == L.a(a) * sign * v and y.sum() == L.a(b) * sign * v
        rows.append(x)
        cols.append(y)
        grids.append(z == 3)
        sx += int(np.arange(a+1, dtype=object) @ x)
        sy += int(np.arange(b+1, dtype=object) @ y)
        assert rotation(z.sum(axis=1), L.a(b)*x)
        assert rotation(z.sum(axis=0), L.a(a)*y)
        i, j = np.nonzero(z == 3)
        np.add.at(counts, (i % p, j % p), 1)
        moment += int(np.arange(a+1, dtype=object) @ z @ np.arange(b+1, dtype=object))
    assert np.all(counts.sum(axis=0) % p == 0) and np.all(counts.sum(axis=1) % p == 0)
    assert (moment - 4 * np.arange(p) @ counts @ np.arange(p)) % p == 0
    assert reflected(rows) and reflected(cols)
    assert centrally_reflected(grids)
    assert sx % modulus == sy % modulus == 0, (sx, sy)
    value = moment % modulus
    check_differences(counts, value, p)
    print(D, B, a, b, L.a(a), L.a(b), modulus, value, moment, counts.tolist(), flush=True)
    if expected is not None:
        assert (B, modulus, value) == expected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="include the mod 9 tests")
    args = parser.parse_args()
    level = gross_data.Level(17)
    cases = [
        (-139, 3, 53, 59, (-3, 3, 0)),
        (-139, 3, 179, 197, (-3, 3, 2)),
        (-167, 3, 41, 53, (-3, 3, 2)),
        (-199, 3, 41, 59, (3, 3, 2)),
        (-283, 3, 47, 359, (-3, 3, 2)),
        (-227, 5, 149, 199, (-5, 5, 4)),
        # Second unit pairs. Each uses a fresh prime and shares the other prime.
        (-139, 3, 179, 227, (-3, 3, 2)),
        (-167, 3, 41, 59, (-3, 3, 1)),
        (-199, 3, 41, 137, (3, 3, 2)),
        (-283, 3, 53, 359, (-3, 3, 2)),
        (-227, 5, 149, 499, (-5, 5, 1)),
    ]
    if args.deep:
        cases.extend([
            (-139, 3, 197, 1061, (-3, 9, 4)),
            (-139, 3, 197, 1187, (-3, 9, 6)),
            (-199, 3, 197, 593, (3, 9, 0)),
            (-283, 3, 197, 359, (-3, 9, 6)),
            (-283, 3, 197, 593, (-3, 9, 3)),
        ])
    for case in cases:
        test_pair(level, *case)
