"""Exact conductor-pair checks using the workshop CM orbit enumerator.

Run with the workshop Python environment (NumPy, cypari2).
Run scripts/check-derived-pairs.py --deep to include mod 9. All signs
are chosen to match Lean's level-17 weighted vector [3,-1]. Compare
probe/rank-beyond-three-2, derived_regulator.py by the rank ladder team.
No analytic Sha inputs. Both Hecke marginals are checked on every fibre.
"""
from pathlib import Path
import argparse
import math
import json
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


def corner(L, D, p):
    """Check the class-number identity in Lean's sign convention."""
    orbit = cm_points.CMOrbit(L, D)
    assert set(L.F) in ({-3, 1}, {3, -1})
    sign = 1 if 3 in L.F else -1
    root = [sign * int(v) for v in orbit.F]
    h = orbit.h
    x = root.count(3)
    assert h == int(gross_data.pari.qfbclassno(D))
    assert 2 * (4*x - h) == sign * orbit.check_orbit(L.theta_counts(-D))
    assert orbit.cyc == [h] and [v["expo"] for v in orbit.points] == [(i,) for i in range(h)]
    if D == -199:
        assert root == [3, -1, -1] * 3
    return orbit, sign, dict(D=D, p=p, h=h, divides_h=(h % p == 0), x=x, B=4*x-h, root=root)


def class_jet(coeff, p):
    """Expansion at g = 1 + Z for the fixed PARI generator of the cyclic class group."""
    # (1+Z)^h-1 is Z^(p-part of h) times a unit at Z=0 over F_p.
    order = 1
    while len(coeff) % (order * p) == 0:
        order *= p
    return [sum(math.comb(i, k)*a for i, a in enumerate(coeff)) % p
            for k in range(order)]


def split_witness(q, p):
    """Find a split auxiliary field, independently counting reduced forms of discr -r."""
    pari = gross_data.pari
    M = 17 * q
    for k in range(M+1, M+1001):
        r = 4 * M * k - 1
        if not pari.isprime(r):
            continue
        h = int(pari.qfbclassno(-r))
        if h % p == 0:
            continue
        assert r > 4 * M**2 and (r+1) % (4*M) == 0
        assert all(pari.kronecker(-r, l) == 1 for l in (17, q))
        # b > 0 accounts for both signs except at the boundary of the reduced domain.
        count = 0
        for b in range(1, math.isqrt(r//3)+1, 2):
            ac = (b*b+r)//4
            for a in map(int, pari.divisors(ac)):
                if b <= a and a*a <= ac:
                    count += 1 if a == b or a*a == ac else 2
        assert count == h
        print(json.dumps(dict(q=q, p=p, auxiliary=r, auxiliary_h=h)), flush=True)
        return
    raise AssertionError(f"No split witness found for q={q}, p={p}")


def test_pair(L, D, p, a, b, expected=None):
    orbit, sign, report = corner(L, D, p)
    assert a != b and p in (3, 5) and D % p
    assert int(gross_data.pari.kronecker(D, 17)) == -1
    assert int(gross_data.pari.isfundamental(D)) and D < -4
    B = report["B"]
    fibres, cubic = [], [0, 0]
    ix, iy = (np.arange(n+1, dtype=np.int64) for n in (a, b))
    # Along these test axes, even the unreduced absolute sum fits in int64.
    assert 3 * (a+1) * (b+1) * a * b * max(a, b) < 2**63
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
        part = int(ix @ z @ iy)
        moment += part
        fibres.append(part % modulus)
        cubic[0] += int((ix * (ix-1) // 2) @ z @ iy)
        cubic[1] += int(ix @ z @ (iy * (iy-1) // 2))
    assert np.all(counts.sum(axis=0) % p == 0) and np.all(counts.sum(axis=1) % p == 0)
    assert (moment - 4 * np.arange(p) @ counts @ np.arange(p)) % p == 0
    assert reflected(rows) and reflected(cols)
    assert centrally_reflected(grids)
    assert sx % modulus == sy % modulus == 0, (sx, sy)
    value = moment % modulus
    check_differences(counts, value, p)
    assert sum(fibres) % modulus == value
    cubic = [v % modulus for v in cubic]
    w = np.arange(p)
    w2 = w * (w-1) // 2
    assert [v % p for v in cubic] == [4*w2@counts@w % p, 4*w@counts@w2 % p]
    jet = class_jet(fibres, p)
    if value % p == 0 and report["divides_h"]:
        assert jet[1] == 0
    if (D, a, b) == (-199, 197, 593):
        assert fibres == [2, 2, 2, 2, 1, 4, 0, 4, 1] and jet[:3] == [0, 0, 1]
        assert cubic == [1, 2]
    if D == -167:
        assert not report["divides_h"] and jet == [value % p] and cubic == [2, 1]
    report.update(axes=[a, b], traces=[int(L.a(a)), int(L.a(b))], modulus=modulus,
                  mixed=value, integral_mixed=moment, counts=counts.tolist(),
                  cubic=cubic, fibres=fibres, content=math.gcd(modulus, *fibres), jet=jet)
    print(json.dumps(report), flush=True)
    if expected is not None:
        assert (B, modulus, value) == expected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="include the mod 9 tests")
    args = parser.parse_args()
    level = gross_data.Level(17)
    for D, p in [(-139, 3), (-283, 3), (-907, 3),
                 (-227, 5), (-619, 5), (-787, 5), (-1051, 5)]:
        _, _, report = corner(level, D, p)
        assert report["x"] == 0 and report["h"] == p
        if D not in (-139, -283, -227):
            print(json.dumps(report), flush=True)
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
    for q, p in sorted({(-c[0], c[1]) for c in cases}):
        split_witness(q, p)
    for case in cases:
        test_pair(level, *case)
