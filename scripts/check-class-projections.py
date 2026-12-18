"""Exact coefficient check for the four twist families.

Extend the original Math corpus calculation in PythonAndVisualizations/lfunctions.py
by summing over all reduced primitive positive forms of a fundamental
discriminant. Compare with the finite Gross trace projections from the
18 December workshop note Gross-projections-and-Euler-coefficients.
Classical ingredients are Gauss reduction, Dirichlet's imaginary quadratic
class number formula and Gross (1987), Proposition 6.4. The comparisons
here are finite checks, independent of the Lean proofs.
"""
import ast
import re
from itertools import product
from math import isqrt
from pathlib import Path

from cypari2 import Pari

PARI = Pari()
TABLES = Path(__file__).resolve().parents[1] / "tau-track/TauTrack/TernarySplit"
FILTERS = {
    17: {1: 3, 2: -1},
    73: {3: -2, 5: 1, 6: -2, 7: 1, 10: 1},
    89: {1: 2, 3: 4, 4: -2, 12: -1, 15: 1},
    113: {1: 2, 4: 1, 6: -2, 7: 1, 12: -2, 15: 1, 18: 1},
}


def reduced_forms(d):
    """Discriminant -d is fundamental. Keep one sign on each boundary."""
    for a in range(1, isqrt(d // 3) + 1):
        for b in range(1 - a, a + 1):
            c, rem = divmod(d + b*b, 4*a)
            if rem == 0 and (a < c or a == c and b >= 0):
                yield a, b, c


def ideal_counts(d, limit):
    forms = list(reduced_forms(d))
    h = len(forms)
    assert h == PARI.qfbclassno(-d)
    units = {-3: 6, -4: 4}.get(-d, 2)
    points = [0] * (limit + 1)
    for a, b, c in forms:
        # 4a Q = (2ax + by)^2 + d y^2, and similarly with x and y swapped.
        xx = isqrt(4 * c * limit // d)
        yy = isqrt(4 * a * limit // d)
        for x, y in product(range(-xx, xx+1), range(-yy, yy+1)):
            n = a*x*x + b*x*y + c*y*y
            if 0 < n <= limit:
                points[n] += 1
    chi = [int(PARI.kronecker(-d, i)) for i in range(1, d+1)]
    assert -units * sum(i*v for i, v in enumerate(chi, 1)) == 2*d*h
    ideals = [0] * (limit + 1)
    for i in range(1, limit+1):
        v = chi[(i-1) % d]
        for j in range(i, limit+1, i):
            ideals[j] += v
    assert points == [units * r for r in ideals], d
    return h, ideals


def verify_projection(level, psi, orders):
    """Check the rank-one matrix identity for every tabulated class pair."""
    weights = ast.literal_eval(re.search(rf"def w{level} : .*? := !(\[.*?\])", orders)[1])
    assert len(weights) == len(psi) and sum(psi) == 0
    phi = [w*x for w, x in zip(weights, psi)]
    pattern = rf"def sh{level}_(\d+)_(\d+) : List ℕ := (\[.*?\])"
    seen = set()
    for file in TABLES.glob(f"Q{level}Theta*.lean"):
        for row, col, values in re.findall(pattern, file.read_text()):
            i, j = sorted((int(row), int(col)))
            shell = ast.literal_eval(values)
            assert shell[1] == (2*weights[i] if i == j else 0)
            entry = sum(c*shell[m] for m, c in FILTERS[level].items())
            assert entry == 2*phi[i]*phi[j], (level, i, j)
            seen.add((i, j))
    assert seen == {(i, j) for j in range(len(psi)) for i in range(j+1)}
    print(f"N={level} verified {len(seen)} symmetric matrix entries")


def ternary_amplitudes(level, limit):
    """Twice the half-amplitude from the workshop's Gross lattices."""
    eigen = (TABLES / f"Q{level}Eigen.lean").read_text()
    psi = ast.literal_eval(re.search(rf"def psi{level}_0 : .*? := !(\[.*?\])", eigen)[1])
    tables = (TABLES / f"Q{level}Orders.lean").read_text()
    verify_projection(level, psi, tables)
    counts = [0] * (limit+1)
    for i, weight in enumerate(psi):
        if not weight:
            continue
        entries = re.search(rf"def S{level}_{i} : .*? := !!\[(.*?)\]", tables)[1]
        a, b, c, b1, d, f, c1, f1, g = map(int, entries.replace(";", ",").split(","))
        assert (b, c, f) == (b1, c1, f1)
        det = a*(d*g-f*f) - b*(b*g-c*f) + c*(b*f-c*d)
        assert a > 0 and a*d > b*b and det == 4*level**2
        # Cauchy-Schwarz for the Gram matrix bounds each squared coordinate.
        ranges = []
        for minor in (d*g-f*f, a*g-c*c, a*d-b*b):
            radius = isqrt(limit*minor // det)
            ranges.append(range(-radius, radius+1))
        for x, y, z in product(*ranges):
            n = a*x*x + d*y*y + g*z*z + 2*(b*x*y + c*x*z + f*y*z)
            if 0 < n <= limit:
                counts[n] += weight
    return counts


def check(limit=3000):
    # -3 and -4 calibrate the exceptional unit factors. -23 has three classes.
    for d in (3, 4, 7, 23):
        ideal_counts(d, 96)
    tables = {n: ternary_amplitudes(n, limit) for n in FILTERS}
    fields = 0
    checked = dict.fromkeys(FILTERS, 0)
    for q in range(7, limit+1, 4):
        if not PARI.isprime(q):
            continue
        fields += 1
        h, r = ideal_counts(q, max(max(c) for c in FILTERS.values()) * q)
        for n, coeff in FILTERS.items():
            if PARI.kronecker(-q, n) != -1:
                continue

            def height(m):
                assert 0 < m < n
                return h*r[m] + sum(r[k]*r[m*q-n*k] for k in range(1, (m*q-1)//n+1))

            square = sum(weight*height(m) for m, weight in coeff.items())
            a = tables[n][q]
            assert a % 2 == 0 and 4*square == a*a, (n, q, square, a)
            checked[n] += 1
            if q in (379, 431):
                print(f"N={n} D={-q} h={h} B={a//2} projected square={square}")
    print("Prime discriminants below -3 checked", fields)
    print("Eligible pairs checked", checked, "total", sum(checked.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
