"""Sieve for the integral points of bounded height on the twists E^(-7), E^(-8) of 11a1.

For each integer x in [lo, B] the value f(x) = x^3 - 4D x^2 - 160 D^2 x - 1264 D^3 is tested
against the squares modulo each modulus of MODS; x survives if f(x) is a square modulo all of them.
Asserted: every survivor is a true integral point (f(x) is a perfect square), and f(x) < 0 for
lo - 1000 <= x < lo. Prints the survivors and the bit masks used by
tau-track/TauTrack/Index11/IntegralPoints.lean (`sqMasks`).
Run: ~/Math/.venv/bin/python integral_points_sieve.py
"""
from math import isqrt

MODS = [64, 63, 65, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]


def mask(q):
    m = 0
    for r in range(q):
        m |= 1 << ((r * r) % q)
    return m


MASKS = {q: mask(q) for q in MODS}


def f(D, x):
    return x ** 3 - 4 * D * x * x - 160 * D * D * x - 1264 * D ** 3


if __name__ == "__main__":
    for D, B, lo in ((-7, 112944, -122), (-8, 151295, -140)):
        survivors = []
        for x in range(lo, B + 1):
            v = f(D, x)
            if all((MASKS[q] >> (v % q)) & 1 for q in MODS):
                assert v >= 0 and isqrt(v) ** 2 == v, (x, v)
                survivors.append(x)
        assert all(f(D, x) < 0 for x in range(lo - 1000, lo))
        print("D =", D, " range", (lo, B), " integral x:", survivors)
    print("sqMasks:", [(q, MASKS[q]) for q in MODS])
