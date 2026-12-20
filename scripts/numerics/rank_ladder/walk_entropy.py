"""Two Haar integrals, reduced by one angular integration. Numerical output only."""

from fractions import Fraction
from math import comb

import mpmath as mp


def moment(k):
    return Fraction(sum(comb(k, j) ** 2 * comb(2 * j, j) for j in range(k + 1)), 3**k)


def angular(a, b):
    # Average of (a+b cos y) log(a+b cos y) over the second angle.
    d = mp.sqrt((a - b) * (a + b))
    return a * mp.log((a + d) / 2) + a - d


def main():
    z = [moment(k) for k in range(23)]
    assert z[:3] == [1, 1, Fraction(5, 3)]
    for s in range(21):
        assert (
            3 * (s + 2) ** 2 * z[s + 2]
            - (10 * s * s + 30 * s + 23) * z[s + 1]
            + 3 * (s + 1) ** 2 * z[s]
            == 0
        )
    print("Exact normalized hexagonal moments", z[:6])
    mp.mp.dps = 35
    pi = mp.pi

    # Hexagon. At fixed x, the other two steps have resultant length r.
    def hexa(x):
        r = 2 * mp.cos(x / 2)
        return angular(1 + r * r, 2 * r) / 3 - mp.log(3) * (1 + r * r) / 3

    Ih = mp.quad(hexa, [0, 2 * pi / 3, pi]) / pi
    Is = mp.quad(lambda x: angular(1 + mp.cos(x) / 2, mp.mpf(1) / 2), [0, pi]) / pi
    for label, val, period, rest in [
        (
            "hexagonal",
            Ih,
            mp.clsin(2, pi / 3) / pi,
            mp.mpf(4) / 3 - mp.sqrt(3) / pi - mp.log(3),
        ),
        ("square", Is, 2 * mp.catalan / pi, 1 - 2 / pi - mp.log(4)),
    ]:
        print(label, "period", period, "integral", val, "formula", 2 * period + rest)


if __name__ == "__main__":
    main()
