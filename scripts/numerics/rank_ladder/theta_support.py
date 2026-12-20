"""Fourth moment on cyclic class groups. All tests use integers or fractions."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from random import Random

from cypari2 import Pari

P = Pari()


@cache
def orbits(h):
    return [(int(d), int(P.eulerphi(d)), P.polcyclo(d)) for d in P.divisors(h) if d > 1]


def zeros(v):
    f = P.Polrev(v)
    return [d for d, _, phi in orbits(len(v)) if f % phi == 0]


def permutations(c, n):
    if not n:
        yield []
    for x in c:
        if c[x]:
            c[x] -= 1
            for tail in permutations(c, n - 1):
                yield [x, *tail]
            c[x] += 1


def forced(v, vanish):
    """Among all inversion-symmetric permutations of this value multiset."""
    if not vanish:
        return False
    n = len(v) // 2
    for p in permutations(Counter(v[1 : n + 1]), n):
        if not zeros([v[0], *p, *reversed(p)]):
            return False
    return True


def fourth(v):
    h = len(v)
    assert h % 2 and v[1:] == v[:0:-1]
    C = [sum(a * b for a, b in zip(v, v[t:] + v[:t])) for t in range(h)]
    M = h * C[0] - sum(v) ** 2
    Q = h * sum(c * c for c in C) - sum(v) ** 4
    vanish = zeros(v)
    support = 0
    totals = {0}
    for d, weight, _ in orbits(h):
        totals |= {s + weight for s in totals}
        if d not in vanish:
            support += weight
        if P.isprimepower(d):
            p = int(P.factor(d)[0][0])
            counts = [sum(v[i::d]) for i in range(d)]
            assert (d in vanish) == (counts == counts[d // p :] + counts[: d // p])
    assert (Q == 0) == (M == 0) == (not support)
    assert M * M <= support * Q
    ratio = Fraction(M * M, Q) if Q else Fraction()
    rounded = min(x for x in totals if x >= ratio)
    assert rounded <= support
    out = {
        "fourth": Q,
        "R2": str(ratio) if Q else None,
        "rounded": rounded,
        "support": support,
        "forced": forced(v, vanish),
    }
    if set(v) <= {-3, 1}:
        x = v.count(-3)
        energy = sum(((c - h + 8 * x) // 16) ** 2 for c in C)
        assert Q == 256 * (h * energy - x**4)
        out["energy"] = energy
    return out


def bit_energy(h, s):
    u = s | (s << h)
    return s.bit_count() ** 2 + 2 * sum(
        (s & (u >> i)).bit_count() ** 2 for i in range(1, h // 2 + 1)
    )


@cache
def distribution(h, x):
    """Uniform conditional on size x. At most 32768 enumerated or sampled subsets."""
    n, k = h // 2, x // 2
    bits = [(1 << i) | (1 << (h - i)) for i in range(1, n + 1)]
    total = comb(n, k)
    rng = Random(20261220 + h * 100 + x)
    choices = (
        combinations(bits, k)
        if total <= 32768
        else (rng.sample(bits, k) for _ in range(32768))
    )
    return Counter(bit_energy(h, (x % 2) + sum(a)) for a in choices), total


@cache
def independent(h):
    """Bernoulli(1/4) per inversion orbit, discard constant vectors.
    Pair complements to sum the small distributions exactly.
    """
    n = h // 2
    bits = [(1 << i) | (1 << (h - i)) for i in range(1, n + 1)]
    dist = Counter()
    if h <= 35:
        for k in range(1, n + 1):
            weight = 3 ** (n + 1 - k) + 3**k
            for J in combinations(bits, k):
                dist[(2 * k, bit_energy(h, sum(J)))] += weight
    else:
        rng = Random(23001220 + h)
        for _ in range(32768):
            s = rng.getrandbits(1) & rng.getrandbits(1)
            s += sum(b for b in bits if rng.getrandbits(2) == 0)
            x = s.bit_count()
            if 0 < x < h:
                dist[(x, bit_energy(h, s))] += 1
    return dist


def percentile(v):
    h, x = len(v), v.count(-3)
    e = bit_energy(h, sum(1 << i for i, c in enumerate(v) if c == -3))
    dist, total = distribution(h, x)
    rank = Fraction(
        sum(n * (int(k <= e) + int(k < e)) for k, n in dist.items()), 2 * dist.total()
    )
    base = independent(h)
    # Compare 1/R2 by cross multiplication.
    score = 0
    for (y, f), n in base.items():
        diff = (h * e - x**4) * (y * (h - y)) ** 2 - (h * f - y**4) * (x * (h - x)) ** 2
        score += n * (int(diff >= 0) + int(diff > 0))
    return {
        "midrank": str(rank),
        "trials": dist.total(),
        "population": total,
        "independent_midrank": str(Fraction(score, 2 * base.total())),
    }
