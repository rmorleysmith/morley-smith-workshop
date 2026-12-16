"""Congruent descent for four Genocchi families: exact checks (companion to docs/CONGRUENT-DESCENT.md).

E_n : y^2 = x^3 - n^2 x, the 2-isogeny phi : E_n -> E'_n : y^2 = x^3 + 4n^2 x. The Selmer conditions are the
quartics
    E_n  side: N^2 = d M^4 - (n^2/d) e^4,   d | n squarefree (signed),
    E'_n side: N^2 = d M^4 + (4n^2/d) e^4,  d | 2n squarefree, d > 0 (d < 0 fails at infinity).
The Lean proof (tau-track/TauTrack/CongruentDescent/) kills every d other than the torsion images {+-1, +-n} (first
side) and {1} (second side) by one of four criteria:
    unit(l)      l odd, l does not divide d, b = d l^2 C0: d and C0 are non-squares mod l;
    ramified(l)  d = l A0, b = d l C0: A0 x^4 + C0 y^4 = 0 has only the trivial solution mod l;
    two          b = d C: none of d, C, d + C is a square mod 16;
    real         d < 0 < b.
This script re-derives, for sample primes in each family, the hypotheses of the criterion the Lean proof uses for
each d (exactly the case split of RankFamilies.lean and RankFamiliesPQ.lean), cross-checks local insolubility by
brute force for small primes, checks the torsion classes are locally soluble, and checks Tunnell's coefficient
modulo 4 (F1, F2: Lean) and modulo 8 (F3: Lean; F4: Lean modulo the parity of P8, which is
computed here), together with the counting identities those proofs use. With cypari2 it also asserts the exact outputs of
PARI's 2-descent (ellrank upper bound 0) and root number +1.

Integers only; no floating-point value is asserted.
"""

from itertools import combinations
from math import isqrt

try:
    import cypari2

    PARI = cypari2.Pari()
except Exception:  # pragma: no cover - PARI optional
    PARI = None


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i :: i] = [False] * len(sieve[i * i :: i])
    return [i for i, v in enumerate(sieve) if v]


def is_sq_mod(a, l):
    """a is a non-zero square modulo the odd prime l."""
    a %= l
    return a != 0 and pow(a, (l - 1) // 2, l) == 1


def nonsq_mod(a, l):
    a %= l
    return a != 0 and pow(a, (l - 1) // 2, l) == l - 1


SQ16 = {(r * r) % 16 for r in range(16)}
assert SQ16 == {0, 1, 4, 9}
# fourth powers mod 16: 0 for even, 1 for odd (the 2-adic criterion of LocalObstructions.lean)
assert all(pow(r, 4, 16) == (r % 2) for r in range(16))


def anisotropic_mod(A0, C0, l):
    return all((A0 * pow(x, 4, l) + C0 * pow(y, 4, l)) % l != 0 for x in range(l) for y in range(l) if (x, y) != (0, 0))


# ---------------------------------------------------------------- criteria

def unit(l, d, b):
    assert d % l != 0 and b % (d * l * l) == 0
    C0 = b // (d * l * l)
    return nonsq_mod(d, l) and nonsq_mod(C0, l)


def ramified(l, d, b):
    assert d % l == 0 and b % (d * l) == 0
    return anisotropic_mod(d // l, b // (d * l), l)


def two(d, b):
    C = b // d
    return all(x % 16 not in SQ16 for x in (d, C, d + C))


def real(d, b):
    return d < 0 < b


# ---------------------------------------------------------------- brute-force local solubility (cross-check)

def sq_padic_mod(a, l, k):
    """Could a be a square in Z_l, given a modulo l^k?  (Undecided counts as square.)"""
    m = l**k
    a %= m
    if a == 0:
        return True
    v = 0
    while a % l == 0:
        a //= l
        v += 1
    if v % 2:
        return False
    rem = k - v
    if l == 2:
        return a % 8 == 1 if rem >= 3 else (a % 4 == 1 if rem == 2 else True)
    return pow(a % l, (l - 1) // 2, l) == 1 if rem >= 1 else True


def soluble_at(A, C, l, k):
    """A primitive solution of N^2 = A M^4 + C e^4 modulo l^k (M or e a unit)."""
    m = l**k
    if any(sq_padic_mod(A * pow(M, 4, m) + C, l, k) for M in range(m)):
        return True
    return any(sq_padic_mod(A + C * pow(e, 4, m), l, k) for e in range(0, m, l))


def locally_soluble(d, b, primes):
    A, C = d, b // d
    if A < 0 and C < 0:
        return False
    return all(soluble_at(A, C, l, 8 if l == 2 else 3) for l in primes)


# ---------------------------------------------------------------- the case split of the Lean proofs

def obstructions(family, p, q=None):
    """Yield (side, d, b, verdict-of-criterion, criterion name) for every d the Lean proof kills."""
    if family == "F1":
        n = p
        b2 = 4 * n * n
        yield "E'", 2, b2, unit(p, 2, b2), "unit(p)"
        yield "E'", p, b2, ramified(p, p, b2), "ramified(p)"
        yield "E'", 2 * p, b2, ramified(p, 2 * p, b2), "ramified(p)"
    elif family == "F2":
        n = 2 * p
        b1, b2 = -n * n, 4 * n * n
        for d in (2, -2):
            yield "E", d, b1, unit(p, d, b1), "unit(p)"
        for d in (p, -p):
            yield "E", d, b1, ramified(p, d, b1), "ramified(p)"
        yield "E'", 2, b2, unit(p, 2, b2), "unit(p)"
        yield "E'", p, b2, ramified(p, p, b2), "ramified(p)"
        yield "E'", 2 * p, b2, two(2 * p, b2), "two"
    elif family == "F3":
        n = p * q
        b1, b2 = -n * n, 4 * n * n
        for d in (p, -p, q, -q):
            yield "E", d, b1, two(d, b1), "two"
        yield "E'", 2, b2, unit(p, 2, b2), "unit(p)"
        for d in (p, 2 * p, p * q, 2 * p * q):
            yield "E'", d, b2, ramified(p, d, b2), "ramified(p)"
        for d in (q, 2 * q):
            yield "E'", d, b2, ramified(q, d, b2), "ramified(q)"
    elif family == "F4":
        n = 2 * p * q
        b1, b2 = -n * n, 4 * n * n
        s = is_sq_mod(q, p)  # (q/p) = (p/q)
        assert s == is_sq_mod(p, q)
        for d in (2, -2):
            yield "E", d, b1, unit(p, d, b1), "unit(p)"
        for d in (p * q, -p * q):
            yield "E", d, b1, ramified(p, d, b1), "ramified(p)"
        for d in (p, -p, 2 * p, -2 * p):
            # (p/q) = 1: p, -p ramified at p; 2p, -2p unit at q.  (p/q) = -1: the other way round.
            if (abs(d) == p) == s:
                yield "E", d, b1, ramified(p, d, b1), "ramified(p)"
            else:
                yield "E", d, b1, unit(q, d, b1), "unit(q)"
        for d in (q, -q, 2 * q, -2 * q):
            if (abs(d) == q) == s:
                yield "E", d, b1, ramified(q, d, b1), "ramified(q)"
            else:
                yield "E", d, b1, unit(p, d, b1), "unit(p)"
        yield "E'", 2, b2, unit(p, 2, b2), "unit(p)"
        yield "E'", p * q, b2, ramified(p, p * q, b2), "ramified(p)"
        for d in (p, 2 * p):
            if (d == p) == s:
                yield "E'", d, b2, ramified(p, d, b2), "ramified(p)"
            else:
                yield "E'", d, b2, unit(q, d, b2), "unit(q)"
        for d in (q, 2 * q):
            if (d == q) == s:
                yield "E'", d, b2, ramified(q, d, b2), "ramified(q)"
            else:
                yield "E'", d, b2, unit(p, d, b2), "unit(p)"
        yield "E'", 2 * p * q, b2, two(2 * p * q, b2), "two"


def family_n(family, p, q=None):
    return {"F1": p, "F2": 2 * p, "F3": p * q if q else None, "F4": 2 * p * q if q else None}[family]


def squarefree_divisors(m, signed):
    ps = [l for l in primes_upto(m) if m % l == 0]
    out = []
    for k in range(len(ps) + 1):
        for c in combinations(ps, k):
            d = 1
            for x in c:
                d *= x
            out += [d, -d] if signed else [d]
    return out


def check_family(family, p, q=None, brute=False):
    n = family_n(family, p, q)
    killed = {}
    for side, d, b, ok, name in obstructions(family, p, q):
        assert ok, (family, p, q, side, d, name)
        killed[(side, d)] = b
    # every other d is a torsion image or obstructed at infinity
    E_rest = [d for d in squarefree_divisors(n, True) if ("E", d) not in killed]
    assert sorted(E_rest) == sorted({1, -1, n, -n}), (family, n, E_rest)
    Ep_rest = [d for d in squarefree_divisors(2 * n, False) if ("E'", d) not in killed]
    assert Ep_rest == [1], (family, n, Ep_rest)
    for d in squarefree_divisors(2 * n, True):
        if d < 0:
            assert real(d, 4 * n * n)
    if brute:
        bad = [2] + [l for l in primes_upto(n) if n % l == 0]
        for (side, d), b in killed.items():
            assert not locally_soluble(d, b, bad), (family, n, side, d)
        for d in (1, -1, n, -n):
            assert locally_soluble(d, -n * n, bad), (family, n, d)
        assert locally_soluble(1, 4 * n * n, bad)
    return len(killed)


# ---------------------------------------------------------------- Tunnell's coefficients

def count3(n, k, c):
    r = 0
    X = isqrt(n)
    for x in range(-X, X + 1):
        rem = n - x * x
        Y = isqrt(rem // k)
        for y in range(-Y, Y + 1):
            t = rem - k * y * y
            if t < 0 or t % c:
                continue
            z = isqrt(t // c)
            if z * z == t // c:
                r += 1 if z == 0 else 2
    return r


def tunnell_c(n):
    m, k = (n, 2) if n % 2 else (n // 2, 4)
    two_c = 2 * count3(m, k, 32) - count3(m, k, 8)
    assert two_c % 2 == 0
    return two_c // 2


def positive_reps(n, k):
    return [(a, b) for b in range(1, isqrt(n // k) + 1) for a in [isqrt(n - k * b * b)] if a > 0 and a * a + k * b * b == n]


def sign_count_identity(n, k, c):
    """#{x^2 + k y^2 + c z^2 = n} = 4 r0 + 8 r1 when every solution has x, y != 0 (TernaryCount.lean)."""
    r0 = len(positive_reps(n, k))
    r1 = sum(1 for z in range(1, isqrt(n // c) + 1) for (a, b) in positive_reps(n - c * z * z, k)) if n > c else 0
    return count3(n, k, c) == 4 * r0 + 8 * r1


def pos_reps2(n, k):
    """#{x, y > 0 : x^2 + k y^2 = n}."""
    return len(positive_reps(n, k))


def pos_reps3(n, k, c):
    """#{x, y, z > 0 : x^2 + k y^2 + c z^2 = n}."""
    return sum(1 for z in range(1, isqrt(n // c) + 1) for _ in positive_reps(n - c * z * z, k)) if n > c else 0


def count_identity_y0(n, k, c):
    """#{x^2 + k y^2 + c z^2 = n} = 4Z + 4Y + 8P when x != 0 always and n is not a square (TunnellPQ.lean)."""
    return count3(n, k, c) == 4 * pos_reps2(n, k) + 4 * pos_reps2(n, c) + 8 * pos_reps3(n, k, c)


def check_F3_counts(p, q):
    """c(pq) = 4 Y32 + 8 P32 - 4 P8, Y8 = Z, Y32 = 1, P8 even (involution (x, y, z) -> (x, 2z, y/2))."""
    m = p * q
    for c in (8, 32):
        assert count_identity_y0(m, 2, c)
    assert pos_reps2(m, 8) == pos_reps2(m, 2)
    assert pos_reps2(m, 32) == 1
    S = {(x, y, z) for z in range(1, isqrt(m // 8) + 1) for (x, y) in positive_reps(m - 8 * z * z, 2)}
    for (x, y, z) in S:
        assert y % 2 == 0 and (x, 2 * z, y // 2) in S and (x, 2 * z, y // 2) != (x, y, z)
    assert len(S) % 2 == 0
    c = tunnell_c(m)
    assert c == 4 * pos_reps2(m, 32) + 8 * pos_reps3(m, 2, 32) - 4 * pos_reps3(m, 2, 8)


def check_F4_counts(p, q):
    """c(2pq) = 2Z - 2Y8 + 4Y32 + 8P32 - 4P8 with Z = 2, Y8 = Y32 = 0; P8 even (ParityFive.lean)."""
    m = p * q
    for c in (8, 32):
        assert count_identity_y0(m, 4, c)
    assert pos_reps2(m, 4) == 2 and pos_reps2(m, 8) == 0 and pos_reps2(m, 32) == 0
    P8 = pos_reps3(m, 4, 8)
    c = tunnell_c(2 * m)
    assert c == 4 + 8 * pos_reps3(m, 4, 32) - 4 * P8
    assert (c - 4 - 4 * P8) % 8 == 0  # tunnellCoeff_two_mul_mod_eight_of_primes_five_mod_eight
    assert P8 % 2 == 0  # even_ncard_eight_of_primes_five_mod_eight
    return P8


def factor_residues(m):
    """The residues mod 8 of the prime factors of a squarefree odd m, sorted; None if m is not squarefree."""
    res, d = [], 3
    while d * d <= m:
        if m % d == 0:
            m //= d
            if m % d == 0:
                return None
            res.append(d % 8)
        d += 2
    if m > 1:
        res.append(m % 8)
    return tuple(sorted(res))


def check_P8_parity_law(bound):
    """For squarefree m = 1 (mod 8), m < bound: P8(m) = #{x, y > 0 : x^2 + 64 y^2 = m} + [m = pq with
    p = q = 3 or p = q = 5 (mod 8)] (mod 2). Observed, not proved (docs/CONGRUENT-DESCENT.md section 7)."""
    n = 0
    for m in range(9, bound, 8):
        pat = factor_residues(m)
        if pat is None:
            continue
        eps = 1 if pat in ((3, 3), (5, 5)) else 0
        assert (pos_reps3(m, 4, 8) - pos_reps2(m, 64) - eps) % 2 == 0, m
        n += 1
    return n


def check_three_squares_reduction(bound):
    """ParityFive.lean: r3(2m) = 6 #{x^2 + 4y^2 + 8z^2 = m} for m = 1 (mod 8), m < bound."""
    n = 0
    for m in range(1, bound, 8):
        assert count3(2 * m, 1, 1) == 6 * count3(m, 4, 8), m
        n += 1
    return n


def check_F4_class_numbers(pairs):
    """ClassNumberParity.lean and ParityFive.lean: for F4 pairs, h(-8pq) = 4 (mod 8), r3(2pq) = 12 h(-8pq) and
    #{x^2 + 4y^2 + 8z^2 = pq} = 2 h(-8pq) = 8 + 8 P8."""
    for p, q in pairs:
        m = p * q
        h = int(PARI.qfbclassno(-8 * m))
        assert h % 8 == 4, (p, q, h)
        assert count3(2 * m, 1, 1) == 12 * h, (p, q)
        assert count3(m, 4, 8) == 2 * h == 8 + 8 * pos_reps3(m, 4, 8), (p, q)
    return len(pairs)


def check_root_numbers(bound):
    """RootNumber.lean: the sign of the functional equation of E_n is +1 exactly for n = 1, 2, 3 (mod 8), and the
    level of the form used there (32 n^2 for odd n, 16 n^2 for even n) is PARI's conductor."""
    n_checked = 0
    for n in range(1, bound):
        if any(n % (d * d) == 0 for d in range(2, isqrt(n) + 1)):
            continue
        E = PARI.ellinit([0, 0, 0, -n * n, 0])
        sign = 1 if n % 8 in (1, 2, 3) else -1
        assert int(PARI.ellrootno(E)) == sign, n
        level = (32 if n % 2 == 1 else 16) * n * n
        assert int(PARI.ellglobalred(E)[0]) == level, n
        n_checked += 1
    return n_checked


def main():
    P = primes_upto(400)
    F1 = [p for p in P if p % 8 == 3]
    F2 = [p for p in P if p % 8 == 5]
    small3 = [p for p in F1 if p < 60]
    small5 = [p for p in F2 if p < 60]
    count = 0

    for p in F1:
        count += check_family("F1", p, brute=p < 40)
        c = tunnell_c(p)
        assert c % 4 == 2, (p, c)
        assert len(positive_reps(p, 2)) == 1
        assert sign_count_identity(p, 2, 8) and sign_count_identity(p, 2, 32)
    for p in F2:
        count += check_family("F2", p, brute=p < 40)
        c = tunnell_c(2 * p)
        assert c % 4 == 2, (p, c)
        assert len(positive_reps(p, 4)) == 1
        assert sign_count_identity(p, 4, 8) and sign_count_identity(p, 4, 32)
    F3 = [(p, q) for p, q in combinations(small3, 2)]
    F4 = [(p, q) for p, q in combinations(small5, 2)]
    for p, q in F3:
        count += check_family("F3", p, q, brute=p * q < 120)
        assert tunnell_c(p * q) % 8 == 4, (p, q)
    for p, q in F4:
        count += check_family("F4", p, q, brute=p * q < 70)
        assert tunnell_c(2 * p * q) % 8 == 4, (p, q)
    # the counting arguments, on a wider range of pairs
    F3w = [(p, q) for p, q in combinations([p for p in F1 if p < 200], 2)]
    F4w = [(p, q) for p, q in combinations([p for p in F2 if p < 200], 2)]
    for p, q in F3w:
        check_F3_counts(p, q)
    P8s = [check_F4_counts(p, q) for p, q in F4w]
    print(f"F3 counts (Y32 = 1, P8 even by the involution) on {len(F3w)} pairs;"
          f" F4 counts (Z = 2, Y = 0, P8 even) on {len(F4w)} pairs, P8 up to {max(P8s)}")
    # F4: #{x, y > 0 : x^2 + 64 y^2 = pq} = 1 (exactly one of the two representations pq = x^2 + 16 w^2 has w even)
    for p, q in F4w:
        assert pos_reps2(p * q, 64) == 1, (p, q)
    nred = check_three_squares_reduction(4000)
    print(f"r3(2m) = 6 #{{x^2 + 4y^2 + 8z^2 = m}} for all {nred} m = 1 (mod 8) below 4000")
    nlaw = check_P8_parity_law(12000)
    print(f"P8 parity law on {nlaw} squarefree m = 1 (mod 8) below 12000; x^2 + 64y^2 = pq once on {len(F4w)} F4 pairs")
    # both values of (p/q) occur in the F4 sample
    assert {is_sq_mod(q, p) for p, q in F4} == {True, False}

    if PARI is not None:
        ns = [3, 11, 19, 43, 10, 26, 58, 33, 57, 209, 130, 290, 754]
        for n in ns:
            E = PARI.ellinit([0, 0, 0, -n * n, 0])
            assert int(PARI.ellrootno(E)) == 1, n
            r = PARI.ellrank(E)
            assert int(r[1]) == 0, (n, r)  # PARI's 2-descent upper bound on the rank
        print(f"PARI: root number +1 and ellrank upper bound 0 for {len(ns)} values of n")
        nrn = check_root_numbers(400)
        print(f"PARI: root number (+1 iff n = 1, 2, 3 mod 8) and conductor (32n^2, 16n^2) for {nrn} squarefree n < 400")
        nh = check_F4_class_numbers(F4w)
        print(f"PARI: h(-8pq) = 4 (mod 8), r3(2pq) = 12h, #{{x^2 + 4y^2 + 8z^2 = pq}} = 2h = 8 + 8 P8 on {nh} F4 pairs")

    print(f"families: F1 {len(F1)} primes, F2 {len(F2)} primes, F3 {len(F3)} pairs, F4 {len(F4)} pairs;"
          f" {count} obstructed classes checked")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
