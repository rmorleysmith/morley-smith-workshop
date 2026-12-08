r"""Witness for tau-track/TauTrack/Heegner/Level37Twist.lean (S79 lane D, 8 Dec 2026):
L(f (x) chi_D, 1) != 0 for f = 37a1 and D = -7, -4, by exact modular symbols.

Exact part.  The 38 Manin symbols Y_j of an eigenform on Gamma_0(37) with T_2 = -2: Y_j is the symbol
of (1 : j), Y_37 that of (0 : 1).  The relations (2-term, 3-term, T_2 at every point of P^1(F_37)) are
rebuilt here; the certificates certs37 and the coefficients coefs37 are read from the Lean file and
rechecked line by line (60 Y_j = a_j Y_4 + b_j Y_5); the rank of the relations is checked to be 36
(so Y_4, Y_5 is a basis of the quotient); the Farey paths of a/7 and a/4 are rebuilt from the continued
fractions and compared with paths7, paths4; the twisted sums sum_a chi(a) int_0^{a/m} f reduce to 2 Y_4.

Numerical part (mpmath; exploration only, nothing here is asserted in Lean).  With a(n) the coefficients
of 37a1 (point counts on y^2 + y = x^3 - x), Y_j = int_{-1/j}^{0} f(z) dz (the symbol of
rowMat j = (0 -1; 1 j)) is computed as int_{tau}^{delta tau} through the antiderivative, delta in
Gamma_0(37) with delta(0) = -1/j; the twisted central values come from the smoothed series
L(E^D, 1) = (1 + w) sum chi_D(n) a(n)/n exp(-2 pi n / sqrt(37 D^2)).  Checks:
  Y_4 real and nonzero, Y_j = (a_j Y_4 + b_j Y_5)/60 for all j,
  L(E^{-4}, 1) = 2 pi Y_4,  L(E^{-7}, 1) = 4 pi Y_4 / sqrt 7  (g(chi_{-7}) = i sqrt 7),
so 7 L(E^{-7}, 1)^2 = 4 L(E^{-4}, 1)^2.
"""

import re
from fractions import Fraction
from pathlib import Path

import mpmath as mp

N, E, SC = 37, -2, 60
LEAN = Path(__file__).resolve().parents[2] / 'tau-track/TauTrack/Heegner/Level37Twist.lean'


def idx(u, v):
    u %= N
    v %= N
    assert (u, v) != (0, 0)
    return N if u == 0 else (v * pow(u, -1, N)) % N


def valid(u, v, j):
    if u % N == 0 and v % N == 0:
        return False
    if u % N == 0:
        return j == N
    return j < N and (u * j - v) % N == 0


def pt(p):
    return (0, 1) if p == N else (1, p)


def line_ok(kind, p, js):
    c, d = pt(p)
    if kind == 'S':
        return valid(d, -c, js[0]) and valid(c, d, js[1])
    if kind == 'T':
        return valid(c, d, js[0]) and valid(-d, c + d, js[1]) and valid(c + d, -c, js[2])
    return (valid(c, 2 * d, js[0]) and valid(2 * c, d, js[1]) and valid(2 * c, c + d, js[2])
            and valid(c + d, 2 * d, js[3]) and valid(c, d, js[4]))


def line_form(kind, m, js):
    if kind == 'H':
        return [(js[0], m), (js[1], m), (js[2], m), (js[3], m), (js[4], -E * m)]
    return [(j, m) for j in js]


def relations():
    out = []
    for p in range(N + 1):
        c, d = pt(p)
        out.append(('S', p, [idx(d, -c), idx(c, d)]))
        out.append(('T', p, [idx(c, d), idx(-d, c + d), idx(c + d, -c)]))
        out.append(('H', p, [idx(c, 2 * d), idx(2 * c, d), idx(2 * c, c + d), idx(c + d, 2 * d),
                             idx(c, d)]))
    return out


def rank(rows):
    rows = [dict(r) for r in rows]
    piv, r = {}, 0
    for row in rows:
        row = {k: Fraction(v) for k, v in row.items() if v}
        while row:
            k = min(row)
            if k in piv:
                f = row[k]
                for kk, vv in piv[k].items():
                    row[kk] = row.get(kk, 0) - f * vv
                    if row[kk] == 0:
                        del row[kk]
            else:
                f = row[k]
                piv[k] = {kk: vv / f for kk, vv in row.items()}
                r += 1
                break
    return r, piv


def parse_lean():
    src = LEAN.read_text()
    block = src[src.index('def certs37'):src.index('def coefs37')]
    certs, cur = [], None
    for ln in block.splitlines():
        if ln.strip().startswith('-- j ='):
            if cur is not None:
                certs.append(cur)
            cur = []
        elif cur is not None:
            for kind, p, m, js in re.findall(r'\.([STH]) (\d+) \(?(-?\d+)\)? ((?:\d+ ?)+)', ln):
                cur.append((kind, int(p), int(m), [int(x) for x in js.split()]))
    certs.append(cur)
    cb = src[src.index('def coefs37'):src.index('theorem redCheck37_a')]
    coefs = [(int(a), int(b)) for a, b in re.findall(r'\((-?\d+), (-?\d+)\)', cb)]
    paths = {}
    for name in ('paths7', 'paths4'):
        pb = src[src.index('def %s' % name):]
        pb = pb[:pb.index('\n\n')]
        rows = pb.split('\n')[1:]
        paths[name] = [[tuple(int(x) for x in t.split(', '))
                        for t in re.findall(r'⟨([^⟩]*)⟩', r)] for r in rows]
    return certs, coefs, paths


def farey(a, m):
    cfs, num, den = [], a, m
    while den:
        q, r = divmod(num, den)
        cfs.append(q)
        num, den = den, r
    conv, p0, q0, p1, q1 = [], 0, 1, 1, 0
    for c in cfs:
        p2, q2 = c * p1 + p0, c * q1 + q0
        conv.append((p2, q2))
        p0, q0, p1, q1 = p1, q1, p2, q2
    steps = []
    for (p, q), (pp, qq) in zip(conv, conv[1:]):
        if pp * q - p * qq == 1:
            steps.append((p, q, pp, qq, 1, idx(qq, q)))
        else:
            assert p * qq - pp * q == 1
            steps.append((p, q, pp, qq, -1, idx(q, qq)))
    return steps


def exact_part():
    rels = relations()
    certs, coefs, paths = parse_lean()
    assert len(certs) == 38 and len(coefs) == 38
    for j in range(N + 1):
        t = {j: SC}
        for k, c in ((4, -coefs[j][0]), (5, -coefs[j][1])):
            t[k] = t.get(k, 0) + c
        tot = {}
        for kind, p, m, js in certs[j]:
            assert line_ok(kind, p, js), (j, kind, p, js)
            for k, c in line_form(kind, m, js):
                tot[k] = tot.get(k, 0) + c
        assert {k: v for k, v in tot.items() if v} == {k: v for k, v in t.items() if v}, j
        assert coefs[j][0] % SC == 0 and coefs[j][1] % SC == 0
    nlines = sum(len(c) for c in certs)
    # the relations have rank 36, and Y_4, Y_5 are independent modulo them
    rows = []
    for kind, p, js in rels:
        r = {}
        for k, c in line_form(kind, 1, js):
            r[k] = r.get(k, 0) + c
        rows.append(r)
    rk, _ = rank(rows)
    assert rk == 36, rk
    assert rank(rows + [{4: 1}, {5: 1}])[0] == 38
    vals = {7: [0, 1, 1, -1, 1, -1, -1], 4: [0, 1, 0, -1]}
    for m in (7, 4):
        assert paths['paths%d' % m] == [farey(a, m) if vals[m][a] else [] for a in range(m)]
        A = B = 0
        for a in range(m):
            for (_, _, _, _, s, j) in (farey(a, m) if vals[m][a] else []):
                A += vals[m][a] * s * coefs[j][0]
                B += vals[m][a] * s * coefs[j][1]
        assert (A, B) == (120, 0), (m, A, B)
    # the character mod 7 with chi(3) = -1 is the Legendre symbol
    assert vals[7] == [0] + [1 if pow(a, 3, 7) == 1 else -1 for a in range(1, 7)]
    print('exact: %d certificate lines, rank 36, twisted sums 2 Y_4 for m = 7 and 4' % nlines)
    return coefs


def coefficients(M):
    """a(n) of 37a1, y^2 + y = x^3 - x, for n <= M (point counts through (2y + 1)^2 = 4x^3 - 4x + 1)."""
    primes = [p for p in range(2, M + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
    ap = {2: 2 - sum(1 for x in range(2) for y in range(2) if (y * y + y - x ** 3 + x) % 2 == 0)}
    for p in primes[1:]:
        cnt = 0
        for x in range(p):
            r = (4 * x ** 3 - 4 * x + 1) % p
            cnt += 1 if r == 0 else (2 if pow(r, (p - 1) // 2, p) == 1 else 0)
        ap[p] = p - cnt
    a = [0] * (M + 1)
    a[1] = 1
    for n in range(2, M + 1):
        p = next(q for q in primes if n % q == 0)
        k, m = 0, n
        while m % p == 0:
            m //= p
            k += 1
        if m > 1:
            a[n] = a[m] * a[n // m]
        elif k == 1:
            a[n] = ap[p]
        else:
            eps = 0 if p == N else 1
            a[n] = ap[p] * a[n // p] - eps * p * a[n // p // p]
    return a


def symbol(a, j):
    """Y_j = int_{-1/j}^{0} f(z) dz for 1 <= j < 37, and Y_37 = int_0^{i infty} f."""
    M = len(a) - 1

    def F(z):
        q = mp.exp(2j * mp.pi * z)
        return mp.fsum(a[n] * q ** n / (2j * mp.pi * n) for n in range(1, M + 1))

    assert 1 <= j < N
    # delta = (alpha -1; 37 t j) in Gamma_0(37), delta(0) = -1/j: alpha j + 37 t = 1, t > 0
    d, b = j, -1
    t = next(t for t in range(1, j + 1) if (1 - 37 * t) % j == 0)
    c, alpha = 37 * t, (1 - 37 * t) // j
    assert alpha * d - b * c == 1
    tau = mp.mpc(-d, 1) / c
    dtau = (alpha * tau + b) / (c * tau + d)
    # int_{-1/j}^{0} f = int_{delta 0}^{0} f = int_{delta tau}^{tau} f
    return F(tau) - F(dtau)


def numeric_part(coefs):
    mp.mp.dps = 30
    a = coefficients(2500)
    assert a[2] == -2 and a[3] == -3 and a[5] == -2 and a[7] == -1
    Y = {j: symbol(a, j) for j in (4, 5, 1, 2, 3, 6, 7, 9, 10, 12)}
    Y4, Y5 = Y[4], Y[5]
    for j in (1, 2, 3, 6, 7, 9, 10, 12):
        pred = (coefs[j][0] * Y4 + coefs[j][1] * Y5) / 60
        assert abs(Y[j] - pred) < mp.mpf(10) ** -15, (j, Y[j], pred)
    assert abs(Y4.imag) < mp.mpf(10) ** -15 and abs(Y4) > 0.1

    def Ltwist(chi, D, w):
        sq = mp.sqrt(N * D * D)
        return (1 + w) * mp.fsum(chi(n) * a[n] / mp.mpf(n) * mp.exp(-2 * mp.pi * n / sq)
                                 for n in range(1, len(a)))

    chi4 = lambda n: 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
    chi7 = lambda n: 0 if n % 7 == 0 else (1 if pow(n, 3, 7) == 1 else -1)
    L4, L7 = Ltwist(chi4, 4, 1), Ltwist(chi7, 7, 1)
    print('Y_4 = %s, Y_5 = %s' % (mp.nstr(Y4, 20), mp.nstr(Y5, 20)))
    print('L(E^-4, 1) = %s, 2 pi Y_4 = %s' % (mp.nstr(L4, 20), mp.nstr(2 * mp.pi * Y4.real, 20)))
    print('L(E^-7, 1) = %s, 4 pi Y_4/sqrt 7 = %s' % (mp.nstr(L7, 20),
                                                      mp.nstr(4 * mp.pi * Y4.real / mp.sqrt(7), 20)))
    assert abs(L4 - 2 * mp.pi * Y4.real) < mp.mpf(10) ** -12
    assert abs(L7 - 4 * mp.pi * Y4.real / mp.sqrt(7)) < mp.mpf(10) ** -12
    assert abs(7 * L7 ** 2 - 4 * L4 ** 2) < mp.mpf(10) ** -12


if __name__ == '__main__':
    coefs = exact_part()
    numeric_part(coefs)
    print('all assertions passed')
