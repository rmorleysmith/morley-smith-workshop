r"""Witness for tau-track/TauTrack/GrossZagier/Gross37Twists.lean (S79 lane D, 8 Dec 2026):
Gross's formula for 37b1, discriminant by discriminant, by exact modular symbols.

Exact part.  The 38 Manin symbols Y_j of an eigenform on Gamma_0(37) with T_2 = 0 (37b1): Y_j is the
symbol of (1 : j), Y_37 that of (0 : 1).  The relations (2-term, 3-term, T_2 at every point of
P^1(F_37)) are rebuilt here; the certificates certs37b and coefficients coefs37b are read from the
Lean file and rechecked line by line (12 Y_j = a_j Y_2 + b_j Y_7); the rank of the relations is 36
and Y_2, Y_7 are independent modulo them.  For the 23 rows (|D|, e_1, e_2) of grossTable (read from
GrossPoints37.lean) the Lean Kronecker symbol is mirrored and compared with chi_D computed from
Euler's criterion; the table is checked to be a primitive quadratic odd character; the Farey paths
of a/|D| are rebuilt as in the Lean fareySteps and their chains checked; and the twisted sum
sum_a chi_D(a) int_0^{a/|D|} f reduces to 12 S = -6 m_D^2 Y_2 + 12 m_D^2 Y_7, m_D = e_1 - e_2.
The routeCheck chunks of the Lean file are checked to cover all 23 rows.

Numerical part (mpmath; exploration only, nothing here is asserted in Lean).  With a(n) the
coefficients of 37b1 (point counts on y^2 + y = x^3 + x^2 - 23x - 50), Y_j = int_{-1/j}^{0} f
is computed through the antiderivative, and the central values from the smoothed series
L(f (x) chi_D, 1) = 2 sum chi_D(n) a(n)/n exp(-2 pi n / (|D| sqrt 37))  (root number +1 since
chi_D(-37) = 1).  Checks:
  Y_j = (a_j Y_2 + b_j Y_7)/12 for sampled j,  L(f_b, 1) = (2 pi i/3) Y_2,
  L(f_b (x) chi_D, 1) = 2 pi m_D^2 Omega_b / sqrt|D|  (g(chi_D) = i sqrt|D|),  Omega_b = Y_7 - Y_2/2,
for all 23 D (the five with m_D = 0 vanish to working precision), and prints the common constant
L(f_b, 1) L(f_b (x) chi_D, 1) sqrt|D| / m_D^2.
"""

import re
from fractions import Fraction
from math import gcd
from pathlib import Path

import mpmath as mp

N, E, SC = 37, 0, 12
ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'tau-track/TauTrack/GrossZagier/Gross37Twists.lean'
POINTS = ROOT / 'tau-track/TauTrack/GrossZagier/GrossPoints37.lean'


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
    return r


def parse_lean():
    src = LEAN.read_text()
    block = src[src.index('def certs37b'):src.index('def coefs37b')]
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
    cb = src[src.index('def coefs37b'):src.index('theorem redCheck37b_a')]
    coefs = [(int(a), int(b)) for a, b in re.findall(r'\((-?\d+), (-?\d+)\)', cb)]
    checked = [tuple(int(x) for x in t)
               for t in re.findall(r'routeCheck (\d+) (\d+) (\d+) = true', src)]
    psrc = POINTS.read_text()
    tb = psrc[psrc.index('def grossTable'):]
    tb = tb[:tb.index('\n\n')]
    table = [tuple(int(x) for x in t) for t in re.findall(r'\((\d+), (\d+), (\d+)\)', tb)]
    return certs, coefs, checked, table


# --- mirrors of the Lean definitions (TableChar.kron, ManinPaths.stdIdx/convs/fareySteps) ---

def jac_loop(fuel, t, a, m):
    while fuel > 0:
        fuel -= 1
        if a == 0:
            return t if m == 1 else 0
        if a % 2 == 0:
            t = -t if m % 8 in (3, 5) else t
            a //= 2
        else:
            t = -t if (a % 4 == 3 and m % 4 == 3) else t
            a, m = m % a, a
    return 0


def kron(D, n):
    if n == 0:
        return 1 if D in (1, -1) else 0
    e, n2 = 0, n
    while n2 % 2 == 0:
        n2 //= 2
        e += 1
    chi8 = 1 if D % 8 in (1, 7) else (-1 if D % 8 in (3, 5) else 0)
    return chi8 ** e * jac_loop(4 * n2 + 4, 1, D % n2, n2)


def std_idx(u, v):
    uu, vv = u % N, v % N
    return N if uu == 0 else (vv * pow(uu, N - 2)) % N


def farey(a, m):
    num, den, p0, q0, p1, q1, fuel, cv = a, m, 0, 1, 1, 0, m + 2, []
    while fuel > 0 and den != 0:
        c = num // den
        p2, q2 = c * p1 + p0, c * q1 + q0
        cv.append((p2, q2))
        num, den, p0, q0, p1, q1, fuel = den, num % den, p1, q1, p2, q2, fuel - 1
    out = []
    for (p, q), (pp, qq) in zip(cv, cv[1:]):
        if pp * q - p * qq == 1:
            out.append((p, q, pp, qq, 1, std_idx(qq, q)))
        else:
            out.append((p, q, pp, qq, -1, std_idx(q, qq)))
    return out


def chain_ok(P, steps, Q):
    for (p, q, pp, qq, s, j) in steps:
        if (p, q) != P or q == 0:
            return False
        if not ((s == 1 and pp * q - p * qq == 1 and valid(qq, q, j))
                or (s == -1 and p * qq - pp * q == 1 and valid(q, qq, j))):
            return False
        P = (pp, qq)
    return P == Q and P[1] != 0


def chi_classical(D, n):
    """Kronecker (D/n) from Euler's criterion at odd primes and the 2-adic rule, multiplicatively."""
    out, m, p = 1, n, 2
    while m > 1:
        while m % p == 0:
            m //= p
            if p == 2:
                out *= 0 if D % 2 == 0 else (1 if D % 8 in (1, 7) else -1)
            else:
                r = pow(D % p, (p - 1) // 2, p)
                out *= 0 if r == 0 else (1 if r == 1 else -1)
        p += 1
    return out if n > 0 else 0


def exact_part():
    certs, coefs, checked, table = parse_lean()
    assert len(certs) == 38 and len(coefs) == 38 and len(table) == 23
    for j in range(N + 1):
        t = {j: SC}
        for k, c in ((2, -coefs[j][0]), (7, -coefs[j][1])):
            t[k] = t.get(k, 0) + c
        tot = {}
        for kind, p, m, js in certs[j]:
            assert line_ok(kind, p, js), (j, kind, p, js)
            for k, c in line_form(kind, m, js):
                tot[k] = tot.get(k, 0) + c
        assert {k: v for k, v in tot.items() if v} == {k: v for k, v in t.items() if v}, j
    nlines = sum(len(c) for c in certs)
    rows = []
    for kind, p, js in relations():
        r = {}
        for k, c in line_form(kind, 1, js):
            r[k] = r.get(k, 0) + c
        rows.append(r)
    assert rank(rows) == 36
    assert rank(rows + [{2: 1}, {7: 1}]) == 38
    assert coefs[37] == (-4, 0)            # 12 Y_37 = -4 Y_2
    assert sorted(checked) == sorted(table), (checked, table)
    for (m, e1, e2) in table:
        D = -m
        v = [kron(D, k) for k in range(m)]
        assert v == [chi_classical(D, k) for k in range(m)], m
        assert v[1] == 1 and all((gcd(k, m) == 1) == (v[k] != 0) for k in range(m))
        assert all(v[a * b % m] == v[a] * v[b] for a in range(m) for b in range(m))
        assert all(x * x == (1 if x else 0) for x in v) and v[m - 1] == -1
        for d in range(1, m):
            if m % d == 0:
                assert any(k % d == 1 % d and v[k] not in (0, 1) for k in range(m)), (m, d)
        assert kron(D, 37) == -1          # 37 inert, root number +1
        A = B = 0
        for k in range(m):
            if v[k] == 0:
                continue
            st = farey(k, m)
            assert chain_ok((0, 1), st, (k, m)), (m, k)
            for (_, _, _, _, s, j) in st:
                A += v[k] * s * coefs[j][0]
                B += v[k] * s * coefs[j][1]
        md2 = (e1 - e2) ** 2
        assert (A, B) == (-6 * md2, 12 * md2), (m, A, B)
    print('exact: %d certificate lines, rank 36, 23 discriminants, S_D = m_D^2 (Y_7 - Y_2/2)'
          % nlines)
    return coefs, table


def coefficients(M):
    """a(n) of 37b1, y^2 + y = x^3 + x^2 - 23x - 50, through (2y + 1)^2 = 4x^3 + 4x^2 - 92x - 199."""
    sieve = bytearray([1]) * (M + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, int(M ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytearray(len(sieve[p * p::p]))
    primes = [p for p in range(M + 1) if sieve[p]]
    ap = {2: 0}
    cnt2 = sum(1 for x in range(2) for y in range(2) if (y * y + y - x ** 3 - x * x + 23 * x + 50) % 2 == 0)
    assert 2 + 1 - (cnt2 + 1) == 0
    for p in primes[1:]:
        sq = [0] * p
        for y in range(p):
            sq[y * y % p] += 1
        ap[p] = p - sum(sq[(4 * x ** 3 + 4 * x * x - 92 * x - 199) % p] for x in range(p))
    a = [0] * (M + 1)
    a[1] = 1
    spf = list(range(M + 1))
    for p in primes:
        for k in range(p * p, M + 1, p):
            if spf[k] == k:
                spf[k] = p
    for n in range(2, M + 1):
        p, m, k = spf[n], n, 0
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


def symbol(a, j, M):
    """Y_j = int_{-1/j}^{0} f(z) dz for 1 <= j < 37 (the symbol of rowMat j = (0 -1; 1 j))."""
    def F(z):
        q = mp.exp(2j * mp.pi * z)
        return mp.fsum(a[n] * q ** n / (2j * mp.pi * n) for n in range(1, M + 1))

    d, b = j, -1
    t = next(t for t in range(1, j + 1) if (1 - 37 * t) % j == 0)
    c, alpha = 37 * t, (1 - 37 * t) // j
    assert alpha * d - b * c == 1
    tau = mp.mpc(-d, 1) / c
    dtau = (alpha * tau + b) / (c * tau + d)
    return F(tau) - F(dtau)


def numeric_part(coefs, table):
    mp.mp.dps = 30
    a = coefficients(8000)
    assert [a[p] for p in (2, 3, 5, 7, 11, 13)] == [0, 1, 0, -1, 3, -4]
    Y = {j: symbol(a, j, 2500) for j in (2, 7, 1, 3, 4, 5, 6, 8, 9, 10)}
    for j in Y:
        pred = (coefs[j][0] * Y[2] + coefs[j][1] * Y[7]) / 12
        assert abs(Y[j] - pred) < mp.mpf(10) ** -15, (j, Y[j], pred)
    om = Y[7] - Y[2] / 2
    assert abs(Y[2].real) < mp.mpf(10) ** -15 and abs(om.imag) < mp.mpf(10) ** -15
    L0 = 2 * mp.fsum(a[n] / mp.mpf(n) * mp.exp(-2 * mp.pi * n / mp.sqrt(N)) for n in range(1, 400))
    assert abs(L0 - 2j * mp.pi / 3 * Y[2]) < mp.mpf(10) ** -15
    print('Y_2 = %s, Omega_b = %s, L(f_b, 1) = %s' % (mp.nstr(Y[2], 20), mp.nstr(om, 20),
                                                     mp.nstr(L0, 20)))
    consts = []
    for (m, e1, e2) in table:
        sq = m * mp.sqrt(N)
        Ld = 2 * mp.fsum(kron(-m, n) * a[n] / mp.mpf(n) * mp.exp(-2 * mp.pi * n / sq)
                         for n in range(1, len(a)))
        md2 = (e1 - e2) ** 2
        pred = 2 * mp.pi * md2 * om.real / mp.sqrt(m)
        assert abs(Ld - pred) < mp.mpf(10) ** -12, (m, Ld, pred)
        if md2:
            consts.append(L0.real * Ld * mp.sqrt(m) / md2)
        else:
            print('D = -%d: m_D = 0, L(f_b (x) chi_D, 1) = %s' % (m, mp.nstr(Ld, 3)))
    assert max(consts) - min(consts) < mp.mpf(10) ** -12
    print('L(f_b, 1) L(f_b (x) chi_D, 1) sqrt|D| / m_D^2 = %s for the other %d D'
          % (mp.nstr(consts[0], 20), len(consts)))


if __name__ == '__main__':
    coefs, table = exact_part()
    numeric_part(coefs, table)
    print('all assertions passed')
