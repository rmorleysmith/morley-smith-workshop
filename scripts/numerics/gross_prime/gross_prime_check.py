"""Gross's formula at prime level from the generated quaternion data (Gross 1987).

For a prime level p with generated data `TernarySplit/Q{p}*.lean` (Pizer's orders O_i, weights
w_i = #O_i^x/2, Gross's ternary lattices S_i, the lattices L_ij = I_i^{-1} I_j with the form
2 nrd/n, and the Brandt eigenvector psi of an elliptic curve E of conductor p), this script checks:

 (E) Eichler's embedding count: sum_i e_i(D)/(2 w_i) = 2 h(D)/w_K, where e_i(D) = #{y : S_i(y) = |D|}
     is the number of embeddings of O_D into O_i (exact).
 (P) Gross's Prop. 6.4: the height form H(m) = sum_ij c_i c_j r_ij(2m)/2 at c_D = (e_i/(2 w_i))
     equals grossTraceRHS p D m (the coefficients of tr(Theta_K . V_p Theta_K), Gross Prop. 8.3,
     as defined in GrossTraceLocal.lean), for m <= M (exact rationals).
 (H) The Hecke relation of the theta matrices at ell = 2 below Sturm's bound:
     sum_k r_ik(2n) r_jk(2 ell)/(2 w_k) = r_ij(2 ell n) + ell [ell | n] r_ij(2n/ell) (exact).
 (G) Gross's formula: sqrt|D| L(E,1) L(E x chi_D,1) = 8 pi^2 <f,f> <psi,c_D>^2/<psi,psi>, with
     <f,f> = deg(phi_E) area(E)/(4 pi^2) (floats, printed to look, never asserted as proof).
     With Mestre's <psi,psi> = deg * #E(Q)_tors this reads 2 area(E) <psi,c_D>^2 / #E(Q)_tors.

Run: ~/Math/.venv/bin/python -I gross_prime_check.py <path to tau-track/TauTrack/TernarySplit> [p ...]
"""
import re, glob, sys
from fractions import Fraction as Fr
from math import gcd, isqrt
from functools import reduce
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)

OPTIMAL = {
    (11, 0): [0, -1, 1, -10, -20], (17, 0): [1, -1, 1, -1, -14], (19, 0): [0, 1, 1, -9, -15],
    (43, 0): [0, 1, 1, 0, 0], (53, 0): [1, -1, 1, 0, 0], (61, 0): [1, 0, 0, -2, 1],
    (67, 0): [0, 1, 1, -12, -21], (73, 0): [1, -1, 0, 4, -3], (89, 0): [1, 1, 0, 4, 5],
    (89, 1): [1, 1, 1, -1, 0], (109, 0): [1, -1, 0, -8, -7], (113, 0): [1, 1, 1, 3, -4],
    (163, 0): [0, 0, 1, -2, 1], (197, 0): [0, 0, 1, -5, 4],
}


def mat(s):
    rows = [r.strip() for r in s.replace("\n", " ").split(";")]
    return [[int(x) for x in r.split(",")] for r in rows]


def load(Ddir, p):
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{Ddir}/Q{p}[A-Z]*.lean")))
    w = [int(x) for x in re.search(rf"def w{p} : Fin \d+ → ℕ := !\[(.*?)\]", src).group(1).split(",")]
    h = len(w)
    S = [mat(re.search(rf"def S{p}_{i} : Matrix \(Fin 3\) \(Fin 3\) ℤ := !!\[(.*?)\]", src, re.S).group(1))
         for i in range(h)]
    L = {}
    for i in range(h):
        for j in range(i, h):
            m = re.search(rf"def L{p}_{i}_{j} : EvenQuatGram {p} where\s*G := !!\[(.*?)\]", src, re.S)
            L[(i, j)] = L[(j, i)] = mat(m.group(1))
    psis = {}
    for c in range(4):
        m = re.search(rf"def psi{p}_{c} : Fin \d+ → ℤ := !\[(.*?)\]", src)
        if m:
            psis[c] = [int(x) for x in m.group(1).split(",")]
    return w, S, L, psis


def kron(a, n):
    return int(pari.kronecker(a, n))


def is_fund(D):
    return int(pari.isfundamental(D)) == 1


def prime_discs(D):
    """The prime discriminants whose product is the fundamental discriminant D."""
    out, n = [], abs(D)
    odd = n
    while odd % 2 == 0:
        odd //= 2
    for q, _ in [(int(a), int(b)) for a, b in zip(*pari.factor(odd))] if odd > 1 else []:
        out.append(q if q % 4 == 1 else -q)
    prod = reduce(lambda a, b: a * b, out, 1)
    if n % 2 == 0:
        out.append(D // prod)
    assert reduce(lambda a, b: a * b, out, 1) == D
    return out


def chi(Dd, n):
    """chi_{Dd}(n) for a fundamental discriminant Dd (Dd = 1: trivial), n any integer."""
    if Dd == 1:
        return 1
    return kron(Dd, n)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def rK(D, n):
    return sum(chi(D, d) for d in divisors(n)) if n > 0 else 0


def rGenus(D1, D2, n):
    return sum(chi(D1, d) * chi(D2, n // d) for d in divisors(n)) if n > 0 else 0


def gross_trace_rhs(N, D, m, T):
    if m == 0:
        return 2 * T * T
    out = 2 * T * rK(D, m) + (2 * T * rK(D, m // N) if m % N == 0 else 0)
    P = prime_discs(D)
    M = m * abs(D)
    inner = 0
    for n1 in range(1, M):
        if (M - n1) % N:
            continue
        n2 = (M - n1) // N
        for mask in range(1 << len(P)):
            S = [P[k] for k in range(len(P)) if mask >> k & 1]
            if any(n1 % (2 if Q % 2 == 0 else abs(Q)) for Q in S):
                continue
            D1 = reduce(lambda a, b: a * b, S, 1)
            D2 = D // D1
            inner += chi(D1, -N) * rGenus(D1, D2, n1) * rGenus(D1, D2, n2)
    return out + inner


def reps(G, top, even):
    """r(n) for n = 0..top: x^T G x = n (even = True: G even, n = 2m, returns r(2m) for m <= top)."""
    g = pari.matrix(len(G), len(G), [x for r in G for x in r])
    v = pari.qfrep(g, top, 1 if even else 0)
    return [1] + [2 * int(x) for x in v]


def main():
    Ddir = sys.argv[1]
    levels = [int(x) for x in sys.argv[2:]] or sorted({p for p, _ in OPTIMAL})
    nchk = 0
    for p in levels:
        w, S, L, psis = load(Ddir, p)
        h = len(w)
        sturm = 2 * (p + 1) // 12 + 1
        Mtop = 2 * sturm + 2
        r = {k: reps(G, Mtop, True) for k, G in L.items()}
        # (H) Hecke relation at ell = 2 below Sturm's bound
        ell = 2
        for i in range(h):
            for j in range(h):
                for n in range(sturm):
                    lhs = sum(Fr(r[(i, k)][n] * r[(j, k)][ell], 2 * w[k]) for k in range(h))
                    rhs = r[(i, j)][ell * n] + (ell * r[(i, j)][n // ell] if n % ell == 0 else 0)
                    assert lhs == rhs, (p, i, j, n, lhs, rhs)
                    nchk += 1
        Dmax = 120
        tern = [reps(Si, Dmax, False) for Si in S]
        for c, psi in psis.items():
            if (p, c) not in OPTIMAL:
                continue
            E = pari.ellinit(OPTIMAL[(p, c)])
            deg = int(pari.ellmoddegree(E))
            tors = int(pari.elltors(E)[0])
            pp = sum(wi * x * x for wi, x in zip(w, psi))
            g = reduce(gcd, psi)
            assert pp == deg * tors * g * g, (p, c)
            om = E.omega()
            area = abs(float((pari.conj(om[0]) * om[1]).imag()))
            L1 = float(pari.lfun(E, 1))
            print(f"N = {p}, class {c}: h = {h}, w = {w}, psi = {psi}, <psi,psi> = {pp}, "
                  f"deg = {deg}, tors = {tors}, L(E,1) = {L1:.6f}")
            for n in range(3, Dmax + 1):
                D = -n
                if not is_fund(D) or kron(D, p) != -1:
                    continue
                e = [tern[i][n] for i in range(h)]
                cD = [Fr(e[i], 2 * w[i]) for i in range(h)]
                wK = {3: 6, 4: 4}.get(n, 2)
                hD = int(pari.qfbclassno(D))
                T = Fr(hD, wK)
                # (E) Eichler's count
                assert sum(cD) == 2 * T, (p, D, sum(cD), T)
                nchk += 1
                # (P) Prop. 6.4 below the Sturm bound (and a little beyond)
                for m in range(0, min(sturm + 2, Mtop) + 1):
                    H = sum(cD[i] * cD[j] * Fr(r[(i, j)][m], 2) for i in range(h) for j in range(h))
                    R = gross_trace_rhs(p, D, m, T)
                    assert H == R, (p, D, m, H, R)
                    nchk += 1
                # (G) the formula, floats only
                a = sum(w[i] * psi[i] * cD[i] for i in range(h))
                ED = pari.ellinit(pari.elltwist(E, D))
                LD = float(pari.lfun(ED, 1))
                lhs = abs(D) ** 0.5 * L1 * LD
                rhs = 2 * deg * area * float(a * a) / pp
                if c == 0 or n < 30:
                    print(f"   D = {D}: e = {e}, <psi,c_D> = {a}, sqrt|D| L L = {lhs:.8f}, "
                          f"8pi^2<f,f><psi,c>^2/<psi,psi> = {rhs:.8f}")
                assert abs(lhs - rhs) < 1e-6 * max(1, abs(lhs)), (p, D)
    print(f"ALL {nchk} GROSS PRIME-LEVEL CHECKS PASSED")


main()
