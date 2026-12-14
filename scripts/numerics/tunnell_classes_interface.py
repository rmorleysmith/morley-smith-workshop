"""The interface (F) between the trace side and the coefficient side, in the shape of the Lean
definitions `genusSumS`, `genusSumU` (TauTrack/GrossZagier/TunnellClassesGenus.lean; they unfold
to `oddTraceRHS` of TunnellClassesOddTrace.lean and `genusInteriorTw`, `genusTermTw`, `rGenusTw`
of TunnellClassesLocal.lean).  The identities (I2) for m = 0..8 are the Lean propositions
`GenusCountS n`, `GenusCountU m'`.

For a positive odd fundamental discriminant Do (Do = n for the class n = 1 mod 8, Do = m' for
n = 2m', m' = 1 mod 4; Do = 1 allowed), a character psi (chi_{-4}, resp. chi_{-8}), N' (8, resp. 4)
and D = D2 * Do (D2 = -4, resp. -8):

    rGenusTw(D1, D2', psi; k) = sum_{d | k} chi_{D1}(d) * chi_{D2'}(k/d) * psi(k/d),
    genusInteriorTw(N', Do, psi; M) = sum_{k1 = 1..M-1, N' | M - k1}
        sum_{S subset primeDiscrs(Do), p_P | k1 for P in S}
            chi_{D1}(-N') * rGenusTw(D1, D2', psi; k1) * rGenusTw(D1, D2', psi; (M - k1)/N'),
                                                   D1 = prod S, D2' = prod (primeDiscrs(Do) \\ S),
    oddTraceRHS(m) = c0^2                                                      (m = 0),
                   = c0 r_K(m) + [N' | m] c0 r_K(m/N') + genusInteriorTw(m * Do)   (m >= 1),

with c0 = h(D)/(2u) = -B_{1, chi_D}/2 (`thetaKConstTerm`) and r_K(m) = sum_{d | m} chi_D(d).  genusSumS(n, m) is oddTraceRHS for
(N', Do, psi, D) = (8, n, chi_{-4}, -4n); genusSumU(m', m) is the one for (4, m', chi_{-8}, -8m').

Asserted, in exact integer arithmetic, for every squarefree n = 1 (mod 8), n <= bound, and every
squarefree m' = 1 (mod 4), m' <= bound (default bound 520):

 (I1) the Lean lists shellsS, shellsSa, shellsSab, shellsU, shellsUJ are the representation numbers
      r(m), m = 0..8, of the Gram matrices of the class lattices;
 (I2) sturmS(N00, N01, N10, N11; m) = 32 * genusSumS(n, m)   for m = 0..8,
      sturmU(N0, N2; m)             = 32 * genusSumU(m', m)  for m = 0..8,
      where N_st, N_r are the embedding numbers by type (embSType, embUType) and sturmS, sturmU
      are the Lean polynomials (coefficients of grossThetaS, 4 * grossThetaU);
 (I3) the same identities for m = 9..MAXM (default 24), with the representation numbers computed
      from the Gram matrices: the counting statement is uniform in m;
 (I4) oddTraceRHS agrees with formula (F) of docs/TUNNELL-CLASSES-1-2.md, section 5.4 (sum over
      the divisors D1 of D prime to 2), as implemented in tunnell_classes_cycles.gross_formula;
 (I5) the consequence used for the central value: with F = genusSum,
      4 * (6 F(1) - F(5)) = (N00 - N11)^2 + (N01 - N10)^2 = 4 a(n)^2            (class S),
      4 * (6 F(1) - F(5)) = 2 (N0 - N2)^2 = 8 b(m')^2                           (class U);
 (I6) the constant of the Lean definition: -B_{1, chi_D}/2 = h(D)/(2u), with
      B_{1, chi} = (1/|D|) sum_{a = 1}^{|D|} chi(a) a.

Run:  ~/Math/.venv/bin/python scripts/numerics/tunnell_classes_interface.py [bound] [maxm]
"""
from fractions import Fraction as Fr
from itertools import product
from math import isqrt
import sys

import sympy as sp

SHELLS_S = [1, 4, 4, 0, 4, 8, 0, 0, 8]
SHELLS_SA = [1, 0, 0, 8, 4, 0, 16, 16, 8]
SHELLS_SAB = [1, 0, 4, 0, 4, 16, 0, 0, 8]
SHELLS_U = [1, 2, 2, 4, 4, 4, 8, 8, 8]
SHELLS_UJ = [1, 0, 2, 4, 4, 8, 8, 8, 8]

G_S = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 16, 0], [0, 0, 0, 16]]
G_SA = [[6, -2, 0, 0], [-2, 6, 0, 0], [0, 0, 6, -2], [0, 0, -2, 6]]
G_SAB = [[4, 0, 2, 2], [0, 4, 2, -2], [2, 2, 10, 0], [2, -2, 0, 10]]
G_U = [[2, 0, 0, 0], [0, 4, 0, 0], [0, 0, 8, 0], [0, 0, 0, 16]]
G_UJ = [[4, 0, 0, 0], [0, 6, 4, 0], [0, 4, 8, 0], [0, 0, 0, 8]]


def shells(G, maxm):
    """r(m) = #{x in Z^4 : x^T G x = 2m}, m = 0..maxm (G positive definite, even)."""
    M = sp.Matrix(G)
    lam = min(M.eigenvals().keys(), key=lambda t: float(t))
    R = isqrt(int(2*maxm/float(lam))) + 1
    out = [0]*(maxm + 1)
    rng = range(-R, R + 1)
    for x in product(rng, repeat=4):
        q = sum(G[i][j]*x[i]*x[j] for i in range(4) for j in range(4))
        if q % 2 == 0 and q//2 <= maxm:
            out[q//2] += 1
    return out


def squarefree(n):
    return all(e == 1 for e in sp.factorint(n).values())


def kron(D, k):
    """Kronecker symbol (D / k), D a fundamental discriminant (or 1), k an integer."""
    if k == 0:
        return 1 if D == 1 else 0
    r = 1
    if k < 0:
        k = -k
        if D < 0:
            r = -1
    e = 0
    while k % 2 == 0:
        k //= 2
        e += 1
    if e:
        if D % 2 == 0:
            return 0
        r *= (1 if D % 8 in (1, 7) else -1)**e
    if k > 1:
        r *= sp.jacobi_symbol(D % k, k)
    return r


def prime_discrs(Do):
    """The prime discriminants of the odd fundamental discriminant Do (with their primes)."""
    return [(p if p % 4 == 1 else -p, p) for p in sp.factorint(abs(Do))] if abs(Do) > 1 else []


def r_genus_tw(D1, D2p, psi, k):
    return sum(kron(D1, d)*kron(D2p, k//d)*psi(k//d) for d in sp.divisors(k))


def genus_interior_tw(Np, Do, psi, M):
    P = prime_discrs(Do)
    tot = 0
    for k1 in range(1, M):
        if (M - k1) % Np:
            continue
        k2 = (M - k1)//Np
        for mask in range(1 << len(P)):
            S = [P[i] for i in range(len(P)) if mask >> i & 1]
            if any(k1 % p for (_, p) in S):
                continue
            D1 = 1
            for (d, _) in S:
                D1 *= d
            D2p = Do//D1
            tot += kron(D1, -Np)*r_genus_tw(D1, D2p, psi, k1)*r_genus_tw(D1, D2p, psi, k2)
    return tot


def class_number(D):
    """h(D) by counting reduced primitive forms."""
    h = 0
    a = 1
    while 3*a*a <= -D:
        for b in range(-a + 1, a + 1):
            if (b*b - D) % (4*a):
                continue
            c = (b*b - D)//(4*a)
            if c < a or (a == c and b < 0) or sp.gcd(sp.gcd(a, b), c) != 1:
                continue
            h += 1
        a += 1
    return h


def const_term(D):
    """c0 = h(D)/(2u), asserted equal to -B_{1, chi_D}/2 (I6)."""
    u = {-4: 2, -3: 3}.get(D, 1)
    c0 = Fr(class_number(D), 2*u)
    assert c0 == -Fr(sum(kron(D, a)*a for a in range(1, -D + 1)), -D)/2, ("I6", D)
    return c0


_C0 = {}


def odd_trace_rhs(Np, Do, D2, m):
    D = D2*Do
    psi = lambda k: kron(D2, k)
    if D not in _C0:
        _C0[D] = const_term(D)
    c0 = _C0[D]
    if m == 0:
        return c0*c0
    rK = lambda k: sum(kron(D, d) for d in sp.divisors(k))
    return (c0*rK(m) + (c0*rK(m//Np) if m % Np == 0 else 0)
            + genus_interior_tw(Np, Do, psi, m*abs(Do)))


def genus_sum_S(n, m):
    return odd_trace_rhs(8, n, -4, m)


def genus_sum_U(m1, m):
    return odd_trace_rhs(4, m1, -8, m)


def emb_S(n):
    """N[(s, t)] = #{(x, p, r) : x^2 + 8p^2 + 8r^2 = n, p = s, r = t mod 2}."""
    N = {(s, t): 0 for s in (0, 1) for t in (0, 1)}
    R = isqrt(n//8) + 1
    for p in range(-R, R + 1):
        for r in range(-R, R + 1):
            v = n - 8*p*p - 8*r*r
            if v < 0:
                continue
            x = isqrt(v)
            if x*x == v:
                N[(p % 2, r % 2)] += 1 if x == 0 else 2
    return N


def emb_U(m1):
    """N[t] = #{(y, b, c) : 2y^2 + 8b^2 + 4c^2 = 2m', c = t mod 4}."""
    N = {0: 0, 1: 0, 2: 0, 3: 0}
    R = isqrt(m1) + 1
    for b in range(-R, R + 1):
        for c in range(-R, R + 1):
            v = m1 - 4*b*b - 2*c*c
            if v < 0:
                continue
            y = isqrt(v)
            if y*y == v:
                N[c % 4] += 1 if y == 0 else 2
    return N


def sturm_S(c0, ca, cb, cab, m, sh):
    return (Fr(c0*c0 + ca*ca + cb*cb + cab*cab, 2)*sh[0][m] + (c0 + cab)*(ca + cb)*sh[1][m]
            + (c0*cab + ca*cb)*sh[2][m])


def sturm_U(c0, c1, m, sh):
    return 2*(c0*c0 + c1*c1)*sh[0][m] + 4*c0*c1*sh[1][m]


def tunnell_a(n):
    """2 a(n) = 2 #{x^2 + 2y^2 + 32z^2 = n} - #{x^2 + 2y^2 + 8z^2 = n}."""
    def cnt(c):
        t = 0
        for z in range(-isqrt(n//c) - 1, isqrt(n//c) + 2):
            for y in range(-isqrt(n//2) - 1, isqrt(n//2) + 2):
                v = n - 2*y*y - c*z*z
                if v >= 0 and isqrt(v)**2 == v:
                    t += 1 if v == 0 else 2
        return t
    return Fr(2*cnt(32) - cnt(8), 2)


def tunnell_b(m1):
    """2 b(m') = 2 #{x^2 + 4y^2 + 32z^2 = m'} - #{x^2 + 4y^2 + 8z^2 = m'}."""
    def cnt(c):
        t = 0
        for z in range(-isqrt(m1//c) - 1, isqrt(m1//c) + 2):
            for y in range(-isqrt(m1//4) - 1, isqrt(m1//4) + 2):
                v = m1 - 4*y*y - c*z*z
                if v >= 0 and isqrt(v)**2 == v:
                    t += 1 if v == 0 else 2
        return t
    return Fr(2*cnt(32) - cnt(8), 2)


def main(bound, maxm):
    shS = [shells(G, maxm) for G in (G_S, G_SA, G_SAB)]
    shU = [shells(G, maxm) for G in (G_U, G_UJ)]
    assert [s[:9] for s in shS] == [SHELLS_S, SHELLS_SA, SHELLS_SAB]
    assert [s[:9] for s in shU] == [SHELLS_U, SHELLS_UJ]
    print("(I1) shell lists of the Lean files confirmed")
    try:
        from tunnell_classes_cycles import gross_formula
    except Exception:          # the comparison (I4) needs the corpus scripts on the path
        gross_formula = None
    cntS = cntU = 0
    for n in range(1, bound + 1, 8):
        if not squarefree(n):
            continue
        N = emb_S(n)
        F = [genus_sum_S(n, m) for m in range(maxm + 1)]
        for m in range(maxm + 1):
            lhs = sturm_S(N[(0, 0)], N[(0, 1)], N[(1, 0)], N[(1, 1)], m, shS)
            assert lhs == 32*F[m], ("S", n, m, lhs, 32*F[m])
        a = tunnell_a(n)
        assert 4*(6*F[1] - F[5]) == (N[(0, 0)] - N[(1, 1)])**2 + (N[(0, 1)] - N[(1, 0)])**2 == 4*a*a
        if gross_formula is not None:
            u = 2 if n == 1 else 1
            h = class_number(-4*n)
            for m in range(9):
                assert gross_formula(-4*n, 8, m, h, u) == F[m], ("F", n, m)
        cntS += 1
    print(f"(I2, I3, I5) class S: sturmS(N; m) = 32 genusSumS(n, m), m = 0..{maxm}, "
          f"for the {cntS} squarefree n = 1 mod 8 up to {bound}")
    for m1 in range(1, bound + 1, 4):
        if not squarefree(m1):
            continue
        N = emb_U(m1)
        assert N[1] == 0 and N[3] == 0
        F = [genus_sum_U(m1, m) for m in range(maxm + 1)]
        for m in range(maxm + 1):
            lhs = sturm_U(N[0], N[2], m, shU)
            assert lhs == 32*F[m], ("U", m1, m, lhs, 32*F[m])
        b = tunnell_b(m1)
        assert 4*(6*F[1] - F[5]) == 2*(N[0] - N[2])**2 == 8*b*b
        if gross_formula is not None:
            h = class_number(-8*m1)
            for m in range(9):
                assert gross_formula(-8*m1, 4, m, h, 1) == F[m], ("F", m1, m)
        cntU += 1
    print(f"(I2, I3, I5) class U: sturmU(N; m) = 32 genusSumU(m', m), m = 0..{maxm}, "
          f"for the {cntU} squarefree m' = 1 mod 4 up to {bound}")
    print("(I4) agreement with formula (F):", "checked" if gross_formula else "skipped")
    print("all assertions passed")


if __name__ == "__main__":
    args = sys.argv[1:]
    main(int(args[0]) if args else 520, int(args[1]) if len(args) > 1 else 24)
