"""Floating-point sanity check of the trace identity for 2 ramified (Tunnell's classes 1, 2 mod 8).

For a fundamental discriminant D < 0 with 2 | D, K = Q(sqrt D), put

    Theta_K(z) = h/(2u) + sum_{m >= 1} r_K(m) q^m = (1/(2u)) sum_{[Q]} theta_Q(z),

a form of weight 1 and character chi_D on Gamma_0(|D|).  Because chi_D(2) = 0 the Eisenstein series
of the corpus (`E1ND 32`) is 32 Theta_K(32 z), and the form whose Petersson product with f32 is
(32 / 8 pi^2) sqrt|D| L(f32, 1) L(f32 x chi_D, 1) (`petersson_trace_eq_central_L_product`) is

    T_D(z) = sum over gamma in Gamma_0(32|D|) \\ Gamma_0(32) of (F |_2 gamma)(z),
    F(z) = 32 Theta_K(z) Theta_K(32 z).

The statement tested here, at two points z of the upper half plane and in double precision, is

    (T_S)  D = -4n,  n = 1 (mod 8):   T_D = (1/2) sum_{g,h} N_g N_h Theta_{g+h}      (Cl(S) = (Z/2)^2),
    (T_U)  D = -8n', n' = 1 (mod 4):  T_D = 2 (N_0^2 + N_1^2) Theta_U + 4 N_0 N_1 Theta_UJ,

where N_t are the numbers of embeddings of Z[sqrt(-n)] into S, resp. U, of each local type at 2
(`tunnell_classes_cycles.py`) and Theta_g are the theta series of the classes of S, resp. U.
In the notation of `TunnellClassesOrders.lean` the right sides are
`grossThetaS N00 N01 N10 N11` and `4 * grossThetaU N0 N2`.

This is a numerical sanity check, not a proof: the script prints the relative deviation and
fails if it exceeds 1e-6.

Run:  ~/Math/.venv/bin/python scripts/numerics/tunnell_classes_trace.py
"""
from math import gcd
import cmath

import numpy as np

from tunnell_classes_cycles import forms
from tunnell_classes_lib import squarefree


def coset_rows(M, N, z):
    """Bottom rows (c, d) of representatives of Gamma_0(M) \\ Gamma_0(N), N | M, chosen with
    |c z + d| small."""
    units = [l for l in range(1, M) if gcd(l, M) == 1]
    seen = set()
    rows = []
    for c0 in range(0, M, N):
        for d0 in range(M):
            if gcd(gcd(c0, d0), M) != 1 or (c0, d0) in seen:
                continue
            best = None
            for l in units:
                c, d = (l*c0) % M, (l*d0) % M
                seen.add((c, d))
                for cc in (c, c - M):
                    for dd in (d, d - M):
                        if gcd(cc, dd) == 1:
                            v = abs(cc*z + dd)
                            if best is None or v < best[0]:
                                best = (v, cc, dd)
            assert best is not None
            rows.append(best[1:])
    return rows


def psi(n):
    out, m, p = n, n, 2
    while p*p <= m:
        if m % p == 0:
            out = out // p * (p + 1)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out = out // m * (m + 1)
    return out


def theta_binary(Q, w):
    """sum over (x, y) of exp(2 pi i Q(x, y) w)."""
    a, b, c = Q
    X = 38.0/(2*np.pi*w.imag)                  # terms below exp(-38) are dropped
    disc = 4*a*c - b*b
    xm = int(np.sqrt(4*c*X/disc)) + 1
    ym = int(np.sqrt(4*a*X/disc)) + 1
    x = np.arange(-xm, xm+1)[:, None]
    y = np.arange(-ym, ym+1)[None, :]
    q = a*x*x + b*x*y + c*y*y
    q = q[q <= X]
    return np.exp(2j*np.pi*w*q).sum()


def theta_K(D, w):
    fs = forms(D)
    u = {-4: 2, -3: 3}.get(D, 1)
    return sum(theta_binary(Q, w) for Q in fs)/(2*u)


def trace(D, z):
    M = 32*abs(D)
    rows = coset_rows(M, 32, z)
    assert len(rows) == psi(M)//psi(32), (len(rows), psi(M)//psi(32))
    tot = 0
    for c, d in rows:
        # a d - b c = 1
        if c == 0:
            a, b = d, 0
        else:
            a = pow(d, -1, abs(c)) if abs(c) > 1 else 0
            b = (a*d - 1)//c
            assert a*d - b*c == 1
        w = (a*z + b)/(c*z + d)
        tot += 32*theta_K(D, w)*theta_K(D, 32*w)/(c*z + d)**2
    return tot


def theta_quat(G, z, bound=80):
    """sum over x in Z^4 of exp(2 pi i z x^t G x / 2), truncated at x^t G x / 2 <= bound."""
    Gi = np.linalg.inv(np.array(G, dtype=float))
    box = [int(np.sqrt(2*bound*Gi[i][i])) + 1 for i in range(4)]
    grids = np.meshgrid(*[np.arange(-b, b+1) for b in box], indexing="ij")
    q = sum(G[i][j]*grids[i]*grids[j] for i in range(4) for j in range(4))//2
    q = q[q <= bound]
    return np.exp(2j*np.pi*z*q).sum()


G_S = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 16, 0], [0, 0, 0, 16]]
G_SA = [[6, -2, 0, 0], [-2, 6, 0, 0], [0, 0, 6, -2], [0, 0, -2, 6]]
G_SAB = [[4, 0, 2, 2], [0, 4, 2, -2], [2, 2, 10, 0], [2, -2, 0, 10]]
G_U = [[2, 0, 0, 0], [0, 4, 0, 0], [0, 0, 8, 0], [0, 0, 0, 16]]
G_UJ = [[4, 0, 0, 0], [0, 6, 4, 0], [0, 4, 8, 0], [0, 0, 0, 8]]


def types_S(n):
    """N_(s,t): solutions of x^2 + 8 p^2 + 8 r^2 = n by (p mod 2, r mod 2)."""
    N = {(s, t): 0 for s in (0, 1) for t in (0, 1)}
    m = int(n**0.5) + 1
    for x in range(-m, m+1):
        for p in range(-m, m+1):
            for r in range(-m, m+1):
                if x*x + 8*p*p + 8*r*r == n:
                    N[(p % 2, r % 2)] += 1
    return N


def types_U(n1):
    """N_0, N_1: solutions of y^2 + 4 b^2 + 8 c^2 = n1 by c mod 2 (n = 2 n1, n1 = 1 mod 4)."""
    N = [0, 0]
    m = int(n1**0.5) + 1
    for y in range(-m, m+1):
        for b in range(-m, m+1):
            for c in range(-m, m+1):
                if y*y + 4*b*b + 8*c*c == n1:
                    N[c % 2] += 1
    return N


def run(z):
    tS, tSa, tSab = (theta_quat(G, z) for G in (G_S, G_SA, G_SAB))
    tU, tUJ = theta_quat(G_U, z), theta_quat(G_UJ, z)
    worst = 0.0
    print("z = %s" % z)
    print("(T_S)  D = -4n, n = 1 mod 8")
    for n in (1, 17, 33, 41, 57, 65):
        N = types_S(n)
        c0, ca, cb, cab = N[(0, 0)], N[(0, 1)], N[(1, 0)], N[(1, 1)]
        rhs = ((c0*c0 + ca*ca + cb*cb + cab*cab)/2*tS + (c0 + cab)*(ca + cb)*tSa
               + (c0*cab + ca*cb)*tSab)
        lhs = trace(-4*n, z)
        dev = abs(lhs - rhs)/abs(rhs)
        worst = max(worst, dev)
        print("  n = %3d  N = %s  trace = %.10f%+.10fi  relative deviation %.2e"
              % (n, (c0, ca, cb, cab), lhs.real, lhs.imag, dev))
    print("(T_U)  D = -8n', n' = 1 mod 4")
    for n1 in (1, 5, 13, 17, 21, 29):
        assert squarefree(n1)
        N = types_U(n1)
        rhs = 2*(N[0]**2 + N[1]**2)*tU + 4*N[0]*N[1]*tUJ
        lhs = trace(-8*n1, z)
        dev = abs(lhs - rhs)/abs(rhs)
        worst = max(worst, dev)
        print("  n' = %3d  N = %s  trace = %.10f%+.10fi  relative deviation %.2e"
              % (n1, tuple(N), lhs.real, lhs.imag, dev))
    return worst


def main():
    worst = max(run(z) for z in (complex(0.137, 0.21), complex(-0.31, 0.16)))
    print("largest relative deviation: %.2e" % worst)
    assert worst < 1e-6
    print("sanity check passed (floating point; not a proof)")


if __name__ == "__main__":
    main()
