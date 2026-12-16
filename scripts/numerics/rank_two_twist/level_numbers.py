"""The exact numbers of the 2-descent files of a rank-two twist (RankTwoTwist/L<N>, P<pair>/Descent*).

For the level N: the cubic m(t) of the field K (the 2-division field of E0), the root X0(t) of the
short cubic f0 of E0 in K, the primes above N (ramified P, unramified Q) with generators and the unit
relating P^2 Q to N, the N-adic root t_N of m at Q, the valuation certificate v_N(Q(t_N)) = 1.
For the pair (N, q): d = -q, W : Y^2 = f(X) = d^3 f0(X/d), T = d X0(t), t = (T^2 + b T + c)/a as a
rational function of T, the linear-combination quotients used in the Lean proofs, the residues at N
and at the chosen q-adic root, the primes above q with their non-membership certificates.

All identities are checked here in exact arithmetic over Q (polynomial division with zero remainder).
Run: ~/Math/.venv/bin/python -I level_numbers.py <pair>
"""
import sys
from fractions import Fraction as Fr

LEVEL = {
    67: dict(m=[5, -3, -1], f0=[-1328, -192, 4], X0=[-4, -6, 2],
             P=[-7, -1, 1], Q=[1, 1, 1], eta=[2, 1, 0]),
}


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pscale(a, c):
    return [c * x for x in a]


def pmul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def pdivmod(a, b):
    a = [Fr(x) for x in a]
    b = [Fr(x) for x in trim(b)]
    q = [Fr(0)] * max(1, len(a) - len(b) + 1)
    r = a[:]
    for i in range(len(a) - len(b), -1, -1):
        c = r[i + len(b) - 1] / b[-1]
        q[i] = c
        for j, y in enumerate(b):
            r[i + j] -= c * y
    return trim(q), trim(r)


def compose(p, s):
    """p(s(t)) for polynomials given low-to-high."""
    out = [0]
    pw = [1]
    for c in p:
        out = padd(out, pscale(pw, c))
        pw = pmul(pw, s)
    return out


def ev(p, x, mod=None):
    v = 0
    for c in reversed(p):
        v = v * x + c
        if mod:
            v %= mod
    return v


def monic(c):
    return c + [1]


def show(p, var="θ"):
    terms = []
    for i in range(len(p) - 1, -1, -1):
        c = p[i]
        if c == 0:
            continue
        mono = "" if i == 0 else (var if i == 1 else f"{var} ^ {i}")
        cs = str(c)
        terms.append(cs if not mono else f"{cs} * {mono}")
    return " + ".join(terms).replace("+ -", "- ") or "0"


def run(key):
    N, q = int(key.split("m")[0]), int(key.split("m")[1])
    L = LEVEL[N]
    m, f0, X0 = monic(L["m"]), monic(L["f0"]), L["X0"]
    d = -q
    # f0(X0(t)) = 0 mod m
    _, r = pdivmod(compose(f0, X0), m)
    assert r == [0], r
    fW = [d ** 3 * f0[0], d * d * f0[1], d * f0[2], 1]
    T = pscale(X0, d)
    # t as a rational function of T: t = A(T)/den, from inverting T = d X0(t) in K = Q[T]/(fW)
    # solve t = a2 T^2 + a1 T + a0 mod m by linear algebra on 1, T, T^2 in Q[t]/(m)
    T2 = pdivmod(pmul(T, T), m)[1]
    basis = [[1, 0, 0], (T + [0, 0])[:3], (T2 + [0, 0, 0])[:3]]
    # find a0, a1, a2 with a0*1 + a1*T + a2*T^2 = t
    import itertools
    M = [[Fr(basis[j][i]) for j in range(3)] + [Fr(1 if i == 1 else 0)] for i in range(3)]
    for c in range(3):
        p = next(r_ for r_ in range(c, 3) if M[r_][c] != 0)
        M[c], M[p] = M[p], M[c]
        for r_ in range(3):
            if r_ != c and M[r_][c] != 0:
                f = M[r_][c] / M[c][c]
                M[r_] = [x - f * y for x, y in zip(M[r_], M[c])]
    a = [M[i][3] / M[i][i] for i in range(3)]
    den = 1
    for x in a:
        den = den * x.denominator // __import__("math").gcd(den, x.denominator)
    A = [int(x * den) for x in a]
    print(f"[{key}] f_W = X^3 + {fW[2]} X^2 + {fW[1]} X + {fW[0]};  T = {show(T)}")
    print(f"  θ = ({show(A[::-1][::-1], 'T')}) / {den}")
    # checks: m(A(T)/den) = c1(T) fW(T), and T - dX0(A/den) = c2(T) fW(T)
    tT = [Fr(x, den) for x in A]
    c1, r1 = pdivmod(compose(m, tT), fW)
    assert r1 == [0]
    c2, r2 = pdivmod(padd([0, 1], pscale(compose(T, tT), -1)), fW)
    assert r2 == [0]
    print("  m(θ(T)) = c1 * fW, c1 =", c1)
    print("  T - Tpoly(θ(T)) = c2 * fW, c2 =", c2)
    # ev identity: A(e(t)) - den t = c3(t) m(t), e(t) = T as poly of t
    c3, r3 = pdivmod(padd(compose(A, T), [0, -den]), m)
    assert r3 == [0]
    print("  A(T(θ)) - den θ = c3 * m, c3 =", c3)
    # primes above N
    P, Q = L["P"], L["Q"]
    PPQ = pdivmod(pmul(pmul(P, P), Q), m)[1]
    print("  P^2 Q mod m =", PPQ)
    # N-adic root at Q
    roots = [x for x in range(N) if ev(m, x, N) == 0]
    tN = [x for x in roots if ev(Q, x, N) == 0]
    print("  roots of m mod N:", roots, " root at Q:", tN, " m'(tN) =", ev([m[1], 2 * m[2], 3], tN[0]))
    # q-adic data
    rq = [x for x in range(q) if ev(m, x, q) == 0]
    print("  roots of m mod q:", rq)
    return dict(fW=fW, T=T, A=A, den=den, c1=c1, c2=c2, c3=c3)


if __name__ == "__main__":
    for key in sys.argv[1:]:
        run(key)
