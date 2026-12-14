"""The Schottky form in genus 3: the three-term theta relation and the polynomial identity behind J^(3) = 0.

Objects (as in `Hub/SchottkyGenusTwo.lean`, `Hub/SchottkyGenusThree*.lean`):

    X_a(Z)      = sum_{p in Z^3, p = a mod 2} exp(pi i p^T Z p / 2)                 second order constants, a in F_2^3
    Q_{e,s}(X)  = sum_a (-1)^{s.a} X_a X_{a+e}
    th[a;b](Z)  = sum_{m in Z^3} (-1)^{m.b} exp(pi i (2m+a)^T Z (2m+a) / 4)       thetanulls (no factor i^{a.b})
    r1 = prod_{b in <e2,e3>} th[0;b],  r2 = prod_{b in e1+<e2,e3>} th[0;b],  r3 = prod_{b in <e2,e3>} th[e1;b]
    A  = prod_{b in <e2,e3>} Q_{0,b},  B  = prod_{b in e1+<e2,e3>} Q_{0,b},  C  = prod_{b in <e2,e3>} Q_{e1,b}

Asserts:

A. (floating point, random Z in H_3, tolerance 1e-25 at 40 digits) the addition formula th[a;b]^2 = Q_{a,b}(X(Z))
   for all 64 characteristics, the vanishing of th[a;b] for a.b odd, and the three-term relation r1 = r2 + r3
   with exactly these signs (the seven other sign patterns r1 = +-r2 +- r3 etc. fail).
B. (exact, integers) the polynomial identity in the eight variables X_a
       (sum_{e,s} Q^4)^2 - 8 sum_{e,s} Q^8 = c * (A^2 + B^2 + C^2 - 2AB - 2AC - 2BC)
   with the constant c printed. The right side vanishes when A = r1^2, B = r2^2, C = r3^2 and r1 = r2 + r3.
C. (exact) the parity bookkeeping of the Hadamard matrix H of order 4 used in the Lean proof of r1 = r2 + r3
   (`Hub/SchottkyGenusThreeRelation.lean`), on a box: (HM)^T (HM) = 4 M^T M, the range of H is
   {q : all coordinates of one parity, sum = 0 mod 4}, q_0 is odd iff the sum of M is odd.
D. (exact) the form of the identity B that Lean checks (`Hub/SchottkyGenusThreePoly.lean`, `poly_abw`): in the nine
   variables a_i = U_i^2 + V_i^2, b_i = U_i^2 - V_i^2 (i = 0..3, U_i = X_{0i}, V_i = X_{1i}) and w = 16 prod U_i V_i,
   with the nine Hadamard quadruples and their power sums F4, F8,
       (sum F4)^2 - 8 sum F8 + 336 (A^2 + B^2 + C^2 - 2AB - 2AC - 2BC) = 473088 (w^2 - prod (a_i^2 - b_i^2)),
   and the sizes (monomials) of the two sides are printed.
"""
import sys
from itertools import product

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from schottky_genus2_enumerator import padd, pmul, ppow, pscale, Q, power_sum  # noqa: E402

F3 = list(product((0, 1), repeat=3))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def numeric_checks():
    import mpmath as mp
    mp.mp.dps = 40
    import random
    random.seed(20261214)
    # a random point of H_3: Z = X + i Y, Y = M^T M + 1
    Mx = [[mp.mpf(random.uniform(-1, 1)) for _ in range(3)] for _ in range(3)]
    Y = [[sum(Mx[k][i] * Mx[k][j] for k in range(3)) + (1 if i == j else 0) for j in range(3)] for i in range(3)]
    Xr = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            Xr[i][j] = Xr[j][i] = mp.mpf(random.uniform(-1, 1))
    Z = [[mp.mpc(Xr[i][j], Y[i][j]) for j in range(3)] for i in range(3)]

    def form(p):
        return sum(p[i] * p[j] * Z[i][j] for i in range(3) for j in range(3))

    R = 14
    rng = range(-R, R + 1)
    X = {a: mp.mpc(0) for a in F3}
    for p in product(rng, repeat=3):
        X[tuple(v % 2 for v in p)] += mp.exp(mp.pi * 1j * form(p) / 2)

    def th(a, b):
        s = mp.mpc(0)
        for m in product(range(-R, R + 1), repeat=3):
            p = tuple(2 * m[i] + a[i] for i in range(3))
            s += (-1) ** (dot(m, b) % 2) * mp.exp(mp.pi * 1j * form(p) / 4)
        return s

    T = {(a, b): th(a, b) for a in F3 for b in F3}

    def Qnum(e, s):
        return sum((-1) ** (dot(s, a) % 2) * X[a] * X[tuple((a[i] + e[i]) % 2 for i in range(3))] for a in F3)

    tol = mp.mpf(10) ** (-25)
    for a in F3:
        for b in F3:
            assert abs(T[(a, b)] ** 2 - Qnum(a, b)) < tol, (a, b)
            if dot(a, b) % 2 == 1:
                assert abs(T[(a, b)]) < tol
    Bs = [(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1)]
    e1 = (1, 0, 0)
    add = lambda u, v: tuple((x + y) % 2 for x, y in zip(u, v))
    zero = (0, 0, 0)
    r1 = mp.fprod(T[(zero, b)] for b in Bs)
    r2 = mp.fprod(T[(zero, add(e1, b))] for b in Bs)
    r3 = mp.fprod(T[(e1, b)] for b in Bs)
    assert abs(r1 - r2 - r3) < tol
    assert min(abs(r1), abs(r2), abs(r3)) > mp.mpf(10) ** (-6)
    for s2, s3 in [(1, -1), (-1, 1), (-1, -1)]:
        assert abs(r1 - s2 * r2 - s3 * r3) > mp.mpf(10) ** (-6)
    print("A. r1 = r2 + r3 at a random point of H_3: |r1 - r2 - r3| =", mp.nstr(abs(r1 - r2 - r3), 3),
          " |r1| =", mp.nstr(abs(r1), 6))
    # the Schottky polynomial vanishes numerically
    S4 = sum(Qnum(e, s) ** 4 for e in F3 for s in F3)
    S8 = sum(Qnum(e, s) ** 8 for e in F3 for s in F3)
    assert abs(S4 ** 2 - 8 * S8) < tol * abs(S8)
    print("   (sum Q^4)^2 - 8 sum Q^8 at that point:", mp.nstr(abs(S4 ** 2 - 8 * S8), 3), " |8 sum Q^8| =",
          mp.nstr(abs(8 * S8), 6))


def polynomial_identity():
    g = 3
    S4 = power_sum(g, 4)
    S8 = power_sum(g, 8)
    P = padd(pmul(S4, S4), pscale(S8, 8), -1)
    zero = (0, 0, 0)
    e1 = (1, 0, 0)
    Bs = [(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1)]
    add = lambda u, v: tuple((x + y) % 2 for x, y in zip(u, v))

    def prod4(lst):
        r = lst[0]
        for q in lst[1:]:
            r = pmul(r, q)
        return r

    A = prod4([Q(g, zero, b) for b in Bs])
    B = prod4([Q(g, zero, add(e1, b)) for b in Bs])
    C = prod4([Q(g, e1, b) for b in Bs])
    R = padd(padd(pmul(A, A), pmul(B, B)), pmul(C, C))
    for U, V in ((A, B), (A, C), (B, C)):
        R = padd(R, pscale(pmul(U, V), 2), -1)
    assert R and P
    # find the constant from one monomial, then assert the identity
    m0 = next(iter(R))
    assert P.get(m0, 0) % R[m0] == 0
    c = P.get(m0, 0) // R[m0]
    assert P == pscale(R, c), "polynomial identity fails"
    print("B. (sum Q^4)^2 - 8 sum Q^8 = c * (A^2 + B^2 + C^2 - 2AB - 2AC - 2BC) with c =", c,
          "; monomials:", len(P), "; A, B, C monomials:", len(A), len(B), len(C))
    return c


def hadamard_checks():
    H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]

    def app(M):
        return tuple(sum(H[j][k] * M[k] for k in range(4)) for j in range(4))

    R = 3
    box = list(product(range(-R, R + 1), repeat=4))
    img = {app(M): M for M in box}
    assert len(img) == len(box)
    for q, M in img.items():
        # range of H: all coordinates of the same parity, sum = 0 mod 4
        assert len({v % 2 for v in q}) == 1 and sum(q) % 4 == 0
        assert sum(v * v for v in q) == 4 * sum(v * v for v in M)
        assert (q[0] % 2 == 1) == (sum(M) % 2 == 1)
        assert q[0] - q[2] == 2 * (M[1] + M[3]) and q[0] - q[1] == 2 * (M[2] + M[3])
    # conversely every q of that shape in a small box is in the range
    for q in product(range(-R, R + 1), repeat=4):
        if len({v % 2 for v in q}) == 1 and sum(q) % 4 == 0:
            M = tuple(v // 4 for v in app(q))
            assert all(v % 4 == 0 for v in app(q)) and app(M) == q
    print("C. Hadamard parity bookkeeping holds on the box |M_j| <=", R)


def abw_identity():
    from itertools import combinations
    NV = 9  # a0..a3, b0..b3, w

    def var(i):
        m = [0] * NV
        m[i] = 1
        return {tuple(m): 1}

    def add(*ps):
        r = {}
        for q in ps:
            r = padd(r, q)
        return r

    def sub(p, q):
        return padd(p, q, -1)

    def mul(*ps):
        r = {tuple([0] * NV): 1}
        for q in ps:
            r = pmul(r, q)
        return r

    a = [var(i) for i in range(4)]
    b = [var(4 + i) for i in range(4)]
    om = var(8)
    pairs = list(combinations(range(4), 2))

    def F4(g, pi):
        s = add(*[pmul(x, x) for x in g])
        e2 = add(*[pmul(g[i], g[j]) for i, j in pairs])
        return pscale(add(s, pscale(e2, 6), pscale(pi, 24)), 4)

    def F8(g, pi):
        t = add(*[ppow(x, 4) for x in g])
        t = add(t, pscale(add(*[pmul(ppow(g[i], 3), g[j]) for i in range(4) for j in range(4) if i != j]), 28))
        t = add(t, pscale(add(*[pmul(ppow(g[i], 2), ppow(g[j], 2)) for i, j in pairs]), 70))
        t = add(t, pscale(add(*[mul(ppow(g[i], 2), g[j], g[k]) for i in range(4)
                                for j, k in combinations([x for x in range(4) if x != i], 2)]), 420))
        t = add(t, pscale(mul(*g), 2520))
        s2 = add(*[pmul(x, x) for x in g])
        e2 = add(*[pmul(g[i], g[j]) for i, j in pairs])
        t = add(t, pmul(pi, add(pscale(s2, 336), pscale(e2, 1120))))
        return pscale(t, 4)

    # F4, F8 are the power sums of a Hadamard quadruple (checked in the four variables h, as in Lean's quad4, quad8)
    h = [var(i) for i in range(4)]
    signs = [(1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1)]
    for k, Fk in ((4, F4), (8, F8)):
        direct = add(*[ppow(add(*[pscale(h[i], sg[i]) for i in range(4)]), k) for sg in signs])
        assert direct == Fk([pmul(x, x) for x in h], mul(*h))

    p_ = [add(a[i], b[i]) for i in range(4)]
    m_ = [sub(a[i], b[i]) for i in range(4)]
    c2 = [sub(pmul(a[i], a[i]), pmul(b[i], b[i])) for i in range(4)]
    quads = [([pmul(x, x) for x in a], mul(*a)), ([pmul(x, x) for x in b], mul(*b)), (c2, om)]
    for (i, j, k, l) in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
        quads.append(([pmul(p_[i], p_[j]), pmul(p_[k], p_[l]), pmul(m_[i], m_[j]), pmul(m_[k], m_[l])], om))
        quads.append(([pmul(p_[i], m_[j]), pmul(p_[j], m_[i]), pmul(p_[k], m_[l]), pmul(p_[l], m_[k])], om))
    S4 = add(*[F4(g, pi) for g, pi in quads])
    S8 = add(*[F8(g, pi) for g, pi in quads])
    P = sub(pmul(S4, S4), pscale(S8, 8))

    def N(v):
        return add(add(*[ppow(x, 4) for x in v]),
                   pscale(add(*[pmul(pmul(v[i], v[i]), pmul(v[j], v[j])) for i, j in pairs]), -2),
                   pscale(mul(*v), 8))

    A, B = N(a), N(b)
    C = add(add(*[pmul(x, x) for x in c2]), pscale(add(*[pmul(c2[i], c2[j]) for i, j in pairs]), -2), pscale(om, 8))
    R = add(pmul(A, A), pmul(B, B), pmul(C, C), pscale(pmul(A, B), -2), pscale(pmul(A, C), -2), pscale(pmul(B, C), -2))
    rel = sub(pmul(om, om), mul(*c2))
    assert padd(P, pscale(R, 336)) == pscale(rel, 473088)
    print("D. nine variables: (sum F4)^2 - 8 sum F8 + 336 R = 473088 (w^2 - prod(a_i^2 - b_i^2)); monomials:",
          len(P), "and", len(R))


def main():
    numeric_checks()
    polynomial_identity()
    hadamard_checks()
    abw_identity()
    print("all assertions passed")


if __name__ == "__main__":
    main()
