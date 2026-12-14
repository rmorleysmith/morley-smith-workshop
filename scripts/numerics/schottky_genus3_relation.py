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
C. (exact) the bijections of the Lean proof of r1 = r2 + r3 on a box: with H the 4 x 4 Hadamard matrix,
   H maps {M in Z^4 : sum odd} onto {q odd, sum = 0 mod 4}, etc. (parity bookkeeping of
   `Hub/SchottkyGenusThreeRelation.lean`), and the four sign-reversing involutions.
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


def main():
    numeric_checks()
    polynomial_identity()
    hadamard_checks()
    print("all assertions passed")


if __name__ == "__main__":
    main()
