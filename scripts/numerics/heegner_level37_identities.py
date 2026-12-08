r"""Witness for tau-track/TauTrack/Heegner/Level37Identities.lean and Level37.lean (S79 lane D, 8 Dec 2026):
the Heegner points of discriminants -7 and -4 on X_0(37) go to P = (0, 0) and to (1, -1) = -2P on 37a1.

Notation as in the Lean files.  theta_A, ..., theta_D: the theta series of the four Gram matrices of
S52/Theta37.lean (coefficient of q^m = #{v : v^T G v = 2m}); phi = theta_C - theta_D = 2f (37a),
phi_b = theta_A - theta_B = 2f_b (37b), g = 4G = -9AA + 11AB + 3AC - BB + 3BC - 3CC,
h = phi Dg - 2 g Dphi (D = q d/dq), eta_k = eta(z)^{2k} eta(37z)^{24-2k}, T4 = E4 + 37^2 E4(37z),
U4 = E4 - 37^2 E4(37z), and x = g/phi^2, y = h/phi^4 - 1/2, so that y^2 + y = x^3 - x.

Exact part (integer q-series; Sturm's bound for Gamma_0(37), index 38):
  R1  74 eta_0 phi^4 + eta_1 (10 g phi^2 + 2h - 13 phi^4) + 2 eta_2 phi^4 = 0      (weight 20, to q^63)
  I1  T4 L1 = P1                                                                  (weight 16, to q^50)
  I2  U4 (g^2 phi^2 - phi^6) + phi_b phi Q6 = 0                                     (weight 16, to q^50)
  I3  phi_b^2 (12 g phi^2 + 2h - 43 phi^4) = phi^2 (4 g phi^2 + 2h + 5 phi^4)       (weight 12, to q^38)
  E   4h^2 = phi^2 (4 g^3 - 4 g phi^4 + phi^6)                                      (weight 16, to q^50)
Algebra (sympy, over Q(s), s^2 = -7): the certificate of heegner_algebra37 (y = -5x, x(x^2 - 25x + 4) = 0,
Phi(x) = 1296 x (x - 1) N_9(x), Bezout with x^2 - 25x + 4), the subresultant identity of `subres`, its values
at p = 0, and C(49/221, 6) != 0.

Numerical part (mpmath; assertions are inequalities): x, y at tau_Q = (-17 + sqrt(-7))/74 from the theta
series (both 0), t + 37/t at tau_Q and at e_2 = (-6 + i)/37 from eta (6 and 2), and x, y at e_2 + eps*i
(tending to 1, -1).
"""

import mpmath as mp
import numpy as np
import sympy as sp

GRAMS = {
    'A': [[2, 0, 1, 1], [0, 4, -1, -2], [1, -1, 10, 1], [1, -2, 1, 20]],
    'B': [[4, 1, -1, -1], [1, 6, -3, 2], [-1, -3, 8, 4], [-1, 2, 4, 14]],
    'C': [[2, 1, 0, 1], [1, 8, 1, 4], [0, 1, 10, -2], [1, 4, -2, 12]],
    'D': [[4, -1, -1, 0], [-1, 4, 2, 1], [-1, 2, 6, -2], [0, 1, -2, 20]],
}


def theta(G, M):
    """r(m) = #{v in Z^4 : v^T G v = 2m} for m <= M, by enumeration in a box."""
    G = np.array(G, dtype=np.int64)
    Gi = np.linalg.inv(G.astype(float))
    bound = [int(np.floor(np.sqrt(2 * M * Gi[i, i]) + 1e-9)) for i in range(4)]
    axes = [np.arange(-b, b + 1, dtype=np.int64) for b in bound]
    r = np.zeros(M + 1, dtype=np.int64)
    for v0 in axes[0]:
        V = np.stack(np.meshgrid(np.array([v0]), axes[1], axes[2], axes[3], indexing='ij'), -1)
        V = V.reshape(-1, 4)
        Q = np.einsum('ni,ij,nj->n', V, G, V) // 2
        Q = Q[Q <= M]
        r += np.bincount(Q, minlength=M + 1)[:M + 1]
    return [int(c) for c in r]


N = 64
th = {k: theta(G, N) for k, G in GRAMS.items()}
assert all(th[k][0] == 1 for k in th)


def mul(a, b):
    c = [0] * N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                c[i + j] += x * b[j]
    return c


def lin(*terms):
    return [sum(c * a[i] for c, a in terms) for i in range(N)]


def D(a):
    return [n * a[n] for n in range(N)]


def euler2(d, k):
    """prod_{n >= 1} (1 - q^{dn})^k."""
    s = [1] + [0] * (N - 1)
    for _ in range(k):
        for n in range(1, N):
            if d * n >= N:
                break
            for m in range(N - 1, d * n - 1, -1):
                s[m] -= s[m - d * n]
    return s


def shift(a, k):
    return [0] * k + a[:N - k]


def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


A, B, C, Dd = th['A'], th['B'], th['C'], th['D']
phi = lin((1, C), (-1, Dd))
phib = lin((1, A), (-1, B))
g = lin((-9, mul(A, A)), (11, mul(A, B)), (3, mul(A, C)), (-1, mul(B, B)), (3, mul(B, C)), (-3, mul(C, C)))
h = lin((1, mul(phi, D(g))), (-2, mul(g, D(phi))))
assert phi[:6] == [0, 2, -4, -6, 4, -4]                 # 2f, f = q - 2q^2 - 3q^3 + 2q^4 - 2q^5 + ...
p2 = mul(phi, phi)
p4 = mul(p2, p2)
p6 = mul(p4, p2)
p8 = mul(p4, p4)
# eta_k = q^{(2k + 37(24 - 2k))/24} prod (1 - q^n)^{2k} (1 - q^{37n})^{24 - 2k}
eta = {k: shift(mul(euler2(1, 2 * k), euler2(37, 24 - 2 * k)), 37 - 3 * k) for k in range(3)}
assert eta[0][37] == 1 and eta[1][34] == 1 and eta[2][31] == 1

# R1
r1 = lin((74, mul(eta[0], p4)), (1, mul(eta[1], lin((10, mul(g, p2)), (2, h), (-13, p4)))),
         (2, mul(eta[2], p4)))
assert all(c == 0 for c in r1[:64])
# I1, I2
E4 = [1] + [240 * sigma(3, n) for n in range(1, N)]
E4b = [1 if n == 0 else 240 * sigma(3, n // 37) if n % 37 == 0 else 0 for n in range(N)]
T4 = lin((1, E4), (1369, E4b))
U4 = lin((1, E4), (-1369, E4b))
g2, gh = mul(g, g), mul(g, h)
L1 = lin((16, mul(g2, p2)), (4, gh), (-14, mul(g, p4)), (-28, mul(h, p2)), (-14, p6))
P1 = lin((2500, mul(mul(g2, g), p2)), (1370, mul(g2, h)), (-1205, mul(g2, p4)), (-3560, mul(gh, p2)),
         (-1550, mul(g, p6)), (570, mul(h, p4)), (285, p8))
assert mul(T4, L1)[:51] == P1[:51]
Q6 = lin((342, mul(g2, g)), (-258, mul(g2, p2)), (60, gh), (-204, mul(g, p4)), (-78, mul(h, p2)),
         (129, p6))
i2 = lin((1, mul(U4, lin((1, mul(g2, p2)), (-1, p6)))), (1, mul(mul(phib, phi), Q6)))
assert all(c == 0 for c in i2[:51])
# I3
i3l = mul(mul(phib, phib), lin((12, mul(g, p2)), (2, h), (-43, p4)))
i3r = mul(p2, lin((4, mul(g, p2)), (2, h), (5, p4)))
assert i3l[:39] == i3r[:39]
# the curve
assert lin((4, mul(h, h)))[:51] == mul(p2, lin((4, mul(g2, g)), (-4, mul(g, p4)), (1, p6)))[:51]
print('exact: R1 to q^63, I1, I2 and the curve to q^50, I3 to q^38')

# ---- the algebra of heegner_algebra37 ----
x, y, e, be, f, b, s = sp.symbols('x y e beta phi b s')
hs = s ** 2 + 7


def div_hs(expr):
    q, r = sp.div(sp.Poly(sp.expand(expr), s), sp.Poly(hs, s))
    assert sp.expand(r.as_expr()) == 0
    return sp.factor(q.as_expr())


G_, H_, PB, BB = x * f ** 2, (2 * y + 1) / 2 * f ** 4, be * f, e * f ** 2
AA, a_ = (2 * s - 3) ** 4 * BB, (3 - 2 * s) * b
hc = 4 * H_ ** 2 - f ** 2 * (4 * G_ ** 3 - 4 * G_ * f ** 4 + f ** 6)
hr = 74 * b ** 12 * f ** 4 + a_ * b ** 11 * (10 * G_ * f ** 2 + 2 * H_ - 13 * f ** 4) + 2 * a_ ** 2 * b ** 10 * f ** 4
print('R1 at tau_Q:', div_hs(f ** 4 * b ** 12 * (y + 5 * x) - (3 + 2 * s) / 74 * hr), '* (s^2 + 7)')
sub = {y: -5 * x}
print('curve at y = -5x:', sp.factor(sp.expand((hc / 4 / f ** 8).subs(sub))))
ell = sp.expand((4 * x ** 2 + x * y - 3 * x - 7 * y - 7).subs(sub))
P7 = sp.expand((1250 * x ** 3 + 685 * x ** 2 * y - 260 * x ** 2 - 1780 * x * y - 1665 * x + 285 * y
                + 285).subs(sub))
P6 = sp.expand((-684 * x ** 3 + 516 * x ** 2 - 120 * x * y + 348 * x + 156 * y - 180).subs(sub))
K, Kp = 722 + 456 * s, -2016 + 456 * s
assert sp.expand((2 * s - 3) ** 4 + 1369 - K - 16 * (s ** 2 - 6 * s + sp.Rational(13, 2)) * hs) == 0
print('1008 K^2 + 361 K\'^2 =', div_hs(1008 * K ** 2 + 361 * Kp ** 2), '* (s^2 + 7)')
Phi = sp.expand(1008 * (x ** 2 - 1) ** 2 * (x - 21) * P7 ** 2 + 361 * ell ** 2 * P6 ** 2 * (3 - 3 * x))
print('Phi(x) =', sp.factor(Phi))
al, bt, gg = sp.gcdex(sp.Poly(Phi, x), sp.Poly(x ** 2 - 25 * x + 4, x))
assert gg.as_expr() == 1
# ---- the subresultant ----
sg, T, p = sp.symbols('sigma T p')
yy = 6 - 5 * x - sg
Cx = sp.expand(x ** 3 - 25 * x ** 2 + (64 - 10 * sg) * x - sg ** 2 + 13 * sg - 42)
assert sp.expand(Cx + (yy ** 2 + yy - x ** 3 + x)) == 0
Lh = sp.expand(2 * T * (4 * x ** 2 + x * yy - 3 * x - 7 * yy - 7)
               - p * (1250 * x ** 3 + 685 * x ** 2 * yy - 260 * x ** 2 - 1780 * x * yy - 1665 * x + 285 * yy + 285))
res = sp.subresultants(sp.Poly(Cx, x), sp.Poly(Lh, x))
S1 = [sp.Poly(r.as_expr(), x) for r in res if sp.Poly(r.as_expr(), x).degree() == 1][0]
s11, s10 = S1.coeff_monomial(x), S1.coeff_monomial(1)
s11p0, s10p0 = sp.factor(s11.subs(p, 0)), sp.factor(s10.subs(p, 0))
print('subresultant at p = 0:', s11p0, '*x +', s10p0)
for sv, xv in [(6, sp.Rational(49, 221)), (2, 1)]:
    assert sp.simplify(-s10p0.subs(sg, sv) / s11p0.subs(sg, sv) - xv) == 0
assert Cx.subs({x: sp.Rational(49, 221), sg: 6}) != 0
print('C(49/221, 6) =', Cx.subs({x: sp.Rational(49, 221), sg: 6}))

# ---- numerics ----
mp.mp.dps = 60
M = 480
thN = {k: theta(G, M) for k, G in GRAMS.items()}


def values(t):
    qq = mp.exp(2j * mp.pi * t)
    pw = [qq ** m for m in range(M + 1)]
    val = {k: mp.fsum(c * pw[m] for m, c in enumerate(r)) for k, r in thN.items()}
    der = {k: mp.fsum(m * c * pw[m] for m, c in enumerate(r)) for k, r in thN.items()}
    a, bb, c, d = (val[k] for k in 'ABCD')
    da, db, dc, dd = (der[k] for k in 'ABCD')
    ph, dph = c - d, dc - dd
    gv = -9 * a * a + 11 * a * bb + 3 * a * c - bb * bb + 3 * bb * c - 3 * c * c
    dg = (-18 * a * da + 11 * (da * bb + a * db) + 3 * (da * c + a * dc) - 2 * bb * db
          + 3 * (db * c + bb * dc) - 6 * c * dc)
    hv = ph * dg - 2 * gv * dph
    return ph, gv / ph ** 2, hv / ph ** 4 - mp.mpf(1) / 2


def eta(t):
    return mp.exp(2j * mp.pi * t / 24) * mp.qp(mp.exp(2j * mp.pi * t))


def sig(t):
    tt = (eta(t) / eta(37 * t)) ** 2
    return tt, tt + 37 / tt


s7 = mp.sqrt(7) * 1j
tQ = (-17 + s7) / 74
ph, X, Y = values(tQ)
tt, sv = sig(tQ)
print('tau_Q: phi =', mp.nstr(ph, 12), ' x =', mp.nstr(X, 5), ' y =', mp.nstr(Y, 5), ' t =', mp.nstr(tt, 15),
      ' sigma =', mp.nstr(sv, 15))
assert abs(ph) > 0.1 and abs(X) < mp.mpf('1e-25') and abs(Y) < mp.mpf('1e-25')
assert abs(tt - (3 - 2 * s7)) < mp.mpf('1e-25') and abs(sv - 6) < mp.mpf('1e-25')
e2 = mp.mpc(-6, 1) / 37
tt, sv = sig(e2)
assert abs(tt - (1 - 6j)) < mp.mpf('1e-25') and abs(sv - 2) < mp.mpf('1e-25')
ph0, _, _ = values(e2)
assert abs(ph0) < mp.mpf('1e-25')
for eps in ['1e-6', '1e-9']:
    ph, X, Y = values(e2 + 1j * mp.mpf(eps))
    print('e_2 + %s i: x - 1 = %s, y + 1 = %s' % (eps, mp.nstr(X - 1, 5), mp.nstr(Y + 1, 5)))
    assert abs(X - 1) < 1e4 * mp.mpf(eps) and abs(Y + 1) < 1e4 * mp.mpf(eps)
print('all assertions passed')
