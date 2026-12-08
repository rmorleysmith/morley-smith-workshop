"""S79 K3, lane A: a 2-descent for E^(-7), the twist of 11a1 by -7, in exact arithmetic.

E^(-7): y^2 = f(x) = x^3 + 28x^2 - 7840x + 433552 (S48 twistModel(-7)), disc f = -2^8 7^6 11^5, conductor 539.

A. The field. f(T) = 0 for T = 98 beta - 56 beta^2, where m(beta) = beta^3 - 2 beta^2 + 2 = 0: the cubic field of
   discriminant -44 of S52 Cubic44 (class number 1, unit rank 1, 2 = (beta)^3). Conversely
   beta = -T^2/5929 - T/1694 + 192/121. Primes: 7 = p7 q7 (degrees 1, 2; beta = 5 mod p7),
   11 = p11^2 q11 (beta = 5 mod p11, beta = 3 mod q11).
B. Counting. S = {2, 7, 11} has 1 + 2 + 2 = 5 primes above it, so #A(S,2) = 2^(1+1) * 2^5 = 128. The norm image
   contains -1, 2, 11, -14 (the norms of -1, 2 - beta, 3 - beta, -2 - beta), independent modulo squares, so the
   classes of square norm form H of order 128/16 = 8. H = <c0, eta, kappa> with c0 = [21 - T] (the point
   G = (21, 539)), eta = 1 - beta (a unit of norm 1), kappa = (3 - beta)(3 - beta^2) (norm 11^2).
C. The local images. For p = 7 and 11, #E(Q_p)/2E(Q_p) = #E(Q_p)[2] = 2 (f has one root in Q_p), and the image is
   found from sampled p-adic points. The real place gives no condition (every class of positive norm is positive at
   the real place). At 2, the classes eta and kappa are excluded by the descents mod 4 below.
D. The exclusions, as integer descents in the coordinates s = (u + v beta + w beta^2)/d of c s^2 = A0 + A1 beta +
   A2 beta^2:
     point system  x - T = c s^2:  A1 = -98 d^2, A2 = 56 d^2;
     one system    1 = c s^2:      A1 = 0, A2 = 0, A0 = d^2.
   eta, kappa: both systems force u, v, w, d even modulo 4. eta kappa: the one system is excluded modulo 4, the
   point system modulo 7 (A1 = A2 = 0 mod 7 forces u = v = w = 0 mod 7, then 7 | d).
E. Result: Sel_2(E^(-7)/Q) = {1, c0}, so rank E^(-7)(Q) <= 1; with S48's point of infinite order, rank = 1.

Integers and rationals only.
"""
from fractions import Fraction as Fr
from itertools import product

# ---------------------------------------------------------------- the field Q(beta), m = X^3 - 2X^2 + 2
M = [2, 0, -2, 1]  # m, constant term first


def red(p):
    """Reduce a polynomial in beta (list, constant first) modulo m."""
    p = list(p) + [0] * max(0, 3 - len(p))
    for i in range(len(p) - 1, 2, -1):
        c = p[i]
        if c:
            p[i] = 0
            p[i - 1] += 2 * c
            p[i - 3] -= 2 * c
    return p[:3]


def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return red(r)


def add(a, b):
    return [x + y for x, y in zip(red(a), red(b))]


def scal(c, a):
    return [c * x for x in red(a)]


def pw(a, n):
    r = [1, 0, 0]
    for _ in range(n):
        r = mul(r, a)
    return r


def norm(a):
    """N(a) = det of multiplication by a in the basis 1, beta, beta^2."""
    cols = [mul(a, [1, 0, 0]), mul(a, [0, 1, 0]), mul(a, [0, 0, 1])]
    m_ = [[cols[j][i] for j in range(3)] for i in range(3)]
    return (m_[0][0] * (m_[1][1] * m_[2][2] - m_[1][2] * m_[2][1])
            - m_[0][1] * (m_[1][0] * m_[2][2] - m_[1][2] * m_[2][0])
            + m_[0][2] * (m_[1][0] * m_[2][1] - m_[1][1] * m_[2][0]))


def f(x):
    return x ** 3 + 28 * x ** 2 - 7840 * x + 433552


def vp(n, p):
    if n == 0:
        return 10 ** 9
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


beta = [0, 1, 0]
T = [0, 98, -56]
fT = add(add(add(pw(T, 3), scal(28, pw(T, 2))), scal(-7840, T)), [433552, 0, 0])
assert fT == [0, 0, 0], "f(T) = 0"
qT = add(add(scal(Fr(-1, 5929), pw(T, 2)), scal(Fr(-1, 1694), T)), [Fr(192, 121), 0, 0])
assert qT == [0, 1, 0], "beta = -T^2/5929 - T/1694 + 192/121"
b_, c_, d_ = 28, -7840, 433552
discf = b_ ** 2 * c_ ** 2 - 4 * c_ ** 3 - 4 * b_ ** 3 * d_ - 27 * d_ ** 2 + 18 * b_ * c_ * d_
assert discf == -(2 ** 8) * 7 ** 6 * 11 ** 5, "disc f"
assert f(21) == 539 ** 2 and f(36) == 484 ** 2, "the points (21, 539) and (36, 484)"
assert all(f(x) % 3 for x in range(3)), "f has no root mod 3, so is irreducible"

# norms of a - beta are m(a); each of the linear elements used divides 154 in Z[beta]
mpoly = lambda a: a ** 3 - 2 * a ** 2 + 2
for a in range(-3, 6):
    assert norm([a, -1, 0]) == mpoly(a)
assert norm(beta) == -2
used = {0: [0, 1, 0], 1: [1, -1, 0], 2: [2, -1, 0], 3: [3, -1, 0], -2: [-2, -1, 0], 5: [5, -1, 0]}
cof = {}
for a, el in used.items():
    # cofactor g with el * g = 154: g = 154 * adj(el) / N(el), adj from (m(X) - m(a)) / (X - a)
    n = norm(el)
    assert 154 % n == 0 or n % 154 == 0 or (154 * 154) % n == 0
    # solve el * g = 154 by the 3x3 linear system
    cols = [mul(el, [1, 0, 0]), mul(el, [0, 1, 0]), mul(el, [0, 0, 1])]
    A = [[Fr(cols[j][i]) for j in range(3)] + [Fr(154 if i == 0 else 0)] for i in range(3)]
    for c in range(3):
        piv = next(r for r in range(c, 3) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(3):
            if r != c:
                A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[c])]
    g = [A[i][3] for i in range(3)]
    assert all(x.denominator == 1 for x in g), (a, g)
    assert mul(el, [int(x) for x in g]) == [154, 0, 0]
    cof[a] = [int(x) for x in g]
print("cofactors g with (a - beta) g = 154 (beta for a = 0):", cof)

# primes above 2, 7, 11 (Kummer-Dedekind; Z[beta] is the ring of integers, index 1 since disc m = -44 = d_K)
roots = {p: [r for r in range(p) if mpoly(r) % p == 0] for p in (2, 7, 11)}
assert roots == {2: [0], 7: [5], 11: [3, 5]}
assert all((r * r + 3 * r + 1) % 7 for r in range(7)), "m = (X - 5)(X^2 + 3X + 1) mod 7, quadratic irreducible"
assert all((c1 - c2) % 7 == 0 for c1, c2 in zip([2, 0, -2, 1], [-5 * 1, 1 - 15, 3 - 5, 1]))
assert all((c1 - c2) % 11 == 0 for c1, c2 in zip([2, 0, -2, 1], [-75, 25 + 30, -13, 1])), "(X-5)^2 (X-3)"
print("primes above S: 1 (2 = (beta)^3) + 2 (7) + 2 (11) = 5, so #A(S,2) = 4 * 2^5 = 128")
# the norm image: -1, 2, 11, -14 are independent modulo squares (sign, v2, v7, v11)
vec = lambda n: (int(n < 0), vp(abs(n), 2) % 2, vp(abs(n), 7) % 2, vp(abs(n), 11) % 2)
span = {(0, 0, 0, 0)}
for n in (-1, norm([2, -1, 0]), norm([3, -1, 0]), norm([-2, -1, 0])):
    span |= {tuple((a + b) % 2 for a, b in zip(x, vec(n))) for x in span}
assert (norm([2, -1, 0]), norm([3, -1, 0]), norm([-2, -1, 0])) == (2, 11, -14) and len(span) == 16
print("norm image has order 16, so H = A(S,2) with square norm has order 128 / 16 = 8")

# ---------------------------------------------------------------- representatives and identities
eta = [1, -1, 0]
kappa = mul([3, -1, 0], [3, 0, -1])
lam = mul(mul(mul(beta, [3, -1, 0]), [-2, -1, 0]), [5, -1, 0])
etakappa = mul(eta, kappa)
assert norm(eta) == 1 and norm(kappa) == 121 and norm(lam) == 154 ** 2
assert mul(eta, lam) == mul(kappa, pw([2, -1, -1], 2)), "eta lambda = kappa (2 - beta - beta^2)^2"
assert lam == mul(etakappa, pw([2, 1, 0], 2)), "lambda = eta kappa (beta + 2)^2"
assert norm([3, 0, -1]) == 11
c0 = add([21, 0, 0], scal(-1, T))  # 21 - T
assert norm(c0) == 539 ** 2
print("eta =", eta, " kappa =", kappa, " eta*kappa =", etakappa, " lambda =", lam)

# ---------------------------------------------------------------- the forms and the certificates
def forms(c):
    """A0, A1, A2 as functions of (u, v, w): c (u + v beta + w beta^2)^2."""
    def F(u, v, w):
        return mul(c, pw([u, v, w], 2))
    return F


def bad_mod(c, k, system, p=2):
    """Residues mod p^k of (u, v, w, d), not all divisible by p, solving the system mod p^k."""
    Mk = p ** k
    F = forms(c)
    bad = 0
    for u, v, w, d in product(range(Mk), repeat=4):
        A0, A1, A2 = F(u, v, w)
        if system == "point":
            ok = (A1 + 98 * d * d) % Mk == 0 and (A2 - 56 * d * d) % Mk == 0
        else:
            ok = A1 % Mk == 0 and A2 % Mk == 0 and (A0 - d * d) % Mk == 0
        if ok and not all(t % p == 0 for t in (u, v, w, d)):
            bad += 1
    return bad


for name, c in (("eta", eta), ("kappa", kappa), ("eta*kappa", etakappa)):
    F = forms(c)
    print(name, "forms at (1,0,0),(0,1,0),(0,0,1):", F(1, 0, 0), F(0, 1, 0), F(0, 0, 1))
for name, c, sysm in (("eta", eta, "point"), ("eta", eta, "one"), ("kappa", kappa, "point"),
                      ("kappa", kappa, "one"), ("eta*kappa", etakappa, "one")):
    b = bad_mod(c, 2, sysm)
    assert b == 0, (name, sysm, b)
    print(f"{name:10s} {sysm:5s} system: mod 4 forces u, v, w, d even")
assert bad_mod(etakappa, 2, "point") > 0, "eta kappa is not excluded at 2"
F = forms(etakappa)
bad7 = [(u, v, w) for u, v, w in product(range(7), repeat=3)
        if F(u, v, w)[1] % 7 == 0 and F(u, v, w)[2] % 7 == 0 and (u, v, w) != (0, 0, 0)]
assert bad7 == [], "A1 = A2 = 0 mod 7 forces u = v = w = 0 mod 7"
print("eta*kappa  point system: mod 7, A1 = A2 = 0 forces u = v = w = 0; then 49 A2' = 56 d^2 gives 7 | d")

# ---------------------------------------------------------------- local symbols at 7 and 11
def hensel_root(p, r0, K):
    r = r0
    for _ in range(K):
        r = (r - mpoly(r) * pow(3 * r * r - 4 * r, -1, p ** K)) % p ** K
    assert mpoly(r) % p ** K == 0
    return r


def vp(n, p):
    if n == 0:
        return 10 ** 9
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def modp(x, Mk):
    x = Fr(x)
    return x.numerator * pow(x.denominator, -1, Mk) % Mk


def legendre(a, p):
    return 1 if pow(a % p, (p - 1) // 2, p) == 1 else -1


K = 12
P7, P11 = 7 ** K, 11 ** K
b7 = hensel_root(7, 5, K)
b11 = hensel_root(11, 3, K)
# quadratic cofactors m = (X - b) (X^2 + s X + t) mod p^K
def quad(b, Mk):
    s = (b - 2) % Mk
    t = (b * b - 2 * b) % Mk
    return s, t


s7, t7 = quad(b7, P7)
s11, t11 = quad(b11, P11)
assert (t7 * -b7 - 2) % P7 == 0 and (t11 * -b11 - 2) % P11 == 0
# 11: shift Y = X - 5 in the quadratic factor: Y^2 + s' Y + t'
s11p = (s11 + 10) % P11
t11p = (25 + 5 * s11 + t11) % P11
assert s11p % 11 == 0 and vp(t11p, 11) == 1, "Eisenstein at p11"


def ev_lin(el, b, Mk):
    return sum(modp(c, Mk) * pow(b, i, Mk) for i, c in enumerate(el)) % Mk


def red_quad(el, s, t, Mk):
    """el(X) modulo X^2 + s X + t, as (a, b) with el = a + b X."""
    c = [modp(x, Mk) for x in el] + [0]
    # X^2 = -s X - t
    a0, a1, a2 = c[0], c[1], c[2]
    return (a0 - a2 * t) % Mk, (a1 - a2 * s) % Mk


def sym_deg1(el, b, p, Mk):
    x = ev_lin(el, b, Mk)
    v = vp(x, p)
    assert v < K - 2
    return (v % 2, legendre(x // p ** v, p))


def sym_p7_quad(el):
    a, bb = red_quad(el, s7, t7, P7)
    v = min(vp(a, 7), vp(bb, 7))
    a, bb = a // 7 ** v, bb // 7 ** v
    # unit residue in F_49 = F_7[X]/(X^2 + s7 X + t7); square iff u^24 = 1
    s, t = s7 % 7, t7 % 7
    def m2(x, y):
        (x0, x1), (y0, y1) = x, y
        z0, z1, z2 = x0 * y0, x0 * y1 + x1 * y0, x1 * y1
        return ((z0 - z2 * t) % 7, (z1 - z2 * s) % 7)
    r, e = (1, 0), (a % 7, bb % 7)
    for _ in range(24):
        r = m2(r, e)
    return (v % 2, 1 if r == (1, 0) else -1)


def sym_p11_ram(el):
    a, bb = red_quad(el, s11, t11, P11)
    A, B = (a + 5 * bb) % P11, bb  # el = A + B Y, Y = X - 5 the uniformiser
    w = (-(t11p // 11)) % 11      # pi^2 / 11 = -t'/11 mod pi
    vA, vB = vp(A, 11), vp(B, 11)
    if 2 * vA < 2 * vB + 1:
        k, u0, par = vA, A // 11 ** vA, 0
    else:
        k, u0, par = vB, B // 11 ** vB, 1
    res = u0 * pow(w, -k, 11) % 11
    return (par, legendre(res, 11))


def symbols(el):
    return {"p7": sym_deg1(el, b7, 7, P7), "q7": sym_p7_quad(el),
            "p11": sym_p11_ram(el), "q11": sym_deg1(el, b11, 11, P11)}


reps = {"c0": c0, "eta": eta, "kappa": kappa, "eta*kappa": etakappa}
for name, el in reps.items():
    print(f"local symbols of {name:10s}", symbols(el))


def is_sq_padic(n, p):
    n = Fr(n)
    v = vp(n.numerator, p) - vp(n.denominator, p)
    if v % 2:
        return False
    u = n.numerator // p ** vp(n.numerator, p) * pow(n.denominator // p ** vp(n.denominator, p), -1, p)
    return legendre(u, p) == 1


def local_image(p):
    seen = {}
    cands = [Fr(a) for a in range(-400, 400)] + [Fr(a, p ** 2) for a in range(-400, 400) if a % p]
    for x in cands:
        fx = f(x)
        if fx != 0 and is_sq_padic(fx, p):
            D = x.denominator  # a square, so x - T and D (x - T) have the same class
            el = [x.numerator, -98 * D, 56 * D]
            sy = symbols(el)
            key = (sy["p7"], sy["q7"]) if p == 7 else (sy["p11"], sy["q11"])
            seen.setdefault(key, x)
    return seen


def key_at(p, el):
    sy = symbols(el)
    return (sy["p7"], sy["q7"]) if p == 7 else (sy["p11"], sy["q11"])


def mulkey(k1, k2):
    return tuple((a[0] ^ b[0], a[1] * b[1]) for a, b in zip(k1, k2))


one = ((0, 1), (0, 1))
for p in (7, 11):
    img = local_image(p)
    assert len(img) == 2 and one in img, (p, img)
    print(f"image of E(Q_{p}) (order 2):", img)
    inside = []
    for bits in product((0, 1), repeat=3):
        k = one
        name = []
        for bit, (nm, el) in zip(bits, (("c0", c0), ("eta", eta), ("kappa", kappa))):
            if bit:
                k = mulkey(k, key_at(p, el))
                name.append(nm)
        if k in img:
            inside.append("*".join(name) or "1")
    print(f"  classes of H locally in the image at {p}:", inside)
    if p == 7:
        assert sorted(inside) == sorted(["1", "c0", "kappa", "c0*kappa"])
    else:
        assert sorted(inside) == sorted(["1", "c0", "eta", "c0*eta"])

# the symbols separate H: c0, eta, kappa are independent modulo squares
vecs = {}
for bits in product((0, 1), repeat=3):
    k = (((0, 1),) * 4)
    for bit, el in zip(bits, (c0, eta, kappa)):
        if bit:
            sy = symbols(el)
            k = tuple((a[0] ^ b[0], a[1] * b[1]) for a, b in zip(k, (sy["p7"], sy["q7"], sy["p11"], sy["q11"])))
    vecs[bits] = k
assert len(set(vecs.values())) == 8, "c0, eta, kappa are independent modulo squares"
# at 2 the descents exclude eta and kappa; at 7 eta and eta*kappa are excluded; at 11 kappa and eta*kappa.
print("Sel_2 = {1, c0}: eta (2, 7), kappa (2, 11), eta*kappa (7, 11) and their products with c0 are excluded")
print("expected bound: #H = 8, #Sel_2 = 2, rank E^(-7)(Q) <= 1")
