"""Newton polygons and the supersingular configurations (docs/CONVEX-HULLS.md §5; RANK-LADDER §5 item 3).

The Newton polygon of x^2 - a x + q at a prime l (q a power of l) is the lower convex hull of the points (0, v_l(q)),
(1, v_l(a)), (2, 0); its slopes are the l-adic valuations of the two roots. Checked, exactly:

1. Good primes. For the 14 curves E of prime conductor N in the CURVES table of voronoi_configurations.py and each of
   the 13 level primes l != N: the polygon of x^2 - a_l(E) x + l is a single segment of slope 1/2 exactly when
   l | a_l(E) (then a_l(E) = 0 when l >= 5, by Hasse), and this happens exactly when j(E) mod l is a root of the
   supersingular polynomial ss_l, i.e. when E mod l is one of the configurations at level l.
2. The curve's own level. At l = N, E has multiplicative reduction (Kodaira type I_n, n >= 1), a_N(E) = +-1 is the
   root number, and the Euler factor 1 - a_N T has degree 1: there is no quadratic Frobenius polynomial, and E mod N
   is a nodal cubic, not a supersingular curve.
3. The configurations at level p (13 levels). ss_p(j) is the radical of the resultant in lambda of the Hasse
   polynomial H_p(lambda) = sum_i C(m, i)^2 lambda^i (m = (p - 1)/2, Legendre form) and
   256(lambda^2 - lambda + 1)^3 - j lambda^2 (lambda - 1)^2. Its irreducible factors over F_p have degree 1 or 2
   (every supersingular j lies in F_{p^2}), the number of distinct roots is h (the number of classes in TernarySplit),
   the number in F_p is the number of doubled cells (isometry pairing, 1.328), j = 1728 is a root iff some class has
   w = 2 and j = 0 iff some class has w = 3 (multiplicities 3 and 2 in the resultant, 6 for every other root). For each
   root j in F_{p^2}, a curve with invariant j over F_{p^2} has trace t of Frobenius divisible by p: the polygon of
   x^2 - t x + p^2 is a single segment of slope 1 (that is 1/2 per power of p).

Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/convex_hulls/newton_polygons.py tau-track/TauTrack/TernarySplit
"""
import glob
import math
import re
import sys
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
pari.allocatemem(10 ** 9)
TS = sys.argv[1]
VARS = "abcd"
LEVELS = [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]
CURVES = {11: [[0, -1, 1, -10, -20]], 17: [[1, -1, 1, -1, -14]], 19: [[0, 1, 1, -9, -15]],
          43: [[0, 1, 1, 0, 0]], 53: [[1, -1, 1, 0, 0]], 61: [[1, 0, 0, -2, 1]], 67: [[0, 1, 1, -12, -21]],
          73: [[1, -1, 0, 4, -3]], 89: [[1, 1, 1, -1, 0], [1, 1, 0, 4, 5]], 109: [[1, -1, 0, -8, -7]],
          113: [[1, 1, 1, 3, -4]], 163: [[0, 0, 1, -2, 1]], 197: [[0, 0, 1, -5, 4]]}


def val(n, l):
    if n == 0:
        return math.inf
    v = 0
    while n % l == 0:
        n //= l
        v += 1
    return v


def newton_slopes(coeffs, l):
    """Slopes of the lower convex hull of (i, v_l(c_i)), coeffs from the constant term up (exact)."""
    pts = [(i, val(c, l)) for i, c in enumerate(coeffs) if c != 0]
    hull = []
    for q in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (q[0] - x1) >= (q[1] - y1) * (x2 - x1):  # middle point on or above the chord
                hull.pop()
            else:
                break
        hull.append(q)
    return [Fraction(y2 - y1, x2 - x1) for (x1, y1), (x2, y2) in zip(hull, hull[1:])]


def grams(p):
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TS}/Q{p}[A-Z]*.lean")))
    m = re.search(rf"def w{p} : Fin (\d+) → ℕ := !\[(.*?)\]", src)
    h, w = int(m.group(1)), [int(x) for x in m.group(2).split(",")]
    out = []
    for i in range(h):
        body = re.search(rf"def q{p}_{i}_{i} \(a b c d : ℤ\) : ℤ :=\s*\n\s*(.*)", src).group(1)
        S = [[Fraction(0)] * 4 for _ in range(4)]
        for coef, x, y in re.findall(r"\(?(-?\d+)\)? \* ([abcd]) \* ([abcd])", body):
            a, b = VARS.index(x), VARS.index(y)
            if a == b:
                S[a][a] += int(coef)
            else:
                S[a][b] += Fraction(int(coef), 2)
                S[b][a] += Fraction(int(coef), 2)
        out.append(pari.matrix(4, 4, [int(S[a][b]) for a in range(4) for b in range(4)]))
    return w, out


TRACES = pari("(R, p) -> my(T = ffinit(p, 2, 'u), g = ffgen(T, 'u), r = polrootsmod(R, [T, p]), out = vector(#r));"
              " for(k = 1, #r, my(j = subst(lift(lift(r[k])), 'u, g), E = ellinit(ellfromj(j)));"
              " out[k] = p^2 + 1 - ellcard(E)); out")

JINV = pari("(e) -> e.j")
x, lam, J = pari("x"), pari("lam"), pari("J")
ss = {}
for p in LEVELS:
    w, G = grams(p)
    h = len(w)
    m = (p - 1) // 2
    H = sum(math.comb(m, i) ** 2 * lam ** i for i in range(m + 1))
    F = 256 * (lam ** 2 - lam + 1) ** 3 - J * lam ** 2 * (lam - 1) ** 2
    R = pari.polresultant(H, F, lam) * pari.Mod(1, p)
    fac = pari.factormod(R, p)
    facs = [(fac[0][k], int(fac[1][k])) for k in range(int(pari.matsize(fac)[0]))]
    assert all(int(pari.poldegree(f)) in (1, 2) for f, e in facs), p
    roots_Fp = [int(-pari.polcoef(pari.lift(f), 0)) % p for f, e in facs if pari.poldegree(f) == 1]
    nroots = sum(int(pari.poldegree(f)) for f, e in facs)
    assert nroots == h, (p, nroots, h)
    mult = {}
    for f, e in facs:
        if pari.poldegree(f) == 1:
            mult[int(-pari.polcoef(pari.lift(f), 0)) % p] = e
        else:
            assert e == 6, (p, f, e)
    for j0, e in mult.items():
        assert e == {0: 2, 1728 % p: 3}.get(j0, 6), (p, j0, e)
    assert (1728 % p in roots_Fp) == (2 in w) == (p % 4 == 3), p
    assert (0 in roots_Fp) == (3 in w) == (p % 3 == 2), p
    # doubled cells: fixed points of the isometry pairing
    doubled = sum(1 for i in range(h) if not any(pari.qfisom(G[i], G[k]) != 0 for k in range(h) if k != i))
    assert len(roots_Fp) == doubled, (p, roots_Fp, doubled)
    ts = [int(t) for t in TRACES(pari.lift(R), p)]
    assert len(set(ts)) >= 1 and all(t % p == 0 for t in ts), (p, ts)
    ss[p] = pari.lift(pari.factorback(pari.matrix(len(facs), 2, [v for f, e in facs for v in (f, 1)])))
    print(f"p = {p:3d}: ss_p has {h} distinct roots = h, {len(roots_Fp)} in F_p = doubled cells "
          f"{sorted(roots_Fp)}; traces of Frob_(p^2) at the supersingular j: {sorted(set(ts))} (all divisible by p)")

print("Curves of prime conductor at the 13 level primes (a_l, Newton slopes; S = supersingular):")
for N in LEVELS:
    for ai in CURVES[N]:
        E = pari.ellinit(ai)
        assert int(pari.ellglobalred(E)[0]) == N
        loc = pari.elllocalred(E, N)
        kod = int(loc[1])
        assert kod >= 5  # Kodaira I_n with n = kod - 4 >= 1: multiplicative reduction
        aN = int(pari.ellap(E, N))
        assert aN in (1, -1) and aN == int(pari.ellrootno(E)), (N, ai)
        line = []
        for l in LEVELS:
            if l == N:
                line.append(f"{l}: mult. I_{kod - 4}, a = {aN:+d}")
                continue
            al = int(pari.ellap(E, l))
            sl = newton_slopes([l, -al, 1], l)
            single = len(sl) == 1
            assert single == (al % l == 0), (N, l, al, sl)
            if single:
                assert sl == [Fraction(-1, 2)]
            else:
                assert sl == [Fraction(-1), Fraction(0)]
            jE = JINV(E)
            jl = int(pari.lift(pari.Mod(pari.numerator(jE), l) / pari.Mod(pari.denominator(jE), l)))
            is_ss = int(pari.subst(ss[l], J, jl)) % l == 0
            assert is_ss == single, (N, l, jl)
            if single:
                line.append(f"{l}: a = {al} S")
        print(f"   {N} {ai}: root number {aN:+d} = a_N; supersingular at "
              + (", ".join(s for s in line if s.endswith("S")) or "none of the 13 primes"))
print("ALL NEWTON-POLYGON CHECKS PASSED")
