"""Levels 53 and 61: the newforms of 53a1 and 61a1 from theta series, and the Lean tables.

For N = 53 and N = 61 this reads the lattices `g 1 j = I_1⁻¹ I_j` (j = 0, …, 4) of
`tau-track/TauTrack/GrossZagier/PrimeLevelDuality/Level{N}.lean`, and

1. computes their theta series θ_j = Σ r_j(2m) q^m and checks that f = (θ_1 − θ_2)/2 has
   a_p(f) = p − #E(F_p)_aff for the primes p ≤ NCHECK (p = N included: a_N = −1), for
     E = 53a1 : y² + xy + y = x³ − x²          (N = 53),
     E = 61a1 : y² + xy = x³ − 2x + 1           (N = 61);
2. solves q dx/dq = f·(2y + a₁x + a₃) on the curve for x = q⁻²(1 + …) in exact rationals, and
   finds G = 4xf² as an integral combination `cG` of the products θ_iθ_j by exact linear
   algebra (the products span a 12-dimensional part of M₄(Γ₀(N)); G lies in it);
3. with F = (θ_1 − θ_2)² = 4f², φ = θ_1 − θ_2, h = F·θG − G·θF and
   I = 4G³ + b₂G²F + 2b₄GF² + b₆F³, checks the weight-20 identity 4h² = φ²·F·I for the
   coefficients q⁰, …, q^NCHECK in exact integers;
4. computes the Kronecker data of the identity (the evaluation of S = 4h² − φ²·F·I at B = 2^W is
   divisible by B^(M+1), and its l¹ bound is below B), the kernel checks of
   `BSDLadder/X0FiftyThree.lean` and `BSDLadder/X0SixtyOne.lean`;
5. writes `BSDLadder/Theta53.lean`, `BSDLadder/Theta61.lean` (tables to the Sturm bound of
   weight 20, packed histograms).

Sturm's bound for weight 20 on Γ₀(N) is ⌊20(N + 1)/12⌋: 90 for N = 53 and 103 for N = 61.

Run from the repository root:
  ~/Math/.venv/bin/python scripts/numerics/level53_61_lean.py [NCHECK] [--no-write]
"""
import itertools
import math
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

from sympy import Matrix, ilcm

ROOT = Path(__file__).resolve().parents[2] / "tau-track" / "TauTrack"
ARGS = [a for a in sys.argv[1:] if not a.startswith("--")]
NCHECK = int(ARGS[0]) if ARGS else 300
WRITE = "--no-write" not in sys.argv
HB = 16         # histogram base 2^16
ROW = 1         # the lattices I_1⁻¹ I_j
I1, I2 = 1, 2   # φ = θ_1 − θ_2

LEVELS = {
    53: dict(curve=(1, -1, 1, 0, 0), name="53a1", eq="y² + xy + y = x³ − x²",
             cG=[(0, 0, -8), (0, 1, 2), (0, 2, 2), (0, 3, -2), (0, 4, 8), (1, 1, -1), (1, 2, -2),
                 (1, 3, -1), (1, 4, 1), (2, 2, -1), (2, 3, -1), (2, 4, 1), (3, 4, 6)]),
    61: dict(curve=(1, 0, 0, -2, 1), name="61a1", eq="y² + xy = x³ − 2x + 1",
             cG=[(0, 0, 1), (0, 1, -1), (0, 2, -1), (0, 4, 2), (1, 2, -1), (1, 3, -3), (1, 4, 3),
                 (2, 3, -3), (2, 4, 3), (3, 3, -3), (3, 4, 6), (4, 4, 1)]),
}
cF = [(I1, I1, 1), (I1, I2, -2), (I2, I2, 1)]
SUP = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")


def mat(s):
    return [[int(v) for v in row.split(",")] for row in s.split(";")]


def box(A, n, NN):
    bs = []
    for i in range(4):
        b = 0
        while not 2 * n * A[i][i] < NN * (b + 1) ** 2:
            b += 1
        bs.append(b)
    return bs


def theta(G, bs, n):
    r = [0] * (n + 1)
    g = G
    for a in range(-bs[0], bs[0] + 1):
        for b in range(-bs[1], bs[1] + 1):
            qab = g[0][0]*a*a + g[1][1]*b*b + 2*g[0][1]*a*b
            for c in range(-bs[2], bs[2] + 1):
                qabc = qab + g[2][2]*c*c + 2*g[0][2]*a*c + 2*g[1][2]*b*c
                lin = 2*(g[0][3]*a + g[1][3]*b + g[2][3]*c)
                for d in range(-bs[3], bs[3] + 1):
                    q = qabc + g[3][3]*d*d + lin*d
                    assert q >= 0 and q % 2 == 0
                    if q <= 2 * n:
                        r[q // 2] += 1
    return r


def mul(a, b, n):
    c = [0] * (n + 1)
    for i, x in enumerate(a[:n + 1]):
        if x:
            for j in range(n + 1 - i):
                c[i + j] += x * b[j]
    return c


def lin(n, *terms):
    c = [0] * (n + 1)
    for coef, a in terms:
        for i in range(n + 1):
            c[i] += coef * a[i]
    return c


def D(a):
    return [n * x for n, x in enumerate(a)]


def pair(l, TH, n):
    c = [0] * (n + 1)
    for i, j, co in l:
        p = mul(TH[i], TH[j], n)
        for k in range(n + 1):
            c[k] += co * p[k]
    return c


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def wrap(items, indent=4, width=100):
    lines, cur = [], " " * indent
    for idx, it in enumerate(items):
        tok = it + ("," if idx < len(items) - 1 else "")
        if len(cur) + len(tok) + 1 > width and cur.strip():
            lines.append(cur.rstrip())
            cur = " " * indent
        cur += tok + " "
    lines.append(cur.rstrip())
    return "\n".join(lines)


def qexpr(G):
    def t(c, mon):
        return ("(%d)" % c if c < 0 else "%d" % c) + mon
    return " + ".join([t(G[0][0], " * a * a"), t(G[1][1], " * b * b"), t(G[2][2], " * c * c"),
                       t(G[3][3], " * d * d"), t(2*G[0][1], " * a * b"), t(2*G[0][2], " * a * c"),
                       t(2*G[0][3], " * a * d"), t(2*G[1][2], " * b * c"), t(2*G[1][3], " * b * d"),
                       t(2*G[2][3], " * c * d")])


def integral_solution(prods, target, pairs, K):
    """An integral solution of Σ d_ij θ_iθ_j = target (coefficients q⁰..q^K), of small l¹ norm."""
    Mx = Matrix([[prods[pr][k] for pr in pairs] for k in range(K + 1)])
    rhs = Matrix([target[k] for k in range(K + 1)])
    ker = []
    for v in Mx.nullspace():
        den = ilcm(*[x.q for x in v])
        ker.append([int(x * den) for x in v])

    def minors_gcd(Bm):
        g = 0
        for cols in itertools.combinations(range(len(Bm[0])), len(Bm)):
            g = math.gcd(g, int(Matrix([[Bm[r][c] for c in cols] for r in range(len(Bm))]).det()))
        return g

    while True:   # saturate the kernel lattice
        g = minors_gcd(ker)
        if g == 1:
            break
        p = min(q for q in range(2, g + 1) if g % q == 0)
        for co in itertools.product(range(p), repeat=len(ker)):
            v = [sum(c * ker[r][k] for r, c in enumerate(co)) for k in range(len(pairs))]
            if any(co) and all(x % p == 0 for x in v):
                ker[max(r for r, c in enumerate(co) if c)] = [x // p for x in v]
                break
    part = Mx.gauss_jordan_solve(rhs)[0]
    part = part.subs({s: 0 for s in part.free_symbols})
    den = ilcm(*[x.q for x in part])
    p0 = [int(x * den) for x in part]
    best = None
    for co in itertools.product(range(den), repeat=len(ker)):
        v = [p0[k] + sum(c * ker[r][k] for r, c in enumerate(co)) for k in range(len(pairs))]
        if all(x % den == 0 for x in v):
            best = [x // den for x in v]
            break
    assert best is not None, "no integral solution"
    improved = True
    while improved:
        improved = False
        for co in itertools.product(range(-4, 5), repeat=len(ker)):
            v = [best[k] + sum(c * ker[r][k] for r, c in enumerate(co)) for k in range(len(pairs))]
            if sum(map(abs, v)) < sum(map(abs, best)):
                best, improved = v, True
    return len(pairs) - len(ker), [(pairs[k][0], pairs[k][1], best[k])
                                   for k in range(len(pairs)) if best[k]]


def run(NN):
    cfg = LEVELS[NN]
    a1, a2, a3, a4, a6 = cfg["curve"]
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    c4 = 2 * b4
    N = 20 * (NN + 1) // 12          # Sturm bound of M_20(Γ₀(NN))
    src = (ROOT / "GrossZagier" / "PrimeLevelDuality" / f"Level{NN}.lean").read_text()
    LAT = {}
    for m in re.finditer(
            r"def g_%d_(\d) : EvenQuatGram %d where\s+G := !!\[(.*?)\]\s+A := !!\[(.*?)\]"
            % (ROW, NN), src, re.S):
        LAT[int(m.group(1))] = (mat(m.group(2)), mat(m.group(3)))
    assert sorted(LAT) == [0, 1, 2, 3, 4]
    cG = cfg["cG"]

    # 1. theta series and the newform
    BIG = {k: theta(LAT[k][0], box(LAT[k][1], NCHECK, NN), NCHECK) for k in range(5)}
    phi = [a - b for a, b in zip(BIG[I1], BIG[I2])]
    assert all(v % 2 == 0 for v in phi)
    an = [v // 2 for v in phi]
    assert an[1] == 1

    def affine_count(p):
        return sum(1 for x in range(p) for y in range(p)
                   if (y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % p == 0)

    CARD = {}
    for p in range(2, NCHECK + 1):
        if is_prime(p):
            CARD[p] = affine_count(p)
            assert an[p] == p - CARD[p], p
    assert an[NN] == -1 and CARD[NN] == NN + 1
    disc = (-b2 * b2 * ((b2 * b6 - b4 * b4) // 4) - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6)
    assert (b2 * b6 - b4 * b4) % 4 == 0 and disc == -NN
    print("level %d: f = (θ_1 − θ_2)/2 = %s…; a_p = p − #E(F_p)_aff for all primes p ≤ %d; Δ = %d"
          % (NN, an[:12], NCHECK, disc))
    for p in [q for q in range(2, NCHECK) if is_prime(q)]:
        for m in range(1, NCHECK // p + 1):
            e = 0 if p == NN else p
            assert an[p * m] == an[p] * an[m] - (e * an[m // p] if m % p == 0 else 0), (p, m)
    # the Hecke checks of `Newform{N}.lean`: Sturm for weight 2
    S = 2 * (NN + 1) // 12 + 1
    for p in [q for q in range(2, S) if is_prime(q)]:
        for i in range(S):
            assert an[p * i] + (p * an[i // p] if i % p == 0 else 0) == an[p] * an[i]

    # 2. the parametrization: x = A/q², 2y + a₁x + a₃ = B/q³
    M = NCHECK - 1
    h = [Fr(v) for v in an[1:]]
    A, B = [Fr(1)], [Fr(-2)]
    for n in range(1, M + 1):
        A0, B0 = A + [Fr(0)], B + [Fr(0)]
        A2 = mul(A0, A0, n)
        A3 = mul(A2, A0, n)
        B2 = mul(B0, B0, n)
        rest = (B2[n] - 4 * A3[n] - (b2 * A2[n - 2] if n >= 2 else 0)
                - (c4 * A0[n - 4] if n >= 4 else 0) - (b6 if n == 6 else 0))
        s = sum(h[k] * B0[n - k] for k in range(1, n + 1))
        a_n = (rest / 4 + s) / (n + 1)
        A.append(a_n)
        B.append((rest - 12 * a_n) / 4)
    assert all(a.denominator == 1 for a in A) and all(b.denominator == 1 for b in B)
    A = [int(a) for a in A]
    hh = [int(v) for v in h]
    G4 = [4 * v for v in mul(A, mul(hh, hh, M), M)]
    pairs = [(i, j) for i in range(5) for j in range(i, 5)]
    K = min(M, 110)
    prods = {pr: mul(BIG[pr[0]], BIG[pr[1]], K) for pr in pairs}
    rank, found = integral_solution(prods, G4, pairs, K)
    print("  the products θ_iθ_j span a space of dimension %d; a solution: %s" % (rank, found))
    Gs = pair(cG, BIG, NCHECK)
    assert Gs[:M + 1] == G4, "G is not 4 x f^2"
    print("  x = q⁻²(%s + …) is integral, and 4 x f² = Σ cG θ_iθ_j to q^%d"
          % (" + ".join(str(v) for v in A[:6]), M))

    # 3. the weight-20 identity
    def identity(TH, n):
        F, G = pair(cF, TH, n), pair(cG, TH, n)
        ph = lin(n, (1, TH[I1]), (-1, TH[I2]))
        hint = lin(n, (1, mul(F, D(G), n)), (-1, mul(G, D(F), n)))
        G2, F2 = mul(G, G, n), mul(F, F, n)
        inner = lin(n, (4, mul(G2, G, n)), (b2, mul(G2, F, n)), (c4, mul(G, F2, n)),
                    (b6, mul(F2, F, n)))
        lhs = [4 * v for v in mul(hint, hint, n)]
        rhs = mul(mul(ph, ph, n), mul(F, inner, n), n)
        return F, G, ph, lhs, rhs

    F, G, ph, lhs, rhs = identity(BIG, NCHECK)
    assert lhs == rhs, "the identity fails"
    assert F[:3] == [0, 0, 4] and G[0] == 4 and ph[:2] == [0, 2]
    print("  identity 4h² = φ²·F·(4G³ + (%d)G²F + (%d)GF² + (%d)F³) holds for q⁰..q^%d;"
          " F = %s…, G = %s…" % (b2, c4, b6, NCHECK, F[:5], G[:5]))

    # 4. the Kronecker data
    TH, BOX = {}, {}
    for k in range(5):
        BOX[k] = box(LAT[k][1], N, NN)
        TH[k] = theta(LAT[k][0], BOX[k], N)
        assert TH[k] == BIG[k][:N + 1]
        assert max(TH[k]) < 2 ** HB
        assert (2*BOX[k][0]+1)*(2*BOX[k][1]+1)*(2*BOX[k][2]+1)*(2*BOX[k][3]+1) < 2 ** HB
    Mk = {k: sum(TH[k]) for k in range(5)}
    DMk = {k: sum(n * x for n, x in enumerate(TH[k])) for k in range(5)}
    mF = sum(abs(c) * Mk[i] * Mk[j] for i, j, c in cF)
    mG = sum(abs(c) * Mk[i] * Mk[j] for i, j, c in cG)
    mDF = sum(abs(c) * (DMk[i] * Mk[j] + Mk[i] * DMk[j]) for i, j, c in cF)
    mDG = sum(abs(c) * (DMk[i] * Mk[j] + Mk[i] * DMk[j]) for i, j, c in cG)
    mPhi = Mk[I1] + Mk[I2]
    mH = mF * mDG + mG * mDF
    mS = 4 * (mH * mH) + (mPhi * mPhi) * (mF * (4 * (mG*mG*mG) + abs(b2) * (mG*mG*mF)
                                                + abs(c4) * (mG*(mF*mF)) + abs(b6) * (mF*mF*mF)))
    W = mS.bit_length() + 1
    BBv = 2 ** W
    E = {k: sum(x * BBv ** n for n, x in enumerate(TH[k])) for k in range(5)}
    DE = {k: sum(n * x * BBv ** n for n, x in enumerate(TH[k])) for k in range(5)}
    eF = sum(c * E[i] * E[j] for i, j, c in cF)
    eG = sum(c * E[i] * E[j] for i, j, c in cG)
    eDF = sum(c * (DE[i] * E[j] + E[i] * DE[j]) for i, j, c in cF)
    eDG = sum(c * (DE[i] * E[j] + E[i] * DE[j]) for i, j, c in cG)
    ePhi = E[I1] - E[I2]
    eH = eF * eDG - eG * eDF
    eS = 4 * (eH * eH) - (ePhi * ePhi) * (eF * (4 * (eG*eG*eG) + b2 * (eG*eG*eF)
                                                + c4 * (eG*(eF*eF)) + b6 * (eF*eF*eF)))
    assert eS % BBv ** (N + 1) == 0 and mS < BBv
    print("  Sturm bound %d; l¹ bound has %d bits; evaluation base 2^%d; #E(F_2)_aff = %d,"
          " #E(F_%d)_aff = %d" % (N, mS.bit_length(), W, CARD[2], NN, CARD[NN]))
    print("  cG = [" + ", ".join("(%d, %d, %d)" % t for t in cG) + "]")
    if not WRITE:
        return

    # 5. the Lean file
    Ns = str(N).translate(SUP)
    blocks = []
    for k in range(5):
        G_, A_ = LAT[k]
        b = BOX[k]
        pts = (2*b[0]+1)*(2*b[1]+1)*(2*b[2]+1)*(2*b[3]+1)
        qlines = wrap(qexpr(G_).split(" + "), indent=2).replace(",", " +")
        blocks.append(f"""/-- `r_{k}(2m)`, `m ≤ {N}`, for the lattice `I_1⁻¹ I_{k}`. -/
def sh{NN}_{k} : List ℕ := [
{wrap([str(v) for v in TH[k]])}]

/-- The quadratic form of `I_1⁻¹ I_{k}` with explicit coefficients. -/
def q{NN}_{k} (a b c d : ℤ) : ℤ :=
{qlines}

theorem qf_g_1_{k} (a b c d : ℤ) : qf g_1_{k}.G a b c d = q{NN}_{k} a b c d := by
  simp [qf, q{NN}_{k}, g_1_{k}]

set_option maxRecDepth 100000 in
/-- **The packed histogram of `I_1⁻¹ I_{k}` for `Q ≤ {2 * N}`**: the box
`|x| ≤ ({b[0]}, {b[1]}, {b[2]}, {b[3]})` has {pts} points. -/
theorem hist{NN}_{k} :
    boxPow (2 ^ {HB}) {N} q{NN}_{k} {b[0]} {b[1]} {b[2]} {b[3]} = pack (2 ^ {HB}) sh{NN}_{k} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **`θ_{k}` up to `q{Ns}`.** -/
theorem agree{NN}_{k} : AgreeTo {N} (thetaZ g_1_{k}) (zN sh{NN}_{k}) :=
  agree_thetaZ_of_boxPow (by norm_num) g_1_{k} q{NN}_{k} qf_g_1_{k} {b[0]} {b[1]} {b[2]} {b[3]} sh{NN}_{k}
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist{NN}_{k}
""")
    an_list = wrap([str(v) for v in an[:N + 1]])
    head = ", ".join(str(v).replace("-", "−") for v in an[:14])
    (ROOT / "BSDLadder" / f"Theta{NN}.lean").write_text(f"""import TauTrack.BSDLadder.KroneckerTheta
import TauTrack.GrossZagier.PrimeLevelDuality.Level{NN}

/-!
# The theta series of the lattices `I_1⁻¹ I_j` of level {NN} up to `q{Ns}`

The five lattices `g 1 j = I_1⁻¹ I_j` (`j = 0, …, 4`) of `PrimeLevelDuality/Level{NN}.lean` are the
right ideal classes seen from the class `I_1` of a maximal order of the quaternion algebra
ramified at `{NN}` and `∞`. Their theta series `θ_j = Σ r_j(2m) qᵐ` are modular forms of weight 2 on
`Γ₀({NN})` and span `M₂(Γ₀({NN}))` `[script]`.

* `sh{NN}_j`: the representation numbers `r_j(2m)`, `0 ≤ m ≤ {N}`.
* `hist{NN}_j`: one kernel computation per lattice: the packed histogram of the form over a box
  containing every vector with `Q ≤ {2 * N}`, in base `2¹⁶`, equals the packed table.
* `agree{NN}_j`: `thetaZ (g 1 j)` has the coefficients `sh{NN}_j` up to `q{Ns}`
  (`Kronecker.agree_thetaZ_of_boxPow`).
* `an{NN}`, `sh{NN}_sub`: `r_1(2m) − r_2(2m) = 2·an{NN}[m]` for `m ≤ {N}`, where
  `an{NN} = [{head}, …]`.

`{N} = ⌊20·{NN + 1}/12⌋` is Sturm's bound for weight 20 on `Γ₀({NN})`.

Generated by `scripts/numerics/level53_61_lean.py`.
-/

namespace TauTrack.BSDLadder.Level{NN}

open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
  TauTrack.BSDLadder.X0ThreeEightyNine TauTrack.GrossZagier.PrimeLevelDuality.Level{NN}

{chr(10).join(blocks)}
/-- The coefficients `a₀, …, a_{{{N}}}` of `(θ_1 − θ_2)/2`. -/
def an{NN} : List ℤ := [
{an_list}]

set_option maxRecDepth 100000 in
/-- `r_1(2m) − r_2(2m) = 2 aₘ` for `m ≤ {N}`. -/
theorem sh{NN}_sub : ∀ m ≤ {N}, zN sh{NN}_1 m - zN sh{NN}_2 m = 2 * zT an{NN} m := by decide +kernel

end TauTrack.BSDLadder.Level{NN}
""")
    print("  wrote Theta%d.lean" % NN)


for level in (53, 61):
    run(level)
