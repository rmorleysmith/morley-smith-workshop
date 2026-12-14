"""Level 43: the newform of 43a1 from theta series, and the Lean tables for its modularity.

Reads the lattices `g 2 j = I_2⁻¹ I_j` (j = 0, 1, 2, 3) of
`tau-track/TauTrack/GrossZagier/PrimeLevelDuality/Level43.lean`, and

1. computes their theta series θ_j = Σ r_j(2m) q^m and checks that f = (θ_2 − θ_3)/2 begins
   q − 2q² − 2q³ + 2q⁴ − 4q⁵ + …, with a_p(f) = p − #E(F_p)_aff for the primes p < NCHECK, p ≠ 43,
   and a_43 = −1, for E = 43a1 : y² + y = x³ + x²;
2. solves q dx/dq = f·(2y + 1), y² + y = x³ + x² for x = q⁻²(1 + 2q + …) in exact rationals, and
   checks that G = 4 x f² is the integral combination `cG` of the products θ_iθ_j;
3. with F = (θ_2 − θ_3)² = 4f², φ = θ_2 − θ_3, h = F·θG − G·θF, I = 4G³ + 4G²F + F³, checks the
   weight-20 identity 4h² = φ²·F·I for the coefficients q⁰, …, q^NCHECK in exact integers;
4. computes the Kronecker data of the identity at the base 2^136 (the evaluation of
   S = 4h² − φ²·F·I is divisible by B^74 and its l¹ bound is below B), the two kernel checks of
   tau-track/TauTrack/BSDLadder/X0FortyThreeShells.lean (`eS_mod`, `mS_lt`; that file is written
   by hand and computes the same numbers from the tables);
5. writes tau-track/TauTrack/BSDLadder/Theta43.lean (tables to q^73, packed histograms).

Sturm's bound for weight 20 on Γ₀(43) (index 44) is ⌊20·44/12⌋ = 73.

Run from the repository root:  ~/Math/.venv/bin/python scripts/numerics/level43_lean.py
"""
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / "tau-track" / "TauTrack"
N = 73          # Sturm bound of M_20(Γ₀(43))
NCHECK = int(sys.argv[1]) if len(sys.argv) > 1 else 300
HB = 16         # histogram base 2^16

src = (ROOT / "GrossZagier" / "PrimeLevelDuality" / "Level43.lean").read_text()


def mat(s):
    return [[int(v) for v in row.split(",")] for row in s.split(";")]


LAT = {}
for m in re.finditer(r"def g_2_(\d) : EvenQuatGram 43 where\s+G := !!\[(.*?)\]\s+A := !!\[(.*?)\]",
                     src, re.S):
    LAT[int(m.group(1))] = (mat(m.group(2)), mat(m.group(3)))
assert sorted(LAT) == [0, 1, 2, 3]


def box(A, n):
    bs = []
    for i in range(4):
        b = 0
        while not 2 * n * A[i][i] < 43 * (b + 1) ** 2:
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


cF = [(2, 2, 1), (2, 3, -2), (3, 3, 1)]
cG = [(0, 0, -4), (0, 1, 10), (0, 2, 5), (0, 3, 5), (1, 2, -3), (1, 3, -3), (2, 2, -2), (2, 3, -2),
      (3, 3, -2)]


def pair(l, TH, n):
    c = [0] * (n + 1)
    for i, j, co in l:
        p = mul(TH[i], TH[j], n)
        for k in range(n + 1):
            c[k] += co * p[k]
    return c


# ---------------------------------------------------------------------------------------------
# 1. theta series and the newform

BIG = {k: theta(LAT[k][0], box(LAT[k][1], NCHECK), NCHECK) for k in range(4)}
phi = [a - b for a, b in zip(BIG[2], BIG[3])]
assert all(v % 2 == 0 for v in phi)
an = [v // 2 for v in phi]
assert an[:14] == [0, 1, -2, -2, 2, -4, 4, 0, 0, 1, 8, 3, -4, -5]


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def affine_count(p):
    return sum(1 for x in range(p) for y in range(p) if (y*y + y - x**3 - x*x) % p == 0)


CARD = {}
for p in range(2, NCHECK + 1):
    if is_prime(p):
        CARD[p] = affine_count(p)
        assert an[p] == p - CARD[p], p    # also at p = 43: a_43 = −1 (non-split node)
assert an[43] == -1 and CARD[43] == 44
print("f = (θ_2 − θ_3)/2 = q − 2q² − 2q³ + 2q⁴ − 4q⁵ + …; a_p = p − #E(F_p)_aff for all primes p ≤ %d"
      % NCHECK)

# Hecke relations of the list (multiplicativity, prime powers) as a sanity check
for p in [q for q in range(2, NCHECK) if is_prime(q)]:
    for m in range(1, NCHECK // p + 1):
        e = (0 if p == 43 else p) if m % p == 0 else 0
        assert an[p * m] == an[p] * an[m] - (e * an[m // p] if m % p == 0 else 0), (p, m)

# ---------------------------------------------------------------------------------------------
# 2. the parametrization: x = A/q², 2y + 1 = B/q³

M = NCHECK - 1
h = [Fr(v) for v in an[1:]]
A, B = [Fr(1)], [Fr(-2)]
for n in range(1, M + 1):
    A0, B0 = A + [Fr(0)], B + [Fr(0)]
    A2 = mul(A0, A0, n)
    A3 = mul(A2, A0, n)
    B2 = mul(B0, B0, n)
    rest = B2[n] - 4 * A3[n] - (4 * A2[n - 2] if n >= 2 else 0) - (1 if n == 6 else 0)
    s = sum(h[k] * B0[n - k] for k in range(1, n + 1))
    a_n = (rest / 4 + s) / (n + 1)
    A.append(a_n)
    B.append((rest - 12 * a_n) / 4)
assert all(a.denominator == 1 for a in A) and all(b.denominator == 1 for b in B)
A = [int(a) for a in A]
assert A[:6] == [1, 2, 4, 7, 13, 20]
hh = [int(v) for v in h]
G4 = [4 * v for v in mul(A, mul(hh, hh, M), M)]
Gs = pair(cG, BIG, NCHECK)
assert Gs[:M + 1] == G4, "G is not 4 x f^2"
print("x = q⁻²(1 + 2q + 4q² + 7q³ + 13q⁴ + …) is integral, and 4 x f² = Σ cG θ_iθ_j to q^%d" % M)

# ---------------------------------------------------------------------------------------------
# 3. the weight-20 identity


def identity(TH, n):
    F, G = pair(cF, TH, n), pair(cG, TH, n)
    ph = lin(n, (1, TH[2]), (-1, TH[3]))
    hint = lin(n, (1, mul(F, D(G), n)), (-1, mul(G, D(F), n)))
    G2, F2 = mul(G, G, n), mul(F, F, n)
    inner = lin(n, (4, mul(G2, G, n)), (4, mul(G2, F, n)), (1, mul(F2, F, n)))
    lhs = [4 * v for v in mul(hint, hint, n)]
    rhs = mul(mul(ph, ph, n), mul(F, inner, n), n)
    return F, G, ph, lhs, rhs


F, G, ph, lhs, rhs = identity(BIG, NCHECK)
assert lhs == rhs, "the identity fails"
assert F[:4] == [0, 0, 4, -16] and G[:3] == [4, -8, -16] and ph[:3] == [0, 2, -4]
print("identity 4h² = φ²·F·(4G³ + 4G²F + F³) holds for q⁰..q^%d" % NCHECK)

# ---------------------------------------------------------------------------------------------
# 4. the Lean files

TH, BOX = {}, {}
for k in range(4):
    BOX[k] = box(LAT[k][1], N)
    TH[k] = theta(LAT[k][0], BOX[k], N)
    assert TH[k] == BIG[k][:N + 1]
    assert max(TH[k]) < 2 ** HB
    assert (2*BOX[k][0]+1)*(2*BOX[k][1]+1)*(2*BOX[k][2]+1)*(2*BOX[k][3]+1) < 2 ** HB

Mk = {k: sum(TH[k]) for k in range(4)}
DMk = {k: sum(n * x for n, x in enumerate(TH[k])) for k in range(4)}
mF = sum(abs(c) * Mk[i] * Mk[j] for i, j, c in cF)
mG = sum(abs(c) * Mk[i] * Mk[j] for i, j, c in cG)
mDF = sum(abs(c) * (DMk[i] * Mk[j] + Mk[i] * DMk[j]) for i, j, c in cF)
mDG = sum(abs(c) * (DMk[i] * Mk[j] + Mk[i] * DMk[j]) for i, j, c in cG)
mPhi = Mk[2] + Mk[3]
mH = mF * mDG + mG * mDF
mS = 4 * (mH * mH) + (mPhi * mPhi) * (mF * (4 * (mG*mG*mG) + 4 * (mG*mG*mF) + mF*mF*mF))
W = mS.bit_length() + 1
BBv = 2 ** W
E = {k: sum(x * BBv ** n for n, x in enumerate(TH[k])) for k in range(4)}
DE = {k: sum(n * x * BBv ** n for n, x in enumerate(TH[k])) for k in range(4)}
eF = sum(c * E[i] * E[j] for i, j, c in cF)
eG = sum(c * E[i] * E[j] for i, j, c in cG)
eDF = sum(c * (DE[i] * E[j] + E[i] * DE[j]) for i, j, c in cF)
eDG = sum(c * (DE[i] * E[j] + E[i] * DE[j]) for i, j, c in cG)
ePhi = E[2] - E[3]
eH = eF * eDG - eG * eDF
eS = 4 * (eH * eH) - (ePhi * ePhi) * (eF * (4 * (eG*eG*eG) + 4 * (eG*eG*eF) + eF*eF*eF))
assert eS % BBv ** (N + 1) == 0 and mS < BBv
print("l¹ bound has %d bits; evaluation base 2^%d" % (mS.bit_length(), W))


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


blocks = []
for k in range(4):
    G_, A_ = LAT[k]
    b = BOX[k]
    pts = (2*b[0]+1)*(2*b[1]+1)*(2*b[2]+1)*(2*b[3]+1)
    qlines = wrap(qexpr(G_).split(" + "), indent=2).replace(",", " +")
    blocks.append(f"""/-- `r_{k}(2m)`, `m ≤ 73`, for the lattice `I_2⁻¹ I_{k}`. -/
def sh43_{k} : List ℕ := [
{wrap([str(v) for v in TH[k]])}]

/-- The quadratic form of `I_2⁻¹ I_{k}` with explicit coefficients. -/
def q43_{k} (a b c d : ℤ) : ℤ :=
{qlines}

theorem qf_g_2_{k} (a b c d : ℤ) : qf g_2_{k}.G a b c d = q43_{k} a b c d := by
  simp [qf, q43_{k}, g_2_{k}]

set_option maxRecDepth 100000 in
/-- **The packed histogram of `I_2⁻¹ I_{k}` for `Q ≤ 146`**: the box
`|x| ≤ ({b[0]}, {b[1]}, {b[2]}, {b[3]})` has {pts} points. -/
theorem hist43_{k} :
    boxPow (2 ^ {HB}) 73 q43_{k} {b[0]} {b[1]} {b[2]} {b[3]} = pack (2 ^ {HB}) sh43_{k} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **`θ_{k}` up to `q⁷³`.** -/
theorem agree43_{k} : AgreeTo 73 (thetaZ g_2_{k}) (zN sh43_{k}) :=
  agree_thetaZ_of_boxPow (by norm_num) g_2_{k} q43_{k} qf_g_2_{k} {b[0]} {b[1]} {b[2]} {b[3]} sh43_{k}
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist43_{k}
""")

an_list = wrap([str(v) for v in an[:N + 1]])
(ROOT / "BSDLadder" / "Theta43.lean").write_text(f"""import TauTrack.BSDLadder.KroneckerTheta
import TauTrack.GrossZagier.PrimeLevelDuality.Level43

/-!
# The theta series of the lattices `I_2⁻¹ I_j` of level 43 up to `q⁷³`

The four lattices `g 2 j = I_2⁻¹ I_j` (`j = 0, 1, 2, 3`) of `PrimeLevelDuality/Level43.lean` are
the right ideal classes seen from the class `I_2` of a maximal order of the quaternion algebra
ramified at `43` and `∞`. Their theta series `θ_j = Σ r_j(2m) qᵐ` are modular forms of weight 2 on
`Γ₀(43)` and span `M₂(Γ₀(43))` `[script]`.

* `sh43_j`: the representation numbers `r_j(2m)`, `0 ≤ m ≤ 73`.
* `hist43_j`: one kernel computation per lattice: the packed histogram of the form over a box
  containing every vector with `Q ≤ 146`, in base `2¹⁶`, equals the packed table.
* `agree43_j`: `thetaZ (g 2 j)` has the coefficients `sh43_j` up to `q⁷³`
  (`Kronecker.agree_thetaZ_of_boxPow`).
* `an43`, `sh43_sub`: `r_2(2m) − r_3(2m) = 2·an43[m]` for `m ≤ 73`, where
  `an43 = [0, 1, −2, −2, 2, −4, 4, 0, 0, 1, 8, 3, −4, −5, …]`.

`73 = ⌊20·44/12⌋` is Sturm's bound for weight 20 on `Γ₀(43)`.

Generated by `scripts/numerics/level43_lean.py`.
-/

namespace TauTrack.BSDLadder.X0FortyThree

open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
  TauTrack.BSDLadder.X0ThreeEightyNine TauTrack.GrossZagier.PrimeLevelDuality.Level43

{chr(10).join(blocks)}
/-- The coefficients `a₀, …, a₇₃` of `(θ_2 − θ_3)/2`. -/
def an43 : List ℤ := [
{an_list}]

set_option maxRecDepth 100000 in
/-- `r_2(2m) − r_3(2m) = 2 aₘ` for `m ≤ 73`. -/
theorem sh43_sub : ∀ m ≤ 73, zN sh43_2 m - zN sh43_3 m = 2 * zT an43 m := by decide +kernel

end TauTrack.BSDLadder.X0FortyThree
""")


def lean_triples(l):
    return "[" + ", ".join("(%d, %d, %d)" % t for t in l) + "]"


print("wrote Theta43.lean; W =", W)
print("cF =", lean_triples(cF))
print("cG =", lean_triples(cG))
print("point counts:", {p: CARD[p] for p in CARD if p <= 47})
