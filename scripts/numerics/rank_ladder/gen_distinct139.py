"""Generate the data of the -139 distinctness certificate and assert it.

Writes tau-track/TauTrack/RankLadder/Rung3/Table37a.lean (the coefficients a_n of 37a1, n <= 140,
with the kernel checks of RankTwoTwist.TraceTable) and Rung3/Discs139.lean (discs for pi, sqrt 139,
q(tau_i), f_a(tau_i), f_b(tau_i)). The coefficients of 37b1 are the first 141 entries of the
corpus table RankThree.Neg139.tbl37b (n <= 900), recomputed here.

Every check is exact integer arithmetic and mirrors the Lean definitions of Rung3/Ball.lean
(GB.add/sub/mul/div, Pexp.ball, expBall, seriesBall, GB.le, GB.excludesZero) step for step, so the
kernel re-checks the same numbers. PARI is used only to cross-check the tables (ellan) and the
weight-16 identity of Rung3/Rel139.lean is re-checked on the theta series to q^60.

Run: ~/Math/.venv/bin/python -I gen_distinct139.py [<tau-track/TauTrack/RankLadder/Rung3>]
"""
import itertools
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "rank_two_twist"))
import grid_cert as gc  # noqa: E402

OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.normpath(
    os.path.join(HERE, "..", "..", "..", "tau-track", "TauTrack", "RankLadder", "Rung3"))

# ------------------------------------------------------------------ the weight-16 identity (Rel139)
NQ = 60
GRAMS = {"A": [[2, 0, 1, 1], [0, 4, -1, -2], [1, -1, 10, 1], [1, -2, 1, 20]],
         "B": [[4, 1, -1, -1], [1, 6, -3, 2], [-1, -3, 8, 4], [-1, 2, 4, 14]],
         "C": [[2, 1, 0, 1], [1, 8, 1, 4], [0, 1, 10, -2], [1, 4, -2, 12]]}


def det(M):
    M = [[Fr(x) for x in row] for row in M]
    n, d = len(M), Fr(1)
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0)
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            M[r] = [M[r][j] - f * M[i][j] for j in range(n)]
    return d


def theta(G):
    # G - (5/6) I is positive definite (Sylvester), so x^T G x / 2 <= 60 forces |x|^2 <= 144, |x_i| <= 12
    H = [[Fr(G[i][j]) - (Fr(5, 6) if i == j else 0) for j in range(4)] for i in range(4)]
    assert all(det([row[:k] for row in H[:k]]) > 0 for k in range(1, 5))
    c = [0] * (NQ + 1)
    R = 12
    for v in itertools.product(range(-R, R + 1), repeat=4):
        n = sum(G[i][j] * v[i] * v[j] for i in range(4) for j in range(4)) // 2
        if n <= NQ:
            c[n] += 1
    return c


def smul(a, b):
    c = [0] * (NQ + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(NQ + 1 - i):
                c[i + j] += x * b[j]
    return c


def sadd(*xs):
    return [sum(t) for t in zip(*xs)]


def ssc(k, a):
    return [k * t for t in a]


def check_rel():
    A, B, C = (theta(GRAMS[k]) for k in "ABC")
    phi = sadd(ssc(2, C), ssc(-1, A), ssc(-1, B))   # phi2 = 2 theta_C - theta_A - theta_B = 2 f_a
    phib = sadd(A, ssc(-1, B))                      # phib2 = theta_A - theta_B = 2 f_b
    L = [A, B, C]
    cF = [(0, 0, -3), (0, 1, -6), (0, 2, 10), (1, 1, 1), (1, 2, 4), (2, 2, -6)]
    cG = [(0, 0, 13), (0, 1, -11), (0, 2, -31), (1, 1, 8), (1, 2, -5), (2, 2, 26)]
    F = sadd(*[ssc(c, smul(L[i], L[j])) for i, j, c in cF])
    G = sadd(*[ssc(c, smul(L[i], L[j])) for i, j, c in cG])
    p2, b2 = smul(phi, phi), smul(phib, phib)
    a = smul(sadd(p2, ssc(-1, b2)), sadd(p2, ssc(-1, b2)))
    b = ssc(8, smul(sadd(p2, ssc(-2, b2)), sadd(p2, b2)))
    c = sadd(ssc(20, smul(p2, p2)), ssc(44, smul(p2, b2)), ssc(64, smul(b2, b2)))
    E = sadd(smul(a, smul(G, G)), smul(b, smul(G, F)), smul(c, smul(F, F)))
    assert all(t == 0 for t in E), "weight-16 identity fails"
    assert F[:6] == [0, 0, 0, 0, 0, -148] and G[:4] == [0, 0, 0, -148]


# ------------------------------------------------------------------ discs (Ball.lean)
K = 100
S = 2 ** K


def div0(a, b):
    return 0 if b == 0 else a // b      # Nat / Int division by a positive number: floor


def log2(n):
    return n.bit_length() - 1 if n > 0 else 0


def newton(n, f, x):
    for _ in range(f):
        y = div0(x + div0(n, x), 2)
        if y < x:
            x = y
        else:
            return x
    return x


def sqrtUB(n):
    s = newton(n, 64, 2 ** (log2(n) // 2 + 1)) + 1
    return s if n <= s * s else n + 1


def nrm(B):
    return sqrtUB(abs(B[0]) ** 2 + abs(B[1]) ** 2)


def ofInt(k):
    return (k * S, 0, 0)


def gadd(A, B):
    return (A[0] + B[0], A[1] + B[1], A[2] + B[2])


def gsub(A, B):
    return (A[0] - B[0], A[1] - B[1], A[2] + B[2])


def gmul(A, B):
    return ((A[0] * B[0] - A[1] * B[1]) // S, (A[0] * B[1] + A[1] * B[0]) // S,
            (nrm(A) * B[2] + nrm(B) * A[2] + A[2] * B[2]) // S + 3)


def gdiv(A, m):
    return (div0(A[0], m), div0(A[1], m), div0(A[2], m) + 3)


def widen(A, r):
    return (A[0], A[1], A[2] + r)


def le(A, B):
    return sqrtUB(abs(A[0] - B[0]) ** 2 + abs(A[1] - B[1]) ** 2) + A[2] <= B[2]


def excludesZero(B):
    return B[2] * B[2] < B[0] ** 2 + B[1] ** 2


# Pexp: ('var', i) | ('int', k) | ('add', a, b) | ('sub', a, b) | ('mul', a, b) | ('div', a, m)
def ball(Bs, e):
    t = e[0]
    if t == "var":
        return Bs[e[1]] if e[1] < len(Bs) else (0, 0, 0)
    if t == "int":
        return ofInt(e[1])
    if t == "add":
        return gadd(ball(Bs, e[1]), ball(Bs, e[2]))
    if t == "sub":
        return gsub(ball(Bs, e[1]), ball(Bs, e[2]))
    if t == "mul":
        return gmul(ball(Bs, e[1]), ball(Bs, e[2]))
    if t == "div":
        return gdiv(ball(Bs, e[1]), e[2])
    raise ValueError(t)


def V(i): return ("var", i)
def I_(k): return ("int", k)
def Add(a, b): return ("add", a, b)
def Sub(a, b): return ("sub", a, b)
def Mul(a, b): return ("mul", a, b)
def Div(a, m): return ("div", a, m)
def Sq(a): return Mul(a, a)


def expH(k, c):
    if c == 0:
        return I_(1)
    return Add(I_(1), Div(Mul(V(0), expH(k + 1, c - 1)), k + 1))


def expOK(Bx, M):
    return 2 * (nrm(Bx) + Bx[2]) <= (M + 2) * S


def expRem(Bx, M):
    return 2 * (nrm(Bx) + Bx[2]) ** (M + 1) // (S ** M * math.factorial(M + 1)) + 1


def expBall(Bx, M):
    return widen(ball([Bx], expH(0, M)), expRem(Bx, M))


def horner(l):
    if not l:
        return I_(0)
    return Add(I_(l[0]), Mul(V(0), horner(l[1:])))


def tailOK(Bq, L):
    u = nrm(Bq) + Bq[2]
    return 1 <= L and (L + 1) ** 2 * u < L ** 2 * S


def tailRem(Bq, L):
    u = nrm(Bq) + Bq[2]
    return L ** 4 * u ** L * S ** 2 // (S ** L * (L ** 2 * S - (L + 1) ** 2 * u)) + 1


def seriesBall(tbl, Bq):
    return widen(ball([Bq], horner(tbl)), tailRem(Bq, len(tbl)))


# the Pexp of Distinct139.lean
def xP(a, d):  # 2 pi i (a + w)/d in the variables [pi, I, w]
    return Div(Mul(Mul(Mul(I_(2), V(0)), V(1)), Add(I_(a), V(2))), d)


def aP(fa, fb): return Sq(Sub(Sq(fa), Sq(fb)))
def bP(fa, fb): return Mul(I_(8), Mul(Sub(Sq(fa), Mul(I_(2), Sq(fb))), Add(Sq(fa), Sq(fb))))
def cP(fa, fb):
    return Add(Add(Mul(I_(20), Sq(Sq(fa))), Mul(I_(44), Mul(Sq(fa), Sq(fb)))), Mul(I_(64), Sq(Sq(fb))))
def f3P(w): return Sq(Add(I_(5), w))
def f2P(w): return Sub(f3P(w), Mul(I_(4), Sq(Sub(I_(2), w))))
def f1P(w):
    return Sub(Sub(Mul(I_(-23), f3P(w)), Mul(I_(24), Sq(Sub(I_(2), w)))),
               Mul(I_(2), Mul(Add(I_(5), w), Sub(I_(2), w))))
def f0P(w):
    return Sub(Sub(Mul(I_(-50), f3P(w)), Mul(I_(36), Sq(Sub(I_(2), w)))),
               Mul(I_(6), Mul(Add(I_(5), w), Sub(I_(2), w))))
def l1P(a, b, c, f3, f2, f1): return Add(Sub(Mul(f3, Sub(Sq(b), Mul(a, c))), Mul(f2, Mul(a, b))), Mul(f1, Sq(a)))
def l0P(a, b, c, f3, f2, f0): return Add(Sub(Mul(f3, Mul(b, c)), Mul(f2, Mul(a, c))), Mul(f0, Sq(a)))
def L1(fa, fb, w): return l1P(aP(fa, fb), bP(fa, fb), cP(fa, fb), f3P(w), f2P(w), f1P(w))
def L0(fa, fb, w): return l0P(aP(fa, fb), bP(fa, fb), cP(fa, fb), f3P(w), f2P(w), f0P(w))
# variables [fa_i, fb_i, fa_k, fb_k, w]
DeltaP = Sub(Mul(L0(V(0), V(1), V(4)), L1(V(2), V(3), V(4))), Mul(L0(V(2), V(3), V(4)), L1(V(0), V(1), V(4))))

PI_LO = Fr(314159265358979323846, 10 ** 20)
PI_HI = Fr(314159265358979323847, 10 ** 20)
TAUS = [(-3, 74), (71, 370), (-151, 370)]   # tau_i = (a + sqrt(-139))/d
MEXP = 40
MTAB = 140
SLACK = 2 ** 20


def lean_list(xs, per=16):
    rows = [", ".join(str(x) for x in xs[i:i + per]) for i in range(0, len(xs), per)]
    return "[" + ",\n  ".join(rows) + "]"


def main():
    check_rel()
    # tables
    import cypari2
    pari = cypari2.Pari()
    E37a, E37b = (0, 0, 1, -1, 0), (0, 1, 1, -23, -50)
    tblA, witA, a2A = gc.table(E37a, 37, MTAB)
    tblB, _, _ = gc.table(E37b, 37, MTAB)
    assert tblA[1:] == [int(t) for t in pari(f"ellan(ellinit({list(E37a)}),{MTAB})")]
    assert tblB[1:] == [int(t) for t in pari(f"ellan(ellinit({list(E37b)}),{MTAB})")]
    assert all(abs(tblA[n]) <= n * n and abs(tblB[n]) <= n * n for n in range(MTAB + 1))
    # input discs
    c = math.floor((PI_LO + PI_HI) / 2 * S)
    r = math.ceil(max(c - PI_LO * S, PI_HI * S - c)) + 1
    assert Fr(c - r, S) <= PI_LO and PI_HI <= Fr(c + r, S)
    Bpi = (c, 0, r)
    s = math.isqrt(139 * S * S)
    assert Fr(s - 1, S) ** 2 <= 139 <= Fr(s + 1, S) ** 2
    Bsq = (s, 0, 1)
    BI = (0, S, 0)
    Bw = gmul(Bsq, BI)
    discs = {}
    for i, (a, d) in enumerate(TAUS):
        Bx = ball([Bpi, BI, Bw], xP(a, d))
        assert expOK(Bx, MEXP)
        q = expBall(Bx, MEXP)
        Bq = (q[0], q[1], q[2] + SLACK)
        assert le(q, Bq)
        assert tailOK(Bq, MTAB + 1)
        fa = seriesBall(tblA, Bq)
        fb = seriesBall(tblB, Bq)
        Ba = (fa[0], fa[1], fa[2] + SLACK)
        Bb = (fb[0], fb[1], fb[2] + SLACK)
        assert le(fa, Ba) and le(fb, Bb)
        discs[i] = (Bq, Ba, Bb)
        print(f"tau_{i}: q = {Fr(Bq[0], S):.12f} + {Fr(Bq[1], S):.12f} i  r = {float(Fr(Bq[2], S)):.2e}")
        print(f"   f_a = {float(Fr(Ba[0], S)):.10f} + {float(Fr(Ba[1], S)):.10f} i  r = {float(Fr(Ba[2], S)):.2e}")
        print(f"   f_b = {float(Fr(Bb[0], S)):.10f} + {float(Fr(Bb[1], S)):.10f} i  r = {float(Fr(Bb[2], S)):.2e}")
    for i, k in [(0, 1), (0, 2), (1, 2)]:
        D = ball([discs[i][1], discs[i][2], discs[k][1], discs[k][2], Bw], DeltaP)
        assert excludesZero(D), (i, k)
        print(f"Delta_{i}{k}: |centre| = {math.hypot(D[0], D[1]) / S:.6e}, radius = {D[2] / S:.6e}")
    write_table(tblA, witA, a2A)
    write_discs(Bpi, Bsq, discs)


HEADER = ("/-\nCopyright (c) 2026 The TauTrack contributors. All rights reserved.\n"
          "Released under Apache 2.0 license as described in the file LICENSE.\n-/\n")


def write_table(tblA, witA, a2A):
    s = HEADER + """import TauTrack.RankTwoTwist.PairRule

/-!
# The coefficients `aₙ` of 37a1, `n ≤ 140`

The table `tbl37a` is checked entry by entry by the kernel (`TraceTable.checkStep`):
`a_p` at odd primes by the Legendre sum `−Σ_x (Ψ₂Sq(x)/p)` (TauCeti), `a₂` by counting points over
`𝔽₂`, the Hecke recurrence at the good primes, `a(37ᵉ) = a₃₇ᵉ`, and multiplicativity.

* `LFunction_E37aQ_eq`: **`aₙ(37a1) = tbl37a[n]` for `n ≤ 140`**.

(The coefficients of 37b1 are in the corpus: `RankThree.Neg139.LFunction_E37bQ_eq`, `n ≤ 900`.)

Generated by `scripts/numerics/rank_ladder/gen_distinct139.py` (cross-checked against PARI's `ellan`).
-/

open WeierstrassCurve
open TauCeti.WorkedExamples (curve37a1 Δ_curve37a1)

namespace TauTrack.RankLadder.Rung3.Table37a

open TauTrack.RankTwoTwist

"""
    for name, curve, tbl, wit, a2, dth, ex in [("37a", "curve37a1", tblA, witA, a2A, "Δ_curve37a1", 1),
                                               ]:
        a2s = f"({a2})" if a2 < 0 else str(a2)
        s += f"""/-- `aₙ({name}1)`, `n ≤ {MTAB}`. -/
def tbl{name} : List ℤ := {lean_list(tbl)}

/-- The witnesses: `(0, a, b)` for `n = ab` coprime, `(1, p, k)` for `n = pᵏ`. -/
def wit{name} : List (ℕ × ℕ × ℕ) := {lean_list([f"({a}, {b}, {c})" for a, b, c in wit], 8)}

theorem length_tbl{name} : tbl{name}.length = {MTAB + 1} := by decide +kernel

/-- The trace of `{curve}` modulo 2. -/
theorem trace{name}_two : ({curve}.map (Int.castRingHom (ZMod 2))).frobeniusTrace = {a2s} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Rule.frobeniusTrace_map_eq_card]
  decide +kernel

theorem check{name} : Table.checkRange {curve}.b₂ {curve}.b₄ {curve}.b₆ 37 {a2s}
    tbl{name} wit{name} 2 {MTAB + 1} = true := by
  decide +kernel

/-- **`aₙ({name}1) = tbl{name}[n]` for `n ≤ {MTAB}`.** -/
theorem LFunction_E{name}Q_eq {{n : ℕ}} (hn : n ≤ {MTAB}) :
    ({curve}.baseChange ℚ).LFunction n = tbl{name}.getD n 0 :=
  Table.table_sound {curve} 37 (by norm_num) (by norm_num)
    (Rule.forall_not_dvd_of_eq_one (a := {ex}) (by norm_num) (Or.inl (by rw [{dth}]; norm_num)))
    (by rw [{dth}]; norm_num) (by rw [{dth}]; norm_num) {a2s} trace{name}_two tbl{name} wit{name} {MTAB}
    (by decide +kernel) (by decide +kernel)
    (fun n h2 hM ↦ Table.checkStep_of_checkRange check{name} h2 (by omega)) n hn

"""
    s += "end TauTrack.RankLadder.Rung3.Table37a\n"
    with open(os.path.join(OUT, "Table37a.lean"), "w") as fh:
        fh.write(s)


def write_discs(Bpi, Bsq, discs):
    def gb(B):
        return f"⟨{B[0]}, {B[1]}, {B[2]}⟩"
    s = HEADER + """import TauTrack.RankLadder.Rung3.Ball

/-!
# Discs for the `−139` distinctness certificate

Centres and radii in units of `2⁻¹⁰⁰` (`Ball.GB`), written by
`scripts/numerics/rank_ladder/gen_distinct139.py`: `π`, `√139`, and at the three Heegner points
`τ₀ = (−3 + √−139)/74`, `τ₁ = (71 + √−139)/370`, `τ₂ = (−151 + √−139)/370` the values `q = e^{2πiτ}`,
`f_a(τ)`, `f_b(τ)`. The membership proofs are in `Distinct139`; this file holds only the numbers.
-/

namespace TauTrack.RankLadder.Rung3.Discs139

open TauTrack.RankLadder.Rung3.Ball

"""
    s += f"/-- A disc for `π`. -/\ndef Bpi : GB := {gb(Bpi)}\n\n"
    s += f"/-- A disc for `√139`. -/\ndef Bsqrt : GB := {gb(Bsq)}\n\n"
    for i in range(3):
        Bq, Ba, Bb = discs[i]
        s += f"/-- A disc for `q(τ{i})`. -/\ndef Bq{i} : GB := {gb(Bq)}\n\n"
        s += f"/-- A disc for `f_a(τ{i})`. -/\ndef Ba{i} : GB := {gb(Ba)}\n\n"
        s += f"/-- A disc for `f_b(τ{i})`. -/\ndef Bb{i} : GB := {gb(Bb)}\n\n"
    s += "end TauTrack.RankLadder.Rung3.Discs139\n"
    with open(os.path.join(OUT, "Discs139.lean"), "w") as fh:
        fh.write(s)


if __name__ == "__main__":
    main()
