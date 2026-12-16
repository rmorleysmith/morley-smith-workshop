"""Eichler's trace formula for the Brandt matrices at the TernarySplit levels, checked exactly and emitted for Lean.

For a prime p and m prime to p (Eichler 1955, 1973),

    tr B(m) = sum_i r_ii(2m) / (2 w_i) = (p - 1)/12 [m square] + 1/2 sum_{s in Z, s^2 < 4m} H_p(4m - s^2),

    H_p(N) = sum_{f^2 | N, d = -N/f^2 a discriminant of conductor prime to p} h(d)/u(d) (1 - (d | p)),

with u(-4) = 2, u(-3) = 3 (the corner weights 1/2 and 1/3) and u = 1 otherwise. This script

  * computes 6 H(N), N <= 4M, three ways: PARI's qfbhclassno, the sum over orders of h(d)/u(d) (qfbclassno), and the
    enumeration of reduced forms by (a, b) that `Corners/Trace/HurwitzFast.lean` uses (`redList`), and asserts that
    they agree;
  * asserts, at each level and each m <= M prime to p, that 6 H_p(N) (sum over orders with conductor prime to p) equals
    the integer `shapeCount6 p N` of `TraceCheck.lean` (the reduction H_p(N) = (1 - (-N/p)) H(N), or H_p(N/p^2)), and
    that 12 tr B(m), from PARI's theta series of the maximal orders, equals `shapeSide12 p m`;
  * emits `Corners/Trace/HurwitzTable.lean` (the table of 6 H(N) and its `decide +kernel` proof against `fastH6`) and
    `Corners/Trace/Level{p}.lean` (the trace formula at level p for m <= M prime to p).

Run from the workshop root (no output path is hard-coded):
    python -I scripts/numerics/corners/trace/gen_trace.py tau-track/TauTrack/TernarySplit tau-track/TauTrack/Corners/Trace M
"""
import glob
import math
import re
import sys
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
pari.allocatemem(10 ** 9)

TS, OUT, M = sys.argv[1], sys.argv[2], int(sys.argv[3])
LEVELS = [int(x) for x in sys.argv[4:]] or [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]
NMAX = 4 * M
TAB_CHUNK = 40     # values of N per `decide +kernel` in the table
CHECK_CHUNK = 30   # values of m per `decide +kernel` at each level

HEADER = """/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
"""


def parse_mat(s):
    return [[int(x) for x in r.replace("\n", " ").split(",")] for r in s.split(";")]


def level_data(p):
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TS}/Q{p}*.lean")))
    m = re.search(rf"def w{p} : Fin (\d+) → ℕ := !\[(.*?)\]", src)
    h, w = int(m.group(1)), [int(x) for x in m.group(2).split(",")]
    diag = {}
    pat = rf"def L{p}_(\d+)_(\d+) : EvenQuatGram {p} where\s*\n\s*G := !!\[(.*?)\]\s*\n\s*A := !!\[(.*?)\]"
    for i, j, G, A in re.findall(pat, src, re.S):
        if i == j:
            diag[int(i)] = parse_mat(G)
    assert sorted(diag) == list(range(h)), (p, sorted(diag))
    return h, w, diag


# ---------------------------------------------------------------- class numbers

def hu(d):  # h(d)/u(d), u = |O_d^x|/2
    return Fraction(int(pari.qfbclassno(d)), {-3: 3, -4: 2}.get(d, 1))


def weight6(a, b, c):
    if b == 0 and a == c:
        return 3
    if a == b == c:
        return 2
    return 6


def is_reduced(a, b, c):
    return abs(b) <= a <= c and (not (abs(b) == a or a == c) or b >= 0)


def fast_h6(D):  # mirrors `redList` / `fastH6` of HurwitzFast.lean
    tot = 0
    for i in range(math.isqrt(D // 3)):
        a = i + 1
        for k in range(2 * a + 1):
            b = k - a
            if (b * b + D) % (4 * a) == 0:
                c = (b * b + D) // (4 * a)
                if is_reduced(a, b, c):
                    tot += weight6(a, b, c)
    return tot


def h6_orders(N):  # 6 sum_{f^2 | N} h(-N/f^2)/u(-N/f^2)
    tot = Fraction(0)
    f = 1
    while f * f <= N:
        if N % (f * f) == 0:
            d = -(N // (f * f))
            if d % 4 in (0, 1):
                tot += hu(d)
        f += 1
    return 6 * tot


TAB = [0]
for N in range(1, NMAX + 1):
    v = Fraction(str(pari.qfbhclassno(N))) * 6
    assert v.denominator == 1
    assert v == h6_orders(N) == fast_h6(N), N
    TAB.append(int(v))


def hp6(p, N):  # 6 H_p(N): orders of conductor prime to p
    tot = Fraction(0)
    f = 1
    while f * f <= N:
        if N % (f * f) == 0:
            d = -(N // (f * f))
            if d % 4 in (0, 1) and int(pari.coredisc(d, 1)[1]) % p:
                tot += hu(d) * (1 - int(pari.kronecker(d, p)))
        f += 1
    return 6 * tot


def euler(a, p):  # `eulerSym`
    v = pow(a % p, p // 2, p)
    return 0 if v == 0 else (1 if v == 1 else -1)


def shape_count6(p, N):  # `shapeCount6`
    if N % (p * p) == 0:
        n = N // (p * p)
        return (1 - euler(-n, p)) * TAB[n]
    return (1 - euler(-N, p)) * TAB[N]


def shape_side12(p, m):  # `shapeSide12`
    r = math.isqrt(4 * m - 1)
    sq = (p - 1) if math.isqrt(m) ** 2 == m else 0
    return sq + sum(shape_count6(p, 4 * m - (k - r) ** 2) for k in range(2 * r + 1))


# ---------------------------------------------------------------- emit the table

def fmt_list(xs, per=20):
    rows = [", ".join(str(x) for x in xs[i:i + per]) for i in range(0, len(xs), per)]
    return "[" + ",\n    ".join(rows) + "]"


def emit_table():
    L = [HEADER, "import TauTrack.Corners.Trace.HurwitzFast", "", "/-!",
         f"# Six times the Hurwitz class number for `N ≤ {NMAX}`", "",
         f"`hTab6`: the integers `6 H(N)`, `0 ≤ N ≤ {NMAX}` (entry `0` unused). `fastH6_eq_hTab6`: **`fastH6 N` is",
         f"the table entry for `1 ≤ N ≤ {NMAX}`**, by `decide +kernel` in blocks of {TAB_CHUNK}; with",
         "`hurwitzClassNumber_eq_fastH6` this gives TauCeti's `hurwitzClassNumber N = hTab6[N]/6`",
         "(`hurwitzClassNumber_eq_hTab6`).", "",
         "Generated by `scripts/numerics/corners/trace/gen_trace.py`, which checks the table against PARI's `qfbhclassno` and",
         "against the sum over orders of `h(d)/u(d)`.", "-/", "",
         "namespace TauTrack.Corners.Trace", "",
         "open TauCeti", "",
         f"/-- `6 H(N)` for `0 ≤ N ≤ {NMAX}`. -/",
         f"def hTab6 : List ℤ :=\n  {fmt_list(TAB)}", ""]
    blocks = []
    lo = 1
    while lo <= NMAX:
        ln = min(TAB_CHUNK, NMAX - lo + 1)
        k = len(blocks)
        L += [f"theorem hTab6_{k} : ∀ N ∈ List.range' {lo} {ln}, fastH6 N = hTab6.getD N 0 := by",
              "  decide +kernel", ""]
        blocks.append((lo, ln))
        lo += ln
    L += [f"/-- **`fastH6 N` is the table entry**, `1 ≤ N ≤ {NMAX}`. -/",
          f"theorem fastH6_eq_hTab6 {{N : ℕ}} (h0 : 0 < N) (h : N ≤ {NMAX}) : fastH6 N = hTab6.getD N 0 := by"]
    alts = " ∨ ".join(f"({lo} ≤ N ∧ N < {lo + ln})" for lo, ln in blocks)
    pats = " | ".join("hN" for _ in blocks)
    L += [f"  rcases (by omega : {alts}) with {pats}"]
    for k, (lo, ln) in enumerate(blocks):
        L.append(f"  · exact hTab6_{k} N (List.mem_range'_1.mpr hN)")
    L += ["", f"/-- **TauCeti's Hurwitz class number from the table**: `H(N) = hTab6[N]/6`, `1 ≤ N ≤ {NMAX}`. -/",
          f"theorem hurwitzClassNumber_eq_hTab6 {{N : ℕ}} (h0 : 0 < N) (h : N ≤ {NMAX}) :",
          "    hurwitzClassNumber N = (hTab6.getD N 0 : ℚ) / 6 := by",
          "  rw [hurwitzClassNumber_eq_fastH6 h0.ne', fastH6_eq_hTab6 h0 h]", "",
          "end TauTrack.Corners.Trace", ""]
    open(f"{OUT}/HurwitzTable.lean", "w").write("\n".join(L))


# ---------------------------------------------------------------- emit the levels

def emit_level(p, h, w, rows):
    L = [HEADER, f"import TauTrack.Corners.Trace.Theta{p}", "import TauTrack.Corners.Trace.TraceCheck", "", "/-!",
         f"# Eichler's trace formula at level {p} for `m ≤ {M}`", "",
         f"`trace_brandt{p}`: **for `1 ≤ m ≤ {M}` prime to {p}, `tr B(m) = ({p} − 1)/12·[m = □] + ½ Σ_{{s² < 4m}} "
         f"H_{p}(4m − s²)`**",
         f"(`shapeSide {p} m`), for the Brandt matrices `brandt{p}` of TernarySplit (Eichler 1955, 1973). The diagonal",
         f"entries come from the theta series `r2_diag{p}` (Theta{p}.lean); the shape side is evaluated through",
         "`shapeSide_eq_shapeSide12`; `check{p}` is the integer identity `12 tr B(m) = shapeSide12`, by `decide +kernel`",
         f"in blocks of {CHECK_CHUNK}.", "",
         "Generated by `scripts/numerics/corners/trace/gen_trace.py`.", "-/", "",
         "namespace TauTrack.Corners.Trace", "",
         f"open TauTrack.TernarySplit TauTrack.TernarySplit.Q{p} TauTrack.TernarySplit.ThetaBrandt", "",
         f"theorem w{p}_dvd_six : ∀ i, w{p} i ∣ 6 := by decide", ""]
    blocks = []
    lo = 1
    while lo <= M:
        ln = min(CHECK_CHUNK, M - lo + 1)
        k = len(blocks)
        L += [f"theorem check{p}_{k} : ∀ m ∈ List.range' {lo} {ln}, m % {p} ≠ 0 →",
              f"    trace12 w{p} shD{p} m = shapeSide12 {p} m := by",
              "  decide +kernel", ""]
        blocks.append((lo, ln))
        lo += ln
    alts = " ∨ ".join(f"({lo} ≤ m ∧ m < {lo + ln})" for lo, ln in blocks)
    pats = " | ".join("hb" for _ in blocks)
    L += [f"/-- **`12 tr B(m) = shapeSide12 {p} m`** for `1 ≤ m ≤ {M}` prime to {p}. -/",
          f"theorem check{p} {{m : ℕ}} (hm : 0 < m) (hM : m ≤ {M}) (hpm : ¬ {p} ∣ m) :",
          f"    trace12 w{p} shD{p} m = shapeSide12 {p} m := by",
          f"  have hmod : m % {p} ≠ 0 := fun h ↦ hpm (Nat.dvd_of_mod_eq_zero h)",
          f"  rcases (by omega : {alts}) with {pats}"]
    for k in range(len(blocks)):
        L.append(f"  · exact check{p}_{k} m (List.mem_range'_1.mpr hb) hmod")
    L += ["", f"/-- **Eichler's trace formula at level {p}**: for `1 ≤ m ≤ {M}` prime to {p},",
          f"`tr B(m) = ({p} − 1)/12·[m = □] + ½ Σ_{{s ∈ ℤ, s² < 4m}} H_{p}(4m − s²)`, where `H_{p}(N)` sums",
          "`h(d)·w(d)·(1 − (d/p))` over the orders of discriminant `d = −N/f²` of conductor prime to `p`, with the",
          "corner weights `w(−4) = ½`, `w(−3) = ⅓` (`shapeSide_eq`). -/",
          f"theorem trace_brandt{p} {{m : ℕ}} (hm : 0 < m) (hM : m ≤ {M}) (hpm : ¬ {p} ∣ m) :",
          f"    (brandt{p} m).trace = shapeSide {p} m := by",
          f"  have e : (brandt{p} m).trace = ∑ i, ((shD{p} i).getD m 0 : ℚ) / (2 * w{p} i) := by",
          f"    simp only [Matrix.trace, Matrix.diag, brandt{p}]",
          "    refine Finset.sum_congr rfl fun i _ ↦ ?_",
          f"    rw [r2_diag{p} i hM]",
          f"  rw [e, sum_div_eq_trace12 w{p} shD{p} w{p}_dvd_six m, check{p} hm hM hpm,",
          f"    shapeSide_eq_shapeSide12 (by norm_num) (by norm_num) hm (by omega)]", "",
          "end TauTrack.Corners.Trace", ""]
    open(f"{OUT}/Level{p}.lean", "w").write("\n".join(L))


emit_table()
total = 0
for p in LEVELS:
    h, w, diag = level_data(p)
    assert all(6 % x == 0 for x in w), (p, w)
    sh = []
    for i in range(h):
        reps = [int(x) for x in pari.qfrep(pari.matrix(4, 4, [x for r in diag[i] for x in r]), M, 1)]
        sh.append([1] + [2 * reps[m - 1] for m in range(1, M + 1)])
        assert sh[i][1] == 2 * w[i]
    # the mass formula: sum 1/(2 w_i) = (p - 1)/24 (Eichler)
    assert sum(Fraction(1, 2 * x) for x in w) == Fraction(p - 1, 24), p
    for m in range(1, M + 1):
        if m % p == 0:
            continue
        r = math.isqrt(4 * m - 1)
        for k in range(2 * r + 1):
            N = 4 * m - (k - r) ** 2
            assert 0 < N <= NMAX
            assert shape_count6(p, N) == hp6(p, N), (p, N)
        tr12 = sum((6 // w[i]) * sh[i][m] for i in range(h))
        assert tr12 == 12 * sum(Fraction(sh[i][m], 2 * w[i]) for i in range(h))
        assert tr12 == shape_side12(p, m), (p, m, tr12, shape_side12(p, m))
        total += 1
    emit_level(p, h, w, sh)
print(f"TRACE FORMULA CHECKS PASSED: {total} pairs (p, m), {len(LEVELS)} levels, M = {M}")
