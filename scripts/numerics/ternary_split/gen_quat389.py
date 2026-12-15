"""389: the quaternion data behind Gross389*/Level389*, as integer certificates for Lean.

Generator for tau-track/TauTrack/TernarySplit/Quat389*.lean, Level389All*.lean and Brandt389*.lean.

The algebra is B = (-2, -389)_Q (i^2 = -2, j^2 = -389, k = ij), Lean `ℍ[ℚ, -2, 0, -389]`.  From the
exact computation of scripts/numerics/bocherer389/qalg.py (Pizer's maximal order O_0, the 33 left
O_0-ideal classes I_i by 2-neighbours, their right orders O_i, the lattices I_i^-1 I_j) it writes:

  orders     Quat389Orders.lean: for each i a basis 1, b_1, b_2, b_3 of O_i with
             b_m - conj(b_m) = tau_m, tau the basis of Gross's lattice behind S389_i
             (Gross389Forms.lean, recomputed and compared here); the multiplication table;
             a basis of I_i; the certificates that O_0 I_i ⊆ I_i, I_i O_i ⊆ I_i and that
             conj(I_i) I_i / n_i ⊆ O_i, I_i conj(I_i) / n_i ⊆ O_0 with 1 in their spans.
  pairs      Quat389PairNN.lean (pairs with an existing L389_i_j) and Level389AllPairNN.lean (new
             pairs): the basis of I_i^-1 I_j behind L389_i_j (the LLL basis of
             gen_level389_glue.py), and the certificates of QuatGlue.ofZ and of
             I_i^-1 I_j = conj(I_i) I_j / n_i.
  theta      Brandt389ThetaNN.lean: r_{ij}(2m), m <= 65, by packed histograms.

Every identity is checked here in exact arithmetic before it is written.

Usage:  gen_quat389.py orders
        gen_quat389.py pairs <name> <i,j> ...
        gen_quat389.py theta <name> <i,j> ...
Writes into $TERNARY_OUT (default: out/ next to this script).

Run: systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
         ~/Math/.venv/bin/python -I gen_quat389.py ...
"""
import os as _os
import re
import sys
import json
import math
import time
from fractions import Fraction as Fr

HERE = _os.path.dirname(_os.path.abspath(__file__))
REPO = _os.path.abspath(_os.path.join(HERE, '..', '..', '..'))
OUT = _os.environ.get('TERNARY_OUT', _os.path.join(HERE, 'out'))
_os.makedirs(OUT, exist_ok=True)
sys.path.insert(0, _os.path.join(REPO, 'scripts', 'numerics', 'bocherer389'))
import qalg  # noqa: E402
from qalg import pari, pmat, conj  # noqa: E402

p = 389
A_, B_ = -2, -389          # i^2 = A_, j^2 = B_ (Lean c₁, c₃)
T0 = time.time()
LEAN = _os.path.join(REPO, 'tau-track', 'TauTrack', 'TernarySplit')


def say(*a):
    print(f"[{time.time() - T0:7.1f}s]", *a, file=sys.stderr, flush=True)


# ---------------------------------------------------------------- integer quaternion arithmetic
def mulZ(x, y):
    a, b = A_, B_
    return (x[0]*y[0] + a*x[1]*y[1] + b*x[2]*y[2] - a*b*x[3]*y[3],
            x[0]*y[1] + x[1]*y[0] - b*x[2]*y[3] + b*x[3]*y[2],
            x[0]*y[2] + x[2]*y[0] + a*x[1]*y[3] - a*x[3]*y[1],
            x[0]*y[3] + x[3]*y[0] + x[1]*y[2] - x[2]*y[1])


def conjZ(x):
    return (x[0], -x[1], -x[2], -x[3])


def polZ(x, y):
    a, b = A_, B_
    return x[0]*y[0] - a*x[1]*y[1] - b*x[2]*y[2] + a*b*x[3]*y[3]


def sc(k, v):
    return tuple(k*c for c in v)


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


def sub(u, v):
    return tuple(x - y for x, y in zip(u, v))


def comb4(c, M):
    out = (0, 0, 0, 0)
    for r in range(4):
        out = add(out, sc(c[r], M[r]))
    return out


def lcm(a, b):
    return a*b // math.gcd(a, b)


def denom(vecs):
    d = 1
    for v in vecs:
        for c in v:
            d = lcm(d, Fr(c).denominator)
    return d


def to_int(vecs, d):
    out = []
    for v in vecs:
        w = tuple(Fr(c) * d for c in v)
        assert all(x.denominator == 1 for x in w)
        out.append(tuple(int(x) for x in w))
    return out


def solve_int(M, v):
    """Integer x with sum_r x_r M_r = v (M: 4 rational rows of full rank)."""
    Mat = pari.matrix(4, 4, [str(Fr(M[r][c])) for c in range(4) for r in range(4)])
    sol = pari.matsolve(Mat, pari.matrix(4, 1, [str(Fr(x)) for x in v]))
    out = [Fr(str(sol[r, 0])) for r in range(4)]
    assert all(x.denominator == 1 for x in out), (M, v, out)
    return [int(x) for x in out]


def span_coeffs(gens, M):
    """Integer y (len(gens) x 4) with M_u = sum_g y[u][g] gens[g]; gens must span the lattice M."""
    coords = [solve_int(M, g) for g in gens]     # each generator in the basis M
    n = len(gens)
    C = pari.matrix(4, n, [coords[g][r] for r in range(4) for g in range(n)])
    res = pari.mathnf(C, 1)
    H, U = res[0], res[1]
    Hm = from_p(H)
    assert Hm == [[int(r == c) for c in range(4)] for r in range(4)], Hm
    Um = from_p(U)
    # C * U = [0 | H] with H = 1: the last four columns of U express the basis vectors
    ys = [[Um[g][n - 4 + u] for g in range(n)] for u in range(4)]
    for u in range(4):
        tot = [0, 0, 0, 0]
        for g in range(n):
            for r in range(4):
                tot[r] += ys[u][g] * coords[g][r]
        assert tot == [int(r == u) for r in range(4)]
    return ys


def from_p(Mt):
    return [[int(Mt[i, j]) for j in range(int(pari.matsize(Mt)[1]))]
            for i in range(int(pari.matsize(Mt)[0]))]


# ---------------------------------------------------------------- the quaternionic data
Q = qalg.Level(p)
B = Q.B
h = Q.h
assert h == 33
assert (B.a, B.b) == (-A_, -B_)
say("level", p, "h", h)

forms = open(_os.path.join(LEAN, 'Gross389Forms.lean')).read()


def lean_S(i):
    m = re.search(rf"def S389_{i} : Matrix \(Fin 3\) \(Fin 3\) ℤ := !!\[([^\]]*)\]", forms)
    return [[int(x) for x in r.split(',')] for r in m.group(1).split(';')]


Sbasis, S = [], []
for i, Or in enumerate(Q.right_orders):
    Sb, G = qalg.gross_lattice(B, Or)
    Gr, U = qalg.lll_gram(G)
    basis = [tuple(sum(Fr(U[l][k]) * Sb[l][c] for l in range(3)) for c in range(4))
             for k in range(3)]
    Si = [[x // 2 for x in r] for r in Gr]
    assert [[B.tr_pair(x, y) for y in basis] for x in basis] == Gr
    assert Si == lean_S(i), i
    Sbasis.append(basis)
    S.append(Si)
say("Gross lattices agree with Gross389Forms.lean")

ONE = (Fr(1), Fr(0), Fr(0), Fr(0))


def order_basis(i):
    """1, b_1, b_2, b_3 with b_m = (tau_m + s_m)/2 in O_i, s_m in {0, 1}."""
    Or = Q.right_orders[i]
    bs = [ONE]
    for m in range(3):
        tau = Sbasis[i][m]
        ok = []
        for s in (0, 1):
            cand = tuple(Fr(tau[c] + (s if c == 0 else 0)) / 2 for c in range(4))
            if qalg.lat(list(Or) + [cand]) == Or:
                ok.append(cand)
        assert len(ok) == 1, (i, m, ok)
        bs.append(ok[0])
    assert qalg.lat(bs) == Or, i
    return bs


def lll_basis(L, n):
    """An LLL basis of the lattice L for the form 2 nrd / n, with its Gram matrix."""
    G0 = qalg.int_gram(B, L, 1 / Fr(n))
    G, U = qalg.lll_gram(G0)
    basis = [tuple(sum(Fr(U[l][k]) * L[l][c] for l in range(4)) for c in range(4))
             for k in range(4)]
    return basis, G


def mul_table(bM, bN, bT, dM, dN, dT, MI, NI, TI):
    """X[r][s] with (dM dN) * sum_t X T_t = dT * mulZ(M_r, N_s)."""
    X = []
    for r in range(4):
        row = []
        for s in range(4):
            prod = B.mul(bM[r], bN[s])
            x = solve_int(bT, prod)
            assert sc(dM * dN, comb4(x, TI)) == sc(dT, mulZ(MI[r], NI[s]))
            row.append(x)
        X.append(row)
    return X


def star_mul_table(num, den, dM, MI, dN, NI, dT, TI, bT, left_conj=True):
    X = []
    for r in range(4):
        row = []
        for t in range(4):
            if left_conj:
                w = mulZ(conjZ(MI[r]), NI[t])
            else:
                w = mulZ(MI[r], conjZ(NI[t]))
            el = tuple(Fr(num * c, den * dM * dN) for c in w)
            x = solve_int(bT, el)
            assert sc(den * dM * dN, comb4(x, TI)) == sc(dT, sc(num, w))
            row.append(x)
        X.append(row)
    return X


def one_coeffs(num, den, dM, MI, dN, NI, bT, left_conj=True):
    """c[r][t] with 1 = sum c_rt (num/den) * conj(M_r) N_t (or M_r conj(N_t))."""
    gens, raw = [], []
    for r in range(4):
        for t in range(4):
            w = mulZ(conjZ(MI[r]), NI[t]) if left_conj else mulZ(MI[r], conjZ(NI[t]))
            raw.append(w)
            gens.append(tuple(Fr(num * c, den * dM * dN) for c in w))
    ys = span_coeffs(gens, bT)
    one_coords = solve_int(bT, ONE)
    c = [0] * 16
    for u in range(4):
        for g in range(16):
            c[g] += one_coords[u] * ys[u][g]
    tot = (0, 0, 0, 0)
    for g in range(16):
        tot = add(tot, sc(c[g], sc(num, raw[g])))
    assert sc(den * dM * dN, (1, 0, 0, 0)) == tot
    return [[c[4*r + t] for t in range(4)] for r in range(4)]


# orders and ideals
ORD, IDL = [], []
for i in range(h):
    bs = order_basis(i)
    dO = denom(bs)
    OM = to_int(bs, dO)
    tau = Sbasis[i]
    eT = denom(tau)
    T = to_int(tau, eT)
    ORD.append(dict(b=bs, d=dO, M=OM, e=eT, T=T))
    I = Q.reps[i]
    n = Q.norms[i]
    assert Fr(n).denominator == 1
    n = int(n)
    Ib, IG = lll_basis(I, n)
    dI = denom(Ib)
    IM = to_int(Ib, dI)
    IDL.append(dict(b=Ib, d=dI, M=IM, n=n, G=IG))
say("bases")


def check_orders():
    for i in range(h):
        o = ORD[i]
        # traces
        for l in range(4):
            assert (2 * o['M'][l][0]) % o['d'] == 0
        # Gross basis: e (M_{m+1} - conj M_{m+1}) = d T_m
        for m in range(3):
            assert sc(o['e'], sub(o['M'][m+1], conjZ(o['M'][m+1]))) == sc(o['d'], o['T'][m])
        # norm form
        for r in range(3):
            for s in range(3):
                assert S[i][r][s] * o['e']**2 == polZ(o['T'][r], o['T'][s])
        assert o['M'][0] == (o['d'], 0, 0, 0)


check_orders()


# ---------------------------------------------------------------- Lean printing
def v4(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def m44(M):
    return "!![" + "; ".join(", ".join(str(x) for x in r) for r in M) + "]"


def m34(M):
    return "![" + ", ".join(v4(r) for r in M) + "]"


def t444(X):
    return "![" + ",\n    ".join("![" + ", ".join(v4(x) for x in row) + "]" for row in X) + "]"


def t44(c):
    return "![" + ", ".join(v4(r) for r in c) + "]"


HDR_OPEN = """open Quaternion Matrix

namespace TauTrack.TernarySplit.Quat389

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.Gross389
"""


def write_orders():
    F = ["""import TauTrack.TernarySplit.Quat389Basic
import TauTrack.TernarySplit.Level389Base
import TauTrack.TernarySplit.Pizer

/-!
# The 33 maximal orders of level 389 and Gross's lattices `S389_i`

The algebra is `B389 = ℍ[ℚ, −2, 0, −389]` (`i² = −2`, `j² = −389`), ramified at `389` and `∞`
(`389 = 8·48 + 5`). `O_0` is Pizer's maximal order (`order389_zero_eq_pizer`: the lattice of
`Pizer.b5 48`); `I_0 = O_0, I_1, …, I_32` are the left `O_0`-ideal classes found by 2-neighbours,
and `O_i` is the right order of `I_i`.

For every `i : Fin 33`:

* `ordB389 i`: a basis `1, b₁, b₂, b₃` of `O_i` with `bₘ − b̄ₘ = tau389 i m`, and
  `order389 i : Subring B389` (closure under multiplication: one integer multiplication table per
  order, `mul389_i`).
* `gross389 i`: **Gross's lattice `{z ∈ ℤ + 2O_i : tr z = 0}` is `⊕ ℤ tau389 i m`**, and
  `norm_tau389 i`: **`S389_i` is the Gram matrix of `nrd` on that basis**,
  `tf S389_i y = nrd (Σ yₘ τₘ)`.
* `ideal389 i`: the lattice `I_i` (basis `idB389 i`, reduced norm `nI389 i`);
  `leftOrder_ideal389 i`: `{x : x I_i ⊆ I_i} = O_0`, and `rightOrder_ideal389 i`:
  `{x : I_i x ⊆ I_i} = O_i`.

Every identity is an identity of integer vectors checked by one kernel evaluation
(`Quat389Basic.lean`). Generated by `scripts/numerics/ternary_split/gen_quat389.py`.

Classical links (recalled): Pizer's maximal orders (Pizer 1980), Gross's ternary lattices
(Gross 1987), the left ideal classes of a maximal order (Eichler). No novelty is claimed.
-/

""" + HDR_OPEN + """
/-- The definite quaternion algebra ramified at `389` and `∞`. -/
abbrev B389 := ℍ[ℚ, -2, 0, -389]

theorem c₁_389 : (-2 : ℚ) = ((-2 : ℤ) : ℚ) := by norm_num

theorem c₃_389 : (-389 : ℚ) = ((-389 : ℤ) : ℚ) := by norm_num
"""]
    for i in range(h):
        o, I = ORD[i], IDL[i]
        X = mul_table(o['b'], o['b'], o['b'], o['d'], o['d'], o['d'], o['M'], o['M'], o['M'])
        tr = [2 * o['M'][l][0] // o['d'] for l in range(4)]
        X0I = mul_table(ORD[0]['b'], I['b'], I['b'], ORD[0]['d'], I['d'], I['d'],
                        ORD[0]['M'], I['M'], I['M'])
        XIO = mul_table(I['b'], o['b'], I['b'], I['d'], o['d'], I['d'], I['M'], o['M'], I['M'])
        YR = star_mul_table(1, I['n'], I['d'], I['M'], I['d'], I['M'], o['d'], o['M'], o['b'], True)
        CR = one_coeffs(1, I['n'], I['d'], I['M'], I['d'], I['M'], o['b'], True)
        YL = star_mul_table(1, I['n'], I['d'], I['M'], I['d'], I['M'], ORD[0]['d'], ORD[0]['M'],
                            ORD[0]['b'], False)
        CL = one_coeffs(1, I['n'], I['d'], I['M'], I['d'], I['M'], ORD[0]['b'], False)
        o.update(X=X, tr=tr)
        I.update(X0I=X0I, XIO=XIO, YR=YR, CR=CR, YL=YL, CL=CL)
        F.append(f"""
/-! ### `O_{i}` and `I_{i}` -/

/-- `{o['d']}·(1, b₁, b₂, b₃)`, the basis of `O_{i}`. -/
def OM389_{i} : Matrix (Fin 4) (Fin 4) ℤ := {m44(o['M'])}

/-- `{o['e']}·τ`, the basis of Gross's lattice of `O_{i}`. -/
def T389_{i} : Fin 3 → Fin 4 → ℤ := {m34(o['T'])}

/-- `{I['d']}·(basis of I_{i})`; `nrd I_{i} = {I['n']}`. -/
def IM389_{i} : Matrix (Fin 4) (Fin 4) ℤ := {m44(I['M'])}

/-- The multiplication table of `O_{i}`. -/
def X389_{i} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(X)}

/-- `O_0·I_{i} ⊆ I_{i}`. -/
def XL389_{i} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(X0I)}

/-- `I_{i}·O_{i} ⊆ I_{i}`. -/
def XR389_{i} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(XIO)}

/-- `Ī_{i} I_{i} / n ⊆ O_{i}`. -/
def YR389_{i} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(YR)}

/-- `1 ∈ Ī_{i} I_{i} / n`. -/
def CR389_{i} : Fin 4 → Fin 4 → ℤ := {t44(CR)}

/-- `I_{i} Ī_{i} / n ⊆ O_0`. -/
def YL389_{i} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(YL)}

/-- `1 ∈ I_{i} Ī_{i} / n`. -/
def CL389_{i} : Fin 4 → Fin 4 → ℤ := {t44(CL)}

theorem mul389_{i} :
    MulCert (-2) (-389) {o['d']} OM389_{i} {o['d']} OM389_{i} {o['d']} OM389_{i} X389_{i} := by
  decide +kernel

theorem leftMul389_{i} :
    MulCert (-2) (-389) {ORD[0]['d']} OM389_0 {I['d']} IM389_{i} {I['d']} IM389_{i} XL389_{i} := by
  decide +kernel

theorem rightMul389_{i} :
    MulCert (-2) (-389) {I['d']} IM389_{i} {o['d']} OM389_{i} {I['d']} IM389_{i} XR389_{i} := by
  decide +kernel

theorem rightIn389_{i} :
    StarMulCert (-2) (-389) 1 {I['n']} {I['d']} IM389_{i} {I['d']} IM389_{i} {o['d']} OM389_{i}
      YR389_{i} := by
  decide +kernel

theorem rightOne389_{i} :
    StarOneCert (-2) (-389) 1 {I['n']} {I['d']} IM389_{i} {I['d']} IM389_{i} CR389_{i} := by
  decide +kernel

theorem leftIn389_{i} :
    MulStarCert (-2) (-389) 1 {I['n']} {I['d']} IM389_{i} {I['d']} IM389_{i} {ORD[0]['d']} OM389_0
      YL389_{i} := by
  decide +kernel

theorem leftOne389_{i} :
    MulStarOneCert (-2) (-389) 1 {I['n']} {I['d']} IM389_{i} {I['d']} IM389_{i} CL389_{i} := by
  decide +kernel
""")
        say("order", i)
    F.append(fin33_section())
    F.append("\nend TauTrack.TernarySplit.Quat389\n")
    open(_os.path.join(OUT, 'Quat389Orders.lean'), 'w').write("".join(F))
    json.dump(dict(orders=[dict(d=o['d'], M=o['M'], e=o['e'], T=o['T']) for o in ORD],
                   ideals=[dict(d=I['d'], M=I['M'], n=I['n']) for I in IDL]),
              open(_os.path.join(OUT, 'quat389_orders.json'), 'w'))
    say("wrote Quat389Orders.lean")


def vec33(name):
    return "![" + ", ".join(f"{name}_{i}" for i in range(h)) + "]"


def agg(thm, stmt):
    """A Fin 33 statement from the 33 instances `thm_i`."""
    lines = [f"theorem {thm} (i : Fin 33) :\n    {stmt} := by", "  fin_cases i"]
    lines += [f"  · exact {thm}_{i}" for i in range(h)]
    return "\n".join(lines) + "\n"


def fin33_section():
    dO = [o['d'] for o in ORD]
    eT = [o['e'] for o in ORD]
    dI = [I['d'] for I in IDL]
    nI = [I['n'] for I in IDL]
    tr = [o['tr'] for o in ORD]
    odd = [next(k for k in range(3) if S[i][k][k] % 2) for i in range(h)]
    out = f"""
/-! ### The 33 orders and ideals -/

/-- Denominators of the order bases. -/
def dO389 : Fin 33 → ℤ := {v4(dO)}

/-- Denominators of the Gross bases. -/
def eT389 : Fin 33 → ℤ := {v4(eT)}

/-- Denominators of the ideal bases. -/
def dI389 : Fin 33 → ℤ := {v4(dI)}

/-- **The reduced norms `nrd I_i`.** -/
def nI389 : Fin 33 → ℕ := {v4(nI)}

/-- The reduced traces of the order bases. -/
def trO389 : Fin 33 → Fin 4 → ℤ := ![{", ".join(v4(t) for t in tr)}]

/-- An index `k` with `S389_i k k` odd. -/
def oddS389 : Fin 33 → Fin 3 := {v4(odd)}

/-- The order bases (times `dO389 i`). -/
def OM389 : Fin 33 → Matrix (Fin 4) (Fin 4) ℤ := {vec33('OM389')}

/-- The Gross bases (times `eT389 i`). -/
def T389 : Fin 33 → Fin 3 → Fin 4 → ℤ := {vec33('T389')}

/-- The ideal bases (times `dI389 i`). -/
def IM389 : Fin 33 → Matrix (Fin 4) (Fin 4) ℤ := {vec33('IM389')}

def X389 : Fin 33 → Fin 4 → Fin 4 → Fin 4 → ℤ := {vec33('X389')}
def XL389 : Fin 33 → Fin 4 → Fin 4 → Fin 4 → ℤ := {vec33('XL389')}
def XR389 : Fin 33 → Fin 4 → Fin 4 → Fin 4 → ℤ := {vec33('XR389')}
def YR389 : Fin 33 → Fin 4 → Fin 4 → Fin 4 → ℤ := {vec33('YR389')}
def CR389 : Fin 33 → Fin 4 → Fin 4 → ℤ := {vec33('CR389')}
def YL389 : Fin 33 → Fin 4 → Fin 4 → Fin 4 → ℤ := {vec33('YL389')}
def CL389 : Fin 33 → Fin 4 → Fin 4 → ℤ := {vec33('CL389')}

/-- **The basis `1, b₁, b₂, b₃` of the order `O_i`.** -/
def ordB389 (i : Fin 33) (r : Fin 4) : B389 := qv (dO389 i) (OM389 i r)

/-- **The basis `τ₀, τ₁, τ₂` of Gross's lattice of `O_i`.** -/
def tau389 (i : Fin 33) (m : Fin 3) : B389 := qv (eT389 i) (T389 i m)

/-- **The basis of the left ideal `I_i`.** -/
def idB389 (i : Fin 33) (r : Fin 4) : B389 := qv (dI389 i) (IM389 i r)

theorem dO389_ne : ∀ i, dO389 i ≠ 0 := by decide

theorem eT389_ne : ∀ i, eT389 i ≠ 0 := by decide

theorem dI389_ne : ∀ i, dI389 i ≠ 0 := by decide

theorem nI389_ne : ∀ i, ((nI389 i : ℕ) : ℤ) ≠ 0 := by decide

theorem OM389_zero : ∀ i, OM389 i 0 = ![dO389 i, 0, 0, 0] := by decide +kernel

theorem tr389 : ∀ i l, 2 * OM389 i l 0 = trO389 i l * dO389 i := by decide +kernel

theorem grossCert389 : ∀ i (m : Fin 3),
    eT389 i • (OM389 i m.succ - conjZ (OM389 i m.succ)) = dO389 i • T389 i m := by
  decide +kernel

theorem norm389 : ∀ i, NormCert (-2) (-389) (eT389 i) (T389 i) (S389 i) := by decide +kernel

theorem odd389 : ∀ i, ¬ 2 ∣ S389 i (oddS389 i) (oddS389 i) := by decide +kernel

"""
    out += agg('mul389', "MulCert (-2) (-389) (dO389 i) (OM389 i) (dO389 i) (OM389 i) (dO389 i) "
               "(OM389 i) (X389 i)") + "\n"
    out += agg('leftMul389', "MulCert (-2) (-389) (dO389 0) (OM389 0) (dI389 i) (IM389 i) "
               "(dI389 i) (IM389 i) (XL389 i)") + "\n"
    out += agg('rightMul389', "MulCert (-2) (-389) (dI389 i) (IM389 i) (dO389 i) (OM389 i) "
               "(dI389 i) (IM389 i) (XR389 i)") + "\n"
    out += agg('rightIn389', "StarMulCert (-2) (-389) 1 (nI389 i) (dI389 i) (IM389 i) (dI389 i) "
               "(IM389 i) (dO389 i) (OM389 i) (YR389 i)") + "\n"
    out += agg('rightOne389', "StarOneCert (-2) (-389) 1 (nI389 i) (dI389 i) (IM389 i) (dI389 i) "
               "(IM389 i) (CR389 i)") + "\n"
    out += agg('leftIn389', "MulStarCert (-2) (-389) 1 (nI389 i) (dI389 i) (IM389 i) (dI389 i) "
               "(IM389 i) (dO389 0) (OM389 0) (YL389 i)") + "\n"
    out += agg('leftOne389', "MulStarOneCert (-2) (-389) 1 (nI389 i) (dI389 i) (IM389 i) "
               "(dI389 i) (IM389 i) (CL389 i)") + "\n"
    PZ = [(4, 0, 0, 0), (2, 0, 2, 2), (0, 1, 2, 1), (0, 0, 4, 0)]
    bPZ = [tuple(Fr(c, 4) for c in r) for r in PZ]
    d0, M0, b0 = ORD[0]['d'], ORD[0]['M'], ORD[0]['b']
    PZC = [solve_int(b0, x) for x in bPZ]
    ZPC = [solve_int(bPZ, x) for x in b0]
    for r in range(4):
        assert sc(4, comb4(PZC[r], M0)) == sc(d0, PZ[r])
        assert sc(d0, comb4(ZPC[r], PZ)) == sc(4, M0[r])
    out += f"""
/-- Pizer's basis in the basis of `O_0`. -/
def PZC389 : Fin 4 → Fin 4 → ℤ := {t44(PZC)}

/-- The basis of `O_0` in Pizer's basis. -/
def ZPC389 : Fin 4 → Fin 4 → ℤ := {t44(ZPC)}
"""
    out += r"""
theorem det389 (i : Fin 33) : (S389 i).det = 4 * ((389 : ℕ) : ℤ) ^ 2 := by
  rw [Matrix.det_fin_three]
  revert i
  decide +kernel

/-! ### The orders -/

theorem ordB389_zero (i : Fin 33) : ordB389 i 0 = 1 := by
  rw [ordB389, OM389_zero, ← qv_one]
  exact qv_eq_qv (dO389_ne i) one_ne_zero (by simp)

theorem ordB389_mul_mem (i : Fin 33) (r s : Fin 4) :
    ordB389 i r * ordB389 i s ∈ latt (ordB389 i) :=
  MulCert.mem c₁_389 c₃_389 (dO389_ne i) (dO389_ne i) (dO389_ne i) (mul389 i) r s

theorem two_re_ordB389 (i : Fin 33) (l : Fin 4) : 2 * (ordB389 i l).re = trO389 i l :=
  two_re_qv (dO389_ne i) (tr389 i l)

/-- **The maximal order `O_i`** (the right order of `I_i`, `rightOrder_ideal389`). -/
def order389 (i : Fin 33) : Subring B389 :=
  order (ordB389 i) (ordB389_zero i) (ordB389_mul_mem i)

theorem coe_order389 (i : Fin 33) :
    (order389 i : Set B389) = (latt (ordB389 i) : Set B389) := rfl

theorem star_mem_order389 (i : Fin 33) {x : B389} (hx : x ∈ order389 i) : star x ∈ order389 i :=
  star_mem_latt (ordB389_zero i) (two_re_ordB389 i) hx

theorem grossBasis_ordB389 (i : Fin 33) (m : Fin 3) : grossBasis (ordB389 i) m = tau389 i m := by
  show grossBasis (fun r ↦ qv (dO389 i) (OM389 i r)) m = _
  rw [grossBasis_qv]
  exact qv_eq_qv (dO389_ne i) (eT389_ne i) (grossCert389 i m)

/-- **Gross's lattice of `O_i`**: `{z ∈ ℤ + 2O_i : tr z = 0} = ⊕ ℤ τ_m`. -/
theorem gross389 (i : Fin 33) :
    grossLatt (order389 i : Set B389) =
      Set.range fun y : Fin 3 → ℤ ↦ ∑ m, ((y m : ℤ) : ℚ) • tau389 i m := by
  have h := grossLatt_eq (ordB389 i) (ordB389_zero i) (two_re_ordB389 i)
  simp only [grossBasis_ordB389] at h
  exact h

/-- **`S389_i` is the norm form of Gross's lattice of `O_i`**: `tf S389_i y = nrd (Σ yₘ τₘ)`. -/
theorem norm_tau389 (i : Fin 33) (y₀ y₁ y₂ : ℤ) :
    (tf (S389 i) y₀ y₁ y₂ : ℚ) =
      qnrd ((y₀ : ℚ) • tau389 i 0 + (y₁ : ℚ) • tau389 i 1 + (y₂ : ℚ) • tau389 i 2) :=
  tf_eq_qnrd_of_polZ (-2) (-389) c₁_389 c₃_389 (eT389_ne i) (norm389 i) y₀ y₁ y₂

/-! ### The ideals -/

/-- **The left `O_0`-ideal `I_i`.** -/
def ideal389 (i : Fin 33) : AddSubgroup B389 := latt (idB389 i)

theorem order_mul_ideal389 (i : Fin 33) (r t : Fin 4) :
    ordB389 0 r * idB389 i t ∈ ideal389 i :=
  MulCert.mem c₁_389 c₃_389 (dO389_ne 0) (dI389_ne i) (dI389_ne i) (leftMul389 i) r t

theorem ideal_mul_order389 (i : Fin 33) (r t : Fin 4) :
    idB389 i r * ordB389 i t ∈ ideal389 i :=
  MulCert.mem c₁_389 c₃_389 (dI389_ne i) (dO389_ne i) (dI389_ne i) (rightMul389 i) r t

/-- `Ī_i I_i / nrd(I_i) ⊆ O_i`. -/
theorem star_ideal_mul389 (i : Fin 33) (r t : Fin 4) :
    (((1 : ℤ) : ℚ) / ((nI389 i : ℕ) : ℤ)) • (star (idB389 i r) * idB389 i t) ∈ latt (ordB389 i) :=
  StarMulCert.mem c₁_389 c₃_389 (nI389_ne i) (dI389_ne i) (dI389_ne i) (dO389_ne i)
    (rightIn389 i) r t

/-- `I_i Ī_i / nrd(I_i) ⊆ O_0`. -/
theorem ideal_mul_star389 (i : Fin 33) (r t : Fin 4) :
    (((1 : ℤ) : ℚ) / ((nI389 i : ℕ) : ℤ)) • (idB389 i r * star (idB389 i t)) ∈ latt (ordB389 0) :=
  MulStarCert.mem c₁_389 c₃_389 (nI389_ne i) (dI389_ne i) (dI389_ne i) (dO389_ne 0)
    (leftIn389 i) r t

theorem one_star_ideal389 (i : Fin 33) :
    (1 : B389) = ∑ r, ∑ t, ((CR389 i r t : ℤ) : ℚ) •
      ((((1 : ℤ) : ℚ) / ((nI389 i : ℕ) : ℤ)) • (star (idB389 i r) * idB389 i t)) :=
  StarOneCert.eq c₁_389 c₃_389 (nI389_ne i) (dI389_ne i) (dI389_ne i) (rightOne389 i)

theorem one_ideal_star389 (i : Fin 33) :
    (1 : B389) = ∑ r, ∑ t, ((CL389 i r t : ℤ) : ℚ) •
      ((((1 : ℤ) : ℚ) / ((nI389 i : ℕ) : ℤ)) • (idB389 i r * star (idB389 i t))) :=
  MulStarOneCert.eq c₁_389 c₃_389 (nI389_ne i) (dI389_ne i) (dI389_ne i) (leftOne389 i)

/-- **The right order of `I_i` is `O_i`.** -/
theorem rightOrder_ideal389 (i : Fin 33) :
    {x | ∀ y ∈ ideal389 i, y * x ∈ ideal389 i} = (order389 i : Set B389) :=
  rightOrder_eq (ideal_mul_order389 i) (star_ideal_mul389 i) ⟨_, one_star_ideal389 i⟩

/-- **The left order of `I_i` is `O_0`.** -/
theorem leftOrder_ideal389 (i : Fin 33) :
    {x | ∀ y ∈ ideal389 i, x * y ∈ ideal389 i} = (order389 0 : Set B389) :=
  leftOrder_eq (order_mul_ideal389 i) (ideal_mul_star389 i) ⟨_, one_ideal_star389 i⟩

/-! ### Pizer's order -/

/-- Pizer's basis `1, (1 + j + k)/2, (i + 2j + k)/4, j` in `B389`. -/
def pz389 (r : Fin 4) : B389 := qv 4 (!![4, 0, 0, 0; 2, 0, 2, 2; 0, 1, 2, 1; 0, 0, 4, 0] r)

/-- `pz389` has the coordinates of `Pizer.b5 48` (`8·48 + 5 = 389`). -/
theorem pz389_coords (r : Fin 4) :
    (pz389 r).re = (Pizer.b5 48 r).re ∧ (pz389 r).imI = (Pizer.b5 48 r).imI ∧
      (pz389 r).imJ = (Pizer.b5 48 r).imJ ∧ (pz389 r).imK = (Pizer.b5 48 r).imK := by
  fin_cases r <;> norm_num [pz389, qv, Pizer.b5]

theorem pz389_le : LattLeCert (dO389 0) (OM389 0) 4
    !![4, 0, 0, 0; 2, 0, 2, 2; 0, 1, 2, 1; 0, 0, 4, 0] PZC389 := by
  decide +kernel

theorem ordB389_zero_le : LattLeCert 4 !![4, 0, 0, 0; 2, 0, 2, 2; 0, 1, 2, 1; 0, 0, 4, 0]
    (dO389 0) (OM389 0) ZPC389 := by
  decide +kernel

/-- **`O_0` is Pizer's maximal order.** -/
theorem order389_zero_eq_pizer : latt (ordB389 0) = latt pz389 :=
  le_antisymm (latt_le_ofZ (by decide) (dO389_ne 0) ordB389_zero_le)
    (latt_le_ofZ (dO389_ne 0) (by decide) pz389_le)
"""
    return out



# ---------------------------------------------------------------- pairs
PI = [0, 0, 0, 1, 1, 2]
PJ = [1, 2, 3, 2, 3, 3]


def existing_pairs():
    """{(i, j): module} for the lattices L389_i_j already in Level389*.lean."""
    out = {}
    for fn in sorted(_os.listdir(LEAN)):
        if not (fn.startswith('Level389Pair') or fn.startswith('Level389Row0')) or \
                fn.startswith('Level389All'):
            continue
        txt = open(_os.path.join(LEAN, fn)).read()
        for m in re.finditer(r"def L389_(\d+)_(\d+) : EvenQuatGram 389", txt):
            out[(int(m.group(1)), int(m.group(2)))] = fn[:-5]
    return out


def parse_existing(mod, i, j):
    txt = open(_os.path.join(LEAN, mod + '.lean')).read()
    X = f"389_{i}_{j}"
    g = re.search(rf"def L{X} : EvenQuatGram 389 where\s*G := !!\[([^\]]*)\]", txt).group(1)
    G = [[int(x) for x in r.split(',')] for r in g.split(';')]
    io = re.search(rf"def iota{X} : Matrix \(Fin 6\) \(Fin 6\) ℤ :=\s*!!\[([^\]]*)\]", txt).group(1)
    iota = [[int(x) for x in r.split(',')] for r in io.split(';')]
    mu = [int(x) for x in re.search(rf"def mu{X} : Fin 6 → ℤ := !\[([^\]]*)\]", txt).group(1).split(',')]
    c = int(re.search(rf"theorem sq₁{X} :\s*S389_{i} - \((-?\d+) : ℤ\)", txt).group(1))
    return dict(G=G, iota=iota, mu=mu, c=c)


def coords3(Sb, u):
    assert u[0] == 0, u
    Mt = pari.matrix(3, 3, [str(Sb[c][r + 1]) for r in range(3) for c in range(3)])
    sol = pari.matsolve(Mt, pari.matrix(3, 1, [str(u[r + 1]) for r in range(3)]))
    out = [Fr(str(sol[r, 0])) for r in range(3)]
    assert all(x.denominator == 1 for x in out), (u, out)
    return [int(x) for x in out]


def rank1(Sm):
    for k in range(3):
        if Sm[k][k] % p:
            c = Sm[k][k] % p
            mu = [(Sm[k][l] * pow(c, -1, p)) % p for l in range(3)]
            assert all((Sm[a][b] - c * mu[a] * mu[b]) % p == 0 for a in range(3) for b in range(3))
            return mu, c
    raise ValueError


def ldl(G):
    n = len(G)
    Gf = [[Fr(x) for x in row] for row in G]
    d = [Fr(0)] * n
    L = [[Fr(0)] * n for _ in range(n)]
    for k in range(n):
        d[k] = Gf[k][k] - sum(L[j][k] ** 2 * d[j] for j in range(k))
        assert d[k] > 0
        for l in range(k + 1, n):
            L[k][l] = (Gf[k][l] - sum(L[j][k] * L[j][l] * d[j] for j in range(k))) / d[k]
    return d, L


def pair_data(i, j):
    M = Q.lattice(i, j)
    n = Fr(qalg.lat_nrd(B, M))
    assert qalg.lat_scale(qalg.lat_conj(M), Fr(Q.norms[i]) / Fr(Q.norms[j])) == Q.lattice(j, i)
    basis, G = lll_basis(M, n)
    assert int(pari.matdet(pmat(G))) == p * p
    dP = denom(basis)
    P = to_int(basis, dP)
    nn, nd = n.numerator, n.denominator
    for r in range(4):
        for s_ in range(4):
            assert G[r][s_] * dP**2 * nn == 2 * nd * polZ(P[r], P[s_])
    # the gluing
    cols = []
    for k in range(6):
        x, y = basis[PI[k]], basis[PJ[k]]
        u = tuple(Fr(c) / n for c in (a - b for a, b in zip(B.mul(x, conj(y)), B.mul(y, conj(x)))))
        v = tuple(Fr(c) / n for c in (a - b for a, b in zip(B.mul(conj(x), y), B.mul(conj(y), x))))
        cols.append(coords3(Sbasis[i], u) + coords3(Sbasis[j], v))
    iota = [[cols[k][r] for k in range(6)] for r in range(6)]
    oi, oj = ORD[i], ORD[j]
    for k in range(6):
        uL = sub(mulZ(P[PI[k]], conjZ(P[PJ[k]])), mulZ(P[PJ[k]], conjZ(P[PI[k]])))
        uR = sub(mulZ(conjZ(P[PI[k]]), P[PJ[k]]), mulZ(conjZ(P[PJ[k]]), P[PI[k]]))
        rhsL = sc(dP * dP, sc(nn, add(add(sc(iota[0][k], oi['T'][0]), sc(iota[1][k], oi['T'][1])),
                                      sc(iota[2][k], oi['T'][2]))))
        rhsR = sc(dP * dP, sc(nn, add(add(sc(iota[3][k], oj['T'][0]), sc(iota[4][k], oj['T'][1])),
                                      sc(iota[5][k], oj['T'][2]))))
        assert sc(nd * oi['e'], uL) == rhsL
        assert sc(nd * oj['e'], uR) == rhsR
    # I_i^-1 I_j = conj(I_i) I_j / n_i
    Ii, Ij = IDL[i], IDL[j]
    PX = star_mul_table(1, Ii['n'], Ii['d'], Ii['M'], Ij['d'], Ij['M'], dP, P, basis, True)
    gens, raw = [], []
    for r in range(4):
        for t in range(4):
            w = mulZ(conjZ(Ii['M'][r]), Ij['M'][t])
            raw.append(w)
            gens.append(tuple(Fr(c, Ii['n'] * Ii['d'] * Ij['d']) for c in w))
    ys = span_coeffs(gens, basis)
    PY = [[[ys[u][4*r + t] for t in range(4)] for r in range(4)] for u in range(4)]
    for u in range(4):
        tot = (0, 0, 0, 0)
        for g in range(16):
            tot = add(tot, sc(ys[u][g], raw[g]))
        assert sc(Ii['n'] * Ii['d'] * Ij['d'], P[u]) == sc(dP, tot)
    # reduction mod 389
    S1, S2 = S[i], S[j]
    mu1, c1 = rank1(S1)
    mu2, c2 = rank1(S2)
    t = next(t for t in range(1, p) if (t * t * c1 - c2) % p == 0)
    mu2 = [(t * x) % p for x in mu2]
    c = c1
    d, Ld = ldl(G)
    A = [[Fr(str(x)) for x in r] for r in
         [[pari.matadjoint(pmat(G))[a, b] * p / (p * p) for b in range(4)] for a in range(4)]]
    assert all(x.denominator == 1 for r in A for x in r)
    A = [[int(x) for x in r] for r in A]
    assert all(A[k][k] % 2 == 0 for k in range(4))
    odd = next(k for k in range(6) if [S1[0][0], S1[1][1], S1[2][2], S2[0][0], S2[1][1],
                                         S2[2][2]][k] % 2)
    return dict(i=i, j=j, G=G, A=A, d=d, L=Ld, n=n, nn=nn, nd=nd, dP=dP, P=P, basis=basis,
                iota=iota, PX=PX, PY=PY, c=c, mu=mu1 + mu2, odd=odd)


def quot(Sm, m_, c):
    Qm = [[Sm[a][b] - c * m_[a] * m_[b] for b in range(3)] for a in range(3)]
    assert all(x % p == 0 for r in Qm for x in r)
    return [[x // p for x in r] for r in Qm]


def m4n(A):
    return "!![" + ";\n      ".join(", ".join(str(x) for x in row) for row in A) + "]"


def m6(A):
    return "!![" + ";\n    ".join(", ".join(str(x) for x in row) for row in A) + "]"


def m3(A):
    return "!![" + "; ".join(", ".join(str(x) for x in row) for row in A) + "]"


def pair_lean(e, new):
    i, j = e['i'], e['j']
    X = f"389_{i}_{j}"
    out = []
    if new:
        d, L = e['d'], e['L']
        Q1 = quot(S[i], e['mu'][:3], e['c'])
        Q2 = quot(S[j], e['mu'][3:], e['c'])
        out.append(f"""
/-! ### `I_{i}⁻¹ I_{j}` -/

/-- **The lattice `I_{i}⁻¹ I_{j}`** with the form `2 nrd / nrd(I_{i}⁻¹ I_{j})`: level 389. -/
def L{X} : EvenQuatGram 389 where
  G := {m4n(e['G'])}
  A := {m4n(e['A'])}
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := ({d[0]})) (d1 := ({d[1]})) (d2 := ({d[2]})) (d3 := ({d[3]}))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ({L[0][1]}) ({L[0][2]}) ({L[0][3]}) ({L[1][2]}) ({L[1][3]}) ({L[2][3]})) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The gluing map `Λ²(I_{i}⁻¹ I_{j}) → S_{i} ⊕ S_{j}`. -/
def iota{X} : Matrix (Fin 6) (Fin 6) ℤ :=
  {m6(e['iota'])}

/-- The reduction vector `μ`. -/
def mu{X} : Fin 6 → ℤ := {v4(e['mu'])}

theorem sq₁{X} :
    S389_{i} - ({e['c']} : ℤ) • vecMulVec (lo mu{X}) (lo mu{X}) = ((389 : ℕ) : ℤ) • {m3(Q1)} := by
  decide +kernel

theorem sq₂{X} :
    S389_{j} - ({e['c']} : ℤ) • vecMulVec (hi mu{X}) (hi mu{X}) = ((389 : ℕ) : ℤ) • {m3(Q2)} := by
  decide +kernel
""")
    else:
        out.append(f"""
/-! ### `I_{i}⁻¹ I_{j}` -/
""")
    out.append(f"""
/-- `{e['dP']}·(basis of I_{i}⁻¹ I_{j})`, the basis behind `L{X}`; `nrd = {e['n']}`. -/
def PM{X} : Matrix (Fin 4) (Fin 4) ℤ := {m44(e['P'])}

/-- `Ī_{i} I_{j} / nrd(I_{i}) ⊆ I_{i}⁻¹ I_{j}`. -/
def PX{X} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(e['PX'])}

/-- `I_{i}⁻¹ I_{j} ⊆ Ī_{i} I_{j} / nrd(I_{i})`. -/
def PY{X} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(e['PY'])}

theorem gramQ{X} : GramCert (-2) (-389) {e['dP']} PM{X} {e['nn']} {e['nd']} L{X}.G := by
  decide +kernel

theorem leftQ{X} :
    LeftCert (-2) (-389) {e['dP']} PM{X} {e['nn']} {e['nd']} (eT389 {i}) (T389 {i}) iota{X} := by
  decide +kernel

theorem rightQ{X} :
    RightCert (-2) (-389) {e['dP']} PM{X} {e['nn']} {e['nd']} (eT389 {j}) (T389 {j}) iota{X} := by
  decide +kernel

theorem pairA{X} : StarMulCert (-2) (-389) 1 (nI389 {i}) (dI389 {i}) (IM389 {i}) (dI389 {j})
    (IM389 {j}) {e['dP']} PM{X} PX{X} := by
  decide +kernel

theorem pairB{X} : SpanCert (-2) (-389) 1 (nI389 {i}) (dI389 {i}) (IM389 {i}) (dI389 {j})
    (IM389 {j}) {e['dP']} PM{X} PY{X} := by
  decide +kernel

/-- **The quaternionic gluing of `I_{i}⁻¹ I_{j}`** (`QuatGlue.ofZ`). -/
def qglue{X} : QuatGlue 389 (-2) (-389) :=
  QuatGlue.ofZ (-2) (-389) c₁_389 c₃_389 {e['dP']} PM{X} {e['nn']} {e['nd']} (eT389 {i}) (T389 {i})
    (eT389 {j}) (T389 {j}) L{X} S389_{i} S389_{j} iota{X} ({e['c']}) mu{X} prime_389 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (eT389_ne {i}) (eT389_ne {j})
    gramQ{X} symm_S389_{i} symm_S389_{j} (norm389 {i}) (norm389 {j}) (det389 {i}) (det389 {j})
    leftQ{X} rightQ{X} (by decide) (sq₁_of_cert sq₁{X}) (sq₂_of_cert sq₂{X})
    ⟨{e['odd']}, by decide⟩

/-- **`I_{i}⁻¹ I_{j} = Ī_{i} I_{j} / nrd(I_{i})`**: the lattice of `qglue{X}`. -/
theorem latt_qglue{X} :
    latt qglue{X}.b = prodLatt (((1 : ℤ) : ℚ) / ((nI389 {i} : ℕ) : ℤ)) (ideal389 {i}) (ideal389 {j}) :=
  latt_eq_prodLatt_ofZ c₁_389 c₃_389 (nI389_ne {i}) (dI389_ne {i}) (dI389_ne {j}) (by decide)
    pairA{X} pairB{X}
""")
    if not new:
        out.append(f"""
/-- **The gluing `glue{X}` of `Level389` is the quaternionic one**: same lattice, ternary forms
and gluing matrix. -/
theorem qglue{X}_eq : qglue{X}.toTernaryGlue.L = glue{X}.L ∧
    qglue{X}.toTernaryGlue.S₁ = glue{X}.S₁ ∧ qglue{X}.toTernaryGlue.S₂ = glue{X}.S₂ ∧
    qglue{X}.toTernaryGlue.ι = glue{X}.ι :=
  ⟨rfl, rfl, rfl, rfl⟩
""")
    else:
        out.append(f"""
/-- **The ternary gluing of `I_{i}⁻¹ I_{j}`** into `(S389_{i}, S389_{j})`. -/
noncomputable def glue{X} : TernaryGlue 389 := qglue{X}.toTernaryGlue
""")
    return "".join(out)


PAIR_HDR = """open Quaternion Matrix

namespace TauTrack.TernarySplit.Level389

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.Siegel.KleinQuadric
open TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.General
open TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.Gross389 TauTrack.TernarySplit.Quat389
open TauTrack.GrossZagier.KleinOrbitalBocherer
"""


def write_pairs(name, pairs):
    ex = existing_pairs()
    new = [pr for pr in pairs if pr not in ex]
    old = [pr for pr in pairs if pr in ex]
    assert not (new and old), "a module holds either existing or new pairs"
    imports = sorted({ex[pr] for pr in old})
    if old:
        doc = f"""/-!
# Level 389: the lattices `I_i⁻¹ I_j` of `{', '.join(imports)}` as quaternion lattices

For each pair `(i, j)` below: `PM389_i_j`, the basis (over `ℤ`, in `B389 = ℍ[ℚ, −2, 0, −389]`)
behind `L389_i_j`, and

* `qglue389_i_j : QuatGlue 389 (-2) (-389)` (`QuatGlue.ofZ`): `L389_i_j.G = 2 nrd / n` on that
  basis (`gramQ389_i_j`), and the gluing `x ∧ y ↦ ((x ȳ − y x̄)/n, (x̄ y − ȳ x)/n)` into Gross's
  lattices of `O_i`, `O_j` has the matrix `iota389_i_j` (`leftQ389_i_j`, `rightQ389_i_j`);
* `latt_qglue389_i_j`: **the lattice is `I_i⁻¹ I_j = Ī_i I_j / nrd(I_i)`**;
* `qglue389_i_j_eq`: **`glue389_i_j` has the lattice, ternary forms and gluing matrix of
  `qglue389_i_j.toTernaryGlue`.**

Generated by `scripts/numerics/ternary_split/gen_quat389.py`, which recomputes the bases of
`gen_level389_glue.py` and compares the Gram and gluing matrices with the Lean files.
-/
"""
    else:
        doc = f"""/-!
# Level 389: the lattices `I_i⁻¹ I_j` and their quaternionic gluings ({name})

For each pair `(i, j)` below (none of them in `Level389Pair*`/`Level389Row0*`):

* `L389_i_j : EvenQuatGram 389`, the lattice `I_i⁻¹ I_j` with the form `2 nrd / nrd(I_i⁻¹ I_j)`
  (LLL-reduced; `det = 389²`), and its basis `PM389_i_j` in `B389 = ℍ[ℚ, −2, 0, −389]`;
* `qglue389_i_j : QuatGlue 389 (-2) (-389)` (`QuatGlue.ofZ`) and
  `glue389_i_j = qglue389_i_j.toTernaryGlue`, the gluing into `(S389_i, S389_j)`;
* `latt_qglue389_i_j`: **the lattice is `I_i⁻¹ I_j = Ī_i I_j / nrd(I_i)`**.

Generated by `scripts/numerics/ternary_split/gen_quat389.py`.
-/
"""
    F = ["import TauTrack.TernarySplit.Quat389Orders\n"]
    for m in imports:
        F.append(f"import TauTrack.TernarySplit.{m}\n")
    F.append("\n" + doc + "\n" + PAIR_HDR)
    for (i, j) in pairs:
        e = pair_data(i, j)
        if (i, j) in ex:
            L = parse_existing(ex[(i, j)], i, j)
            assert L['G'] == e['G'], (i, j)
            assert L['iota'] == e['iota'], (i, j)
            e['c'], e['mu'] = L['c'], L['mu']
            S1, S2 = S[i], S[j]
            quot(S1, e['mu'][:3], e['c'])
            quot(S2, e['mu'][3:], e['c'])
        F.append(pair_lean(e, (i, j) not in ex))
        json.dump(dict(G=e['G'], P=e['P'], dP=e['dP'], nn=e['nn'], nd=e['nd']),
                  open(_os.path.join(OUT, f'pair389_{i}_{j}.json'), 'w'))
        say("pair", i, j)
    F.append("\nend TauTrack.TernarySplit.Level389\n")
    open(_os.path.join(OUT, f'{name}.lean'), 'w').write("".join(F))
    say("wrote", name)



# ---------------------------------------------------------------- theta series
MTH = 65          # Sturm: 66 coefficients q^0 .. q^65 at weight 2, level 389


def box_counts(G, A):
    """Box radii b_k (2*MTH*A_kk < 389 (b_k+1)^2) and r(2m), m <= MTH, by enumerating the box."""
    bs = []
    for k in range(4):
        b = 0
        while not (2 * MTH * A[k][k] < p * (b + 1) ** 2):
            b += 1
        bs.append(b)
    cnt = [0] * (MTH + 1)
    R = [range(-b, b + 1) for b in bs]
    for x0 in R[0]:
        for x1 in R[1]:
            for x2 in R[2]:
                for x3 in R[3]:
                    x = (x0, x1, x2, x3)
                    q = sum(G[a][c] * x[a] * x[c] for a in range(4) for c in range(4))
                    if q <= 2 * MTH:
                        assert q % 2 == 0
                        cnt[q // 2] += 1
    npts = 1
    for b in bs:
        npts *= 2 * b + 1
    return bs, cnt, npts


def qform_text(G):
    t = [f"{G[0][0]} * a * a", f"{G[1][1]} * b * b", f"{G[2][2]} * c * c", f"{G[3][3]} * d * d"]
    nm = ['a', 'b', 'c', 'd']
    for a in range(4):
        for c in range(a + 1, 4):
            t.append(f"({G[a][c] + G[c][a]}) * {nm[a]} * {nm[c]}")
    return " + ".join(t)


def lattice_GA(i, j):
    """G, A of L389_i_j (i <= j) from the pair json written by `allpairs`."""
    e = json.load(open(_os.path.join(OUT, f'pair389_{i}_{j}.json')))
    G = e['G']
    A = [[Fr(str(x)) for x in r] for r in
         [[pari.matadjoint(pmat(G))[a, b] * p / (p * p) for b in range(4)] for a in range(4)]]
    A = [[int(x) for x in r] for r in A]
    return G, A


def write_theta(name, src, pairs):
    F = [f"""import TauTrack.TernarySplit.{src}
import TauTrack.BSDLadder.KroneckerTheta

/-!
# Level 389: the theta series of the lattices of `{src}` up to `q⁶⁵`

For each lattice `L389_i_j = I_i⁻¹ I_j` below:

* `sh389_i_j`: the representation numbers `r(2m) = #{{x : 2 nrd(x)/n = 2m}}`, `0 ≤ m ≤ 65`;
* `hist389_i_j`: one kernel computation: the packed histogram of the form over a box containing
  every vector with `Q ≤ 130`;
* `agree389_i_j`: `thetaZ L389_i_j` has the coefficients `sh389_i_j` up to `q⁶⁵`
  (`Kronecker.agree_thetaZ_of_boxPow`).

`65 = ⌊2·390/12⌋` is Sturm's bound for weight 2 on `Γ₀(389)`.
Generated by `scripts/numerics/ternary_split/gen_quat389.py`.
-/

namespace TauTrack.TernarySplit.Level389

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
open TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
"""]
    data = {}
    for (i, j) in pairs:
        G, A = lattice_GA(i, j)
        bs, cnt, npts = box_counts(G, A)
        ref = Q.theta_counts(i, j, MTH)
        assert ref == cnt, (i, j)
        Bk = 1
        while 2 ** Bk <= max(npts, max(cnt)):
            Bk += 1
        X = f"389_{i}_{j}"
        sh = ", ".join(str(x) for x in cnt)
        F.append(f"""
/-- `r(2m)`, `m ≤ 65`, for `I_{i}⁻¹ I_{j}`. -/
def sh{X} : List ℕ := [{sh}]

/-- The quadratic form of `L{X}` with explicit coefficients. -/
def q{X} (a b c d : ℤ) : ℤ :=
  {qform_text(G)}

theorem qf{X} (a b c d : ℤ) : qf L{X}.G a b c d = q{X} a b c d := by
  simp [qf, q{X}, L{X}]

set_option maxRecDepth 100000 in
/-- The packed histogram of `I_{i}⁻¹ I_{j}` for `Q ≤ 130`: the box
`|x| ≤ ({bs[0]}, {bs[1]}, {bs[2]}, {bs[3]})` has {npts} points. -/
theorem hist{X} :
    boxPow (2 ^ {Bk}) 65 q{X} {bs[0]} {bs[1]} {bs[2]} {bs[3]} = pack (2 ^ {Bk}) sh{X} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **`θ` of `I_{i}⁻¹ I_{j}` up to `q⁶⁵`.** -/
theorem agree{X} : AgreeTo 65 (thetaZ L{X}) (zN sh{X}) :=
  agree_thetaZ_of_boxPow (by norm_num) L{X} q{X} qf{X} {bs[0]} {bs[1]} {bs[2]} {bs[3]} sh{X}
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist{X}
""")
        data[f"{i},{j}"] = cnt
        say("theta", i, j, npts)
    F.append("\nend TauTrack.TernarySplit.Level389\n")
    open(_os.path.join(OUT, f'{name}.lean'), 'w').write("".join(F))
    return data


def theta_name(mod):
    if mod.startswith('Level389AllPair'):
        return 'Brandt389ThetaA' + mod[len('Level389AllPair'):]
    if mod.startswith('Level389Pair'):
        return 'Brandt389ThetaP' + mod[len('Level389Pair'):]
    if mod.startswith('Level389Row0'):
        return 'Brandt389ThetaR' + mod[len('Level389Row0'):]
    raise ValueError(mod)


def write_all_theta():
    mods = json.load(open(_os.path.join(OUT, 'pairs389_modules.json')))
    bymod = {}
    for k, m in list(mods['existing'].items()) + list(mods['new'].items()):
        i, j = (int(t) for t in k.split(','))
        bymod.setdefault(m, []).append((i, j))
    allsh = {}
    for m in sorted(bymod):
        allsh.update(write_theta(theta_name(m), m, sorted(bymod[m])))
        say("wrote", theta_name(m))
    json.dump(allsh, open(_os.path.join(OUT, 'theta389.json'), 'w'))



# ---------------------------------------------------------------- 33 x 33 tables
def quat_module(m):
    return m.replace('Level389Pair', 'Quat389Pair').replace('Level389Row0', 'Quat389Row0')


def mn(i, j):
    return (i, j) if i <= j else (j, i)


def vec_lines(items, indent='    ', width=100):
    out, line = [], indent
    for k, it in enumerate(items):
        piece = it + (', ' if k + 1 < len(items) else '')
        if len(line) + len(piece) > width:
            out.append(line.rstrip())
            line = indent
        line += piece
    out.append(line.rstrip())
    return "\n".join(out)


def table_def(kind, name, typ, fmt, rows=range(33)):
    F = []
    for k in rows:
        items = [fmt(*mn(k, j)) for j in range(33)]
        F.append(f"""
/-- Row `{k}` of `{name}` (entries `j < {k}` are placeholders, never used). -/
{kind} {name}Row_{k} : Fin 33 → {typ} :=
  ![
{vec_lines(items)}]
""")
    rows_ = ", ".join(f"{name}Row_{k}" for k in range(33))
    F.append(f"""
/-- The table `{name}` (entries `(i, j)`, `i ≤ j`). -/
{kind} {name} : Fin 33 → Fin 33 → {typ} :=
  ![
{vec_lines([f"{name}Row_{k}" for k in range(33)])}]
""")
    return "".join(F)


HDR_OPEN_TABLES = """open Quaternion Matrix

namespace TauTrack.TernarySplit.Level389

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.Siegel.KleinQuadric
open TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.General
open TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.Gross389 TauTrack.TernarySplit.Quat389
"""


def write_tables():
    mods = json.load(open(_os.path.join(OUT, 'pairs389_modules.json')))
    qmods = sorted({quat_module(m) for m in mods['existing'].values()})
    nmods = sorted(set(mods['new'].values()))
    imports = ["TauTrack.TernarySplit.Quat389PairOrders"] + \
        [f"TauTrack.TernarySplit.{m}" for m in qmods + nmods]
    F = ["".join(f"import {m}\n" for m in imports), """
/-!
# Level 389: the 33 × 33 tables of lattices `I_i⁻¹ I_j` and their gluings

Upper tables (entries `i ≤ j`): `latUp389 i j = L389_i_j`, `glueUp389 i j = glue389_i_j`,
`qglueUp389 i j = qglue389_i_j`. The full tables (`Level389AllTableSpec.lean`) take the conjugate
(`QuatGlue.conj`) or the swap (`TernaryGlue.swap`) below the diagonal.

Generated by `scripts/numerics/ternary_split/gen_quat389.py`.
-/

""", HDR_OPEN_TABLES]
    F.append(table_def("def", "latUp389", "EvenQuatGram 389", lambda i, j: f"L389_{i}_{j}"))
    F.append(table_def("noncomputable def", "glueUp389", "TernaryGlue 389",
                       lambda i, j: f"glue389_{i}_{j}"))
    F.append(table_def("noncomputable def", "qglueUp389", "QuatGlue 389 (-2) (-389)",
                       lambda i, j: f"qglue389_{i}_{j}"))
    F.append("\nend TauTrack.TernarySplit.Level389\n")
    open(_os.path.join(OUT, 'Level389AllTable.lean'), 'w').write("".join(F))
    say("wrote Level389AllTable")

    # row lemmas, in 3 modules of 11 rows
    for part in range(3):
        rows = range(11 * part, 11 * part + 11)
        G = [f"""import TauTrack.TernarySplit.Level389AllTable

/-!
# Level 389: the upper table, rows {rows[0]}–{rows[-1]}

`upRow389_k`: for `k ≤ j`, the gluing `glueUp389 k j` is a gluing of `latUp389 k j` into
`(S389 k, S389 j)` at `q = 389`, it has the lattice, forms and gluing matrix of the quaternionic
gluing `qglueUp389 k j`, and the lattice of `qglueUp389 k j` is `Ī_k I_j / nrd(I_k)`.

Generated by `scripts/numerics/ternary_split/gen_quat389.py`.
-/

""", HDR_OPEN_TABLES]
        for k in rows:
            G.append(f"""
set_option maxRecDepth 20000 in
theorem upRow389_{k} (j : Fin 33) (hj : {k} ≤ (j : ℕ)) :
    (glueUp389 {k} j).q = 389 ∧ (glueUp389 {k} j).S₁ = S389 {k} ∧ (glueUp389 {k} j).S₂ = S389 j ∧
      (glueUp389 {k} j).L = latUp389 {k} j ∧ (qglueUp389 {k} j).L = latUp389 {k} j ∧
      (qglueUp389 {k} j).toTernaryGlue.S₁ = (glueUp389 {k} j).S₁ ∧
      (qglueUp389 {k} j).toTernaryGlue.S₂ = (glueUp389 {k} j).S₂ ∧
      (qglueUp389 {k} j).toTernaryGlue.ι = (glueUp389 {k} j).ι ∧
      latt (qglueUp389 {k} j).b = prodLatt (sI389 {k}) (ideal389 {k}) (ideal389 j) := by
  fin_cases j
""")
            for j in range(33):
                if j < k:
                    G.append("  · exact absurd hj (by decide)\n")
                else:
                    G.append(f"  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, latt_qglue389_{k}_{j}⟩\n")
        G.append("\nend TauTrack.TernarySplit.Level389\n")
        open(_os.path.join(OUT, f'Level389AllRows{part}.lean'), 'w').write("".join(G))
        say("wrote rows", part)

    # theta table
    tmods = sorted({theta_name(m) for m in list(mods['existing'].values()) + list(mods['new'].values())})
    T = ["import TauTrack.TernarySplit.Level389AllTable\n" +
         "".join(f"import TauTrack.TernarySplit.{m}\n" for m in tmods), """
/-!
# Level 389: the table of theta series up to `q⁶⁵`

`shUp389 i j = sh389_i_j` (`i ≤ j`): the representation numbers `r(2m)`, `m ≤ 65`, of `I_i⁻¹ I_j`;
`agreeUpRow389_k`: `θ(latUp389 k j)` has these coefficients for `k ≤ j`.

Generated by `scripts/numerics/ternary_split/gen_quat389.py`.
-/

""", HDR_OPEN_TABLES, "open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven\n",
         "open TauTrack.BSDLadder.X0ThreeEightyNine\n"]
    T.append(table_def("def", "shUp389", "List ℕ", lambda i, j: f"sh389_{i}_{j}"))
    for k in range(33):
        T.append(f"""
set_option maxRecDepth 20000 in
theorem agreeUpRow389_{k} (j : Fin 33) (hj : {k} ≤ (j : ℕ)) :
    AgreeTo 65 (thetaZ (latUp389 {k} j)) (zN (shUp389 {k} j)) := by
  fin_cases j
""")
        for j in range(33):
            if j < k:
                T.append("  · exact absurd hj (by decide)\n")
            else:
                T.append(f"  · exact agree389_{k}_{j}\n")
    T.append("""
/-- **`θ` of `I_i⁻¹ I_j` up to `q⁶⁵`**, `i ≤ j`. -/
theorem agreeUp389 (i j : Fin 33) (h : i ≤ j) :
    AgreeTo 65 (thetaZ (latUp389 i j)) (zN (shUp389 i j)) := by
  fin_cases i
""")
    for k in range(33):
        T.append(f"  · exact agreeUpRow389_{k} j h\n")
    T.append("\nend TauTrack.TernarySplit.Level389\n")
    open(_os.path.join(OUT, 'Brandt389Table.lean'), 'w').write("".join(T))
    say("wrote Brandt389Table")



# ---------------------------------------------------------------- the -2 eigenspace of B(2)
PHI389 = [0, 0, 0, -1, 1, 1, -1, 0, 2, -1, -1, -1, -1, 2, -2, 1, 0, 0, 1, 1, 0, 0, 1, -2, 1, 1, 0,
          -1, 0, -2, -1, 2, 0]
W389 = [1] * 32 + [3]


def write_kernel():
    """C N = d (1 + phi e_3^T), N_ij = r_ij(4) + 4 w_j [i = j] = 2 w_j (B(2) + 2)_ij."""
    sh = json.load(open(_os.path.join(OUT, 'theta389.json')))

    def r(i, j, m):
        return sh[f"{min(i, j)},{max(i, j)}"][m]
    n = 33
    N = [[r(i, j, 2) + (4 * W389[j] if i == j else 0) for j in range(n)] for i in range(n)]
    assert all(sum(N[i][j] * PHI389[j] for j in range(n)) == 0 for i in range(n))
    k = 3
    assert PHI389[k] == -1
    P = [[(1 if a == j else 0) + (PHI389[a] if j == k else 0) for j in range(n)] for a in range(n)]
    Nt = pari.matrix(n, n, [N[j][i] for i in range(n) for j in range(n)])
    Pt = pari.matrix(n, n, [P[j][i] for i in range(n) for j in range(n)])
    X = pari.matinverseimage(Nt, Pt)
    assert int(pari.matsize(X)[1]) == n, "B(2) + 2 has a kernel of dimension > 1"
    C = [[Fr(str(X[c, a])) for c in range(n)] for a in range(n)]
    d = 1
    for row in C:
        for x in row:
            d = math.lcm(d, x.denominator)
    CZ = [[int(x * d) for x in row] for row in C]
    for a in range(n):
        for j in range(n):
            assert sum(CZ[a][i] * N[i][j] for i in range(n)) == d * P[a][j]
    say("kernel certificate: d =", d, "max |C| =", max(abs(x) for row in CZ for x in row))
    rows = "".join(f"""
/-- Row `{a}` of the certificate `C`. -/
def kerC389_{a} : Fin 33 → ℤ :=
  ![{", ".join(str(x) for x in CZ[a])}]

/-- Row `{a}` of `C N = {d} (1 + φ e₃ᵀ)`. -/
theorem kerCert389_{a} : ∀ j : Fin 33,
    ∑ i : Fin 33, kerC389_{a} i * kerN389 i j = {d} * (if ({a} : Fin 33) = j then 1 else 0) +
      {d} * (if j = 3 then phi389 {a} else 0) := by
  decide +kernel
""" for a in range(n))
    rowsC = ", ".join(f"kerC389_{a}" for a in range(n))
    cases = "\n".join(f"  · exact kerCert389_{a} j" for a in range(n))
    txt = f"""import TauTrack.TernarySplit.Brandt389

/-!
# Level 389: `φ` spans the `−2` eigenspace of `B(2)`

`brandt389_two_eigen`: **`B(2) v = −2 v` if and only if `v ∈ ℚ φ`.**

Certificate: with `N = (B(2) + 2)·diag(2 w_j)` (`kerN389`, an integer matrix:
`N_ij = r_ij(4) + 4 w_j δ_ij`) there is an integer matrix `C` (`kerC389`) with
`C N = {d} (1 + φ e₃ᵀ)` (`kerCert389_k`, one kernel computation per row; `φ_3 = −1`). If
`B(2) v = −2 v` then `N u = 0` for `u_j = v_j/(2 w_j)`, so `u + u_3 φ = 0`, and `v = −v_3 φ`.

Generated by `scripts/numerics/ternary_split/gen_quat389.py`.
-/

open Matrix

namespace TauTrack.TernarySplit.Level389

open TauTrack.TernarySplit.Gross389 TauTrack.BSDLadder TauTrack.BSDLadder.Newform389

/-- `N = (B(2) + 2)·diag(2 w_j)`: `N_ij = r_ij(4) + 4 w_j δ_ij`. -/
def kerN389 (i j : Fin 33) : ℤ :=
  ((shAll389 i j).getD 2 0 : ℤ) + if i = j then 4 * (w389 j : ℤ) else 0
{rows}
/-- The certificate `C`. -/
def kerC389 : Fin 33 → Fin 33 → ℤ :=
  ![{rowsC}]

set_option maxRecDepth 20000 in
theorem kerCert389 (a j : Fin 33) :
    ∑ i : Fin 33, kerC389 a i * kerN389 i j =
      {d} * (if a = j then 1 else 0) + {d} * (if j = 3 then phi389 a else 0) := by
  fin_cases a
{cases}

theorem w389_ne (j : Fin 33) : (w389 j : ℚ) ≠ 0 := by
  have : w389 j ≠ 0 := by fin_cases j <;> decide
  exact_mod_cast this

theorem phi_mul_w389 (j : Fin 33) : (phi389 j : ℚ) * w389 j = phi389 j := by
  have h := phi_div_w389 j
  rw [div_eq_iff (w389_ne j)] at h
  exact h.symm

/-- **`φ` spans the `−2` eigenspace of `B(2)`**: `B(2) v = −2 v` forces `v = −v_3 φ`. -/
theorem brandt389_two_ker (v : Fin 33 → ℚ) (hv : brandt389 2 *ᵥ v = (-2 : ℚ) • v) :
    v = (-v 3) • fun j ↦ (phi389 j : ℚ) := by
  set u : Fin 33 → ℚ := fun j ↦ v j / (2 * w389 j) with hu
  have hN : ∀ i, ∑ j, (kerN389 i j : ℚ) * u j = 0 := by
    intro i
    have h := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, brandt389, Pi.smul_apply, smul_eq_mul] at h
    have e : ∀ j, (Newform389.rep (latAll389 i j).G (2 * ((2 : ℕ) : ℤ)) : ℚ) =
        ((shAll389 i j).getD 2 0 : ℚ) := fun j ↦ by
      exact_mod_cast rep_latAll389 i j (m := 2) (by norm_num)
    simp_rw [e] at h
    simp only [kerN389, hu]
    push_cast
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hw := w389_ne i
    have e2 : ∑ j, ((shAll389 i j).getD 2 0 : ℚ) * (v j / (2 * w389 j)) =
        ∑ j, ((shAll389 i j).getD 2 0 : ℚ) / (2 * w389 j) * v j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e2, h]
    field_simp
    ring
  have hP : ∀ a, u a + phi389 a * u 3 = 0 := by
    intro a
    have h0 : ∑ i, (kerC389 a i : ℚ) * ∑ j, (kerN389 i j : ℚ) * u j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hN i, mul_zero]
    simp_rw [Finset.mul_sum, ← mul_assoc] at h0
    rw [Finset.sum_comm] at h0
    simp_rw [← Finset.sum_mul] at h0
    have hc : ∀ j, ∑ i, (kerC389 a i : ℚ) * (kerN389 i j : ℚ) =
        {d} * (if a = j then 1 else 0) + {d} * (if j = 3 then (phi389 a : ℚ) else 0) := by
      intro j
      have := kerCert389 a j
      have hq : ((∑ i, kerC389 a i * kerN389 i j : ℤ) : ℚ) =
          (({d} * (if a = j then 1 else 0) + {d} * (if j = 3 then phi389 a else 0) : ℤ) : ℚ) := by
        rw [this]
      push_cast at hq
      rw [hq]
    simp_rw [hc, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
    linarith
  funext a
  have h3 : u 3 = v 3 / 2 := by simp [hu, w389]
  have ha := hP a
  have hva : v a = 2 * w389 a * u a := by
    simp only [hu]
    field_simp [w389_ne a]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hva, show u a = -(phi389 a * u 3) by linarith, h3]
  have := phi_mul_w389 a
  linear_combination (-(v 3)) * this

/-- **The `−2` eigenspace of `B(2)` is `ℚ φ`.** -/
theorem brandt389_two_eigen (v : Fin 33 → ℚ) :
    brandt389 2 *ᵥ v = (-2 : ℚ) • v ↔ ∃ c : ℚ, v = c • fun j ↦ (phi389 j : ℚ) := by
  constructor
  · exact fun hv ↦ ⟨-v 3, brandt389_two_ker v hv⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, brandt389_two, smul_comm]

end TauTrack.TernarySplit.Level389
"""
    open(_os.path.join(OUT, 'Brandt389Kernel.lean'), 'w').write(txt)
    say("wrote Brandt389Kernel")


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'orders':
        write_orders()
    elif cmd == 'allpairs':
        ex = existing_pairs()
        mods = {}
        for pr, m in ex.items():
            mods.setdefault(m, []).append(pr)
        for m in sorted(mods):
            write_pairs(m.replace('Level389', 'Quat389'), sorted(mods[m]))
        new = [(i, j) for i in range(h) for j in range(i, h) if (i, j) not in ex]
        assert len(ex) + len(new) == h * (h + 1) // 2
        per = 12
        groups = [new[k:k + per] for k in range(0, len(new), per)]
        for g, prs in enumerate(groups):
            write_pairs(f'Level389AllPair{g:02d}', prs)
        json.dump(dict(existing={f'{i},{j}': m for (i, j), m in ex.items()},
                       new={f'{i},{j}': f'Level389AllPair{k // per:02d}'
                            for k, (i, j) in enumerate(new)}),
                  open(_os.path.join(OUT, 'pairs389_modules.json'), 'w'), indent=0)
    elif cmd == 'theta':
        write_all_theta()
    elif cmd == 'tables':
        write_tables()
    elif cmd == 'kernel':
        write_kernel()
    elif cmd == 'pairs':
        write_pairs(sys.argv[2], [tuple(int(t) for t in a.split(',')) for a in sys.argv[3:]])
