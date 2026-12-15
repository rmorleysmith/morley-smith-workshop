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


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'orders':
        write_orders()
