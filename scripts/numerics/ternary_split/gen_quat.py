#!/usr/bin/env python3
"""The quaternion side at a prime level p, as Lean modules: orders, ideals, the lattices I_i^-1 I_j,
their theta tables, units and Brandt matrices.  `gen_quat389.py` with p a parameter.

    gen_quat.py <p> [--out DIR] [--per-pair K] [--per-row K]

For the definite quaternion algebra B ramified at p and infinity (p odd, p >= 5) and Pizer's maximal
order O_0 (`qalg.maximal_order`: p = 3 mod 4, 5 mod 8, and 1 mod 8 with the auxiliary prime of
`TernarySplit/PizerAux.lean`), from the exact computation of `scripts/numerics/bocherer389/qalg.py`
(the h left O_0-ideal classes I_i by 2-neighbours, their right orders O_i, the lattices I_i^-1 I_j),
it writes into DIR (default: $TERNARY_OUT, else out/ next to this script) the modules of
`tau-track/TauTrack/TernarySplit/`, all in the namespace `TauTrack.TernarySplit.Q{p}`:

  Q{p}Orders        the algebra B{p} = H[Q, c1, 0, c3], Gross's ternary lattices S{p}_i, the weights
                    w{p}, the orders O_i (bases, multiplication tables), the ideals I_i, the
                    certificates of their left and right orders, O_0 = Pizer's order;
  Q{p}Pair{NN}      for every i <= j, I_i^-1 I_j as an `EvenQuatGram p` with its basis in B{p}, the
                    `QuatGlue.ofZ` certificates and I_i^-1 I_j = conj(I_i) I_j / nrd(I_i);
  Q{p}Theta{NN}     r_ij(2m) for m up to Sturm's bound floor(2(p+1)/12), by packed histograms;
  Q{p}Table, Q{p}Rows{k}, Q{p}ThetaTable      the h x h tables;
  Q{p}Spec          all h x h lattices, their gluings, left and right orders (from the templates of
                    `Quat389PairOrders.lean` and `Level389AllSpec.lean`);
  Q{p}Brandt        #O_i^x = 2 w_i, sum 1/w_i = (p - 1)/12, the Brandt matrices and B(1) = 1.

Then `gen_brandt_system.py <p> --scheme q` writes the Brandt system (Q{p}System*) and
`gen_quat_eigen.py <p>` the eigenlines of the elliptic curves of conductor p (Q{p}Eigen).

Every identity is checked here in exact arithmetic before it is written.  At p = 389 the module
names differ from the 389 files (`Quat389*`, `Level389All*`, `Brandt389*`, written by
`gen_quat389.py` on top of the older `Gross389Forms.lean` and `Level389*.lean`); the data agree
(`gen_quat.py 389 --compare389`: the Gross lattices, the weights and the theta tables to Sturm's
bound are compared with `Gross389Forms.lean`, `w389` and `Brandt389Theta*.lean`; no module is
written).

Run:  systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
          ~/Math/.venv/bin/python -I gen_quat.py <p>
"""
import json
import math
import os as _os
import re
import sys
import time
from fractions import Fraction as Fr

HERE = _os.path.dirname(_os.path.abspath(__file__))
REPO = _os.path.abspath(_os.path.join(HERE, '..', '..', '..'))
LEAN = _os.path.join(REPO, 'tau-track', 'TauTrack', 'TernarySplit')
sys.path.insert(0, _os.path.join(REPO, 'scripts', 'numerics', 'bocherer389'))
import qalg  # noqa: E402
from qalg import pari, pmat, conj  # noqa: E402

T0 = time.time()


def say(*a):
    print(f"[{time.time() - T0:7.1f}s]", *a, file=sys.stderr, flush=True)


# ---------------------------------------------------------------- integer quaternion arithmetic
class ZArith:
    def __init__(self, a, b):
        self.a, self.b = a, b          # i^2 = a, j^2 = b (Lean c1, c3)

    def mul(self, x, y):
        a, b = self.a, self.b
        return (x[0]*y[0] + a*x[1]*y[1] + b*x[2]*y[2] - a*b*x[3]*y[3],
                x[0]*y[1] + x[1]*y[0] - b*x[2]*y[3] + b*x[3]*y[2],
                x[0]*y[2] + x[2]*y[0] + a*x[1]*y[3] - a*x[3]*y[1],
                x[0]*y[3] + x[3]*y[0] + x[1]*y[2] - x[2]*y[1])

    def pol(self, x, y):
        a, b = self.a, self.b
        return x[0]*y[0] - a*x[1]*y[1] - b*x[2]*y[2] + a*b*x[3]*y[3]


def conjZ(x):
    return (x[0], -x[1], -x[2], -x[3])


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


def denom(vecs):
    d = 1
    for v in vecs:
        for c in v:
            d = math.lcm(d, Fr(c).denominator)
    return d


def to_int(vecs, d):
    out = []
    for v in vecs:
        w = tuple(Fr(c) * d for c in v)
        assert all(x.denominator == 1 for x in w)
        out.append(tuple(int(x) for x in w))
    return out


def from_p(Mt):
    return [[int(Mt[i, j]) for j in range(int(pari.matsize(Mt)[1]))]
            for i in range(int(pari.matsize(Mt)[0]))]


def solve_int(M, v):
    """Integer x with sum_r x_r M_r = v (M: 4 rational rows of full rank)."""
    Mat = pari.matrix(4, 4, [str(Fr(M[r][c])) for c in range(4) for r in range(4)])
    sol = pari.matsolve(Mat, pari.matrix(4, 1, [str(Fr(x)) for x in v]))
    out = [Fr(str(sol[r, 0])) for r in range(4)]
    assert all(x.denominator == 1 for x in out), (M, v, out)
    return [int(x) for x in out]


def span_coeffs(gens, M):
    """Integer y (4 x len(gens)) with M_u = sum_g y[u][g] gens[g]; gens must span the lattice M."""
    coords = [solve_int(M, g) for g in gens]
    n = len(gens)
    C = pari.matrix(4, n, [coords[g][r] for r in range(4) for g in range(n)])
    res = pari.mathnf(C, 1)
    H, U = res[0], res[1]
    assert from_p(H) == [[int(r == c) for c in range(4)] for r in range(4)]
    Um = from_p(U)
    ys = [[Um[g][n - 4 + u] for g in range(n)] for u in range(4)]
    for u in range(4):
        tot = [0, 0, 0, 0]
        for g in range(n):
            for r in range(4):
                tot[r] += ys[u][g] * coords[g][r]
        assert tot == [int(r == u) for r in range(4)]
    return ys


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


def m4n(A):
    return "!![" + ";\n      ".join(", ".join(str(x) for x in row) for row in A) + "]"


def m6(A):
    return "!![" + ";\n    ".join(", ".join(str(x) for x in row) for row in A) + "]"


def m3(A):
    return "!![" + "; ".join(", ".join(str(x) for x in row) for row in A) + "]"


def lit(x):
    """An integer literal, parenthesised when negative."""
    return f"({x})" if x < 0 else str(x)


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


def cases(lines, indent="  "):
    return "".join(f"{indent}· {x}\n" for x in lines)


# ---------------------------------------------------------------- the level
class Level:
    def __init__(self, p):
        assert p >= 5 and qalg._is_prime(p), "p must be a prime >= 5"
        self.p = p
        say("level", p)
        Q = self.Q = qalg.Level(p)
        B = self.B = Q.B
        self.h = Q.h
        self.A_, self.B_ = -B.a, -B.b           # Lean c1, c3
        self.Z = ZArith(self.A_, self.B_)
        assert Q.mass == Fr(p - 1, 12)
        assert all(x.denominator == 1 for x in Q.w)
        self.w = [int(x) for x in Q.w]
        self.MTH = 2 * (p + 1) // 12               # Sturm's bound: coefficients q^0 .. q^MTH
        say("h", self.h, "w", self.w, "algebra", (self.A_, self.B_), "Sturm", self.MTH)
        self.gross()
        self.orders_ideals()
        self.check_orders()

    # Gross's lattices
    def gross(self):
        B, Q = self.B, self.Q
        self.Sbasis, self.S = [], []
        for Or in Q.right_orders:
            Sb, G = qalg.gross_lattice(B, Or)
            Gr, U = qalg.lll_gram(G)
            basis = [tuple(sum(Fr(U[l][k]) * Sb[l][c] for l in range(3)) for c in range(4))
                     for k in range(3)]
            assert [[B.tr_pair(x, y) for y in basis] for x in basis] == Gr
            Si = [[x // 2 for x in r] for r in Gr]
            assert all(x % 2 == 0 for r in Gr for x in r)
            assert int(pari.matdet(pmat(Si))) == 4 * self.p ** 2
            self.Sbasis.append(basis)
            self.S.append(Si)

    def order_basis(self, i):
        """1, b_1, b_2, b_3 with b_m = (tau_m + s_m)/2 in O_i, s_m in {0, 1}."""
        Or = self.Q.right_orders[i]
        bs = [(Fr(1), Fr(0), Fr(0), Fr(0))]
        for m in range(3):
            tau = self.Sbasis[i][m]
            ok = []
            for s in (0, 1):
                cand = tuple(Fr(tau[c] + (s if c == 0 else 0)) / 2 for c in range(4))
                if qalg.lat(list(Or) + [cand]) == Or:
                    ok.append(cand)
            assert len(ok) == 1, (i, m, ok)
            bs.append(ok[0])
        assert qalg.lat(bs) == Or, i
        return bs

    def lll_basis(self, L, n):
        G0 = qalg.int_gram(self.B, L, 1 / Fr(n))
        G, U = qalg.lll_gram(G0)
        basis = [tuple(sum(Fr(U[l][k]) * L[l][c] for l in range(4)) for c in range(4))
                 for k in range(4)]
        return basis, G

    def mul_table(self, bM, bN, bT, dM, dN, dT, MI, NI, TI):
        X = []
        for r in range(4):
            row = []
            for s in range(4):
                x = solve_int(bT, self.B.mul(bM[r], bN[s]))
                assert sc(dM * dN, comb4(x, TI)) == sc(dT, self.Z.mul(MI[r], NI[s]))
                row.append(x)
            X.append(row)
        return X

    def star_mul_table(self, num, den, dM, MI, dN, NI, dT, TI, bT, left_conj=True):
        X = []
        for r in range(4):
            row = []
            for t in range(4):
                w = self.Z.mul(conjZ(MI[r]), NI[t]) if left_conj else self.Z.mul(MI[r], conjZ(NI[t]))
                x = solve_int(bT, tuple(Fr(num * c, den * dM * dN) for c in w))
                assert sc(den * dM * dN, comb4(x, TI)) == sc(dT, sc(num, w))
                row.append(x)
            X.append(row)
        return X

    def one_coeffs(self, num, den, dM, MI, dN, NI, bT, left_conj=True):
        gens, raw = [], []
        for r in range(4):
            for t in range(4):
                w = self.Z.mul(conjZ(MI[r]), NI[t]) if left_conj else self.Z.mul(MI[r], conjZ(NI[t]))
                raw.append(w)
                gens.append(tuple(Fr(num * c, den * dM * dN) for c in w))
        ys = span_coeffs(gens, bT)
        one = solve_int(bT, (Fr(1), Fr(0), Fr(0), Fr(0)))
        c = [0] * 16
        for u in range(4):
            for g in range(16):
                c[g] += one[u] * ys[u][g]
        tot = (0, 0, 0, 0)
        for g in range(16):
            tot = add(tot, sc(c[g], sc(num, raw[g])))
        assert sc(den * dM * dN, (1, 0, 0, 0)) == tot
        return [[c[4*r + t] for t in range(4)] for r in range(4)]

    def orders_ideals(self):
        Q = self.Q
        self.ORD, self.IDL = [], []
        for i in range(self.h):
            bs = self.order_basis(i)
            dO = denom(bs)
            tau = self.Sbasis[i]
            eT = denom(tau)
            self.ORD.append(dict(b=bs, d=dO, M=to_int(bs, dO), e=eT, T=to_int(tau, eT)))
            n = Fr(Q.norms[i])
            assert n.denominator == 1
            Ib, IG = self.lll_basis(Q.reps[i], n)
            dI = denom(Ib)
            self.IDL.append(dict(b=Ib, d=dI, M=to_int(Ib, dI), n=int(n), G=IG))
        O0, Z = self.ORD[0], self.Z
        for i in range(self.h):
            o, I = self.ORD[i], self.IDL[i]
            o['X'] = self.mul_table(o['b'], o['b'], o['b'], o['d'], o['d'], o['d'], o['M'], o['M'],
                                    o['M'])
            o['tr'] = [2 * o['M'][l][0] // o['d'] for l in range(4)]
            I['X0I'] = self.mul_table(O0['b'], I['b'], I['b'], O0['d'], I['d'], I['d'], O0['M'],
                                      I['M'], I['M'])
            I['XIO'] = self.mul_table(I['b'], o['b'], I['b'], I['d'], o['d'], I['d'], I['M'], o['M'],
                                      I['M'])
            I['YR'] = self.star_mul_table(1, I['n'], I['d'], I['M'], I['d'], I['M'], o['d'], o['M'],
                                          o['b'], True)
            I['CR'] = self.one_coeffs(1, I['n'], I['d'], I['M'], I['d'], I['M'], o['b'], True)
            I['YL'] = self.star_mul_table(1, I['n'], I['d'], I['M'], I['d'], I['M'], O0['d'],
                                          O0['M'], O0['b'], False)
            I['CL'] = self.one_coeffs(1, I['n'], I['d'], I['M'], I['d'], I['M'], O0['b'], False)
        _ = Z
        say("orders and ideals")

    def check_orders(self):
        for i in range(self.h):
            o = self.ORD[i]
            for l in range(4):
                assert (2 * o['M'][l][0]) % o['d'] == 0
            for m in range(3):
                assert sc(o['e'], sub(o['M'][m+1], conjZ(o['M'][m+1]))) == sc(o['d'], o['T'][m])
            for r in range(3):
                for s in range(3):
                    assert self.S[i][r][s] * o['e']**2 == self.Z.pol(o['T'][r], o['T'][s])
            assert o['M'][0] == (o['d'], 0, 0, 0)

    # Pizer's basis of O_0, in the coordinates of B{p}
    def pizer(self):
        p = self.p
        if p % 4 == 3:
            k = (p - 3) // 4
            d, PZ = 2, [(2, 0, 0, 0), (0, 2, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1)]
            return dict(d=d, PZ=PZ, ref=f"Pizer.b3 {k}", doc=f"`Pizer.b3 {k}` (`4·{k} + 3 = {p}`)",
                        basis="`1, i, (1 + j)/2, (i + k)/2`", unfold="Pizer.b3", imp="Pizer")
        if p % 8 == 5:
            k = (p - 5) // 8
            d, PZ = 4, [(4, 0, 0, 0), (2, 0, 2, 2), (0, 1, 2, 1), (0, 0, 4, 0)]
            return dict(d=d, PZ=PZ, ref=f"Pizer.b5 {k}", doc=f"`Pizer.b5 {k}` (`8·{k} + 5 = {p}`)",
                        basis="`1, (1 + j + k)/2, (i + 2j + k)/4, j`", unfold="Pizer.b5", imp="Pizer")
        ell, c = qalg.aux_prime(p)
        s = (ell - 3) // 4
        d = 2 * ell
        PZ = [(ell, 0, ell, 0), (0, ell, 0, ell), (0, 0, 2, 2 * c), (0, 0, 0, 2 * ell)]
        return dict(d=d, PZ=PZ, ref=f"Pizer.bA {p} {s} {c}",
                    doc=(f"`Pizer.bA {p} {s} {c}` (the auxiliary prime `ℓ = 4·{s} + 3 = {ell}`, "
                         f"`(p/ℓ) = −1`, `c = {c}`, `ℓ ∣ c²p + 1`)"),
                    basis=f"`(1 + j)/2, (i + k)/2, (j + {c}k)/{ell}, k`", unfold="Pizer.bA",
                    imp="PizerAux")


# ---------------------------------------------------------------- module texts
def hdr_open(p, extra=""):
    return f"""open Quaternion Matrix

namespace TauTrack.TernarySplit.Q{p}

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.QuatZ{extra}
"""


def write(out, name, text):
    _os.makedirs(out, exist_ok=True)
    open(_os.path.join(out, name + '.lean'), 'w').write(text)
    say("wrote", name)


def orders_module(L):
    p, h = L.p, L.h
    a, b = lit(L.A_), lit(L.B_)
    pz = L.pizer()
    F = [f"""import TauTrack.TernarySplit.Quat389Basic
import TauTrack.TernarySplit.{pz['imp']}

/-!
# Level {p}: the {h} maximal orders of `B_{{{p},∞}}`, their ideals and Gross's lattices

The algebra is `B{p} = ℍ[ℚ, {L.A_}, 0, {L.B_}]` (`i² = {L.A_}`, `j² = {L.B_}`), ramified at `{p}` and `∞`.
`O_0` is Pizer's maximal order (`order{p}_zero_eq_pizer`: the lattice of {pz['doc']}, the basis
{pz['basis']}); `I_0 = O_0, …, I_{h - 1}` are the left `O_0`-ideal classes found by 2-neighbours, and
`O_i` is the right order of `I_i`.

For every `i : Fin {h}`:

* `S{p} i`: **Gross's ternary lattice** `{{2z − trd z : z ∈ O_i}}`, the (LLL-reduced) Gram matrix of
  `nrd`, of determinant `4·{p}²` (`det{p}`); `w{p} i = #O_i^×/2` (proved in `Q{p}Brandt.lean`).
* `ordB{p} i`: a basis `1, b₁, b₂, b₃` of `O_i` with `bₘ − b̄ₘ = tau{p} i m`, and
  `order{p} i : Subring B{p}` (closure under multiplication: one integer multiplication table per
  order, `mul{p}_i`).
* `gross{p} i`: **Gross's lattice `{{z ∈ ℤ + 2O_i : tr z = 0}}` is `⊕ ℤ tau{p} i m`**, and
  `norm_tau{p} i`: **`S{p} i` is the Gram matrix of `nrd` on that basis**.
* `ideal{p} i`: the lattice `I_i` (basis `idB{p} i`, reduced norm `nI{p} i`);
  `leftOrder_ideal{p} i`: `{{x : x I_i ⊆ I_i}} = O_0`, and `rightOrder_ideal{p} i`:
  `{{x : I_i x ⊆ I_i}} = O_i`.

Every identity is an identity of integer vectors checked by one kernel evaluation
(`Quat389Basic.lean`, generic in the algebra). Generated by
`scripts/numerics/ternary_split/gen_quat.py {p}`.

Classical links (recalled): Pizer's maximal orders (Pizer 1980), Gross's ternary lattices
(Gross 1987), the left ideal classes of a maximal order (Brandt, Eichler). No novelty is claimed.
-/

""" + hdr_open(p) + f"""
/-- The definite quaternion algebra ramified at `{p}` and `∞`. -/
abbrev B{p} := ℍ[ℚ, {L.A_}, 0, {L.B_}]

theorem c₁_{p} : ({L.A_} : ℚ) = (({L.A_} : ℤ) : ℚ) := by norm_num

theorem c₃_{p} : ({L.B_} : ℚ) = (({L.B_} : ℤ) : ℚ) := by norm_num

theorem prime_{p} : Nat.Prime {p} := by norm_num

/-! ### Gross's lattices and the weights -/
"""]
    for i in range(h):
        F.append(f"""
/-- Gross's lattice of `O_{i}` (Gram matrix of `nrd`). -/
def S{p}_{i} : Matrix (Fin 3) (Fin 3) ℤ := {m3(L.S[i])}

theorem symm_S{p}_{i} : S{p}_{i}.IsSymm := by decide
""")
    F.append(f"""
/-- **Gross's lattices** `S_i` of the orders `O_i`. -/
def S{p} : Fin {h} → Matrix (Fin 3) (Fin 3) ℤ := ![{", ".join(f"S{p}_{i}" for i in range(h))}]

/-- **The weights** `w_i = #O_i^×/2` (`card_units_order{p}`). -/
def w{p} : Fin {h} → ℕ := ![{", ".join(str(x) for x in L.w)}]
""")
    O0 = L.ORD[0]
    for i in range(h):
        o, I = L.ORD[i], L.IDL[i]
        F.append(f"""
/-! ### `O_{i}` and `I_{i}` -/

/-- `{o['d']}·(1, b₁, b₂, b₃)`, the basis of `O_{i}`. -/
def OM{p}_{i} : Matrix (Fin 4) (Fin 4) ℤ := {m44(o['M'])}

/-- `{o['e']}·τ`, the basis of Gross's lattice of `O_{i}`. -/
def T{p}_{i} : Fin 3 → Fin 4 → ℤ := {m34(o['T'])}

/-- `{I['d']}·(basis of I_{i})`; `nrd I_{i} = {I['n']}`. -/
def IM{p}_{i} : Matrix (Fin 4) (Fin 4) ℤ := {m44(I['M'])}

/-- The multiplication table of `O_{i}`. -/
def X{p}_{i} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(o['X'])}

/-- `O_0·I_{i} ⊆ I_{i}`. -/
def XL{p}_{i} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(I['X0I'])}

/-- `I_{i}·O_{i} ⊆ I_{i}`. -/
def XR{p}_{i} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(I['XIO'])}

/-- `Ī_{i} I_{i} / n ⊆ O_{i}`. -/
def YR{p}_{i} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(I['YR'])}

/-- `1 ∈ Ī_{i} I_{i} / n`. -/
def CR{p}_{i} : Fin 4 → Fin 4 → ℤ := {t44(I['CR'])}

/-- `I_{i} Ī_{i} / n ⊆ O_0`. -/
def YL{p}_{i} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(I['YL'])}

/-- `1 ∈ I_{i} Ī_{i} / n`. -/
def CL{p}_{i} : Fin 4 → Fin 4 → ℤ := {t44(I['CL'])}

theorem mul{p}_{i} :
    MulCert {a} {b} {o['d']} OM{p}_{i} {o['d']} OM{p}_{i} {o['d']} OM{p}_{i} X{p}_{i} := by
  decide +kernel

theorem leftMul{p}_{i} :
    MulCert {a} {b} {O0['d']} OM{p}_0 {I['d']} IM{p}_{i} {I['d']} IM{p}_{i} XL{p}_{i} := by
  decide +kernel

theorem rightMul{p}_{i} :
    MulCert {a} {b} {I['d']} IM{p}_{i} {o['d']} OM{p}_{i} {I['d']} IM{p}_{i} XR{p}_{i} := by
  decide +kernel

theorem rightIn{p}_{i} :
    StarMulCert {a} {b} 1 {I['n']} {I['d']} IM{p}_{i} {I['d']} IM{p}_{i} {o['d']} OM{p}_{i}
      YR{p}_{i} := by
  decide +kernel

theorem rightOne{p}_{i} :
    StarOneCert {a} {b} 1 {I['n']} {I['d']} IM{p}_{i} {I['d']} IM{p}_{i} CR{p}_{i} := by
  decide +kernel

theorem leftIn{p}_{i} :
    MulStarCert {a} {b} 1 {I['n']} {I['d']} IM{p}_{i} {I['d']} IM{p}_{i} {O0['d']} OM{p}_0
      YL{p}_{i} := by
  decide +kernel

theorem leftOne{p}_{i} :
    MulStarOneCert {a} {b} 1 {I['n']} {I['d']} IM{p}_{i} {I['d']} IM{p}_{i} CL{p}_{i} := by
  decide +kernel
""")
    F.append(fin_section(L, pz))
    F.append(f"\nend TauTrack.TernarySplit.Q{p}\n")
    return "".join(F)


def fin_section(L, pz):
    p, h = L.p, L.h
    a, b = lit(L.A_), lit(L.B_)
    H = f"Fin {h}"

    def vec(name):
        return "![" + ", ".join(f"{name}{p}_{i}" for i in range(h)) + "]"

    def agg(thm, stmt):
        out = [f"theorem {thm}{p} (i : {H}) :\n    {stmt} := by", "  fin_cases i"]
        out += [f"  · exact {thm}{p}_{i}" for i in range(h)]
        return "\n".join(out) + "\n"

    odd = [next(k for k in range(3) if L.S[i][k][k] % 2) for i in range(h)]
    out = f"""
/-! ### The {h} orders and ideals -/

/-- Denominators of the order bases. -/
def dO{p} : {H} → ℤ := {v4([o['d'] for o in L.ORD])}

/-- Denominators of the Gross bases. -/
def eT{p} : {H} → ℤ := {v4([o['e'] for o in L.ORD])}

/-- Denominators of the ideal bases. -/
def dI{p} : {H} → ℤ := {v4([I['d'] for I in L.IDL])}

/-- **The reduced norms `nrd I_i`.** -/
def nI{p} : {H} → ℕ := {v4([I['n'] for I in L.IDL])}

/-- The reduced traces of the order bases. -/
def trO{p} : {H} → Fin 4 → ℤ := ![{", ".join(v4(o['tr']) for o in L.ORD)}]

/-- An index `k` with `S{p} i k k` odd. -/
def oddS{p} : {H} → Fin 3 := {v4(odd)}

/-- The order bases (times `dO{p} i`). -/
def OM{p} : {H} → Matrix (Fin 4) (Fin 4) ℤ := {vec('OM')}

/-- The Gross bases (times `eT{p} i`). -/
def T{p} : {H} → Fin 3 → Fin 4 → ℤ := {vec('T')}

/-- The ideal bases (times `dI{p} i`). -/
def IM{p} : {H} → Matrix (Fin 4) (Fin 4) ℤ := {vec('IM')}

def X{p} : {H} → Fin 4 → Fin 4 → Fin 4 → ℤ := {vec('X')}
def XL{p} : {H} → Fin 4 → Fin 4 → Fin 4 → ℤ := {vec('XL')}
def XR{p} : {H} → Fin 4 → Fin 4 → Fin 4 → ℤ := {vec('XR')}
def YR{p} : {H} → Fin 4 → Fin 4 → Fin 4 → ℤ := {vec('YR')}
def CR{p} : {H} → Fin 4 → Fin 4 → ℤ := {vec('CR')}
def YL{p} : {H} → Fin 4 → Fin 4 → Fin 4 → ℤ := {vec('YL')}
def CL{p} : {H} → Fin 4 → Fin 4 → ℤ := {vec('CL')}

/-- **The basis `1, b₁, b₂, b₃` of the order `O_i`.** -/
def ordB{p} (i : {H}) (r : Fin 4) : B{p} := qv (dO{p} i) (OM{p} i r)

/-- **The basis `τ₀, τ₁, τ₂` of Gross's lattice of `O_i`.** -/
def tau{p} (i : {H}) (m : Fin 3) : B{p} := qv (eT{p} i) (T{p} i m)

/-- **The basis of the left ideal `I_i`.** -/
def idB{p} (i : {H}) (r : Fin 4) : B{p} := qv (dI{p} i) (IM{p} i r)

theorem dO{p}_ne : ∀ i, dO{p} i ≠ 0 := by decide

theorem eT{p}_ne : ∀ i, eT{p} i ≠ 0 := by decide

theorem dI{p}_ne : ∀ i, dI{p} i ≠ 0 := by decide

theorem nI{p}_ne : ∀ i, ((nI{p} i : ℕ) : ℤ) ≠ 0 := by decide

theorem OM{p}_zero : ∀ i, OM{p} i 0 = ![dO{p} i, 0, 0, 0] := by decide +kernel

theorem tr{p} : ∀ i l, 2 * OM{p} i l 0 = trO{p} i l * dO{p} i := by decide +kernel

theorem grossCert{p} : ∀ i (m : Fin 3),
    eT{p} i • (OM{p} i m.succ - conjZ (OM{p} i m.succ)) = dO{p} i • T{p} i m := by
  decide +kernel

theorem norm{p} : ∀ i, NormCert {a} {b} (eT{p} i) (T{p} i) (S{p} i) := by decide +kernel

theorem odd{p} : ∀ i, ¬ 2 ∣ S{p} i (oddS{p} i) (oddS{p} i) := by decide +kernel

theorem symm_S{p} (i : {H}) : (S{p} i).IsSymm := by
  fin_cases i
{cases([f"exact symm_S{p}_{i}" for i in range(h)])}
"""
    out += agg('mul', f"MulCert {a} {b} (dO{p} i) (OM{p} i) (dO{p} i) (OM{p} i) (dO{p} i) (OM{p} i) "
               f"(X{p} i)") + "\n"
    out += agg('leftMul', f"MulCert {a} {b} (dO{p} 0) (OM{p} 0) (dI{p} i) (IM{p} i) (dI{p} i) "
               f"(IM{p} i) (XL{p} i)") + "\n"
    out += agg('rightMul', f"MulCert {a} {b} (dI{p} i) (IM{p} i) (dO{p} i) (OM{p} i) (dI{p} i) "
               f"(IM{p} i) (XR{p} i)") + "\n"
    out += agg('rightIn', f"StarMulCert {a} {b} 1 (nI{p} i) (dI{p} i) (IM{p} i) (dI{p} i) (IM{p} i) "
               f"(dO{p} i) (OM{p} i) (YR{p} i)") + "\n"
    out += agg('rightOne', f"StarOneCert {a} {b} 1 (nI{p} i) (dI{p} i) (IM{p} i) (dI{p} i) "
               f"(IM{p} i) (CR{p} i)") + "\n"
    out += agg('leftIn', f"MulStarCert {a} {b} 1 (nI{p} i) (dI{p} i) (IM{p} i) (dI{p} i) (IM{p} i) "
               f"(dO{p} 0) (OM{p} 0) (YL{p} i)") + "\n"
    out += agg('leftOne', f"MulStarOneCert {a} {b} 1 (nI{p} i) (dI{p} i) (IM{p} i) (dI{p} i) "
               f"(IM{p} i) (CL{p} i)") + "\n"
    d0, M0, b0 = L.ORD[0]['d'], L.ORD[0]['M'], L.ORD[0]['b']
    dz, PZ = pz['d'], pz['PZ']
    bPZ = [tuple(Fr(c, dz) for c in r) for r in PZ]
    PZC = [solve_int(b0, x) for x in bPZ]
    ZPC = [solve_int(bPZ, x) for x in b0]
    for r in range(4):
        assert sc(dz, comb4(PZC[r], M0)) == sc(d0, PZ[r])
        assert sc(d0, comb4(ZPC[r], PZ)) == sc(dz, M0[r])
    out += f"""
/-- Pizer's basis in the basis of `O_0`. -/
def PZC{p} : Fin 4 → Fin 4 → ℤ := {t44(PZC)}

/-- The basis of `O_0` in Pizer's basis. -/
def ZPC{p} : Fin 4 → Fin 4 → ℤ := {t44(ZPC)}

theorem det{p} (i : {H}) : (S{p} i).det = 4 * (({p} : ℕ) : ℤ) ^ 2 := by
  rw [Matrix.det_fin_three]
  revert i
  decide +kernel

/-! ### The orders -/

theorem ordB{p}_zero (i : {H}) : ordB{p} i 0 = 1 := by
  rw [ordB{p}, OM{p}_zero, ← qv_one]
  exact qv_eq_qv (dO{p}_ne i) one_ne_zero (by simp)

theorem ordB{p}_mul_mem (i : {H}) (r s : Fin 4) :
    ordB{p} i r * ordB{p} i s ∈ latt (ordB{p} i) :=
  MulCert.mem c₁_{p} c₃_{p} (dO{p}_ne i) (dO{p}_ne i) (dO{p}_ne i) (mul{p} i) r s

theorem two_re_ordB{p} (i : {H}) (l : Fin 4) : 2 * (ordB{p} i l).re = trO{p} i l :=
  two_re_qv (dO{p}_ne i) (tr{p} i l)

/-- **The maximal order `O_i`** (the right order of `I_i`, `rightOrder_ideal{p}`). -/
def order{p} (i : {H}) : Subring B{p} :=
  order (ordB{p} i) (ordB{p}_zero i) (ordB{p}_mul_mem i)

theorem coe_order{p} (i : {H}) :
    (order{p} i : Set B{p}) = (latt (ordB{p} i) : Set B{p}) := rfl

theorem star_mem_order{p} (i : {H}) {{x : B{p}}} (hx : x ∈ order{p} i) : star x ∈ order{p} i :=
  star_mem_latt (ordB{p}_zero i) (two_re_ordB{p} i) hx

theorem grossBasis_ordB{p} (i : {H}) (m : Fin 3) : grossBasis (ordB{p} i) m = tau{p} i m := by
  show grossBasis (fun r ↦ qv (dO{p} i) (OM{p} i r)) m = _
  rw [grossBasis_qv]
  exact qv_eq_qv (dO{p}_ne i) (eT{p}_ne i) (grossCert{p} i m)

/-- **Gross's lattice of `O_i`**: `{{z ∈ ℤ + 2O_i : tr z = 0}} = ⊕ ℤ τ_m`. -/
theorem gross{p} (i : {H}) :
    grossLatt (order{p} i : Set B{p}) =
      Set.range fun y : Fin 3 → ℤ ↦ ∑ m, ((y m : ℤ) : ℚ) • tau{p} i m := by
  have h := grossLatt_eq (ordB{p} i) (ordB{p}_zero i) (two_re_ordB{p} i)
  simp only [grossBasis_ordB{p}] at h
  exact h

/-- **`S{p} i` is the norm form of Gross's lattice of `O_i`**: `tf (S{p} i) y = nrd (Σ yₘ τₘ)`. -/
theorem norm_tau{p} (i : {H}) (y₀ y₁ y₂ : ℤ) :
    (tf (S{p} i) y₀ y₁ y₂ : ℚ) =
      qnrd ((y₀ : ℚ) • tau{p} i 0 + (y₁ : ℚ) • tau{p} i 1 + (y₂ : ℚ) • tau{p} i 2) :=
  tf_eq_qnrd_of_polZ {a} {b} c₁_{p} c₃_{p} (eT{p}_ne i) (norm{p} i) y₀ y₁ y₂

/-! ### The ideals -/

/-- **The left `O_0`-ideal `I_i`.** -/
def ideal{p} (i : {H}) : AddSubgroup B{p} := latt (idB{p} i)

/-- `s_i = 1/nrd(I_i)`. -/
def sI{p} (i : {H}) : ℚ := ((1 : ℤ) : ℚ) / ((nI{p} i : ℕ) : ℤ)

theorem order_mul_ideal{p} (i : {H}) (r t : Fin 4) :
    ordB{p} 0 r * idB{p} i t ∈ ideal{p} i :=
  MulCert.mem c₁_{p} c₃_{p} (dO{p}_ne 0) (dI{p}_ne i) (dI{p}_ne i) (leftMul{p} i) r t

theorem ideal_mul_order{p} (i : {H}) (r t : Fin 4) :
    idB{p} i r * ordB{p} i t ∈ ideal{p} i :=
  MulCert.mem c₁_{p} c₃_{p} (dI{p}_ne i) (dO{p}_ne i) (dI{p}_ne i) (rightMul{p} i) r t

/-- `Ī_i I_i / nrd(I_i) ⊆ O_i`. -/
theorem star_ideal_mul{p} (i : {H}) (r t : Fin 4) :
    sI{p} i • (star (idB{p} i r) * idB{p} i t) ∈ latt (ordB{p} i) :=
  StarMulCert.mem c₁_{p} c₃_{p} (nI{p}_ne i) (dI{p}_ne i) (dI{p}_ne i) (dO{p}_ne i)
    (rightIn{p} i) r t

/-- `I_i Ī_i / nrd(I_i) ⊆ O_0`. -/
theorem ideal_mul_star{p} (i : {H}) (r t : Fin 4) :
    sI{p} i • (idB{p} i r * star (idB{p} i t)) ∈ latt (ordB{p} 0) :=
  MulStarCert.mem c₁_{p} c₃_{p} (nI{p}_ne i) (dI{p}_ne i) (dI{p}_ne i) (dO{p}_ne 0)
    (leftIn{p} i) r t

theorem one_star_ideal{p} (i : {H}) :
    (1 : B{p}) = ∑ r, ∑ t, ((CR{p} i r t : ℤ) : ℚ) • (sI{p} i • (star (idB{p} i r) * idB{p} i t)) :=
  StarOneCert.eq c₁_{p} c₃_{p} (nI{p}_ne i) (dI{p}_ne i) (dI{p}_ne i) (rightOne{p} i)

theorem one_ideal_star{p} (i : {H}) :
    (1 : B{p}) = ∑ r, ∑ t, ((CL{p} i r t : ℤ) : ℚ) • (sI{p} i • (idB{p} i r * star (idB{p} i t))) :=
  MulStarOneCert.eq c₁_{p} c₃_{p} (nI{p}_ne i) (dI{p}_ne i) (dI{p}_ne i) (leftOne{p} i)

/-- **The right order of `I_i` is `O_i`.** -/
theorem rightOrder_ideal{p} (i : {H}) :
    {{x | ∀ y ∈ ideal{p} i, y * x ∈ ideal{p} i}} = (order{p} i : Set B{p}) :=
  rightOrder_eq (ideal_mul_order{p} i) (star_ideal_mul{p} i) ⟨_, one_star_ideal{p} i⟩

/-- **The left order of `I_i` is `O_0`.** -/
theorem leftOrder_ideal{p} (i : {H}) :
    {{x | ∀ y ∈ ideal{p} i, x * y ∈ ideal{p} i}} = (order{p} 0 : Set B{p}) :=
  leftOrder_eq (order_mul_ideal{p} i) (ideal_mul_star{p} i) ⟨_, one_ideal_star{p} i⟩

/-! ### Pizer's order -/

/-- Pizer's basis {pz['basis']} in `B{p}`. -/
def pz{p} (r : Fin 4) : B{p} := qv {dz} ({m44(PZ)} r)

/-- `pz{p}` has the coordinates of {pz['doc']}. -/
theorem pz{p}_coords (r : Fin 4) :
    (pz{p} r).re = ({pz['ref']} r).re ∧ (pz{p} r).imI = ({pz['ref']} r).imI ∧
      (pz{p} r).imJ = ({pz['ref']} r).imJ ∧ (pz{p} r).imK = ({pz['ref']} r).imK := by
  fin_cases r <;> norm_num [pz{p}, qv, {pz['unfold']}]

theorem pz{p}_le : LattLeCert (dO{p} 0) (OM{p} 0) {dz} {m44(PZ)} PZC{p} := by
  decide +kernel

theorem ordB{p}_zero_le : LattLeCert {dz} {m44(PZ)} (dO{p} 0) (OM{p} 0) ZPC{p} := by
  decide +kernel

/-- **`O_0` is Pizer's maximal order.** -/
theorem order{p}_zero_eq_pizer : latt (ordB{p} 0) = latt pz{p} :=
  le_antisymm (latt_le_ofZ (by decide) (dO{p}_ne 0) ordB{p}_zero_le)
    (latt_le_ofZ (dO{p}_ne 0) (by decide) pz{p}_le)
"""
    return out


# ---------------------------------------------------------------- pairs
PI = [0, 0, 0, 1, 1, 2]
PJ = [1, 2, 3, 2, 3, 3]


def coords3(Sb, u):
    assert u[0] == 0, u
    Mt = pari.matrix(3, 3, [str(Sb[c][r + 1]) for r in range(3) for c in range(3)])
    sol = pari.matsolve(Mt, pari.matrix(3, 1, [str(u[r + 1]) for r in range(3)]))
    out = [Fr(str(sol[r, 0])) for r in range(3)]
    assert all(x.denominator == 1 for x in out), (u, out)
    return [int(x) for x in out]


def rank1(Sm, p):
    for k in range(3):
        if Sm[k][k] % p:
            c = Sm[k][k] % p
            mu = [(Sm[k][l] * pow(c, -1, p)) % p for l in range(3)]
            assert all((Sm[a][b] - c * mu[a] * mu[b]) % p == 0 for a in range(3) for b in range(3))
            return mu, c
    raise ValueError


def quot(Sm, m_, c, p):
    Qm = [[Sm[a][b] - c * m_[a] * m_[b] for b in range(3)] for a in range(3)]
    assert all(x % p == 0 for r in Qm for x in r)
    return [[x // p for x in r] for r in Qm]


def pair_data(L, i, j):
    p, B, Q, Z = L.p, L.B, L.Q, L.Z
    M = Q.lattice(i, j)
    n = Fr(qalg.lat_nrd(B, M))
    assert qalg.lat_scale(qalg.lat_conj(M), Fr(Q.norms[i]) / Fr(Q.norms[j])) == Q.lattice(j, i)
    basis, G = L.lll_basis(M, n)
    assert int(pari.matdet(pmat(G))) == p * p
    dP = denom(basis)
    P = to_int(basis, dP)
    nn, nd = n.numerator, n.denominator
    for r in range(4):
        for s_ in range(4):
            assert G[r][s_] * dP**2 * nn == 2 * nd * Z.pol(P[r], P[s_])
    cols = []
    for k in range(6):
        x, y = basis[PI[k]], basis[PJ[k]]
        u = tuple(Fr(c) / n for c in (a - b for a, b in zip(B.mul(x, conj(y)), B.mul(y, conj(x)))))
        v = tuple(Fr(c) / n for c in (a - b for a, b in zip(B.mul(conj(x), y), B.mul(conj(y), x))))
        cols.append(coords3(L.Sbasis[i], u) + coords3(L.Sbasis[j], v))
    iota = [[cols[k][r] for k in range(6)] for r in range(6)]
    oi, oj = L.ORD[i], L.ORD[j]
    for k in range(6):
        uL = sub(Z.mul(P[PI[k]], conjZ(P[PJ[k]])), Z.mul(P[PJ[k]], conjZ(P[PI[k]])))
        uR = sub(Z.mul(conjZ(P[PI[k]]), P[PJ[k]]), Z.mul(conjZ(P[PJ[k]]), P[PI[k]]))
        rhsL = sc(dP * dP, sc(nn, add(add(sc(iota[0][k], oi['T'][0]), sc(iota[1][k], oi['T'][1])),
                                      sc(iota[2][k], oi['T'][2]))))
        rhsR = sc(dP * dP, sc(nn, add(add(sc(iota[3][k], oj['T'][0]), sc(iota[4][k], oj['T'][1])),
                                      sc(iota[5][k], oj['T'][2]))))
        assert sc(nd * oi['e'], uL) == rhsL
        assert sc(nd * oj['e'], uR) == rhsR
    Ii, Ij = L.IDL[i], L.IDL[j]
    PX = L.star_mul_table(1, Ii['n'], Ii['d'], Ii['M'], Ij['d'], Ij['M'], dP, P, basis, True)
    gens, raw = [], []
    for r in range(4):
        for t in range(4):
            w = Z.mul(conjZ(Ii['M'][r]), Ij['M'][t])
            raw.append(w)
            gens.append(tuple(Fr(c, Ii['n'] * Ii['d'] * Ij['d']) for c in w))
    ys = span_coeffs(gens, basis)
    PY = [[[ys[u][4*r + t] for t in range(4)] for r in range(4)] for u in range(4)]
    for u in range(4):
        tot = (0, 0, 0, 0)
        for g in range(16):
            tot = add(tot, sc(ys[u][g], raw[g]))
        assert sc(Ii['n'] * Ii['d'] * Ij['d'], P[u]) == sc(dP, tot)
    S1, S2 = L.S[i], L.S[j]
    mu1, c1 = rank1(S1, p)
    mu2, c2 = rank1(S2, p)
    t = next(t for t in range(1, p) if (t * t * c1 - c2) % p == 0)
    mu2 = [(t * x) % p for x in mu2]
    d, Ld = ldl(G)
    adj = pari.matadjoint(pmat(G))
    A = [[Fr(str(adj[a_, b_])) * p / (p * p) for b_ in range(4)] for a_ in range(4)]
    assert all(x.denominator == 1 for r in A for x in r)
    A = [[int(x) for x in r] for r in A]
    assert all(A[k][k] % 2 == 0 for k in range(4))
    odd = next(k for k in range(6) if [S1[0][0], S1[1][1], S1[2][2], S2[0][0], S2[1][1],
                                         S2[2][2]][k] % 2)
    Q1 = quot(S1, mu1, c1, p)
    Q2 = quot(S2, mu2, c1, p)
    return dict(i=i, j=j, G=G, A=A, d=d, L=Ld, n=n, nn=nn, nd=nd, dP=dP, P=P, iota=iota, PX=PX,
                PY=PY, c=c1, mu=mu1 + mu2, odd=odd, Q1=Q1, Q2=Q2)


def pair_lean(L, e):
    p = L.p
    a, b = lit(L.A_), lit(L.B_)
    i, j = e['i'], e['j']
    X = f"{p}_{i}_{j}"
    d, Ld = e['d'], e['L']
    return f"""
/-! ### `I_{i}⁻¹ I_{j}` -/

/-- **The lattice `I_{i}⁻¹ I_{j}`** with the form `2 nrd / nrd(I_{i}⁻¹ I_{j})`: level {p}. -/
def L{X} : EvenQuatGram {p} where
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
      ({Ld[0][1]}) ({Ld[0][2]}) ({Ld[0][3]}) ({Ld[1][2]}) ({Ld[1][3]}) ({Ld[2][3]})) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The gluing map `Λ²(I_{i}⁻¹ I_{j}) → S_{i} ⊕ S_{j}`. -/
def iota{X} : Matrix (Fin 6) (Fin 6) ℤ :=
  {m6(e['iota'])}

/-- The reduction vector `μ`. -/
def mu{X} : Fin 6 → ℤ := {v4(e['mu'])}

theorem sq₁{X} :
    S{p}_{i} - ({e['c']} : ℤ) • vecMulVec (lo mu{X}) (lo mu{X}) = (({p} : ℕ) : ℤ) • {m3(e['Q1'])} := by
  decide +kernel

theorem sq₂{X} :
    S{p}_{j} - ({e['c']} : ℤ) • vecMulVec (hi mu{X}) (hi mu{X}) = (({p} : ℕ) : ℤ) • {m3(e['Q2'])} := by
  decide +kernel

/-- `{e['dP']}·(basis of I_{i}⁻¹ I_{j})`; `nrd = {e['n']}`. -/
def PM{X} : Matrix (Fin 4) (Fin 4) ℤ := {m44(e['P'])}

/-- `Ī_{i} I_{j} / nrd(I_{i}) ⊆ I_{i}⁻¹ I_{j}`. -/
def PX{X} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(e['PX'])}

/-- `I_{i}⁻¹ I_{j} ⊆ Ī_{i} I_{j} / nrd(I_{i})`. -/
def PY{X} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  {t444(e['PY'])}

theorem gramQ{X} : GramCert {a} {b} {e['dP']} PM{X} {e['nn']} {e['nd']} L{X}.G := by
  decide +kernel

theorem leftQ{X} :
    LeftCert {a} {b} {e['dP']} PM{X} {e['nn']} {e['nd']} (eT{p} {i}) (T{p} {i}) iota{X} := by
  decide +kernel

theorem rightQ{X} :
    RightCert {a} {b} {e['dP']} PM{X} {e['nn']} {e['nd']} (eT{p} {j}) (T{p} {j}) iota{X} := by
  decide +kernel

theorem pairA{X} : StarMulCert {a} {b} 1 (nI{p} {i}) (dI{p} {i}) (IM{p} {i}) (dI{p} {j})
    (IM{p} {j}) {e['dP']} PM{X} PX{X} := by
  decide +kernel

theorem pairB{X} : SpanCert {a} {b} 1 (nI{p} {i}) (dI{p} {i}) (IM{p} {i}) (dI{p} {j})
    (IM{p} {j}) {e['dP']} PM{X} PY{X} := by
  decide +kernel

/-- **The quaternionic gluing of `I_{i}⁻¹ I_{j}`** (`QuatGlue.ofZ`). -/
def qglue{X} : QuatGlue {p} ({L.A_}) ({L.B_}) :=
  QuatGlue.ofZ {a} {b} c₁_{p} c₃_{p} {e['dP']} PM{X} {e['nn']} {e['nd']} (eT{p} {i}) (T{p} {i})
    (eT{p} {j}) (T{p} {j}) L{X} S{p}_{i} S{p}_{j} iota{X} ({e['c']}) mu{X} prime_{p} (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (eT{p}_ne {i}) (eT{p}_ne {j})
    gramQ{X} symm_S{p}_{i} symm_S{p}_{j} (norm{p} {i}) (norm{p} {j}) (det{p} {i}) (det{p} {j})
    leftQ{X} rightQ{X} (by decide) (sq₁_of_cert sq₁{X}) (sq₂_of_cert sq₂{X})
    ⟨{e['odd']}, by decide⟩

/-- **`I_{i}⁻¹ I_{j} = Ī_{i} I_{j} / nrd(I_{i})`**: the lattice of `qglue{X}`. -/
theorem latt_qglue{X} :
    latt qglue{X}.b = prodLatt (sI{p} {i}) (ideal{p} {i}) (ideal{p} {j}) :=
  latt_eq_prodLatt_ofZ c₁_{p} c₃_{p} (nI{p}_ne {i}) (dI{p}_ne {i}) (dI{p}_ne {j}) (by decide)
    pairA{X} pairB{X}
"""


def pair_module(L, name, prs, data):
    p = L.p
    F = [f"""import TauTrack.TernarySplit.Q{p}Orders

/-!
# Level {p}: the lattices `I_i⁻¹ I_j` and their quaternionic gluings ({name})

For each pair `(i, j)`, `i ≤ j`, below:

* `L{p}_i_j : EvenQuatGram {p}`, the lattice `I_i⁻¹ I_j` with the form `2 nrd / nrd(I_i⁻¹ I_j)`
  (LLL-reduced; `det = {p}²`), and its basis `PM{p}_i_j` in `B{p} = ℍ[ℚ, {L.A_}, 0, {L.B_}]`;
* `qglue{p}_i_j : QuatGlue {p} ({L.A_}) ({L.B_})` (`QuatGlue.ofZ`): the Gram matrix is `2 nrd / n` on that
  basis (`gramQ`), and the gluing `x ∧ y ↦ ((x ȳ − y x̄)/n, (x̄ y − ȳ x)/n)` into Gross's lattices of
  `O_i`, `O_j` has the matrix `iota{p}_i_j` (`leftQ`, `rightQ`);
* `latt_qglue{p}_i_j`: **the lattice is `I_i⁻¹ I_j = Ī_i I_j / nrd(I_i)`**.

Generated by `scripts/numerics/ternary_split/gen_quat.py {p}`.
-/

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q{p}

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.Siegel.KleinQuadric
open TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.General
open TauTrack.TernarySplit.QuatZ TauTrack.GrossZagier.KleinOrbitalBocherer
"""]
    for (i, j) in prs:
        F.append(pair_lean(L, data[(i, j)]))
    F.append(f"\nend TauTrack.TernarySplit.Q{p}\n")
    return "".join(F)


# ---------------------------------------------------------------- theta series
def box_counts(G, A, p, MTH):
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


def theta_module(L, name, src, prs, data):
    p, MTH = L.p, L.MTH
    F = [f"""import TauTrack.TernarySplit.{src}
import TauTrack.BSDLadder.KroneckerTheta

/-!
# Level {p}: the theta series of the lattices of `{src}` up to `q^{MTH}`

For each lattice `L{p}_i_j = I_i⁻¹ I_j` below:

* `sh{p}_i_j`: the representation numbers `r(2m) = #{{x : 2 nrd(x)/n = 2m}}`, `0 ≤ m ≤ {MTH}`;
* `hist{p}_i_j`: one kernel computation, the packed histogram of the form over a box containing
  every vector with `Q ≤ {2 * MTH}`;
* `agree{p}_i_j`: `thetaZ L{p}_i_j` has the coefficients `sh{p}_i_j` up to `q^{MTH}`
  (`Kronecker.agree_thetaZ_of_boxPow`).

`{MTH} = ⌊2·{p + 1}/12⌋` is Sturm's bound for weight 2 on `Γ₀({p})`.
Generated by `scripts/numerics/ternary_split/gen_quat.py {p}`.
-/

namespace TauTrack.TernarySplit.Q{p}

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
open TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
"""]
    for (i, j) in prs:
        G, A = data[(i, j)]['G'], data[(i, j)]['A']
        bs, cnt, npts = box_counts(G, A, p, MTH)
        ref = L.Q.theta_counts(i, j, MTH)
        assert ref == cnt, (i, j)
        data[(i, j)]['sh'] = cnt
        Bk = 1
        while 2 ** Bk <= max(npts, max(cnt)):
            Bk += 1
        X = f"{p}_{i}_{j}"
        F.append(f"""
/-- `r(2m)`, `m ≤ {MTH}`, for `I_{i}⁻¹ I_{j}`. -/
def sh{X} : List ℕ := [{", ".join(str(x) for x in cnt)}]

/-- The quadratic form of `L{X}` with explicit coefficients. -/
def q{X} (a b c d : ℤ) : ℤ :=
  {qform_text(G)}

theorem qf{X} (a b c d : ℤ) : qf L{X}.G a b c d = q{X} a b c d := by
  simp [qf, q{X}, L{X}]

set_option maxRecDepth 100000 in
/-- The packed histogram of `I_{i}⁻¹ I_{j}` for `Q ≤ {2 * MTH}`: the box
`|x| ≤ ({bs[0]}, {bs[1]}, {bs[2]}, {bs[3]})` has {npts} points. -/
theorem hist{X} :
    boxPow (2 ^ {Bk}) {MTH} q{X} {bs[0]} {bs[1]} {bs[2]} {bs[3]} = pack (2 ^ {Bk}) sh{X} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **`θ` of `I_{i}⁻¹ I_{j}` up to `q^{MTH}`.** -/
theorem agree{X} : AgreeTo {MTH} (thetaZ L{X}) (zN sh{X}) :=
  agree_thetaZ_of_boxPow (by norm_num) L{X} q{X} qf{X} {bs[0]} {bs[1]} {bs[2]} {bs[3]} sh{X}
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist{X}
""")
        say("theta", i, j, npts)
    F.append(f"\nend TauTrack.TernarySplit.Q{p}\n")
    return "".join(F)


# ---------------------------------------------------------------- tables
def mn(i, j):
    return (i, j) if i <= j else (j, i)


def table_def(L, kind, name, typ, fmt):
    h = L.h
    F = []
    for k in range(h):
        items = [fmt(*mn(k, j)) for j in range(h)]
        F.append(f"""
/-- Row `{k}` of `{name}` (entries `j < {k}` are placeholders, never used). -/
{kind} {name}Row_{k} : Fin {h} → {typ} :=
  ![
{vec_lines(items)}]
""")
    F.append(f"""
/-- The table `{name}` (entries `(i, j)`, `i ≤ j`). -/
{kind} {name} : Fin {h} → Fin {h} → {typ} :=
  ![
{vec_lines([f"{name}Row_{k}" for k in range(h)])}]
""")
    return "".join(F)


def tables_modules(L, pair_mods, theta_mods, per_row):
    p, h, MTH = L.p, L.h, L.MTH
    hdr_t = f"""open Quaternion Matrix

namespace TauTrack.TernarySplit.Q{p}

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ
"""
    mods = {}
    T = ["".join(f"import TauTrack.TernarySplit.{m}\n" for m in pair_mods), f"""
/-!
# Level {p}: the {h} × {h} tables of lattices `I_i⁻¹ I_j` and their gluings

Upper tables (entries `i ≤ j`): `latUp{p} i j = L{p}_i_j`, `qglueUp{p} i j = qglue{p}_i_j`. The
full tables (`Q{p}Spec.lean`) take the conjugate (`QuatGlue.conj`) below the diagonal.

Generated by `scripts/numerics/ternary_split/gen_quat.py {p}`.
-/

""", hdr_t]
    T.append(table_def(L, "def", f"latUp{p}", f"EvenQuatGram {p}", lambda i, j: f"L{p}_{i}_{j}"))
    T.append(table_def(L, "def", f"qglueUp{p}", f"QuatGlue {p} ({L.A_}) ({L.B_})",
                       lambda i, j: f"qglue{p}_{i}_{j}"))
    T.append(f"\nend TauTrack.TernarySplit.Q{p}\n")
    mods[f'Q{p}Table'] = "".join(T)
    rows_mods = []
    for part, start in enumerate(range(0, h, per_row)):
        rows = range(start, min(h, start + per_row))
        name = f'Q{p}Rows{part}'
        rows_mods.append(name)
        G = [f"""import TauTrack.TernarySplit.Q{p}Table

/-!
# Level {p}: the upper table, rows {rows[0]}–{rows[-1]}

`upRow{p}_k`: for `k ≤ j`, the gluing `qglueUp{p} k j` has the lattice `latUp{p} k j` and the
ternary forms `S{p} k`, `S{p} j`, and its lattice is `Ī_k I_j / nrd(I_k)`.

Generated by `scripts/numerics/ternary_split/gen_quat.py {p}`.
-/

""", hdr_t]
        for k in rows:
            G.append(f"""
set_option maxRecDepth 20000 in
theorem upRow{p}_{k} (j : Fin {h}) (hj : {k} ≤ (j : ℕ)) :
    (qglueUp{p} {k} j).L = latUp{p} {k} j ∧ (qglueUp{p} {k} j).S₁ = S{p} {k} ∧
      (qglueUp{p} {k} j).S₂ = S{p} j ∧
      latt (qglueUp{p} {k} j).b = prodLatt (sI{p} {k}) (ideal{p} {k}) (ideal{p} j) := by
  fin_cases j
""")
            for j in range(h):
                if j < k:
                    G.append("  · exact absurd hj (by decide)\n")
                else:
                    G.append(f"  · exact ⟨rfl, rfl, rfl, latt_qglue{p}_{k}_{j}⟩\n")
        G.append(f"\nend TauTrack.TernarySplit.Q{p}\n")
        mods[name] = "".join(G)
    Th = [f"import TauTrack.TernarySplit.Q{p}Table\n" +
          "".join(f"import TauTrack.TernarySplit.{m}\n" for m in theta_mods), f"""
/-!
# Level {p}: the table of theta series up to `q^{MTH}`

`shUp{p} i j = sh{p}_i_j` (`i ≤ j`): the representation numbers `r(2m)`, `m ≤ {MTH}`, of `I_i⁻¹ I_j`;
`agreeUp{p}`: `θ(latUp{p} i j)` has these coefficients for `i ≤ j`.

Generated by `scripts/numerics/ternary_split/gen_quat.py {p}`.
-/

""", hdr_t, "open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven\n",
          "open TauTrack.BSDLadder.X0ThreeEightyNine\n"]
    Th.append(table_def(L, "def", f"shUp{p}", "List ℕ", lambda i, j: f"sh{p}_{i}_{j}"))
    for k in range(h):
        Th.append(f"""
set_option maxRecDepth 20000 in
theorem agreeUpRow{p}_{k} (j : Fin {h}) (hj : {k} ≤ (j : ℕ)) :
    AgreeTo {MTH} (thetaZ (latUp{p} {k} j)) (zN (shUp{p} {k} j)) := by
  fin_cases j
""")
        for j in range(h):
            Th.append("  · exact absurd hj (by decide)\n" if j < k else f"  · exact agree{p}_{k}_{j}\n")
    Th.append(f"""
/-- **`θ` of `I_i⁻¹ I_j` up to `q^{MTH}`**, `i ≤ j`. -/
theorem agreeUp{p} (i j : Fin {h}) (h : i ≤ j) :
    AgreeTo {MTH} (thetaZ (latUp{p} i j)) (zN (shUp{p} i j)) := by
  fin_cases i
""")
    Th.append(cases([f"exact agreeUpRow{p}_{k} j h" for k in range(h)]))
    Th.append(f"\nend TauTrack.TernarySplit.Q{p}\n")
    mods[f'Q{p}ThetaTable'] = "".join(Th)
    return mods, rows_mods


# ---------------------------------------------------------------- the spec and Brandt modules
def spec_module(L, rows_mods):
    p, h = L.p, L.h
    H = f"Fin {h}"
    imps = "".join(f"import TauTrack.TernarySplit.{m}\n" for m in rows_mods)
    return imps + f"""import TauTrack.TernarySplit.Quat389Lemmas

/-!
# Level {p}: all {h} × {h} lattices `I_i⁻¹ I_j` as quaternion lattices

**Left and right orders of `Ī_i I_j / nrd(I_i)`** (any lattice `latt b` equal to it), from the
certificates of `Q{p}Orders.lean` for `I_i` and `I_j` alone:

* `leftOrder_pair{p}`: **`{{x : x L ⊆ L}} = O_i`**; `rightOrder_pair{p}`: **`{{x : L x ⊆ L}} = O_j`**
  (`QuatZ.mem_of_mul_prodLatt_le`, `QuatZ.mem_of_prodLatt_mul_le`);
* `unitOrder{p}_eq`: `Ī_i I_i / nrd(I_i) = O_i`.

**The full tables**, for all `i, j : {H}`:

* `latAll{p} i j : EvenQuatGram {p}`: `L{p}_i_j` for `i ≤ j` and `L{p}_j_i` for `i > j`;
* `qglueAll{p} i j : QuatGlue {p} ({L.A_}) ({L.B_})`: `qglue{p}_i_j`, or the conjugate gluing
  `(qglue{p}_j_i).conj` for `i > j`; `glueAll{p} i j` its `TernaryGlue`;
* `latt_qglueAll{p}`: **the lattice of `qglueAll{p} i j` is `Ī_i I_j / nrd(I_min(i,j))`**, a
  rational multiple of `I_i⁻¹ I_j = Ī_i I_j / nrd(I_i)`;
* `leftOrder_qglueAll{p}`, `rightOrder_qglueAll{p}`: **its left order is `O_i` and its right order is
  `O_j`**;
* `qf_latAll{p}`: **`latAll{p} i j` is the Gram matrix of `2 nrd / n` on the basis of
  `qglueAll{p} i j`**;
* `glueAll{p}_spec`: `glueAll{p} i j` glues `latAll{p} i j` into `(S{p} i, S{p} j)` at `q = {p}`;
* `latAll{p}_comm`: `latAll{p} i j = latAll{p} j i`.

The level-free statements are those of `Quat389PairOrders.lean` and `Level389AllSpec.lean`, here
generated from the same template. Generated by `scripts/numerics/ternary_split/gen_quat.py {p}`.

Classical links (recalled): Brandt's and Eichler's ideal classes of a definite quaternion algebra;
the lattices `I_i⁻¹ I_j` with the form `nrd / nrd(I_i⁻¹ I_j)` are those of Gross (1987), §1–§5, and
of Pizer's algorithm (1980). No novelty is claimed.
-/

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q{p}

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ

/-! ## Left and right orders of `Ī_i I_j / nrd(I_i)` -/

theorem star_mem_ordB{p} (i : {H}) {{x : B{p}}} (hx : x ∈ latt (ordB{p} i)) :
    star x ∈ latt (ordB{p} i) :=
  star_mem_latt (ordB{p}_zero i) (two_re_ordB{p} i) hx

theorem ideal_mul_order_mem{p} (i : {H}) {{y x : B{p}}} (hy : y ∈ ideal{p} i)
    (hx : x ∈ latt (ordB{p} i)) : y * x ∈ ideal{p} i :=
  mul_mem_of_basis (ideal_mul_order{p} i) hy hx

theorem order_mul_ideal_mem{p} (i : {H}) {{o y : B{p}}} (ho : o ∈ latt (ordB{p} 0))
    (hy : y ∈ ideal{p} i) : o * y ∈ ideal{p} i :=
  mul_mem_of_basis (order_mul_ideal{p} i) ho hy

theorem star_ideal_mul_mem{p} (i : {H}) {{y y' : B{p}}} (hy : y ∈ ideal{p} i)
    (hy' : y' ∈ ideal{p} i) : sI{p} i • (star y * y') ∈ latt (ordB{p} i) :=
  smul_star_mul_mem (star_ideal_mul{p} i) hy hy'

theorem ideal_mul_star_mem{p} (i : {H}) {{y y' : B{p}}} (hy : y ∈ ideal{p} i)
    (hy' : y' ∈ ideal{p} i) : sI{p} i • (y * star y') ∈ latt (ordB{p} 0) :=
  smul_mul_star_mem (ideal_mul_star{p} i) hy hy'

theorem one_mem_star_ideal{p} (i : {H}) :
    (1 : B{p}) ∈ prodLatt (sI{p} i) (ideal{p} i) (ideal{p} i) :=
  one_mem_prodLatt (one_star_ideal{p} i)

theorem one_mem_ideal_star{p} (i : {H}) :
    (1 : B{p}) ∈ prodLattR (sI{p} i) (ideal{p} i) (ideal{p} i) :=
  one_mem_prodLattR (one_ideal_star{p} i)

/-- **The left order of `Ī_i I_j / nrd(I_i)` is `O_i`.** -/
theorem leftOrder_pair{p} (i j : {H}) {{b : Fin 4 → B{p}}}
    (hb : latt b = prodLatt (sI{p} i) (ideal{p} i) (ideal{p} j)) :
    {{x | ∀ y ∈ latt b, x * y ∈ latt b}} = (order{p} i : Set B{p}) := by
  rw [hb, coe_order{p}]
  ext x
  constructor
  · intro hx
    exact mem_of_mul_prodLatt_le (O₀ := latt (ordB{p} 0)) (fun y hy y' hy' ↦
      star_ideal_mul_mem{p} i hy hy') (one_mem_star_ideal{p} i)
      (fun w hw w' hw' ↦ ideal_mul_star_mem{p} j hw hw') (one_mem_ideal_star{p} j)
      (fun o ho y hy ↦ order_mul_ideal_mem{p} i ho hy) hx
  · intro hx z hz
    exact mul_mem_prodLatt (fun y hy x hx ↦ ideal_mul_order_mem{p} i hy hx)
      (fun x hx ↦ star_mem_ordB{p} i hx) hx hz

/-- **The right order of `Ī_i I_j / nrd(I_i)` is `O_j`.** -/
theorem rightOrder_pair{p} (i j : {H}) {{b : Fin 4 → B{p}}}
    (hb : latt b = prodLatt (sI{p} i) (ideal{p} i) (ideal{p} j)) :
    {{x | ∀ y ∈ latt b, y * x ∈ latt b}} = (order{p} j : Set B{p}) := by
  rw [hb, coe_order{p}]
  ext x
  constructor
  · intro hx
    exact mem_of_prodLatt_mul_le (O₀ := latt (ordB{p} 0)) (fun w hw w' hw' ↦
      star_ideal_mul_mem{p} j hw hw') (one_mem_star_ideal{p} j)
      (fun y hy y' hy' ↦ ideal_mul_star_mem{p} i hy hy') (one_mem_ideal_star{p} i)
      (fun o ho w hw ↦ order_mul_ideal_mem{p} j ho hw) hx
  · intro hx z hz
    exact prodLatt_mul_mem (fun y hy x hx ↦ ideal_mul_order_mem{p} j hy hx) hx hz

/-- **`Ī_i I_i / nrd(I_i) = O_i`.** -/
theorem unitOrder{p}_eq (i : {H}) :
    prodLatt (sI{p} i) (ideal{p} i) (ideal{p} i) = latt (ordB{p} i) :=
  prodLatt_self_eq (fun _ hy _ hy' ↦ star_ideal_mul_mem{p} i hy hy') (one_mem_star_ideal{p} i)
    (fun _ hy _ hx ↦ ideal_mul_order_mem{p} i hy hx)

/-! ## The {h} × {h} tables -/

set_option maxRecDepth 20000 in
/-- The upper table: the four statements of `upRow{p}_k` for every `i ≤ j`. -/
theorem upRow{p} (i j : {H}) (h : i ≤ j) :
    (qglueUp{p} i j).L = latUp{p} i j ∧ (qglueUp{p} i j).S₁ = S{p} i ∧ (qglueUp{p} i j).S₂ = S{p} j ∧
      latt (qglueUp{p} i j).b = prodLatt (sI{p} i) (ideal{p} i) (ideal{p} j) := by
  fin_cases i
{cases([f"exact upRow{p}_{k} j h" for k in range(h)])}
/-- **The lattices `I_i⁻¹ I_j`**, `i, j : {H}`, with the form `2 nrd / n`. -/
def latAll{p} (i j : {H}) : EvenQuatGram {p} :=
  if i ≤ j then latUp{p} i j else latUp{p} j i

/-- **The quaternionic gluings** (`General.QuatGlue`) of the lattices `I_i⁻¹ I_j`. -/
noncomputable def qglueAll{p} (i j : {H}) : QuatGlue {p} ({L.A_}) ({L.B_}) :=
  if i ≤ j then qglueUp{p} i j else (qglueUp{p} j i).conj

/-- **The ternary gluings** of the lattices `I_i⁻¹ I_j` into `(S{p} i, S{p} j)`. -/
noncomputable def glueAll{p} (i j : {H}) : TernaryGlue {p} := (qglueAll{p} i j).toTernaryGlue

theorem latAll{p}_comm (i j : {H}) : latAll{p} i j = latAll{p} j i := by
  unfold latAll{p}
  split_ifs with h₁ h₂ h₂
  · rw [le_antisymm h₁ h₂]
  · rfl
  · rfl
  · exact absurd (le_total i j) (by tauto)

/-- **The lattice of `qglueAll{p} i j` is `Ī_i I_j / nrd(I_min(i,j))`.** -/
theorem latt_qglueAll{p} (i j : {H}) :
    latt (qglueAll{p} i j).b = prodLatt (sI{p} (min i j)) (ideal{p} i) (ideal{p} j) := by
  unfold qglueAll{p}
  split_ifs with h
  · rw [min_eq_left h]
    exact (upRow{p} i j h).2.2.2
  · have h' : j ≤ i := le_of_lt (not_le.mp h)
    rw [min_eq_right h']
    exact latt_star_eq_prodLatt (upRow{p} j i h').2.2.2

/-- **The left order of `I_i⁻¹ I_j` is `O_i`.** -/
theorem leftOrder_qglueAll{p} (i j : {H}) :
    {{x | ∀ y ∈ latt (qglueAll{p} i j).b, x * y ∈ latt (qglueAll{p} i j).b}} =
      (order{p} i : Set B{p}) := by
  unfold qglueAll{p}
  split_ifs with h
  · exact leftOrder_pair{p} i j (upRow{p} i j h).2.2.2
  · have h' : j ≤ i := le_of_lt (not_le.mp h)
    exact leftOrder_star (fun x hx ↦ star_mem_order{p} i hx)
      (rightOrder_pair{p} j i (upRow{p} j i h').2.2.2)

/-- **The right order of `I_i⁻¹ I_j` is `O_j`.** -/
theorem rightOrder_qglueAll{p} (i j : {H}) :
    {{x | ∀ y ∈ latt (qglueAll{p} i j).b, y * x ∈ latt (qglueAll{p} i j).b}} =
      (order{p} j : Set B{p}) := by
  unfold qglueAll{p}
  split_ifs with h
  · exact rightOrder_pair{p} i j (upRow{p} i j h).2.2.2
  · have h' : j ≤ i := le_of_lt (not_le.mp h)
    exact rightOrder_star (fun x hx ↦ star_mem_order{p} j hx)
      (leftOrder_pair{p} j i (upRow{p} j i h').2.2.2)

theorem qglueAll{p}_L (i j : {H}) : (qglueAll{p} i j).L = latAll{p} i j := by
  unfold qglueAll{p} latAll{p}
  split_ifs with h
  · exact (upRow{p} i j h).1
  · exact (upRow{p} j i (le_of_lt (not_le.mp h))).1

/-- **`latAll{p} i j` is the Gram matrix of `2 nrd / n` on the basis of `qglueAll{p} i j`.** -/
theorem qf_latAll{p} (i j : {H}) (x : Fin 4 → ℤ) :
    (qf (latAll{p} i j).G (x 0) (x 1) (x 2) (x 3) : ℚ) =
      2 * qnrd (ofCoord (qglueAll{p} i j).b x) / (qglueAll{p} i j).n := by
  rw [← qglueAll{p}_L]
  exact (qglueAll{p} i j).two_qnrd x

/-- `glueAll{p} i j` glues `latAll{p} i j` into `(S{p} i, S{p} j)` at `q = {p}`. -/
theorem glueAll{p}_spec (i j : {H}) :
    (glueAll{p} i j).q = {p} ∧ (glueAll{p} i j).S₁ = S{p} i ∧ (glueAll{p} i j).S₂ = S{p} j ∧
      (glueAll{p} i j).L = latAll{p} i j := by
  refine ⟨rfl, ?_, ?_, qglueAll{p}_L i j⟩ <;> unfold glueAll{p} qglueAll{p} <;> split_ifs with h
  · exact (upRow{p} i j h).2.1
  · exact (conj_toTernaryGlue (qglueUp{p} j i)).2.1.trans
      (upRow{p} j i (le_of_lt (not_le.mp h))).2.2.1
  · exact (upRow{p} i j h).2.2.1
  · exact (conj_toTernaryGlue (qglueUp{p} j i)).2.2.1.trans
      (upRow{p} j i (le_of_lt (not_le.mp h))).2.1

end TauTrack.TernarySplit.Q{p}
"""


def brandt_module(L):
    p, h, MTH = L.p, L.h, L.MTH
    H = f"Fin {h}"
    mass = Fr(p - 1, 12)
    return f"""import TauTrack.TernarySplit.Q{p}Spec
import TauTrack.TernarySplit.Q{p}ThetaTable
import TauTrack.TernarySplit.BrandtTheta

/-!
# Level {p}: unit groups and Brandt matrices

Let `O_0, …, O_{h - 1}` be the orders of `Q{p}Orders.lean` (the right orders of the ideals
`I_0, …, I_{h - 1}` of `O_0`), `L_ij = latAll{p} i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q{p}Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w{p}`.

* `rep_latAll{p}`: `r_ij(2m)` for `m ≤ {MTH}` (Sturm's bound), from the theta table.
* `card_units_order{p}`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass{p}`: `Σ_i 1/w_i = ({p} − 1)/12`; `mass_units{p}`: `Σ_i 2/#O_i^× = ({p} − 1)/12`.
* `brandt{p} m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt{p}_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level {p} by
`scripts/numerics/ternary_split/gen_quat.py {p}`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the {h} classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q{p}

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ {MTH}`, for all `i, j`. -/
def shAll{p} (i j : {H}) : List ℕ := if i ≤ j then shUp{p} i j else shUp{p} j i

theorem agreeAll{p} (i j : {H}) : AgreeTo {MTH} (thetaZ (latAll{p} i j)) (zN (shAll{p} i j)) := by
  unfold latAll{p} shAll{p}
  split_ifs with h
  · exact agreeUp{p} i j h
  · exact agreeUp{p} j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ {MTH}`**, from the theta table. -/
theorem rep_latAll{p} (i j : {H}) {{m : ℕ}} (hm : m ≤ {MTH}) :
    r2 (latAll{p} i j) m = (shAll{p} i j).getD m 0 := by
  have h := agreeAll{p} i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll{p}_n_diag (i : {H}) : (qglueAll{p} i i).n = 1 := by
  simp only [qglueAll{p}, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag{p} : ∀ i : {H}, (shAll{p} i i).getD 1 0 = 2 * w{p} i := by
  decide +kernel

theorem w{p}_pos (j : {H}) : 0 < w{p} j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order{p} (i : {H}) : Nat.card (order{p} i)ˣ = 2 * w{p} i := by
  have hl := latt_qglueAll{p} i i
  rw [min_self, unitOrder{p}_eq] at hl
  have hO : (order{p} i : Set B{p}) = Set.range (ofCoord (qglueAll{p} i i).b) := by
    rw [coe_order{p}, ← hl, coe_latt]
  rw [(qglueAll{p} i i).card_units (qglueAll{p}_n_diag i) (order{p} i) hO
    (fun x hx ↦ star_mem_order{p} i hx), qglueAll{p}_L]
  have e := rep_latAll{p} i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag{p} i]

/-- The mass: `Σ_i 1/w_i = ({p} − 1)/12`. -/
theorem mass{p} : ∑ i : {H}, (1 : ℚ) / w{p} i = ({p} - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w{p}]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = ({p} − 1)/12`. -/
theorem mass_units{p} : ∑ i : {H}, (2 : ℚ) / Nat.card (order{p} i)ˣ = ({p} - 1) / 12 := by
  rw [← mass{p}]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order{p}]
  have : (w{p} i : ℚ) ≠ 0 := by exact_mod_cast (w{p}_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt{p} (m : ℕ) : Matrix ({H}) ({H}) ℚ :=
  fun i j ↦ (r2 (latAll{p} i j) m : ℚ) / (2 * w{p} j)

theorem sh_one{p} : ∀ i j : {H}, (shAll{p} i j).getD 1 0 = if i = j then 2 * w{p} i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt{p}_one : brandt{p} 1 = 1 := by
  ext i j
  have : (w{p} j : ℚ) ≠ 0 := by exact_mod_cast (w{p}_pos j).ne'
  simp only [brandt{p}, Matrix.one_apply]
  rw [rep_latAll{p} i j (m := 1) (by norm_num), sh_one{p}]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q{p}
"""


def compare389():
    """The data of `Level(389)` against the 389 modules of `gen_quat389.py`."""
    sys.path.insert(0, HERE)
    import gen_brandt_system as gbs
    L = Level(389)
    forms = open(_os.path.join(LEAN, 'Gross389Forms.lean')).read()
    for i in range(L.h):
        m = re.search(rf"def S389_{i} : Matrix \(Fin 3\) \(Fin 3\) ℤ := !!\[([^\]]*)\]", forms)
        assert [[int(x) for x in r.split(',')] for r in m.group(1).split(';')] == L.S[i], i
    h, w = gbs.read_w(389)
    assert (h, w) == (L.h, L.w)
    tabs = gbs.read_tables(389)
    for (i, j), sh in tabs.items():
        assert L.Q.theta_counts(i, j, L.MTH) == sh, (i, j)
    say(f"389: the {L.h} Gross lattices, the weights and the {len(tabs)} theta series to q^{L.MTH} "
        "agree with Gross389Forms.lean, w389 and Brandt389Theta*.lean")


def main():
    args = sys.argv[1:]
    p = int(args[0])
    if '--compare389' in args:
        assert p == 389
        compare389()
        return
    opt = {args[k]: args[k + 1] for k in range(1, len(args) - 1, 2) if args[k].startswith('--')}
    out = opt.get('--out', _os.environ.get('TERNARY_OUT', _os.path.join(HERE, 'out')))
    per_pair = int(opt.get('--per-pair', 12))
    per_row = int(opt.get('--per-row', 11))
    L = Level(p)
    h = L.h
    write(out, f'Q{p}Orders', orders_module(L))
    pairs = [(i, j) for i in range(h) for j in range(i, h)]
    data = {}
    for (i, j) in pairs:
        data[(i, j)] = pair_data(L, i, j)
    say("pairs", len(pairs))
    groups = [pairs[k:k + per_pair] for k in range(0, len(pairs), per_pair)]
    pair_mods, theta_mods = [], []
    for g, prs in enumerate(groups):
        pm, tm = f'Q{p}Pair{g:02d}', f'Q{p}Theta{g:02d}'
        write(out, pm, pair_module(L, pm, prs, data))
        write(out, tm, theta_module(L, tm, pm, prs, data))
        pair_mods.append(pm)
        theta_mods.append(tm)
    mods, rows_mods = tables_modules(L, pair_mods, theta_mods, per_row)
    for name, txt in mods.items():
        write(out, name, txt)
    write(out, f'Q{p}Spec', spec_module(L, rows_mods))
    write(out, f'Q{p}Brandt', brandt_module(L))
    json.dump(dict(p=p, h=h, w=L.w, MTH=L.MTH, A=L.A_, B=L.B_,
                   sh={f"{i},{j}": data[(i, j)]['sh'] for (i, j) in pairs}),
              open(_os.path.join(out, f'quat{p}.json'), 'w'))


if __name__ == '__main__':
    main()
