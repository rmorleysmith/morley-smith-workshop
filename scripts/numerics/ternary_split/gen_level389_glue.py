"""389: the lattices I_i^-1 I_j of level 389 and their ternary gluings, as Lean certificates.

Generator for tau-track/TauTrack/TernarySplit/Level389*.lean (task T016, goal 1, target 5).

For each requested pair (i, j) it computes the lattice L = I_i^-1 I_j of the maximal order of the
quaternion algebra ramified at 389 and infinity (qalg, scripts/numerics/bocherer389), its even Gram
matrix G of 2 nrd / nrd(L) (LLL-reduced; det 389^2), and the gluing

    x ^ y  |->  ((x ybar - y xbar) / n, (xbar y - ybar x) / n)    in  S(O_i) + S(O_j),

in the bases of Gross's lattices used in Gross389Forms.lean (recomputed here and checked against
that file).  The certificates of TernaryGlue.ofCert (Gross389GlueCert.lean) are computed and
checked exactly: iota^T (S_i + S_j) iota = 2 Lambda^2 G, iota^T (S_i - S_j) iota = k P_pf,
iota K = K iota = 2q, K = q a lam^T + 2 b mu^T + 2q C, lam^T iota = 2 l, mu^T iota = q l',
S - c mu mu^T = q Q.

The modules in the repository: Level389Row0a/b/c with the pairs (0, j), j = 0..10, 11..21, 22..32;
Level389Pair00..22 with the 253 pairs (i, j), i <= j in the support of phi, in lexicographic
order, eleven per module.  Level389Bilinear.lean is written by gen_level389_bilinear.py;
Level389Row0.lean by hand.

Usage:  gen_level389_glue.py <name> <i,j> <i,j> ...
Writes $TERNARY_OUT/<name>.lean (one Lean module with the lattices and gluings) and, with the
pseudo-name `base`, $TERNARY_OUT/Level389Base.lean (bounds and symmetry of the 33 lattices S_i).

Run: systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
         ~/Math/.venv/bin/python -I gen_level389_glue.py ...
"""
import os as _os
import re
import sys
import math
import time
from fractions import Fraction as Fr

HERE = _os.path.dirname(_os.path.abspath(__file__))
REPO = _os.path.abspath(_os.path.join(HERE, '..', '..', '..'))
OUT = _os.environ.get('TERNARY_OUT', _os.path.join(HERE, 'out'))
_os.makedirs(OUT, exist_ok=True)
sys.path.insert(0, REPO + '/scripts/numerics/bocherer389')
import qalg  # noqa: E402
from qalg import pari, pmat, conj  # noqa: E402

p = 389
T0 = time.time()


def say(*a):
    print(f"[{time.time() - T0:7.1f}s]", *a, file=sys.stderr, flush=True)


def matmul(A, C):
    return [[sum(A[i][k] * C[k][j] for k in range(len(C))) for j in range(len(C[0]))]
            for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def tf(S, y):
    return sum(S[i][j] * y[i] * y[j] for i in range(3) for j in range(3))


def from_p(M):
    return [[int(M[i, j]) for j in range(int(pari.matsize(M)[1]))]
            for i in range(int(pari.matsize(M)[0]))]


# ---------------------------------------------------------------- the quaternionic data
Q = qalg.Level(p)
B = Q.B
h = Q.h
assert h == 33
say("level", p, "h", h)

# Gross's lattices, bases as in gen_gross389.py, checked against Gross389Forms.lean
forms = open(REPO + '/tau-track/TauTrack/TernarySplit/Gross389Forms.lean').read()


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

PI = [0, 0, 0, 1, 1, 2]
PJ = [1, 2, 3, 2, 3, 3]


def inv(A):
    n = len(A)
    M = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [row[n:] for row in M]


def wedge2(g):
    return [[g[PI[a]][PI[b]] * g[PJ[a]][PJ[b]] - g[PI[a]][PJ[b]] * g[PJ[a]][PI[b]]
             for b in range(6)] for a in range(6)]


PF = [[int(a + b == 5) * (-1 if a in (1, 4) else 1) for b in range(6)] for a in range(6)]


def blk(S1, S2):
    M = [[0] * 6 for _ in range(6)]
    for a in range(3):
        for b in range(3):
            M[a][b] = S1[a][b]
            M[a + 3][b + 3] = S2[a][b]
    return M


def coords(Sb, u):
    assert u[0] == 0, u
    M = pari.matrix(3, 3, [str(Sb[c][r + 1]) for r in range(3) for c in range(3)])
    sol = pari.matsolve(M, pari.matrix(3, 1, [str(u[r + 1]) for r in range(3)]))
    out = [Fr(str(sol[r, 0])) for r in range(3)]
    assert all(x.denominator == 1 for x in out), (u, out)
    return [int(x) for x in out]


def rank1(Sm):
    """mu, c with S = c mu mu^T mod p."""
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


def glue(i, j):
    M = Q.lattice(i, j)
    n = qalg.lat_nrd(B, M)
    # conjugation carries I_i^-1 I_j onto nrd(I_j)/nrd(I_i) * I_j^-1 I_i (used by TernaryGlue.swap)
    assert qalg.lat_scale(qalg.lat_conj(M), Fr(Q.norms[i]) / Fr(Q.norms[j])) == Q.lattice(j, i)
    G0 = qalg.int_gram(B, M, 1 / n)
    G, U = qalg.lll_gram(G0)
    basis = [tuple(sum(Fr(U[l][k]) * M[l][c] for l in range(4)) for c in range(4))
             for k in range(4)]
    assert [[B.tr_pair(x, y) / n for y in basis] for x in basis] == G
    assert int(pari.matdet(pmat(G))) == p * p
    assert all(G[k][k] % 2 == 0 for k in range(4))
    A = [[Fr(str(x)) for x in r] for r in
         [[pari.matadjoint(pmat(G))[a, b] * p / (p * p) for b in range(4)] for a in range(4)]]
    assert all(x.denominator == 1 for r in A for x in r)
    A = [[int(x) for x in r] for r in A]
    assert all(A[k][k] % 2 == 0 for k in range(4))
    assert matmul(G, A) == [[p * int(a == b) for b in range(4)] for a in range(4)]
    d, L = ldl(G)
    cols = []
    for k in range(6):
        x, y = basis[PI[k]], basis[PJ[k]]
        u = tuple(Fr(c) / n for c in
                  (a - b for a, b in zip(B.mul(x, conj(y)), B.mul(y, conj(x)))))
        v = tuple(Fr(c) / n for c in
                  (a - b for a, b in zip(B.mul(conj(x), y), B.mul(conj(y), x))))
        cols.append(coords(Sbasis[i], u) + coords(Sbasis[j], v))
    iota = [[cols[k][r] for k in range(6)] for r in range(6)]
    S1, S2 = S[i], S[j]
    W = wedge2(G)
    assert matmul(transpose(iota), matmul(blk(S1, S2), iota)) == [[2 * x for x in r] for r in W]
    Msub = matmul(transpose(iota), matmul(blk(S1, [[-x for x in r] for r in S2]), iota))
    k = Msub[0][5]
    assert Msub == [[k * x for x in r] for r in PF]
    assert abs(2 * k) == 4 * p
    Ki = inv(iota)
    K = [[2 * p * x for x in r] for r in Ki]
    assert all(x.denominator == 1 for r in K for x in r)
    K = [[int(x) for x in r] for r in K]
    assert matmul(iota, K) == [[2 * p * int(a == b) for b in range(6)] for a in range(6)]
    assert matmul(K, iota) == [[2 * p * int(a == b) for b in range(6)] for a in range(6)]
    lam = [S1[0][0], S1[1][1], S1[2][2], S2[0][0], S2[1][1], S2[2][2]]
    mu1, c1 = rank1(S1)
    mu2, c2 = rank1(S2)
    t = next(t for t in range(1, p) if (t * t * c1 - c2) % p == 0)
    mu2 = [(t * x) % p for x in mu2]
    c = c1
    li = [sum(lam[r] * iota[r][col] for r in range(6)) for col in range(6)]
    assert all(x % 2 == 0 for x in li)
    mu = None
    for s in (1, -1):
        cand = mu1 + [s * x for x in mu2]
        mi = [sum(cand[r] * iota[r][col] for r in range(6)) for col in range(6)]
        if all(x % p == 0 for x in mi):
            mu = cand
            break
    assert mu is not None
    mi = [sum(mu[r] * iota[r][col] for r in range(6)) for col in range(6)]
    l2 = [x // 2 for x in li]
    lp = [x // p for x in mi]
    av, bv, Cm = [], [], []
    for r in range(6):
        found = None
        for a_ in range(2):
            for b_ in range(p):
                rr = [K[r][col] - p * a_ * lam[col] - 2 * b_ * mu[col] for col in range(6)]
                if all(x % (2 * p) == 0 for x in rr):
                    found = (a_, b_, [x // (2 * p) for x in rr])
                    break
            if found:
                break
        assert found
        av.append(found[0])
        bv.append(found[1])
        Cm.append(found[2])
    assert all(K[r][col] == p * av[r] * lam[col] + 2 * bv[r] * mu[col] + 2 * p * Cm[r][col]
               for r in range(6) for col in range(6))

    def quot(Sm, m_):
        Qm = [[Sm[a][b] - c * m_[a] * m_[b] for b in range(3)] for a in range(3)]
        assert all(x % p == 0 for r in Qm for x in r)
        return [[x // p for x in r] for r in Qm]
    Q1 = quot(S1, mu[:3])
    Q2 = quot(S2, mu[3:])
    assert c % p != 0
    return dict(i=i, j=j, G=G, A=A, d=d, L=L, iota=iota, K=K, k=k, c=c, mu=mu, a=av, b=bv,
                C=Cm, l=l2, lp=lp, Q1=Q1, Q2=Q2)


# ---------------------------------------------------------------- Lean
def m3(A):
    return "!![" + "; ".join(", ".join(str(x) for x in row) for row in A) + "]"


def m4(A):
    return "!![" + ";\n      ".join(", ".join(str(x) for x in row) for row in A) + "]"


def m6(A):
    return "!![" + ";\n    ".join(", ".join(str(x) for x in row) for row in A) + "]"


def vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def lin(c, names):
    terms = [f"{ci} * {nm}" for ci, nm in zip(c, names) if ci]
    return " + ".join(terms) if terms else "0"


def ldl_hints(Sm):
    for dd in range(1, 50):
        A = [[Fr(dd * Sm[a][b]) - (1 if a == b else 0) for b in range(3)] for a in range(3)]
        L = [[Fr(0)] * 3 for _ in range(3)]
        D = [Fr(0)] * 3
        ok = True
        for jj in range(3):
            D[jj] = A[jj][jj] - sum(L[jj][k] ** 2 * D[k] for k in range(jj))
            if D[jj] <= 0:
                ok = False
                break
            L[jj][jj] = 1
            for ii in range(jj + 1, 3):
                L[ii][jj] = (A[ii][jj] - sum(L[ii][k] * L[jj][k] * D[k] for k in range(jj))) / D[jj]
        if ok:
            hints = []
            for jj in range(3):
                coeffs = [L[ii][jj] for ii in range(3)]
                den = 1
                for x in coeffs:
                    den = den * x.denominator // math.gcd(den, x.denominator)
                hints.append([int(x * den) for x in coeffs])
            return dd, hints
    raise ValueError


HEADER_OPEN = """open Matrix

namespace TauTrack.TernarySplit.Level389

open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.TernarySplit.Gross389
"""

name = sys.argv[1]
if name == 'base':
    F = ["""import TauTrack.TernarySplit.Gross389Forms
import TauTrack.TernarySplit.Gross389GlueCert

/-!
# Level 389: symmetry and coercivity of Gross's lattices

For the 33 Gross lattices `S389_i` (`Gross389Forms.lean`): `symm_S389_i : S389_i.IsSymm` and
`bound_S389_i : a² + b² + e² ≤ d·tf S389_i a b e` (a sum-of-squares certificate from an `LDL`
decomposition of `d·S − 1`), the data of `TernaryGlue.ofCert` that depend on one lattice only.
Generated by `scripts/numerics/ternary_split/gen_level389_glue.py`.
-/

""" + HEADER_OPEN + """
theorem prime_389 : Nat.Prime 389 := by norm_num
"""]
    dmax = {}
    for i in range(h):
        dd, hints = ldl_hints(S[i])
        dmax[i] = dd
        hs = ", ".join(f"sq_nonneg ({lin(hh, ['a', 'b', 'e'])})" for hh in hints)
        F.append(f"""
theorem symm_S389_{i} : S389_{i}.IsSymm := by decide

theorem bound_S389_{i} (a b e : ℤ) :
    a ^ 2 + b ^ 2 + e ^ 2 ≤ (({dd} : ℕ) : ℤ) * LatticeCholesky.tf S389_{i} a b e := by
  simp only [LatticeCholesky.tf, S389_{i}]
  simp
  nlinarith [{hs}]
""")
    F.append("\nend TauTrack.TernarySplit.Level389\n")
    open(f'{OUT}/Level389Base.lean', 'w').write("".join(F))
    import json
    json.dump(dmax, open(f'{OUT}/level389_bounds.json', 'w'))
    say("wrote Level389Base.lean")
    sys.exit(0)

import json  # noqa: E402
dmax = {int(k): v for k, v in json.load(open(f'{OUT}/level389_bounds.json')).items()}
pairs = [tuple(int(t) for t in s.split(',')) for s in sys.argv[2:]]
F = [f"""import TauTrack.TernarySplit.Level389Base

/-!
# Level 389: the lattices `I_i⁻¹ I_j` and their ternary gluings ({name})

For each pair `(i, j)` below: `L389_i_j : EvenQuatGram 389`, the lattice `I_i⁻¹ I_j` of the
maximal order of the quaternion algebra ramified at `389` and `∞` with the form
`2 nrd / nrd(I_i⁻¹ I_j)` (LLL-reduced; `det = 389²`), and `glue389_i_j : TernaryGlue 389`, its
gluing `x ∧ y ↦ ((x ȳ − y x̄)/n, (x̄ y − ȳ x)/n)` into Gross's lattices `(S389_i, S389_j)` of the
right orders of `I_i` and `I_j`, built by `TernaryGlue.ofCert` from matrix identities each checked
by one kernel evaluation.

Generated by `scripts/numerics/ternary_split/gen_level389_glue.py`, which computes the quaternion
lattices exactly, checks the bases of Gross's lattices against `Gross389Forms.lean`, and checks
every identity below before writing it.
-/

""" + HEADER_OPEN]
for (i, j) in pairs:
    e = glue(i, j)
    X = f"389_{i}_{j}"
    d, L = e['d'], e['L']
    q = f"((389 : ℕ) : ℤ)"
    F.append(f"""
/-! ### `I_{i}⁻¹ I_{j}` -/

/-- **The lattice `I_{i}⁻¹ I_{j}`** with the form `2 nrd / nrd(I_{i}⁻¹ I_{j})`: level 389. -/
def L{X} : EvenQuatGram 389 where
  G := {m4(e['G'])}
  A := {m4(e['A'])}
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

/-- `2·389·ι⁻¹`. -/
def adj{X} : Matrix (Fin 6) (Fin 6) ℤ :=
  {m6(e['K'])}

/-- The remainder in `K = q·a λᵀ + 2·b μᵀ + 2q·C`. -/
def rem{X} : Matrix (Fin 6) (Fin 6) ℤ :=
  {m6(e['C'])}

/-- The reduction vector `μ`. -/
def mu{X} : Fin 6 → ℤ := {vec(e['mu'])}

theorem add{X} :
    (iota{X})ᵀ * blk S389_{i} S389_{j} * iota{X} = (2 : ℤ) • wedge2Gram L{X}.G := by
  decide +kernel

theorem sub{X} :
    (iota{X})ᵀ * blk S389_{i} (-S389_{j}) * iota{X} = ({e['k']} : ℤ) • pfGram := by
  decide +kernel

theorem iotaAdj{X} : iota{X} * adj{X} = (2 * {q}) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide +kernel

theorem adjIota{X} : adj{X} * iota{X} = (2 * {q}) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide +kernel

theorem adjEq{X} :
    adj{X} = {q} • vecMulVec {vec(e['a'])}
        ![S389_{i} 0 0, S389_{i} 1 1, S389_{i} 2 2, S389_{j} 0 0, S389_{j} 1 1, S389_{j} 2 2] +
      (2 : ℤ) • vecMulVec {vec(e['b'])} mu{X} + (2 * {q}) • rem{X} := by
  decide +kernel

theorem lam{X} :
    vecMul ![S389_{i} 0 0, S389_{i} 1 1, S389_{i} 2 2, S389_{j} 0 0, S389_{j} 1 1, S389_{j} 2 2]
      iota{X} = (2 : ℤ) • {vec(e['l'])} := by
  decide +kernel

theorem mu_iota{X} : vecMul mu{X} iota{X} = {q} • {vec(e['lp'])} := by
  decide +kernel

theorem sq₁{X} :
    S389_{i} - ({e['c']} : ℤ) • vecMulVec (lo mu{X}) (lo mu{X}) = {q} • {m3(e['Q1'])} := by
  decide +kernel

theorem sq₂{X} :
    S389_{j} - ({e['c']} : ℤ) • vecMulVec (hi mu{X}) (hi mu{X}) = {q} • {m3(e['Q2'])} := by
  decide +kernel

/-- **The ternary gluing of `I_{i}⁻¹ I_{j}`** into `(S389_{i}, S389_{j})`. -/
def glue{X} : TernaryGlue 389 :=
  TernaryGlue.ofCert L{X} S389_{i} S389_{j} iota{X} adj{X} rem{X} 389 ({e['k']}) ({e['c']}) mu{X}
    {vec(e['a'])} {vec(e['b'])} {vec(e['l'])} {vec(e['lp'])} {m3(e['Q1'])} {m3(e['Q2'])}
    {dmax[i]} {dmax[j]} bound_S389_{i} bound_S389_{j} prime_389 (by decide) (by decide) (by decide)
    symm_S389_{i} symm_S389_{j} add{X} sub{X} iotaAdj{X} adjIota{X} adjEq{X} lam{X} mu_iota{X}
    sq₁{X} sq₂{X}
""")
    say("glued", i, j, "k", e['k'], "c", e['c'])
F.append("\nend TauTrack.TernarySplit.Level389\n")
open(f'{OUT}/{name}.lean', 'w').write("".join(F))
say("wrote", f'{name}.lean')
