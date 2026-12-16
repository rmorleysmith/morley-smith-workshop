"""389: Gross's ternary lattices, the forms S + <1> of level 3112, and the theta certificates.

Generator for tau-track/TauTrack/TernarySplit/Gross389Forms.lean and Gross389Cert.lean
(STRUCTURES 1.304, 1.305; task T016).  Everything is exact (integers, Fractions, PARI integer
matrices).  Output goes to out/ (or $TERNARY_OUT):

  gross389_data.json      the 33 reduced Gross lattices S_i (Gram of nrd), phi, w_i, the types,
                          the isometries inside each type, the 14 forms S_t + <1> with their
                          scaled inverses A = 3112 G^-1 and LDL data, boxes, and theta counts;
  Gross389Forms.lean      the lattices and the 14 EvenQuatGram 3112 instances;
  Gross389Cert.lean       the theta coefficients R_t(n), n <= 780, from one packed histogram each.

Run: systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
         ~/Math/.venv/bin/python -I gen_gross389.py
"""
import os as _os
import sys
import json
import time
from fractions import Fraction as Fr
from math import isqrt

HERE = _os.path.dirname(_os.path.abspath(__file__))
REPO = _os.path.abspath(_os.path.join(HERE, '..', '..', '..'))
OUT = _os.environ.get('TERNARY_OUT', _os.path.join(HERE, 'out'))
_os.makedirs(OUT, exist_ok=True)
sys.path.insert(0, REPO + '/scripts/numerics/bocherer389')
import qalg  # noqa: E402
from qalg import pari, pmat  # noqa: E402

p = 389
N = 8 * p            # level of S + <1>
NMAX = 2000          # range of the numerical checks
STURM = 2 * (12 * (p + 1)) // 12   # 2 [SL2(Z) : Gamma0(8p)] / 12 = 2 (p + 1) = 780
B = 4096             # base of the packed histograms
T0 = time.time()


def say(*a):
    print(f"[{time.time() - T0:7.1f}s]", *a, flush=True)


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
h = Q.h
assert h == 33
w = [int(x) for x in Q.w]
assert [Fr(x) for x in w] == list(Q.w)
B2 = pmat(Q.brandt(2))
E = pari.ellinit([0, 1, 1, -2, 0])                  # 389a1
a2 = int(pari.ellap(E, 2))
assert a2 == -2
K = pari.matker(B2 - a2 * pari.matid(h))
assert int(pari.matsize(K)[1]) == 1
phi = [Fr(int(pari.numerator(K[i, 0])), int(pari.denominator(K[i, 0]))) for i in range(h)]
assert all(x.denominator == 1 for x in phi)
phi = [int(x) for x in phi]
say("h =", h, "w =", w, "phi =", phi)

# Gross's lattices S_i = {2z - trd z : z in O_i}, Gram of trd(x conj y) = 2 nrd form, LLL-reduced
S = []
for _, G in Q.gross_lattices():
    G = G if isinstance(G, list) else from_p(G)
    Gr, U = qalg.lll_gram(G)
    assert all(x % 2 == 0 for r in Gr for x in r)
    Si = [[x // 2 for x in r] for r in Gr]
    assert int(pari.matdet(pmat(Si))) == 4 * p * p
    S.append(Si)


def counts(Si, nmax):
    r = [0] * (nmax + 1)
    r[0] = 1
    for _, q in qalg.short_vectors([[2 * x for x in row] for row in Si], 2 * nmax):
        r[q // 2] += 1
    return r


R = [counts(Si, NMAX) for Si in S]
a = [Fr(phi[i], w[i]) for i in range(h)]
assert all(sum(a[i] * R[i][n] for i in range(h)) == 0 for n in range(NMAX + 1))
say("Gross's relation sum (phi_i/w_i) R_i(n) = 0 holds for n <=", NMAX)

# types: classes of equal theta series; isometries inside a type (verified)
types = {}
for i in range(h):
    types.setdefault(tuple(R[i]), []).append(i)
types = list(types.values())
iso = {}
for ty in types:
    r0 = ty[0]
    for i in ty[1:]:
        # qfisom(G, H) = U with G = U~ H U; here S_i = U~ S_r0 U, so tf S_i y = tf S_r0 (U y)
        Um = pari.qfisom(pmat([[2 * x for x in row] for row in S[i]]),
                         pmat([[2 * x for x in row] for row in S[r0]]))
        assert Um != 0, (r0, i)
        U = from_p(Um)
        assert matmul(transpose(U), matmul(S[r0], U)) == S[i]
        V = from_p(pari.matsolve(Um, pari.matid(3)))
        assert matmul(U, V) == [[int(r == c) for c in range(3)] for r in range(3)]
        iso[i] = dict(rep=r0, U=U, V=V)
weights = [(ty, sum(a[i] for i in ty)) for ty in types]
plus = [ty[0] for ty, c in weights if c == 2]
minus = [ty[0] for ty, c in weights if c == -2]
assert all(c in (0, 2, -2) for _, c in weights)
assert len(plus) == 7 and len(minus) == 7
assert all(phi[i] == 0 for ty, c in weights if c == 0 for i in ty)
say("types:", types)
say("plus representatives:", plus, "minus representatives:", minus)
assert all(sum(R[i][n] for i in plus) == sum(R[i][n] for i in minus) for n in range(NMAX + 1))

# ---------------------------------------------------------------- S + <1>, level 3112
quat = {}
for r in plus + minus:
    G4 = [[2 * x for x in row] + [0] for row in S[r]] + [[0, 0, 0, 2]]
    Gp = pmat(G4)
    det = int(pari.matdet(Gp))
    assert det == N * N
    Ap = pari.matadjoint(Gp) * N / det
    A = [[Fr(str(Ap[i, j])) for j in range(4)] for i in range(4)]
    assert all(x.denominator == 1 for row in A for x in row)
    A = [[int(x) for x in row] for row in A]
    assert all(A[i][i] % 2 == 0 and G4[i][i] % 2 == 0 for i in range(4))
    assert matmul(G4, A) == [[N * int(i == j) for j in range(4)] for i in range(4)]
    # LDL: x^T G x = sum_k d_k (x_k + sum_{l > k} L[k][l] x_l)^2
    Gf = [[Fr(x) for x in row] for row in G4]
    d = [Fr(0)] * 4
    L = [[Fr(0)] * 4 for _ in range(4)]
    for k in range(4):
        d[k] = Gf[k][k] - sum(L[j][k] ** 2 * d[j] for j in range(k))
        assert d[k] > 0
        for l in range(k + 1, 4):
            L[k][l] = (Gf[k][l] - sum(L[j][k] * L[j][l] * d[j] for j in range(k))) / d[k]
    # boxes for S(y) <= STURM: 2 STURM A_kk < N (b + 1)^2
    box = []
    for k in range(3):
        b = 0
        while not 2 * STURM * A[k][k] < N * (b + 1) ** 2:
            b += 1
        box.append(b)
    hist = [0] * (STURM + 1)
    for y0 in range(-box[0], box[0] + 1):
        for y1 in range(-box[1], box[1] + 1):
            for y2 in range(-box[2], box[2] + 1):
                v = tf(S[r], (y0, y1, y2))
                if 0 <= v <= STURM:
                    hist[v] += 1
    assert hist == R[r][:STURM + 1], r
    quat[r] = dict(G=G4, A=A, d=[str(x) for x in d],
                   L=[str(L[0][1]), str(L[0][2]), str(L[0][3]), str(L[1][2]), str(L[1][3]),
                      str(L[2][3])], box=box, hist=hist)
boxcard = {r: (2 * quat[r]['box'][0] + 1) * (2 * quat[r]['box'][1] + 1) *
           (2 * quat[r]['box'][2] + 1) for r in quat}
assert sum(boxcard[r] for r in plus) < B and sum(boxcard[r] for r in minus) < B
say("boxes:", {r: quat[r]['box'] for r in quat}, "points:", boxcard)


def pack(l):
    v = 0
    for x in reversed(l):
        v = x + B * v
    return v


assert sum(pack(quat[r]['hist']) for r in plus) == sum(pack(quat[r]['hist']) for r in minus)
json.dump(dict(p=p, N=N, M=STURM, B=B, S=S, phi=phi, w=w, types=types, iso=iso, plus=plus,
               minus=minus, quat=quat), open(f'{OUT}/gross389_data.json', 'w'))
say("wrote", f'{OUT}/gross389_data.json')


# ---------------------------------------------------------------- Lean
def m3(A):
    return "!![" + "; ".join(", ".join(str(x) for x in row) for row in A) + "]"


def m4(A):
    return "!![" + ";\n      ".join(", ".join(str(x) for x in row) for row in A) + "]"


def vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def poly(Si):
    """tf S as an explicit polynomial in a b e."""
    names = ['a', 'b', 'e']
    terms = []
    for i in range(3):
        for j in range(i, 3):
            c = Si[i][j] if i == j else 2 * Si[i][j]
            if c:
                terms.append((c, f"{names[i]} * {names[j]}"))
    out = ""
    for k, (c, t) in enumerate(terms):
        if k == 0:
            out = f"{c} * {t}"
        elif c > 0:
            out += f" + {c} * {t}"
        else:
            out += f" - {-c} * {t}"
    return out


def linrow(row):
    names = ['y.1', 'y.2.1', 'y.2.2']
    terms = [f"{c} * {n}" for c, n in zip(row, names) if c]
    return " + ".join(terms) if terms else "0"


def chunks(l, n):
    return [l[i:i + n] for i in range(0, len(l), n)]


def table(l):
    rows = chunks(l, 30)
    return "[" + ",\n    ".join(", ".join(str(x) for x in r) for r in rows) + "]"


F = []
F.append(f"""import TauTrack.TernarySplit.Gross389Weight2

/-!
# Gross's ternary lattices at 389 and the forms `S ⊕ ⟨1⟩` of level 3112

Data for Gross's ternary relation of 389a1 (task T016; STRUCTURES 1.304, 1.305).

* `S389_i`, `S389 i` (`i < 33`): **Gross's ternary lattice** `S_i = {{2z − trd z : z ∈ O_i}}` of the
  right order `O_i` of the `i`-th left ideal class of a maximal order of the quaternion algebra
  ramified at `389` and `∞`, as the (LLL-reduced) Gram matrix of `nrd`, so `tf (S389 i) y = nrd`
  of the vector `y` (determinant `4·389²`).
* `phi389`: the 389a1 vector `φ`, the kernel of `B(2) + 2` (the Brandt matrix at 2; `a₂ = −2`).
  `w389 i = |O_i^×|/2`.
* `quat389_t : EvenQuatGram 3112` for the 14 representatives `t` of the theta classes with nonzero
  weight: **`S_t ⊕ ⟨1⟩`, Gram matrix `2S_t ⊕ 2`, is an even quaternary form of level 3112 = 8·389**
  (`A = 3112·G⁻¹` integral with even diagonal, `det = 3112²`). `qf_quat389_t`: its form is
  `2(S_t(y) + d²)`.
* `R_S389_i`: inside each theta class the lattices are isometric (an explicit `U ∈ GL₃(ℤ)`), so
  their counts agree.

The quaternionic computations (classes, right orders, Gross lattices, the Brandt matrix and its
kernel, the theta classes and the isometries) are in `scripts/numerics/ternary_split/gen_gross389.py`,
which generated this file; the Lean statements below are about the Gram matrices.
-/

open Matrix

namespace TauTrack.TernarySplit.Gross389

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit
open TauTrack.TernarySplit.Weight2
""")
for i in range(h):
    F.append(f"""
/-- Gross's lattice `S_{i}` (Gram of `nrd`). -/
def S389_{i} : Matrix (Fin 3) (Fin 3) ℤ := {m3(S[i])}
""")
F.append(f"""
/-- Gross's lattices `S_i`, `i < 33`. -/
def S389 : Fin 33 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![{", ".join(f"S389_{i}" for i in range(h))}]

/-- **The 389a1 vector** `φ`: `B(2)φ = −2φ` for the Brandt matrix `B(2)` at 389. -/
def phi389 : Fin 33 → ℤ := {vec(phi)}

/-- `w_i = |O_i^×|/2`. -/
def w389 : Fin 33 → ℕ := {vec(w)}
""")
for i, e in sorted(iso.items()):
    r0, U, V = e['rep'], e['U'], e['V']
    if phi[i] == 0:
        continue
    # inside the 389 types the isometries are sign changes (the proofs below rely on it)
    assert all(U[r][c] == (U[r][r] if r == c else 0) for r in range(3) for c in range(3))
    F.append(f"""
/-- `S_{i} ≅ S_{r0}`: `S_{i} = Uᵀ S_{r0} U`. -/
theorem R_S389_{i} (n : ℕ) : R S389_{i} n = R S389_{r0} n :=
  R_eq_of_iso S389_{i} S389_{r0}
    (fun y ↦ ({linrow(U[0])}, {linrow(U[1])}, {linrow(U[2])}))
    (fun y ↦ ({linrow(V[0])}, {linrow(V[1])}, {linrow(V[2])}))
    (fun y ↦ by ext <;> simp) (fun y ↦ by ext <;> simp)
    (fun y ↦ by simp [LatticeCholesky.tf, S389_{i}, S389_{r0}]) n
""")
for r in plus + minus:
    e = quat[r]
    d, L = e['d'], e['L']
    F.append(f"""
/-- **`S_{r} ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_{r} : EvenQuatGram 3112 where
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
      ({L[0]}) ({L[1]}) ({L[2]}) ({L[3]}) ({L[4]}) ({L[5]})) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_{r} (a b e d : ℤ) :
    qf quat389_{r}.G a b e d = 2 * (tf S389_{r} a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_{r}, S389_{r}]
  ring

theorem A_nonneg_quat389_{r} : ∀ i, 0 ≤ quat389_{r}.A i i := by decide
""")
F.append("""
end TauTrack.TernarySplit.Gross389
""")
open(f'{OUT}/Gross389Forms.lean', 'w').write("".join(F))

C = []
C.append(f"""import TauTrack.TernarySplit.Gross389Forms

/-!
# Theta coefficients of Gross's ternary lattices at 389, to `q^{STURM}`

For each of the 14 representatives `t` (`TernarySplit/Gross389Forms.lean`), the counts
`R_{{S_t}}(n)` for `n ≤ {STURM}` (`table389_t`), from one packed histogram: `ternPow389_t` evaluates
`Σ_y {B}^{{S_t(y)}}` over a box (a single kernel computation, `decide +kernel`), and
`R_S389_t_eq` reads the counts off as its base-`{B}` digits (`Weight2.R_eq_of_ternPow`). The box
`|yᵢ| ≤ bᵢ` contains every `y` with `S_t(y) ≤ {STURM}` by Cauchy–Schwarz against the scaled
inverse of `S_t ⊕ ⟨1⟩` (`Weight2.mem_box_of_tf_le`).

`{STURM} = 2·[SL₂(ℤ) : Γ₀(3112)]/12` is Sturm's bound in weight 2 at level 3112.
Generated by `scripts/numerics/ternary_split/gen_gross389.py`.
-/

namespace TauTrack.TernarySplit.Gross389

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit TauTrack.GrossZagier
open TauTrack.TernarySplit.Weight2 TauTrack.BSDLadder.Kronecker
""")
for r in plus + minus:
    e = quat[r]
    b0, b1, b2 = e['box']
    C.append(f"""
/-! ### `S_{r}` -/

/-- `S_{r}(a, b, e)` as a polynomial. -/
def f389_{r} (a b e : ℤ) : ℤ := {poly(S[r])}

theorem tf_S389_{r} (a b e : ℤ) : tf S389_{r} a b e = f389_{r} a b e := by
  simp [LatticeCholesky.tf, S389_{r}, f389_{r}]
  ring

/-- `R_{{S_{r}}}(n)`, `n ≤ {STURM}`. -/
def table389_{r} : List ℕ :=
  {table(e['hist'])}

/-- The box `|y| ≤ ({b0}, {b1}, {b2})`. -/
def box389_{r} : ℕ × ℕ × ℕ := ({b0}, {b1}, {b2})

theorem ternPow389_{r}_f : ternPow {B} {STURM} f389_{r} {b0} {b1} {b2} = pack {B} table389_{r} := by
  decide +kernel

theorem ternPow389_{r} :
    ternPow {B} {STURM} (tf S389_{r}) box389_{r}.1 box389_{r}.2.1 box389_{r}.2.2 = pack {B} table389_{r} := by
  rw [show tf S389_{r} = f389_{r} from funext fun a ↦ funext fun b ↦ funext fun e ↦ tf_S389_{r} a b e]
  exact ternPow389_{r}_f

theorem ternCount389_{r} {{n : ℕ}} (hn : n ≤ {STURM}) :
    R S389_{r} n = ternCount S389_{r} box389_{r}.1 box389_{r}.2.1 box389_{r}.2.2 n :=
  R_eq_ternCount quat389_{r} S389_{r} qf_quat389_{r} A_nonneg_quat389_{r} (by decide) (by decide)
    (by decide) hn

/-- **The theta coefficients of `S_{r}` to `q^{STURM}`.** -/
theorem R_S389_{r}_eq {{n : ℕ}} (hn : n ≤ {STURM}) : R S389_{r} n = table389_{r}.getD n 0 :=
  R_eq_of_ternPow quat389_{r} S389_{r} qf_quat389_{r} A_nonneg_quat389_{r} (by decide) (by decide)
    (by decide) (by norm_num) f389_{r} tf_S389_{r} table389_{r} (by decide +kernel)
    (by decide +kernel) (by norm_num)
    ternPow389_{r}_f hn
""")
C.append("""
end TauTrack.TernarySplit.Gross389
""")
open(f'{OUT}/Gross389Cert.lean', 'w').write("".join(C))
say("wrote Gross389Forms.lean and Gross389Cert.lean to", OUT)
