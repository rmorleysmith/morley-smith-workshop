# Write the Lean data files of the level-389 newform from the certificates of genus389.py.
#
#   genus389.py 300 cert389.json
#   newform389_lean.py cert389.json tau-track/TauTrack/BSDLadder
#
# Output (all checked by the Lean kernel; nothing here is trusted):
#   Newform389Data.lean     the 22 lattices as `Gram389` (with A = 389 G^-1 and an LDL^T
#                           decomposition for positivity), the eigenvector v, the coefficients
#                           a_n(389a1) for n <= 66, the shells r_k(2) with their boxes;
#   Newform389Shell778.lean   the shells Q = 778 of the lattices with v_k != 0 (for a_389);
#   Newform389Blocks<g>.lean  for each prime p <= 61 and each lattice i with v_i != 0, the
#                           hyperbolic coordinates and the p + 1 plane certificates (packed, see
#                           Newform389Check.lean), one `decide +kernel` per block, and the eigen
#                           relation of the combination at p.
# Exact integers and fractions only.  The script re-checks every certificate before writing it.
import json, math, sys, itertools
from fractions import Fraction as Fr

N = 389
R4 = range(4)
d = json.load(open(sys.argv[1]))
out = sys.argv[2]
G = d["grams"]
v = d["v"]
PR = d["primes"]
h = len(G)
supp = [i for i in range(h) if v[i] != 0]
c = d["scale"]

def mul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
                      for i in range(len(A))]
def T(M): return [list(r) for r in zip(*M)]
def inv(A):
    n = len(A); A = [[Fr(x) for x in r] + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for col in range(n):
        p = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[p] = A[p], A[col]
        A[col] = [a / A[col][col] for a in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]; A[r] = [a - f*b for a, b in zip(A[r], A[col])]
    return [r[n:] for r in A]
def det(A):
    A = [[Fr(x) for x in r] for r in A]; n = len(A); dd = Fr(1)
    for col in range(n):
        p = next((r for r in range(col, n) if A[r][col] != 0), None)
        if p is None: return Fr(0)
        if p != col: A[col], A[p] = A[p], A[col]; dd = -dd
        dd *= A[col][col]
        for r in range(col + 1, n):
            f = A[r][col] / A[col][col]
            A[r] = [a - f*b for a, b in zip(A[r], A[col])]
    return dd
def Q(g, x): return sum(g[i][j]*x[i]*x[j] for i in R4 for j in R4)

def ldl(Gm):
    """Q(x) = sum_i d_i (x_i + sum_{j>i} l_ij x_j)^2."""
    M = [[Fr(x) for x in r] for r in Gm]
    ds, ls = [], {}
    for i in R4:
        di = M[i][i]; ds.append(di)
        for j in range(i + 1, 4): ls[(i, j)] = M[i][j] / di
        for a in range(i + 1, 4):
            for b in range(i + 1, 4):
                M[a][b] -= M[a][i] * M[i][b] / di
    assert all(x > 0 for x in ds)
    return ds, ls

def fr(x):
    x = Fr(x)
    if x.denominator == 1: return "%d" % x.numerator if x >= 0 else "(%d)" % x.numerator
    return "(%d / %d)" % (x.numerator, x.denominator)

def lmat(M): return "!![" + "; ".join(", ".join(str(x) for x in r) for r in M) + "]"

def wrap(items, indent, first, last, width=100, sep=", "):
    """Join items with `sep` into lines of at most `width` characters."""
    lines, cur = [], first
    for k, it in enumerate(items):
        piece = it + (sep if k < len(items) - 1 else last)
        if len(cur) + len(piece.rstrip()) > width:
            lines.append(cur.rstrip()); cur = " " * indent
        cur += piece
    lines.append(cur.rstrip())
    return lines

# --- coefficients of 389a1 by point counts and the Hecke recursion (exact)
def ap(p):
    n = sum(1 for x in range(p) for y in range(p)
            if (y*y + y - (x**3 + x*x - 2*x)) % p == 0)
    return p - n
NA = 67
apd = {p: ap(p) for p in range(2, NA) if all(p % q for q in range(2, p))}
an = [0] * NA; an[1] = 1
def fac(n):
    out, q = {}, 2
    while q * q <= n:
        while n % q == 0: out[q] = out.get(q, 0) + 1; n //= q
        q += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out
def apow(p, e):
    a = [1, apd[p]]
    for k in range(2, e + 1): a.append(apd[p]*a[-1] - (0 if p == N else p)*a[-2])
    return a[e]
for n in range(2, NA):
    an[n] = math.prod(apow(p, e) for p, e in fac(n).items())
assert an[2] == -2 and an[3] == -2 and an[5] == -3

# --- the theta coefficients, and the eigenvector against a_n
th = d["theta"]
for n in range(len(th[0])):
    assert sum(v[i]*th[i][n] for i in range(h)) == c * an[n] if n < NA else True
assert c == 2

# --- lattices
As = []
for g in G:
    Gi = inv(g)
    A = [[N * x for x in r] for r in Gi]
    assert all(x.denominator == 1 for r in A for x in r)
    A = [[int(x) for x in r] for r in A]
    assert all(A[i][i] % 2 == 0 for i in R4) and det(g) == N * N
    assert mul(g, A) == [[N * int(i == j) for j in R4] for i in R4]
    assert all(g[i][i] % 2 == 0 for i in R4) and g == T(g)
    As.append(A)

def box(k, n):
    """Smallest b_i with n A_ii < 389 (b_i + 1)^2."""
    return [next(b for b in range(100) if n * As[k][i][i] < N * (b + 1) ** 2) for i in R4]
def shell(k, n, b):
    return sum(1 for x in itertools.product(*[range(-bi, bi + 1) for bi in b]) if Q(G[k], x) == n)
r2 = []
for k in range(h):
    b = box(k, 2); r2.append(shell(k, 2, b))
    assert r2[-1] == th[k][1]
assert sum(v[k] * r2[k] for k in range(h)) == 2

# --- certificates: re-check and pack
def pack(k, M):
    n = k
    for e, x in enumerate(sum(M, [])):
        assert -128 <= x < 128
        n += (x + 128) * 256 ** (e + 1)
    return n
H = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
blocks = {}
B = {}
for p in PR:
    Bp = [[0]*h for _ in range(h)]
    for i in range(h):
        A, Ap, rows = d["cert"]["%d,%d" % (i, p)]
        D = [[G[i][a][b] - mul(mul(T(A), H), A)[a][b] for b in R4] for a in R4]
        assert all(D[a][b] % (2*p if a == b else p) == 0 for a in R4 for b in R4)
        assert len(rows) == p + 1
        packed = []
        for j, (s, k, M) in enumerate(rows):
            assert s == (j if j < p else -1)
            assert mul(mul(T(M), G[i]), M) == [[p*x for x in r] for r in G[k]]
            Bp[i][k] += 1
            packed.append(pack(k, M))
        blocks[(i, p)] = (sum(A, []), sum(Ap, []), packed)
    for k in range(h):
        assert sum(v[i]*Bp[i][k] for i in range(h)) == an[p] * v[k]
    B[p] = Bp

# --- Newform389Data.lean
L = []
L.append("import TauTrack.BSDLadder.Newform389Lattices")
L.append("")
L.append("/-!")
L.append("# The 22 lattices of level 389 and the eigenvector of the Brandt matrices")
L.append("")
L.append("Generated by `scripts/numerics/newform389_lean.py` from the output of")
L.append("`scripts/numerics/genus389.py`; every fact is checked by Lean.")
L.append("")
L.append("* `L0`, …, `L21`: the norm forms `Q = 2 nrd / N(I)` of the left ideal classes of a maximal")
L.append("  order of the quaternion algebra ramified at 389 and `∞`, up to isometry, as `Gram389`")
L.append("  (positivity by an explicit `LDLᵀ` decomposition, `pos_of_squares`).")
L.append("* `Gs`: their Gram matrices indexed by `ℕ`; `Ls_G`.")
L.append("* `vList`: the rational eigenvector `v` of the Brandt matrices with eigenvalues `a_p(389a1)`;")
L.append("  `an389`: the coefficients `a_n(389a1)` for `n ≤ 66` (point counts and the Hecke")
L.append("  recursion, in the script; here they are just data).")
L.append("* `rep_two_*`: the shells `r_k(2)` of the lattices with `v_k ≠ 0`.")
L.append("")
L.append("Lane D of the 8 Dec 2026 push (round 3).")
L.append("-/")
L.append("")
L.append("namespace TauTrack.BSDLadder.Newform389")
L.append("")
L.append("open TauTrack.S52")
L.append("")
for k in range(h):
    ds, ls = ldl(G[k])
    L.append("/-- Lattice %d of the genus (`r(2) = %d`, `v_%d = %d`). -/" % (k, r2[k], k, v[k]))
    L.append("def L%d : Gram389 where" % k)
    L.append("  G := " + lmat(G[k]))
    L.append("  A := " + lmat(As[k]))
    L.append("  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl")
    L.append("  even := by decide")
    L.append("  evenA := by decide")
    L.append("  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide")
    L.append("  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, "
             "Fin.succAbove]")
    L.append("  pos := fun x hx ↦ by")
    L.append("    refine lt_of_lt_of_eq (pos_of_squares x hx")
    L += wrap(["(d%d := %s)" % (t, fr(ds[t])) for t in R4], 6, "      ", "", sep=" ")
    L.append("      (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    L += wrap([fr(ls[(a, b)]) for a in R4 for b in range(a + 1, 4)], 6, "      ", ") ?_",
              sep=" ")
    L.append("    simp [Fin.sum_univ_four]")
    L.append("    ring")
    L.append("")
L.append("/-- The Gram matrices, indexed by `ℕ`. -/")
L.append("def Gs : ℕ → Matrix (Fin 4) (Fin 4) ℤ")
for k in range(h): L.append("  | %d => L%d.G" % (k, k))
L.append("  | _ => 0")
L.append("")
L.append("/-- The lattices, indexed by `Fin 22`. -/")
L.append("def Ls : Fin 22 → Gram389 :=")
L += wrap(["L%d" % k for k in range(h)], 4, "  ![", "]")
L.append("")
L.append("theorem Ls_G (k : Fin 22) : (Ls k).G = Gs k := by")
L.append("  fin_cases k <;> rfl")
L.append("")
L.append("/-- The eigenvector `v`: `f = ½ Σ vₖ θₖ` is the newform. -/")
L.append("def vList : List ℤ := [" + ", ".join(str(x) for x in v) + "]")
L.append("")
L.append("/-- `vₖ`, read from the list. -/")
L.append("def vv (k : ℕ) : ℤ := vList.getD k 0")
L.append("")
L.append("/-- `a_n(389a1)` for `n ≤ 66`. -/")
L += wrap([str(x) for x in an], 2, "def an389 : List ℤ := [", "]")
L.append("")
L.append("/-- The Hecke eigenvalues `a_p(389a1)`, read from the list. -/")
L.append("def lam (p : ℕ) : ℤ := an389.getD p 0")
L.append("")
for k in supp:
    b = box(k, 2)
    L.append("theorem shellCount_two_%d : shellCount (Gs %d) %d %d %d %d 2 = %d := by decide +kernel"
             % (k, k, b[0], b[1], b[2], b[3], r2[k]))
    L.append("")
    L.append("/-- `r_%d(2) = %d`. -/" % (k, r2[k]))
    L.append("theorem rep_two_%d : rep (Gs %d) 2 = %d := by" % (k, k, r2[k]))
    L.append("  rw [← shellCount_two_%d]" % k)
    L.append("  exact L%d.rep_eq_shellCount 2 %d %d %d %d (by decide) (by decide) (by decide) "
             "(by decide)" % (k, b[0], b[1], b[2], b[3]))
    L.append("")
L.append("end TauTrack.BSDLadder.Newform389")
open(out + "/Newform389Data.lean", "w").write("\n".join(L) + "\n")

# --- block files
groups = [[2, 3, 5, 7, 11, 13], [17, 19, 23, 29, 31], [37, 41, 43, 47], [53, 59], [61]]
names = {2: "two", 3: "three", 5: "five", 7: "seven"}
for gi, grp in enumerate(groups, 1):
    L = []
    L.append("import TauTrack.BSDLadder.Newform389Brandt")
    L.append("")
    L.append("/-!")
    L.append("# Brandt certificates of level 389 at p = %s" % ", ".join(map(str, grp)))
    L.append("")
    L.append("Generated by `scripts/numerics/newform389_lean.py`. For each prime `p` here and each")
    L.append("lattice `i` with `vᵢ ≠ 0`: hyperbolic coordinates `A`, `A'` modulo `p` and the `p + 1`")
    L.append("plane certificates (packed as in `Newform389Check.lean`), checked by the kernel")
    L.append("(`blk_i_p`). Then `brandt_p`: **Eichler's relation for the combination `Σ vᵢ θᵢ` at `p`**,")
    L.append("`Σ vᵢ (rᵢ(2pn) + p rᵢ(2n/p)) = a_p Σ vₖ rₖ(2n)` (`brandt_eigen`).")
    L.append("")
    L.append("Lane D of the 8 Dec 2026 push (round 3).")
    L.append("-/")
    L.append("")
    L.append("namespace TauTrack.BSDLadder.Newform389")
    L.append("")
    for p in grp:
        for i in supp:
            A, Ap, packed = blocks[(i, p)]
            L += wrap([str(x) for x in A], 2, "def hA_%d_%d : List ℤ := [" % (i, p), "]")
            L += wrap([str(x) for x in Ap], 2, "def hA'_%d_%d : List ℤ := [" % (i, p), "]")
            L += wrap([str(x) for x in packed], 2, "def pl_%d_%d : List ℕ := [" % (i, p), "]")
            L.append("")
            L.append("theorem blk_%d_%d : checkBlock (Gs %d) Gs %d hA_%d_%d hA'_%d_%d pl_%d_%d = true := by"
                     % (i, p, i, p, i, p, i, p, i, p))
            L.append("  decide +kernel")
            L.append("")
        L.append("/-- The certificates at %d, by lattice. -/" % p)
        L.append("def blocks%d : ℕ → List ℤ × List ℤ × List ℕ" % p)
        for i in supp:
            L.append("  | %d => (hA_%d_%d, hA'_%d_%d, pl_%d_%d)" % (i, i, p, i, p, i, p))
        L.append("  | _ => ([], [], [])")
        L.append("")
        L.append("theorem comb%d : checkComb 22 vv (lam %d) (fun i ↦ (blocks%d i).2.2) = true := by"
                 % (p, p, p))
        L.append("  decide +kernel")
        L.append("")
        L.append("/-- **Eichler's relation for the combination at %d.** -/" % p)
        L.append("theorem brandt%d (n : ℕ) :" % p)
        L.append("    ∑ i ∈ Finset.range 22, vv i * ((rep (Gs i) (2 * (%d : ℕ) * n) : ℤ) +" % p)
        L.append("      (%d : ℕ) * if %d ∣ n then (rep (Gs i) (2 * (n / %d : ℕ)) : ℤ) else 0) ="
                 % (p, p, p))
        L.append("    lam %d * ∑ k ∈ Finset.range 22, vv k * (rep (Gs k) (2 * n) : ℤ) := by" % p)
        L.append("  have : Fact (Nat.Prime %d) := ⟨by norm_num⟩" % p)
        L.append("  refine brandt_eigen (by norm_num) vv vv_eq_zero (lam %d) (blocks%d) Gs_symm Gs_even"
                 % (p, p))
        L.append("    Gs_finite ?_ comb%d n" % p)
        L.append("  intro i hi hv")
        L.append("  interval_cases i")
        for i in range(h):
            if v[i] != 0: L.append("  · exact blk_%d_%d" % (i, p))
            else: L.append("  · exact absurd rfl hv")
        L.append("")
    L.append("end TauTrack.BSDLadder.Newform389")
    open(out + "/Newform389Blocks%d.lean" % gi, "w").write("\n".join(L) + "\n")

# --- Newform389Shell778.lean: the shells Q = 778 (for a_389)
r778 = []
L = []
L.append("import TauTrack.BSDLadder.Newform389Data")
L.append("")
L.append("/-!")
L.append("# The shells `Q = 778` of the lattices of level 389")
L.append("")
L.append("Generated by `scripts/numerics/newform389_lean.py`. For each lattice `k` with `vₖ ≠ 0`, the")
L.append("number of vectors with `Q = 2·389` (`rep_778_k`), counted by the kernel in the box")
L.append("`389 xᵢ² ≤ 778 Aᵢᵢ` (`Gram389.rep_eq_shellCount`). They give `a₃₈₉` of the newform.")
L.append("")
L.append("Lane D of the 8 Dec 2026 push (round 3).")
L.append("-/")
L.append("")
L.append("namespace TauTrack.BSDLadder.Newform389")
L.append("")
L.append("open TauTrack.S52")
L.append("")
for k in supp:
    b = box(k, 778)
    r = shell(k, 778, b); r778.append(r)
    L.append("theorem shellCount_778_%d : shellCount (Gs %d) %d %d %d %d 778 = %d := by decide +kernel"
             % (k, k, b[0], b[1], b[2], b[3], r))
    L.append("")
    L.append("/-- `r_%d(778) = %d`. -/" % (k, r))
    L.append("theorem rep_778_%d : rep (Gs %d) 778 = %d := by" % (k, k, r))
    L.append("  rw [← shellCount_778_%d]" % k)
    L.append("  exact L%d.rep_eq_shellCount 778 %d %d %d %d (by decide) (by decide) (by decide)"
             % (k, b[0], b[1], b[2], b[3]))
    L.append("    (by decide)")
    L.append("")
L.append("end TauTrack.BSDLadder.Newform389")
open(out + "/Newform389Shell778.lean", "w").write("\n".join(L) + "\n")
assert sum(v[k] * r for k, r in zip(supp, r778)) == 2 * an[1] * 1   # a_389 = 1 (= r/2 sum)

print("support", supp, "r(2)", r2, "r(778)", r778)
print("a_n, n <= 66:", an)
print("max line length check")
for fn in ["Newform389Data.lean", "Newform389Shell778.lean"] + ["Newform389Blocks%d.lean" % g for g in range(1, 6)]:
    m = max(len(l) for l in open(out + "/" + fn).read().split("\n"))
    print(fn, m)
    assert m <= 100
