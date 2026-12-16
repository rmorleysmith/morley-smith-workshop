"""Generate `MassFormula/Complete{p}.lean`: unconditional completeness of the class list at level
`p`, from Minkowski's bound `T ≤ 8p/π²` and the local counts of `LocalCount.lean`.

Usage: python gen_complete.py p [p ...]   (run from tau-track/; needs `Level{p}.lean`)

For the maximal order `O_0` of `Q{p}Orders.lean` the script computes, and asserts:
* the structure constants `m` of the basis `ordB{p} 0`;
* a commutator `b_i b_r − b_r b_i` of reduced norm `p`;
* for each prime `ℓ` with `ℓ² ≤ 8p/π²`: the `ℓ + 1` planes of `O_0/ℓO_0` closed under left
  multiplication, with generators, and the witnesses behind the finite checks of `ResidueData`
  (which Lean re-checks by `decide +kernel`; for `ℓ ≥ 5` explicit witness tables, split by
  `(u0, u1)` for `ℓ > SPLIT`);
* for `ℓ⁴ ≤ 8p/π²` (`ℓ ≤ LMAX`): `FourData` (bases of the modules `L_k` of index `ℓ²`, the action
  of `O_0` on them, and residue data mod `ℓ` for each); for `ℓ⁶ ≤ 8p/π²`, `FourData` for each `L_k`;
* for every `T ≤ 8p/π²`, the lemma `loc{p}_T` bounding the local count by `σ₁(√T)` or `0`, from
  `LocalCount.lean`, `LocalCountFour.lean`, `LocalCountSix.lean` and (coprime factors)
  `LocalCountWit.lean`. Indices not reached are left as an explicit hypothesis `hS`.
"""

import itertools
import math
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path("TauTrack/TernarySplit")
OUT = Path("TauTrack/MassFormula")
LMAX = 3  # data for index ℓ⁴ only for ℓ ≤ LMAX
LSQ = 11  # residue data mod ℓ for ℓ ≤ LSQ; by search for ℓ ≤ 3, from witness tables for ℓ ≥ 5
SPLIT = 7  # witness tables split by (u0, u1) for ℓ > SPLIT


def parse_mat(txt, name):
    m = re.search(rf"def {name} : Matrix \(Fin 4\) \(Fin 4\) ℤ := !!\[(.*?)\]", txt, re.S)
    return [[int(x) for x in r.split(",")] for r in m.group(1).split(";")]


def parse_vec(txt, name):
    m = re.search(rf"def {name} : Fin \d+ → ℤ := !\[(.*?)\]", txt, re.S)
    return [int(x) for x in m.group(1).split(",")]


def inverse(M):
    n = len(M)
    A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [r[n:] for r in A]


def primes_upto(n):
    return [q for q in range(2, n + 1) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


def data(p):
    txt = (ROOT / f"Q{p}Orders.lean").read_text()
    mB = re.search(rf"abbrev B{p} := ℍ\[ℚ, (-?\d+), 0, (-?\d+)\]", txt)
    c1, c3 = int(mB.group(1)), int(mB.group(2))
    d = parse_vec(txt, f"dO{p}")[0]
    B = [[Fraction(x, d) for x in r] for r in parse_mat(txt, f"OM{p}_0")]
    Binv = inverse(B)

    def mul(x, y):
        a1, b1, e1, d1 = x
        a2, b2, e2, d2 = y
        return (a1 * a2 + c1 * b1 * b2 + c3 * e1 * e2 - c1 * c3 * d1 * d2,
                a1 * b2 + b1 * a2 - c3 * e1 * d2 + c3 * d1 * e2,
                a1 * e2 + e1 * a2 + c1 * b1 * d2 - c1 * d1 * b2,
                a1 * d2 + d1 * a2 + b1 * e2 - e1 * b2)

    def coords(x):
        c = [sum(x[s] * Binv[s][r] for s in range(4)) for r in range(4)]
        assert all(t.denominator == 1 for t in c), c
        return [int(t) for t in c]

    def nrd(x):
        return x[0] ** 2 - c1 * x[1] ** 2 - c3 * x[2] ** 2 + c1 * c3 * x[3] ** 2

    m = [[coords(mul(B[i], B[r])) for r in range(4)] for i in range(4)]
    comm = next((i, r) for i in range(4) for r in range(4)
                if nrd(tuple(a - b for a, b in zip(mul(B[i], B[r]), mul(B[r], B[i])))) == p)
    M = math.floor(8 * p / math.pi ** 2)
    assert Fraction(8 * p) / Fraction('9.869600294464') < M + 1, p
    return c1, c3, m, comm, M


def residue(m, ell):
    V = list(itertools.product(range(ell), repeat=4))
    zero = (0,) * 4

    def Mv(i, v):
        return tuple(sum(m[i][r][s] * v[r] for r in range(4)) % ell for s in range(4))

    def esum(e, u):
        mv = [Mv(i, u) for i in range(4)]
        return tuple(sum(e[i] * mv[i][s] for i in range(4)) % ell for s in range(4))

    closure = {u: frozenset(esum(e, u) for e in itertools.product(range(ell), repeat=4))
               for u in V if u != zero}
    planes = sorted({S for S in closure.values() if len(S) == ell * ell}, key=sorted)
    assert len(planes) == ell + 1
    assert all(len(S) in (ell * ell, ell ** 4) for S in closure.values())
    gens = []
    for S in planes:
        g0 = sorted(S)[1]
        line = {tuple((a * t) % ell for t in g0) for a in range(ell)}
        g1 = next(x for x in sorted(S) if x not in line)
        span = {tuple((a * x + b * y) % ell for x, y in zip(g0, g1))
                for a in range(ell) for b in range(ell)}
        assert span == set(S)
        gens.append((g0, g1))
    std = [tuple(int(r == s) for s in range(4)) for r in range(4)]
    for k, kk in itertools.combinations(range(ell + 1), 2):
        sp = {tuple((a * x + b * y + c * z + e * w) % ell
                    for x, y, z, w in zip(gens[k][0], gens[k][1], gens[kk][0], gens[kk][1]))
              for a, b, c, e in itertools.product(range(ell), repeat=4)}
        assert len(sp) == ell ** 4
    for u, S in closure.items():
        if len(S) == ell ** 4:
            assert all(v in S for v in std)
        else:
            k = planes.index(S)
            assert u in planes[k] and gens[k][0] in S and gens[k][1] in S
    return planes, gens


def residue_wit(m, ell):
    """`residue` for larger `ℓ`, with witness tables: for each `u ≠ 0`, the plane through `u` (or
    `None`) and coefficients `e` with `∑ e_i b_i u` = the plane's generators (or the standard basis);
    and, for planes `k < k'`, coefficients writing the standard basis in their generators."""
    import numpy as np
    E = np.array(list(itertools.product(range(ell), repeat=4)), dtype=np.int64)
    w4 = np.array([ell ** 3, ell ** 2, ell, 1], dtype=np.int64)
    mm = np.array(m, dtype=np.int64)

    def vals(u):
        Mu = np.einsum("irs,r->is", mm, np.array(u, dtype=np.int64)) % ell
        return (E @ Mu) % ell

    U = [tuple(int(x) for x in u) for u in E[1:]]
    clo = {}
    for u in U:
        codes = np.unique(vals(u) @ w4)
        assert len(codes) in (ell * ell, ell ** 4)
        clo[u] = tuple(codes) if len(codes) == ell * ell else None

    def dec(c):
        return tuple(int(c) // ell ** (3 - j) % ell for j in range(4))

    planes = sorted({frozenset(dec(c) for c in S) for S in clo.values() if S is not None}, key=sorted)
    assert len(planes) == ell + 1
    gens = []
    for S in planes:
        g0 = sorted(S)[1]
        line = {tuple((a * t) % ell for t in g0) for a in range(ell)}
        g1 = next(x for x in sorted(S) if x not in line)
        gens.append((g0, g1))
    std = [tuple(int(r == t) for t in range(4)) for r in range(4)]
    oT, eT = {(0, 0, 0, 0): None}, {(0, 0, 0, 0): [[0] * 4] * 4}
    for u in U:
        codes = vals(u) @ w4

        def find(v):
            return [int(x) for x in E[int(np.nonzero(codes == np.array(v) @ w4)[0][0])]]
        if clo[u] is None:
            oT[u], eT[u] = None, [find(v) for v in std]
        else:
            k = planes.index(frozenset(dec(c) for c in clo[u]))
            g0, g1 = gens[k]
            xy = next((x, y) for x in range(ell) for y in range(ell)
                      if all((x * a + y * b - c) % ell == 0 for a, b, c in zip(g0, g1, u)))
            oT[u], eT[u] = k, [find(g0), find(g1), [xy[0], xy[1], 0, 0], [0] * 4]
    bw = {}
    for k, kk in itertools.combinations(range(ell + 1), 2):
        G = np.array([gens[k][0], gens[k][1], gens[kk][0], gens[kk][1]], dtype=np.int64)
        codes = ((E @ G) % ell) @ w4
        bw[k, kk] = [[int(x) for x in E[int(np.nonzero(codes == np.array(v) @ w4)[0][0])]]
                     for v in std]
    return planes, gens, oT, eT, bw


def hnf(rows):
    """An upper-triangular basis of the full-rank lattice spanned by integer `rows`."""
    rows = [list(r) for r in rows]
    basis = []
    for col in range(4):
        while True:
            nz = [r for r in rows if r[col] != 0]
            if len(nz) <= 1:
                break
            nz.sort(key=lambda r: abs(r[col]))
            piv = nz[0]
            for r in nz[1:]:
                q = r[col] // piv[col]
                for j in range(4):
                    r[j] -= q * piv[j]
        piv = next(r for r in rows if r[col] != 0)
        rows.remove(piv)
        basis.append(piv if piv[col] > 0 else [-x for x in piv])
    return basis


def solve(basis, v):
    """Integer coordinates of `v` in the upper-triangular `basis` (asserted integral)."""
    v = list(v)
    z = []
    for t in range(4):
        assert v[t] % basis[t][t] == 0, (basis, v)
        a = v[t] // basis[t][t]
        z.append(a)
        v = [x - a * y for x, y in zip(v, basis[t])]
    assert all(x == 0 for x in v)
    return z


def four(m, ell, planes, gens):
    """The data of `FourData`: bases of the modules `L_k` and the left action of `O` on them."""
    out = []
    for k, (g0, g1) in enumerate(gens):
        rows = [[ell * int(r == s) for s in range(4)] for r in range(4)] + [list(g0), list(g1)]
        wC = hnf(rows)
        for r in range(4):
            assert tuple(x % ell for x in wC[r]) in planes[k]
        mC = [[solve(wC, [sum(wC[r][rr] * m[i][rr][s] for rr in range(4)) for s in range(4)])
               for r in range(4)] for i in range(4)]
        zB = [solve(wC, [ell * int(r == s) for s in range(4)]) for r in range(4)]
        zG = [solve(wC, list(g)) for g in (g0, g1)]
        pl, gs = residue(mC, ell)
        out.append((wC, mC, zB, zG, pl, gs))
    return out


def four_lean(tag, mname, rdname, F, ell):
    """Lean text of `FourData` named `fourData{tag}` over the lattice with structure constants
    `mname` and residue data `rdname`."""
    out = []
    w = out.append
    w(f"""
/-! ### Index `{ell ** 4}`: the modules `L_k` of index `{ell * ell}` and the planes of `{ell}⁻¹L_k/L_k` -/

/-- Bases `C k r = {ell}⁻¹ ∑ wC k r s · b_s` of the modules `L_k`. -/
def wC{tag} : Fin {ell + 1} → Fin 4 → Fin 4 → ℤ :=
  ![{(","+chr(10)+"    ").join("![" + ", ".join(vec(r) for r in f[0]) + "]" for f in F)}]

/-- Left multiplication by `b_i` on the bases of the `L_k`. -/
def mC{tag} : Fin {ell + 1} → Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![{(","+chr(10)+"    ").join("![" + ", ".join("![" + ", ".join(vec(f[1][i][r]) for r in range(4)) + "]" for i in range(4)) + "]" for f in F)}]

def zB{tag} : Fin {ell + 1} → Fin 4 → Fin 4 → ℤ :=
  ![{", ".join("![" + ", ".join(vec(r) for r in f[2]) + "]" for f in F)}]

def zG{tag} : Fin {ell + 1} → Fin 2 → Fin 4 → ℤ :=
  ![{", ".join("![" + ", ".join(vec(r) for r in f[3]) + "]" for f in F)}]

theorem hmC{tag} : ∀ k i r, (fun s ↦ ∑ r', wC{tag} k r r' * {mname} i r' s) =
    ∑ t, mC{tag} k i r t • wC{tag} k t := by
  decide +kernel

theorem hzB{tag} : ∀ k r, (fun s ↦ if r = s then ({ell} : ℤ) else 0) =
    ∑ t, zB{tag} k r t • wC{tag} k t := by
  decide +kernel

theorem hzG{tag} : ∀ k t, (fun s ↦ (({rdname}.g k t s).val : ℤ)) =
    ∑ u, zG{tag} k t u • wC{tag} k u := by
  decide +kernel

theorem hres{tag} : ∀ k r, (fun s ↦ ((wC{tag} k r s : ℤ) : ZMod {ell})) ∈ {rdname}.W k := by
  decide +kernel
""")
    for k, f in enumerate(F):
        pl, gs = f[4], f[5]
        nm = f"{tag}_{k}"
        w(f"""
/-- The planes of `{ell}⁻¹L_{k}/L_{k}`. -/
def W'{nm} : Fin {ell + 1} → Finset (Fin 4 → ZMod {ell}) :=
  ![{(","+chr(10)+"    ").join("{" + ", ".join(vec(v) for v in sorted(S)) + "}" for S in pl)}]

def g'{nm} : Fin {ell + 1} → Fin 2 → Fin 4 → ZMod {ell} :=
  ![{", ".join("![" + vec(a) + ", " + vec(b) + "]" for a, b in gs)}]

theorem zero_mem'{nm} : ∀ k, (0 : Fin 4 → ZMod {ell}) ∈ W'{nm} k := by
  decide +kernel

theorem plane'{nm} : ∀ k, ∀ w ∈ W'{nm} k, ∃ x y : ZMod {ell}, w = x • g'{nm} k 0 + y • g'{nm} k 1 := by
  decide +kernel

theorem basis'{nm} : ∀ k k', k < k' → ∀ r, ∃ x y z t : ZMod {ell},
    stdV {ell} r = x • g'{nm} k 0 + y • g'{nm} k 1 + (z • g'{nm} k' 0 + t • g'{nm} k' 1) := by
  decide +kernel
""")
        for a in range(ell):
            w(f"""
set_option synthInstance.maxSize 4096 in
theorem gen'{nm}_{a} : ∀ u1 u2 u3 : ZMod {ell}, GenAt {ell} (mC{tag} {k}) W'{nm} g'{nm} {a} u1 u2 u3 := by
  decide +kernel
""")
        alts = " ∨ ".join(f"u0 = {a}" for a in range(ell))
        pats = " | ".join("rfl" for _ in range(ell))
        names = ", ".join(f"gen'{nm}_{a}" for a in range(ell))
        w(f"""
theorem gen'{nm} : ∀ u0 u1 u2 u3 : ZMod {ell}, GenAt {ell} (mC{tag} {k}) W'{nm} g'{nm} u0 u1 u2 u3 := by
  intro u0
  have : {alts} := by revert u0; decide
  rcases this with {pats}
  exacts [{names}]

def residueData'{nm} : ResidueData {ell} (mC{tag} {k}) where
  W := W'{nm}
  g := g'{nm}
  zero_mem := zero_mem'{nm}
  plane := plane'{nm}
  gen := gen'{nm}
  basis := basis'{nm}
""")
    w(f"""
/-- **The modules of index `{ell ** 4}` over `O_0`, as planes over those of index `{ell * ell}`.** -/
def fourData{tag} : FourData {ell} {mname} {rdname} where
  wC := wC{tag}
  mC := mC{tag}
  D' := fun k ↦ match k with
{chr(10).join(f"    | ⟨{k}, _⟩ => residueData'{tag}_{k}" for k in range(ell + 1))}
    | ⟨n + {ell + 1}, h⟩ => absurd h (by omega)
  hmC := hmC{tag}
  zB := zB{tag}
  hzB := hzB{tag}
  zG := zG{tag}
  hzG := hzG{tag}
  hres := hres{tag}
""")
    return "".join(out)


def vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def lean(p):
    c1, c3, m, (ia, ib), M = data(p)
    ells = [q for q in primes_upto(M) if q * q <= M and q <= LSQ]
    cubes = [q for q in primes_upto(M) if q ** 3 <= M]

    def method(T):
        if T == 1:
            return ("one",)
        if any(T == q * q for q in ells):
            return ("sq", next(q for q in ells if T == q * q))
        if any(T == q ** 3 for q in cubes):
            return ("cube", next(q for q in cubes if T == q ** 3))
        for q in primes_upto(T):
            for a in range(2, 20):
                if T == q ** (2 * a + 1):
                    return ("odd", q, a)
        if any(T == q ** 4 for q in ells if q <= LMAX):
            return ("four", next(q for q in ells if T == q ** 4))
        if any(T == q ** 6 for q in ells if q <= LMAX):
            return ("six", next(q for q in ells if T == q ** 6))
        qs = [q for q in primes_upto(T) if T % q == 0 and T % (q * q) != 0]
        if qs:
            return ("empty", qs[0])
        q = next(q for q in primes_upto(T) if T % q == 0)
        A = q
        while T % (A * q) == 0:
            A *= q
        if A < T and method(A)[0] != "open" and method(T // A)[0] != "open":
            return ("mul", A, T // A)
        return ("open",)

    S = [T for T in range(1, M + 1) if method(T) == ("open",)]
    sixes = sorted({meth[1] for meth in map(method, range(1, M + 1)) if meth[0] == "six"})
    fours = sorted({meth[1] for meth in map(method, range(1, M + 1)) if meth[0] == "four"} | set(sixes))
    cond = bool(S)
    Sfin = "({" + ", ".join(map(str, S)) + "} : Finset ℕ)"
    hS = (f" (hS : ∀ T ∈ {Sfin},\n    (overModules (order{p} 0) T).encard ≤ localBound {p} T)"
          if cond else "")
    hSarg = " hS" if cond else ""
    suffix = "_of_local" if cond else ""
    kinds = {meth[0] for meth in map(method, range(1, M + 1))}
    wit_doc = "; witness tables for `ℓ ≥ 5`, `LocalCountWit.lean`" if any(q > LMAX for q in ells) else ""
    four_doc = ("" if not (fours or "odd" in kinds) else
                "\n* (`LocalCountFour.lean`) none of index `ℓ^(2a+1)`"
                + ("" if not fours else ", and at most `ℓ² + ℓ + 1` of index `ℓ⁴`\n  (`ℓ ∈ {"
                   + ", ".join(map(str, fours)) + "}`; `fourData" + str(p)
                   + "_ℓ`: bases of the modules of index `ℓ²` and the\n  planes over them, finite checks)")
                + ";")
    mul_doc = ("" if "mul" not in kinds else
               "\n* (`LocalCountWit.lean`) the count is submultiplicative in coprime factors of `T`;")
    six_doc = ("" if not sixes else "\n* (`LocalCountSix.lean`) at most `ℓ³ + ℓ² + ℓ + 1` of index `ℓ⁶` (`ℓ ∈ {"
               + ", ".join(map(str, sixes)) + "}`;\n  `sixData" + str(p)
               + "_ℓ`: `FourData` for each module of index `ℓ²`);")
    out = []
    w = out.append
    hcls = int(re.search(rf"def classList{p} : ClassList {p} \(-?\d+\) \(-?\d+\) (\d+)",
                         (OUT / f"Level{p}.lean").read_text()).group(1))
    splits = [q for q in ells if q > SPLIT]
    extra = {}
    mdef = f"""/-- The structure constants of `O_0`: `b_i b_r = ∑_s m_{{irs}} b_s`. -/
def m{p} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![{(","+chr(10)+"    ").join("![" + ", ".join(vec(m[i][r]) for r in range(4)) + "]" for i in range(4))}]
"""
    wit_imports = "".join(f"import TauTrack.MassFormula.Wit{p}_{q}_{a}\n" for q in splits for a in range(q))
    w(f"""import TauTrack.MassFormula.{"LocalCountSix" if sixes else "LocalCountWit"}
import TauTrack.MassFormula.Level{p}
{wit_imports}
/-!
# Level {p}: completeness of the class list{"" if cond else ", unconditionally"}

For the maximal order `O_0` of `B_{{{p},∞}} = ({c1}, {c3})_ℚ` (`Q{p}Orders.lean`):

* Minkowski (`Minkowski.lean`): every left ideal class has a co-integral representative `K ⊇ O_0`
  with `[K : O_0] ≤ 8·{p}/π² < {M + 1}`;
* the commutator `b_{ia} b_{ib} − b_{ib} b_{ia}` of the basis has reduced norm `{p}`, so
  (`LocalCount.lean`) there is no `O_0`-stable over-lattice of index `T` when some prime `ℓ ∥ T`,
  none of index `ℓ³`, the only one of index `1` is `O_0`, and those of index `ℓ²`
  (`ℓ ∈ {{{", ".join(map(str, ells))}}}`) correspond to the `ℓ + 1` planes of `O_0/ℓO_0` closed under
  left multiplication (`residueData{p}_ℓ`, finite checks{wit_doc});{four_doc}{six_doc}{mul_doc}
* these are the local counts `σ₁⁽{p}⁾(√T)` used in `Completeness.lean`.

{("Hence `complete" + str(p) + "_unconditional`: `#Cls_L O_0 = " + str(hcls) + "` and `∑ 1/#O_R(I)^× = (" + str(p) + " − 1)/24`, with no" + chr(10) + "hypothesis.") if not cond else ("Hence `complete" + str(p) + "_of_local`: `#Cls_L O_0 = " + str(hcls) + "` and `∑ 1/#O_R(I)^× = (" + str(p) + " − 1)/24`, given" + chr(10) + "the local counts at the indices `T ∈ " + Sfin + "` only: the `T ≤ 8·" + str(p) + "/π²` other than" + chr(10) + "those reached by the lemmas above (`loc" + str(p) + "_T`).")}

Classical (recalled): Eichler (1955); Pizer (1980); Gross (1987, §1); Voight, *Quaternion
Algebras*, ch. 17 and ch. 25. No novelty is claimed.

Generated by `MassFormula/gen_complete.py {p}`.
-/

open Quaternion

namespace TauTrack.MassFormula.Level{p}

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.TernarySplit.Q{p} TauTrack.TernarySplit.ThetaBrandt

{"" if splits else mdef}
theorem mul_ordB{p} (i r : Fin 4) :
    ordB{p} 0 i * ordB{p} 0 r = ofCoord (ordB{p} 0) (m{p} i r) := by
  fin_cases i <;> fin_cases r <;>
    ext <;> simp [ordB{p}, qv, OM{p}, OM{p}_0, dO{p}, ofCoord, Fin.sum_univ_four, m{p}] <;> norm_num

theorem ordB{p}_mem (r : Fin 4) : ordB{p} 0 r ∈ order{p} 0 := by
  have := basis_mem_latt (ordB{p} 0) r
  rwa [← toAddSubgroup_order{p}] at this

/-- **A commutator of `O_0` of reduced norm `{p}`.** -/
def commutator{p} : Commutator (order{p} 0) {p} where
  a := ordB{p} 0 {ia}
  b := ordB{p} 0 {ib}
  ha := ordB{p}_mem {ia}
  hb := ordB{p}_mem {ib}
  star_mem := star_mem_order{p} 0 ((order{p} 0).sub_mem ((order{p} 0).mul_mem (ordB{p}_mem {ia})
    (ordB{p}_mem {ib})) ((order{p} 0).mul_mem (ordB{p}_mem {ib}) (ordB{p}_mem {ia})))
  nrd_eq := by
    simp [ordB{p}, qv, OM{p}, OM{p}_0, dO{p}, qnrd]
    norm_num

theorem coprime{p} (ℓ : ℕ) (hℓ : ℓ.Prime) (hlt : ℓ < {p}) : IsCoprime ({p} : ℤ) ℓ := by
  have := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (p := {p}) (by norm_num) hℓ).mpr
    (by omega))
  exact_mod_cast this
""")
    for ell in ells:
        if ell <= LMAX:
            planes, gens = residue(m, ell)
        else:
            planes, gens, oT, eT, bw = residue_wit(m, ell)
        if ell <= LMAX:
            w(f"""
/-! ### `O_0/{ell}O_0` -/

/-- The `{ell + 1}` planes of `O_0/{ell}O_0` closed under left multiplication. -/
def W{p}_{ell} : Fin {ell + 1} → Finset (Fin 4 → ZMod {ell}) :=
  ![{(","+chr(10)+"    ").join("{" + ", ".join(vec(v) for v in sorted(S)) + "}" for S in planes)}]

/-- Their generators. -/
def g{p}_{ell} : Fin {ell + 1} → Fin 2 → Fin 4 → ZMod {ell} :=
  ![{", ".join("![" + vec(a) + ", " + vec(b) + "]" for a, b in gens)}]

theorem zero_mem{p}_{ell} : ∀ k, (0 : Fin 4 → ZMod {ell}) ∈ W{p}_{ell} k := by
  decide +kernel

theorem plane{p}_{ell} : ∀ k, ∀ w ∈ W{p}_{ell} k, ∃ x y : ZMod {ell}, w = x • g{p}_{ell} k 0 + y • g{p}_{ell} k 1 := by
  decide +kernel
""")
        else:
            gdef = f"""
/-- Generators of the `{ell + 1}` planes of `O_0/{ell}O_0` closed under left multiplication. -/
def g{p}_{ell} : Fin {ell + 1} → Fin 2 → Fin 4 → ZMod {ell} :=
  ![{", ".join("![" + vec(a) + ", " + vec(b) + "]" for a, b in gens)}]

/-- The planes. -/
abbrev W{p}_{ell} : Fin {ell + 1} → Finset (Fin 4 → ZMod {ell}) := spanW {ell} g{p}_{ell}
"""
            if ell > SPLIT:
                extra.setdefault(f"Data{p}", []).append(gdef)
            w(f"""
/-! ### `O_0/{ell}O_0` -/
{"" if ell > SPLIT else gdef}
theorem zero_mem{p}_{ell} : ∀ k, (0 : Fin 4 → ZMod {ell}) ∈ W{p}_{ell} k := zero_mem_spanW g{p}_{ell}

theorem plane{p}_{ell} : ∀ k, ∀ w ∈ W{p}_{ell} k, ∃ x y : ZMod {ell}, w = x • g{p}_{ell} k 0 + y • g{p}_{ell} k 1 :=
  plane_spanW g{p}_{ell}
""")
        w(f"""
theorem basis{p}_{ell} : ∀ k k', k < k' → ∀ r, ∃ x y z t : ZMod {ell},
    stdV {ell} r = x • g{p}_{ell} k 0 + y • g{p}_{ell} k 1 + (z • g{p}_{ell} k' 0 + t • g{p}_{ell} k' 1) := by
  decide +kernel
""" if ell <= LMAX else f"""
def bw{p}_{ell} : Fin {ell + 1} → Fin {ell + 1} → Fin 4 → Fin 4 → ZMod {ell} :=
  ![{(","+chr(10)+"    ").join("![" + ", ".join("![" + ", ".join(vec(v) for v in bw.get((k, kk), [[0] * 4] * 4)) + "]" for kk in range(ell + 1)) + "]" for k in range(ell + 1))}]

theorem basisW{p}_{ell} : ∀ k k', k < k' → ∀ r, stdV {ell} r = bw{p}_{ell} k k' r 0 • g{p}_{ell} k 0 +
    bw{p}_{ell} k k' r 1 • g{p}_{ell} k 1 + (bw{p}_{ell} k k' r 2 • g{p}_{ell} k' 0 + bw{p}_{ell} k k' r 3 • g{p}_{ell} k' 1) := by
  decide +kernel

theorem basis{p}_{ell} : ∀ k k', k < k' → ∀ r, ∃ x y z t : ZMod {ell},
    stdV {ell} r = x • g{p}_{ell} k 0 + y • g{p}_{ell} k 1 + (z • g{p}_{ell} k' 0 + t • g{p}_{ell} k' 1) :=
  basis_of_wit bw{p}_{ell} basisW{p}_{ell}
""")
        for a in range(ell):
            if ell <= LMAX:
                w(f"""
set_option synthInstance.maxSize 4096 in
theorem gen{p}_{ell}_{a} : ∀ u1 u2 u3 : ZMod {ell}, GenAt {ell} m{p} W{p}_{ell} g{p}_{ell} {a} u1 u2 u3 := by
  decide +kernel
""")
                continue
            R = range(ell)

            def ostr(o):
                return "none" if o is None else f"some {o}"
            if ell > SPLIT:
                ww = extra.setdefault(f"Wit{p}_{ell}_{a}", []).append
                for b in R:
                    ww(f"""
/-- Witnesses for `u = ({a}, {b}, u2, u3)`: the plane through `u`, or `none`. -/
def oT{p}_{ell}_{a}_{b} : ZMod {ell} → ZMod {ell} → Option (Fin {ell + 1}) :=
  ![{(","+chr(10)+"    ").join("![" + ", ".join(ostr(oT[a, b, y, z]) for z in R) + "]" for y in R)}]

/-- Witness coefficients for `u = ({a}, {b}, u2, u3)`. -/
def eT{p}_{ell}_{a}_{b} : ZMod {ell} → ZMod {ell} → Fin 4 → Fin 4 → ZMod {ell} :=
  ![{(","+chr(10)+"    ").join("![" + ", ".join("![" + ", ".join(vec(v) for v in eT[a, b, y, z]) + "]" for z in R) + "]" for y in R)}]

set_option synthInstance.maxSize 4096 in
theorem genW{p}_{ell}_{a}_{b} : ∀ u2 u3 : ZMod {ell}, ![{a}, {b}, u2, u3] ≠ 0 →
    GenWit {ell} m{p} g{p}_{ell} ![{a}, {b}, u2, u3] (oT{p}_{ell}_{a}_{b} u2 u3)
      (eT{p}_{ell}_{a}_{b} u2 u3) := by
  decide +kernel

theorem gen{p}_{ell}_{a}_{b} : ∀ u2 u3 : ZMod {ell}, GenAt {ell} m{p} W{p}_{ell} g{p}_{ell} {a} {b} u2 u3 :=
  fun u2 u3 ↦ genAt_of_wit (genW{p}_{ell}_{a}_{b} u2 u3)
""")
                alts1 = " ∨ ".join(f"u1 = {b}" for b in R)
                pats1 = " | ".join("rfl" for _ in R)
                names1 = ", ".join(f"gen{p}_{ell}_{a}_{b}" for b in R)
                ww(f"""
theorem gen{p}_{ell}_{a} : ∀ u1 u2 u3 : ZMod {ell}, GenAt {ell} m{p} W{p}_{ell} g{p}_{ell} {a} u1 u2 u3 := by
  intro u1
  have : {alts1} := by revert u1; decide
  rcases this with {pats1}
  exacts [{names1}]
""")
                continue
            w(f"""
/-- Witnesses for `u = ({a}, u1, u2, u3)`: the plane through `u`, or `none`. -/
def oT{p}_{ell}_{a} : ZMod {ell} → ZMod {ell} → ZMod {ell} → Option (Fin {ell + 1}) :=
  ![{(","+chr(10)+"    ").join("![" + ", ".join("![" + ", ".join(ostr(oT[a, x, y, z]) for z in R) + "]" for y in R) + "]" for x in R)}]

/-- Witness coefficients for `u = ({a}, u1, u2, u3)`. -/
def eT{p}_{ell}_{a} : ZMod {ell} → ZMod {ell} → ZMod {ell} → Fin 4 → Fin 4 → ZMod {ell} :=
  ![{(","+chr(10)+"    ").join("![" + ", ".join("![" + ", ".join("![" + ", ".join(vec(v) for v in eT[a, x, y, z]) + "]" for z in R) + "]" for y in R) + "]" for x in R)}]

set_option synthInstance.maxSize 4096 in
theorem genW{p}_{ell}_{a} : ∀ u1 u2 u3 : ZMod {ell}, ![{a}, u1, u2, u3] ≠ 0 →
    GenWit {ell} m{p} g{p}_{ell} ![{a}, u1, u2, u3] (oT{p}_{ell}_{a} u1 u2 u3)
      (eT{p}_{ell}_{a} u1 u2 u3) := by
  decide +kernel

theorem gen{p}_{ell}_{a} : ∀ u1 u2 u3 : ZMod {ell}, GenAt {ell} m{p} W{p}_{ell} g{p}_{ell} {a} u1 u2 u3 :=
  fun u1 u2 u3 ↦ genAt_of_wit (genW{p}_{ell}_{a} u1 u2 u3)
""")
        alts = " ∨ ".join(f"u0 = {a}" for a in range(ell))
        pats = " | ".join("rfl" for _ in range(ell))
        names = ", ".join(f"gen{p}_{ell}_{a}" for a in range(ell))
        w(f"""
theorem gen{p}_{ell} : ∀ u0 u1 u2 u3 : ZMod {ell}, GenAt {ell} m{p} W{p}_{ell} g{p}_{ell} u0 u1 u2 u3 := by
  intro u0
  have : {alts} := by revert u0; decide
  rcases this with {pats}
  exacts [{names}]

/-- **The left ideals of `O_0/{ell}O_0`.** -/
def residueData{p}_{ell} : ResidueData {ell} m{p} where
  W := W{p}_{ell}
  g := g{p}_{ell}
  zero_mem := zero_mem{p}_{ell}
  plane := plane{p}_{ell}
  gen := gen{p}_{ell}
  basis := basis{p}_{ell}

theorem localBound{p}_{ell * ell} : localBound {p} {ell * ell} = {ell + 1} := by
  decide +kernel
""")
    for ell in fours:
        planes, gens = residue(m, ell)
        F = four(m, ell, planes, gens)
        w(four_lean(f"{p}_{ell}", f"m{p}", f"residueData{p}_{ell}", F, ell))
        w(f"""
theorem localBound{p}_{ell ** 4} : localBound {p} {ell ** 4} = {ell * ell + ell + 1} := by
  decide +kernel
""")
        if ell in sixes:
            for k, f in enumerate(F):
                F2 = four(f[1], ell, f[4], f[5])
                w(four_lean(f"{p}_{ell}_L{k}", f"(mC{p}_{ell} {k})", f"residueData'{p}_{ell}_{k}", F2, ell))
            w(f"""
/-- **The modules of index `{ell ** 6}` over `O_0`**: `FourData` for each `L_k`. -/
def sixData{p}_{ell} : ∀ k, FourData {ell} (fourData{p}_{ell}.mC k) (fourData{p}_{ell}.D' k) :=
  fun k ↦ match k with
{chr(10).join(f"    | ⟨{k}, _⟩ => fourData{p}_{ell}_L{k}" for k in range(ell + 1))}
    | ⟨n + {ell + 1}, h⟩ => absurd h (by omega)

theorem localBound{p}_{ell ** 6} : localBound {p} {ell ** 6} = {ell ** 3 + ell ** 2 + ell + 1} := by
  decide +kernel
""")
    w(f"""
theorem localBound{p}_one : localBound {p} 1 = 1 := by
  decide +kernel

theorem hQ{p} : latt (classList{p}.glue 0 0).b = (order{p} 0).toAddSubgroup :=
  classList{p}.latt_glue_diag 0

/-! ### The local counts `#{{K ⊇ O_0 : [K : O_0] = T}} ≤ σ₁⁽{p}⁾(√T)`, index by index -/
""")
    for T in range(1, M + 1):
        meth = method(T)
        if meth[0] == "open":
            continue
        head = f"""
theorem loc{p}_{T} : (overModules (order{p} 0) {T}).encard ≤ localBound {p} {T} := by"""
        if meth[0] == "one":
            body = f"""
  refine (Set.encard_le_encard overModules_one).trans ?_
  rw [Set.encard_singleton, localBound{p}_one]
  rfl"""
        elif meth[0] == "sq":
            q = meth[1]
            body = f"""
  refine (encard_overModules_sq (ℓ := {q}) commutator{p} (by norm_num) (coprime{p} {q} (by norm_num)
    (by norm_num)) (by norm_num) (by norm_num) (classList{p}.glue 0 0) hQ{p} (ordB{p} 0)
    (toAddSubgroup_order{p} 0).symm m{p} mul_ordB{p} residueData{p}_{q}).trans ?_
  rw [localBound{p}_{q * q}]
  norm_num"""
        elif meth[0] == "cube":
            q = meth[1]
            body = f"""
  have h := overModules_cube (ℓ := {q}) commutator{p} (by norm_num)
    (coprime{p} {q} (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (classList{p}.glue 0 0) hQ{p}
  rw [show ({q} : ℕ) ^ 3 = {T} by norm_num] at h
  rw [h, Set.encard_empty]
  exact zero_le"""
        elif meth[0] == "odd":
            q, a = meth[1], meth[2]
            body = f"""
  have h := overModules_odd (ℓ := {q}) commutator{p} (by norm_num)
    (coprime{p} {q} (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (classList{p}.glue 0 0)
    hQ{p} {a}
  rw [show ({q} : ℕ) ^ (2 * {a} + 1) = {T} by norm_num] at h
  rw [h, Set.encard_empty]
  exact zero_le"""
        elif meth[0] == "four":
            q = meth[1]
            body = f"""
  have h := encard_overModules_four (ℓ := {q}) commutator{p} (by norm_num)
    (coprime{p} {q} (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (classList{p}.glue 0 0)
    hQ{p} (ordB{p} 0) (toAddSubgroup_order{p} 0).symm m{p} mul_ordB{p} residueData{p}_{q}
    fourData{p}_{q}
  rw [show ({q} : ℕ) ^ 4 = {T} by norm_num] at h
  refine h.trans ?_
  rw [localBound{p}_{T}]
  norm_num"""
        elif meth[0] == "six":
            q = meth[1]
            body = f"""
  have h := encard_overModules_six (ℓ := {q}) commutator{p} (by norm_num)
    (coprime{p} {q} (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (classList{p}.glue 0 0)
    hQ{p} (ordB{p} 0) (toAddSubgroup_order{p} 0).symm m{p} mul_ordB{p} residueData{p}_{q}
    fourData{p}_{q} sixData{p}_{q}
  rw [show ({q} : ℕ) ^ 6 = {T} by norm_num] at h
  refine h.trans ?_
  rw [localBound{p}_{T}]
  norm_num"""
        elif meth[0] == "empty":
            q = meth[1]
            assert q < p
            body = f"""
  rw [overModules_eq_empty (ℓ := {q}) (T := {T}) commutator{p} (by norm_num)
    (coprime{p} {q} (by norm_num) (by norm_num)) (by norm_num) (by norm_num), Set.encard_empty]
  exact zero_le"""
        else:
            A, B = meth[1], meth[2]
            body = f"""
  have h := encard_overModules_mul (O := order{p} 0) (T₁ := {A}) (T₂ := {B}) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show ({A} : ℕ) * {B} = {T} by norm_num] at h
  refine h.trans ((mul_le_mul' loc{p}_{A} loc{p}_{B}).trans ?_)
  rw [← Nat.cast_mul]
  exact_mod_cast (show localBound {p} {A} * localBound {p} {B} ≤ localBound {p} {T} by decide +kernel)"""
        w(head + body + chr(10))
    w(f"""
/-- **The local counts at level {p}, for `T ≤ 8·{p}/π²`.** -/
theorem hloc{p}{hS.replace(chr(10), chr(10) + "   ") if cond else ""} (T : ℕ) (hT : 0 < T)
    (hTM : (T : ℝ) ≤ 8 * ({p} : ℕ) / Real.pi ^ 2) :
    (overModules (order{p} 0) T).encard ≤ localBound {p} T := by
  have hT9 : T < {M + 1} := by
    have hπ : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hπ2 : (9.869600294464 : ℝ) < Real.pi ^ 2 := by nlinarith
    have h : (T : ℝ) < {M + 1} := by
      calc (T : ℝ) ≤ 8 * ({p} : ℕ) / Real.pi ^ 2 := hTM
        _ < {M + 1} := by
          rw [div_lt_iff₀ (by positivity)]
          push_cast
          nlinarith
    exact_mod_cast h
  interval_cases T""")
    for T in range(1, M + 1):
        if method(T)[0] == "open":
            w(f"""
  · exact hS {T} (by decide)""")
        else:
            w(f"""
  · exact loc{p}_{T}""")
    w(f"""

/-- **The listed classes are all the left ideal classes of `O_0`.** -/
theorem classOf_surjective{p}{suffix}{hS} :
    Function.Surjective classList{p}.classOf :=
  classList{p}.classOf_surjective_minkowski (hloc{p}{hSarg})

/-- **Eichler's mass formula and the class number at level {p}{"" if cond else ", unconditionally"}**. -/
theorem complete{p}{suffix if cond else "_unconditional"}{hS} :
    Nat.card (LeftClass (order{p} 0)) = {hcls} ∧
      ∑ᶠ c : LeftClass (order{p} 0), (1 : ℚ) / c.unitCount = (({p} : ℕ) - 1 : ℚ) / 24 :=
  ⟨classList{p}.natCard_leftClass (classOf_surjective{p}{suffix}{hSarg}),
    classList{p}.mass_all (classOf_surjective{p}{suffix}{hSarg})⟩

end TauTrack.MassFormula.Level{p}
""")
    files = {f"Complete{p}": "".join(out)}
    if splits:
        files[f"Data{p}"] = (f"""import TauTrack.MassFormula.LocalCountWit

/-!
# Level {p}: structure constants and planes mod `ℓ ∈ {{{", ".join(map(str, splits))}}}`

Shared by `Wit{p}_ℓ_a.lean` (the residue checks for `u = (a, u1, u2, u3)`, one module per `a`, to
keep each module light) and `Complete{p}.lean`.

Generated by `MassFormula/gen_complete.py {p}`.
-/

namespace TauTrack.MassFormula.Level{p}

""" + mdef + "".join(extra[f"Data{p}"]) + f"""
end TauTrack.MassFormula.Level{p}
""")
        for q in splits:
            for a in range(q):
                files[f"Wit{p}_{q}_{a}"] = (f"""import TauTrack.MassFormula.Data{p}

/-!
# Level {p}: residue checks mod `{q}` at `u = ({a}, u1, u2, u3)`

The finite checks of `ResidueData {q} m{p}` (`Complete{p}.lean`) for `u0 = {a}`, from witness tables
(`GenWit`, `genAt_of_wit` in `LocalCountWit.lean`), split by `u1`.

Generated by `MassFormula/gen_complete.py {p}`.
-/

namespace TauTrack.MassFormula.Level{p}
""" + "".join(extra[f"Wit{p}_{q}_{a}"]) + f"""
end TauTrack.MassFormula.Level{p}
""")
    return files


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        p = int(arg)
        for name, text in lean(p).items():
            (OUT / f"{name}.lean").write_text(text)
            print("wrote", OUT / f"{name}.lean")
