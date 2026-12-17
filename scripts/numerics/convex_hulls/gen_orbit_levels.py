"""Generate Corners/Simplex/Orbits{p}.lean: every Galois orbit of newforms of prime level p.

For a level p of TernarySplit/ (theta tables, w{p}, thetaData{p}) this script takes the orbit
eigenvectors of hecke_orbits.py (psi(y) = sum_k y^k v_k over K = Q[y]/(P)) and writes a Lean module
with, for every orbit of degree d >= 2:

* the integer vectors v_k, the d real roots of P (explicit for d = 2, isolated by sign changes
  for d >= 3), and their injectivity;
* the Brandt eigen-equation B(l) phi = a_l(alpha) phi, phi_j = w_j psi(alpha)_j, at every root,
  for every prime l <= 11, l != p, from integer identities in the basis 1, y, ..., y^{d-1}
  (the multiplication matrix of a_l, and quotients by P checked by linear_combination);
* the orbit theta series at each root, with coefficient 1 equal to 1 and coefficient l equal to
  a_l(alpha);

and, for the level:

* a spanning certificate (integer matrix X, denominator den) for the rational eigenvectors and
  all the v_k; the equilibrium line as the intersection of all hyperplanes, conjugates included;
  the full eigenbasis (Eisenstein plus all cusp eigenvectors) spans R^h;
* when Level{p}.lean (round two) exists: for every listed D, the amplitude polynomial
  <psi(x), e(D)> of every orbit, its vanishing or its non-vanishing at every root (a Bezout
  identity U A + V P = r with r a nonzero integer), the mirror-odd orbits, and the L-function side
  with Gross's formula for the orbit newforms as a named hypothesis.

All identities are asserted here exactly (PARI over Q[y]/(P), Fractions) before they are written.

Usage (from the repository root):
    python scripts/numerics/convex_hulls/gen_orbit_levels.py 67 73
"""

import re
import sys
from fractions import Fraction
from math import lcm, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hecke_orbits as H  # noqa: E402
import gen_simplex_levels as G  # noqa: E402

pari = H.pari
TT = H.ROOT / "tau-track" / "TauTrack"
OUT = TT / "Corners" / "Simplex"


# ---------------------------------------------------------------- polynomials

def pc(f, d):
    """Coefficients c_0..c_{d-1} of a PARI polynomial in y, as Fractions."""
    f = pari(f)
    return [Fraction(str(pari.polcoef(f, k, "y"))) for k in range(d)]


def pdeg(f):
    f = pari(f)
    return -1 if f == 0 else int(pari.poldegree(f, "y"))


def ints(cs):
    assert all(Fraction(c).denominator == 1 for c in cs), cs
    return [int(c) for c in cs]


def fmt_poly(cs, var="x"):
    """Lean expression of sum_k cs[k] var^k (integer coefficients), highest degree first."""
    cs = ints(cs)
    terms = []
    for k in reversed(range(len(cs))):
        c = cs[k]
        if c == 0:
            continue
        mon = "" if k == 0 else (var if k == 1 else f"{var} ^ {k}")
        if mon == "":
            body = str(abs(c))
        elif abs(c) == 1:
            body = mon
        else:
            body = f"{abs(c)} * {mon}"
        terms.append(("-" if c < 0 else "+", body))
    if not terms:
        return "0"
    s = ("-" if terms[0][0] == "-" else "") + terms[0][1]
    for sign, body in terms[1:]:
        s += f" {sign} {body}"
    return s


def poly_of(cs):
    return pari("+".join(f"({int(c)})*y^{k}" for k, c in enumerate(ints(cs))) or "0")


def lvec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def lvecs(vs):
    return "![" + ", ".join(lvec(v) for v in vs) + "]"


def lmat(M):
    return "!![" + "; ".join(", ".join(str(x) for x in row) for row in M) + "]"


def evalF(cs, x):
    return sum(Fraction(c) * x ** k for k, c in enumerate(cs))


def fmt_q(q):
    q = Fraction(q)
    if q.denominator == 1:
        return f"({q.numerator} : ℝ)"
    return f"({q.numerator} / {q.denominator} : ℝ)"


# ---------------------------------------------------------------- level data

def corpus_psis(p):
    txt = (TT / "TernarySplit" / f"Q{p}Eigen.lean").read_text()
    return {int(k): G.parse_vec(v) for k, v in
            re.findall(rf"^def psi{p}_(\d+) : Fin \d+ → ℤ := !\[([^\]]*)\]", txt, re.M)}


def level_file(p):
    """Round two's Level{p}.lean, or this round's Mirror{p}.lean (levels 43 and 53)."""
    for name in (f"Level{p}.lean", f"Mirror{p}.lean"):
        if (OUT / name).exists():
            return OUT / name
    return None


def mirror(p):
    path = level_file(p)
    if path is None:
        return None
    m = re.search(rf"^def mirror{p} : Fin \d+ → Fin \d+ := !\[([^\]]*)\]", path.read_text(), re.M)
    return G.parse_vec(m.group(1)) if m else None


def per_d(p):
    """(tag, D, e, source) for the D with an embedding vector in the corpus or in Mirror{p}.lean."""
    out = []
    for path in (TT / "GrossPrime" / f"Q{p}GrossSmall.lean", TT / "GrossPrime" / f"Q{p}GrossPrimeD.lean",
                 TT / "Corners" / "Twists" / f"Q{p}GrossSmall.lean", OUT / f"Mirror{p}.lean"):
        if not path.exists():
            continue
        for m in re.finditer(rf"^theorem emb{p}_(m\d+|neg_three|neg_four) : emb{p} \((-\d+)\) = !\[([^\]]*)\]",
                             path.read_text(), re.M):
            out.append((m.group(1), int(m.group(2)), G.parse_vec(m.group(3)), path.name))
    return out


def solve_cert(psis, h, i0=0):
    """Integer X (h x K) and den with sum_k X[i][k] psis[k] = den (delta_i - delta_i0)."""
    K = len(psis)
    A = pari.matrix(h, K, [psis[k][j] for j in range(h) for k in range(K)])
    sols = []
    for i in range(h):
        b = pari.matrix(h, 1, [(1 if j == i else 0) - (1 if j == i0 else 0) for j in range(h)])
        s = pari.matinverseimage(A, b)
        assert int(pari.matsize(s)[1]) == 1, (i, "no solution")
        sols.append([Fraction(str(s[k, 0])) for k in range(K)])
    den = lcm(*[x.denominator for row in sols for x in row])
    X = [[int(x * den) for x in row] for row in sols]
    for i in range(h):
        for j in range(h):
            assert sum(X[i][k] * psis[k][j] for k in range(K)) == den * ((j == i) - (j == i0))
    return X, den


def isolate(Pcs):
    """Rational isolating intervals (a_m, b_m) of the real roots of P, increasing, disjoint."""
    d = len(Pcs) - 1
    roots = sorted(float(pari.real(r)) for r in pari.polroots(poly_of(Pcs)))
    assert len(roots) == d
    gaps = [roots[i + 1] - roots[i] for i in range(d - 1)]
    out = []
    den = 1
    while True:
        ok = True
        out = []
        for r in roots:
            a = Fraction(int(r * den) - (1 if r < 0 else 0), den)
            while a >= r:
                a -= Fraction(1, den)
            b = a + Fraction(1, den)
            if evalF(Pcs, a) * evalF(Pcs, b) >= 0:
                ok = False
                break
            out.append((a, b))
        if ok and all(out[i][1] <= out[i + 1][0] for i in range(d - 1)):
            return out
        den *= 2
        assert den < 2 ** 20, gaps


# ---------------------------------------------------------------- the module

SIMP = "orbit_expand"


def gen(p):
    w, h, r, B, orbs = H.level(p, verbose=False)
    psis = corpus_psis(p)
    sigma = mirror(p)
    lf = level_file(p)
    has_level = lf is not None
    data = per_d(p) if has_level else []
    ells = sorted({l for o in orbs for l in o["aps"]})
    assert all(l <= 11 for l in ells)

    rat, irr = [], []
    ri = 0
    for oi, o in enumerate(orbs):
        o["idx"] = oi
        if o["d"] == 1:
            cp = psis[ri]
            v = o["v"][0]
            assert any(all(c * x == y for x, y in zip(v, cp)) for c in (1, -1)), (p, v, cp)
            o["name"] = f"psi{p}_{ri}"
            o["vec"] = cp
            ri += 1
            rat.append(o)
        else:
            o["name"] = f"orbV{p}_{oi}"
            irr.append(o)
    assert irr, p
    for o in orbs:
        o["odd"] = False
        if sigma is not None:
            vs = [o["vec"]] if o["d"] == 1 else o["v"]
            odd = all(v[sigma[j]] == -v[j] for v in vs for j in range(h))
            even = all(v[sigma[j]] == v[j] for v in vs for j in range(h))
            assert odd == (o["AL"] == 1) and even == (o["AL"] == -1), (p, o["P"])
            o["odd"] = odd

    L = []
    A = L.append
    A("/-\nCopyright (c) 2026 The TauTrack contributors. All rights reserved.\n"
      "Released under Apache 2.0 license as described in the file LICENSE.\n-/")
    A("import TauTrack.Corners.Simplex.Orbit")
    if has_level:
        A(f"import TauTrack.Corners.Simplex.{lf.stem}")
    else:
        A(f"import TauTrack.TernarySplit.Q{p}Eigen")
    A("")

    # ------------------------------------------------------------ header
    A("/-!")
    A(f"# Level {p}: the Galois orbits of newforms, their Brandt eigenvectors, and the equilibrium line")
    A("")
    dims = [o["d"] for o in orbs]
    A(f"At level `{p}` there are `{h}` classes, `w = {G.vec_str(w)}`, and the newforms of weight `2` fall")
    A(f"into Galois orbits of dimensions `{dims}` (PARI's `mfeigenbasis`, `mffields`):")
    A("")
    for o in orbs:
        eps = -o["AL"]
        if o["d"] == 1:
            A(f"* the rational newform, `w_{p} = {o['AL']:+d}`, root number `{eps:+d}`: corpus eigenvector "
              f"`{o['name']} = {G.vec_str(o['vec'])}`;")
        else:
            P = o["P"].replace("y", "y")
            A(f"* the orbit with Hecke field `ℚ[y]/({P})`, `w_{p} = {o['AL']:+d}`, root number `{eps:+d}`:")
            A(f"  `ψ(y) = " + " + ".join(("" if k == 0 else ("y " if k == 1 else f"y^{k} ")) + f"v_{k}"
                                         for k in range(o["d"])) + "` with")
            for k in range(o["d"]):
                A(f"  `v_{k} = {G.vec_str(o['v'][k])}`" + (("." if o is orbs[-1] else ";") if k == o["d"] - 1 else ","))
    A("")
    A("Each newform of an orbit is a real root `α` of its Hecke polynomial, and its Brandt eigenvector is")
    A("`ψ(α)`. Pairing with an embedding vector `e`, `⟨ψ(α), e⟩ = Σ_k α^k ⟨v_k, e⟩`.")
    A("")
    for o in irr:
        n = o["name"]
        A(f"* `{n}`, `orbRoots{p}_{o['idx']}`: the orbit `{o['P']}` and its {o['d']} real roots;")
        A(f"  `orbEigen{p}_{o['idx']}_<ℓ>`: **`B(ℓ) φ = a_ℓ(α) φ`**, `φ_j = w_j ψ(α)_j`, at every root, for")
        A(f"  `ℓ ∈ {ells}`; `orbForm{p}_{o['idx']}`: the theta series of `ψ(α)`, a nonzero cusp form on `Γ₀({p})`")
        A(f"  with coefficient `1` equal to `1` and coefficient `ℓ` equal to `a_ℓ(α)` for these `ℓ`.")
    A(f"* `mem_eisLine_iff_amps_{p}`: the rational eigenvectors and all the `v_k` span the degree-zero")
    A(f"  space (`orbCert{p}`), so **`e` lies on the equilibrium line iff every amplitude `⟨v_k, e⟩`")
    A(f"  vanishes**; `mem_eisLine_iff_orbits_{p}`: **iff `⟨ψ_g, e⟩ = 0` for every newform `g`, Galois")
    A(f"  conjugates included** (the Vandermonde determinant of the roots); `orbTrace{p}_<o>`: for an")
    A(f"  orbit, the conjugate hyperplanes all contain `e` iff the trace form `Σ_α ⟨ψ(α), e⟩²` vanishes.")
    A(f"* `eisLine_eq_iInf_{p}`: over `ℝ`, the equilibrium line is the intersection of the {h - 1}")
    A(f"  hyperplanes `ψ_g^⊥`; `span_eigBasis{p}`: **the Eisenstein vector and the {h - 1} cusp")
    A(f"  eigenvectors span `ℝ^{h}`**.")
    if sigma is not None:
        odd = [o for o in orbs if o["odd"]]
        if odd:
            A(f"* `orbOdd{p}_<o>`: under the mirror `σ = mirror{p}` the orbits with `w_{p} = +1` are odd, so their")
            A(f"  hyperplanes contain every `σ`-invariant `e`; `mem_eisLine_iff_of_mirror_{p}`: for such `e` the")
            A(f"  equilibrium line is cut out by the orbits with `w_{p} = −1` alone.")
    if has_level and len(rat) == 1:
        A(f"* `mem_eisLine_iff_L_{p}`: with Gross's Proposition 6.4 for `c_D` (`GrossPrime.GrossProp64`) and")
        A(f"  Gross's formula for every orbit newform as a named hypothesis (`Simplex.GrossFormulaReal`):")
        A(f"  **`e(D)` lies on the equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g`")
        A(f"  of level {p}**.")
    if has_level and sigma is not None and any(o["odd"] for o in orbs):
        A(f"* `mem_eisLine_iff_L_of_mirror_{p}`: for a mirror-invariant `e(D)`, **`e(D)` lies on the")
        A(f"  equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g` with `w_{p} = −1`**")
        A(f"  (Gross's formula for these newforms as named hypotheses).")
    if has_level:
        A(f"* `orbHyper{p}_<D>`: for every `D` of the corpus's lists, which hyperplanes contain `e(D)`")
        A(f"  (`⟨ψ_f, e⟩` for the rational newforms, the amplitudes `(⟨v_k, e⟩)_k` for the orbits):")
    # filled after per-D computations (placeholder index)
    hdr_pos = len(L)
    A("")
    A("Classical links (recalled): M. Eichler (1955); B. Gross, *Heights and the special values of")
    A("L-series* (1987), Prop. 11.2 and Cor. 11.6; G. Shimura (1977) for the Galois action on central")
    A("values. No novelty is claimed.")
    A("")
    A("Generated by `scripts/numerics/convex_hulls/gen_orbit_levels.py` from the orbit eigenvectors of")
    A("`scripts/numerics/convex_hulls/hecke_orbits.py`.")
    A("-/")
    A("")
    A("open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti")
    A("open scoped MatrixGroups")
    A("")
    A(f"namespace TauTrack.Corners.Simplex.Q{p}")
    A("")
    if has_level:
        lv = lf.read_text()
        body = lv[lv.index(f"namespace TauTrack.Corners.Simplex.Q{p}"):]
        for line in body.splitlines()[1:]:
            if line.startswith("open "):
                A(line)
            elif line.strip() and not line.startswith("open"):
                break
    else:
        A("open TauTrack.Corners.Trace TauTrack.Corners.Simplex TauTrack.GrossPrime")
        A(f"open TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q{p}")
        A("open TauTrack.GrossZagier.RankinSelbergOne")
        A("open TauTrack.S75.TwistFricke (chiD)")
    A("open Matrix")
    A("")
    if not has_level:
        A(f"theorem w{p}_pos' : ∀ i, 0 < w{p} i := by decide")
        A("")

    # ------------------------------------------------------------ Brandt rows
    A("/-! ### The Brandt matrices as integer rows -/")
    A("")
    A(f"/-- `r_ij(2) = 2 w_j δ_ij`: **`B(1)` is the identity**. -/")
    A(f"theorem bQ{p}_one : thetaData{p}.bQ 1 = 1 :=")
    A(f"  bQ_one_of_rows thetaData{p} fun i j ↦ by")
    A(f"    rw [show thetaData{p}.L = latAll{p} from rfl, show thetaData{p}.w = w{p} from rfl,")
    A(f"      rep_latAll{p} i j (by norm_num)]")
    A(f"    revert i j")
    A(f"    decide")
    A("")
    for l in ells:
        R = [[r(i, j, l) for j in range(h)] for i in range(h)]
        A(f"/-- The representation numbers `r_ij({2 * l})` (`B({l})_ij = r_ij({2 * l})/(2 w_j)`). -/")
        A(f"def rMat{p}_{l} : Fin {h} → Fin {h} → ℤ := {lvecs(R)}")
        A("")
        A(f"theorem rMat{p}_{l}_spec (i j : Fin {h}) : (r2 (thetaData{p}.L i j) {l} : ℤ) = rMat{p}_{l} i j := by")
        A(f"  rw [show thetaData{p}.L = latAll{p} from rfl, rep_latAll{p} i j (by norm_num)]")
        A(f"  revert i j")
        A(f"  decide")
        A("")

    # ------------------------------------------------------------ orbits
    for o in irr:
        oi, d, n = o["idx"], o["d"], o["name"]
        Pp = pari(o["P"])
        Pcs = ints(pc(Pp, d + 1))
        Pstr = fmt_poly(Pcs)
        o["Pstr"] = Pstr
        A(f"/-! ### The orbit `{o['P']}` (`w_{p} = {o['AL']:+d}`, root number `{-o['AL']:+d}`) -/")
        A("")
        A(f"/-- **The Brandt eigenvector of the orbit** in the basis `1, y, …`: `ψ(y) = Σ_k y^k v_k`. -/")
        A(f"def {n} : Fin {d} → Fin {h} → ℤ := {lvecs(o['v'])}")
        A("")
        A(f"theorem {n}_deg : ∀ k, ∑ j, {n} k j = 0 := by decide")
        A("")
        R_ = f"orbRoots{p}_{oi}"
        if d == 2:
            b, e = Pcs[1], Pcs[0]
            c, Dl = -b, b * b - 4 * e
            assert Dl > 0 and isqrt(Dl) ** 2 != Dl
            A(f"/-- **The two newforms of the orbit**: the real roots `({c} ± √{Dl})/2` of `{o['P']}`. -/")
            A(f"noncomputable def {R_} : Fin 2 → ℝ := quadRoots ({c}) {Dl}")
            A("")
            A(f"theorem {R_}_eq (m : Fin 2) : {Pstr.replace('x', f'{R_} m')} = 0 := by")
            A(f"  have h := quadRoots_eq_int ({c}) {Dl} ({e}) (by norm_num) m")
            A(f"  simp only [{R_}]")
            A(f"  push_cast at h")
            A(f"  linear_combination h")
            A("")
            A(f"theorem {R_}_injective : Function.Injective {R_} := quadRoots_injective ({c}) (by norm_num)")
            A("")
            A(f"theorem irrational_{R_} (m : Fin 2) : Irrational ({R_} m) :=")
            A(f"  irrational_quadRoots ({c}) (by norm_num) m")
            A("")
        else:
            iv = isolate(Pcs)
            o["iv"] = iv
            A(f"/-- The Hecke polynomial `{o['P']}` of the orbit. -/")
            A(f"noncomputable def orbPoly{p}_{oi} : ℝ → ℝ := fun x ↦ {Pstr}")
            A("")
            A(f"theorem orbPoly{p}_{oi}_cont : Continuous orbPoly{p}_{oi} := by")
            A(f"  unfold orbPoly{p}_{oi}")
            A(f"  fun_prop")
            A("")
            roots = []
            for (a, bb) in iv:
                roots.append(f"isolatedRoot (a := {fmt_q(a)}) (b := {fmt_q(bb)}) orbPoly{p}_{oi}_cont (by norm_num)\n"
                             f"      (by norm_num [orbPoly{p}_{oi}])")
            A(f"/-- **The {d} newforms of the orbit**: the real roots of `{o['P']}`, isolated by sign changes"
              f" in " + ", ".join(f"`({a}, {bb})`" for a, bb in iv) + ". -/")
            A(f"noncomputable def {R_} : Fin {d} → ℝ :=")
            A("  ![" + ",\n    ".join(roots) + "]")
            A("")
            A(f"theorem {R_}_eq (m : Fin {d}) : {Pstr.replace('x', f'{R_} m')} = 0 := by")
            A(f"  fin_cases m")
            for (a, bb) in iv:
                A(f"  · exact isolatedRoot_eq (a := {fmt_q(a)}) (b := {fmt_q(bb)}) orbPoly{p}_{oi}_cont (by norm_num)\n"
                  f"      (by norm_num [orbPoly{p}_{oi}])")
            A("")
            A(f"theorem {R_}_mem (m : Fin {d}) : {R_} m ∈ Set.Ioo ({lvec([fmt_q(a) for a, _ in iv])} m)"
              f" ({lvec([fmt_q(bb) for _, bb in iv])} m) := by")
            A(f"  fin_cases m")
            for (a, bb) in iv:
                A(f"  · exact isolatedRoot_mem (a := {fmt_q(a)}) (b := {fmt_q(bb)}) orbPoly{p}_{oi}_cont (by norm_num)\n"
                  f"      (by norm_num [orbPoly{p}_{oi}])")
            A("")
            A(f"theorem {R_}_injective : Function.Injective {R_} :=")
            A(f"  injective_of_isolating {R_} _ _ {R_}_mem (by intro m; fin_cases m <;> norm_num)")
            A("")
        # a_l, multiplication matrices, coords, eigen
        for l in ells:
            a = pari(o["aps"][l])
            acs = ints(pc(a, d))
            M = [[0] * d for _ in range(d)]
            Q = []
            for k in range(d):
                red = pari.lift(pari.Mod(a * pari("y") ** k, Pp))
                col = ints(pc(red, d))
                for t in range(d):
                    M[t][k] = col[t]
                num = a * pari("y") ** k - red
                q, rem = pari.divrem(num, Pp, "y")
                assert rem == 0
                Q.append(fmt_poly(ints(pc(q, max(pdeg(q) + 1, 1)))))
            # integer identities
            for i in range(h):
                for t in range(d):
                    lhs = sum(r(i, j, l) * o["v"][t][j] for j in range(h))
                    rhs = 2 * w[i] * sum(M[t][k] * o["v"][k][i] for k in range(d))
                    assert lhs == rhs, (p, oi, l, i, t)
            astr = fmt_poly(acs)
            A(f"/-- `a_{l} = {astr.replace('x', 'y')}` on the orbit. -/")
            if all(c == 0 for c in acs[1:]):
                A(f"def orbA{p}_{oi}_{l} : ℝ → ℝ := fun _ ↦ {astr}")
            else:
                A(f"def orbA{p}_{oi}_{l} : ℝ → ℝ := fun x ↦ {astr}")
            A("")
            A(f"/-- Multiplication by `a_{l}` in the basis `1, y, …` modulo `{o['P']}`. -/")
            A(f"def orbM{p}_{oi}_{l} : Fin {d} → Fin {d} → ℤ := {lvecs(M)}")
            A("")
            A(f"theorem orbM{p}_{oi}_{l}_spec (x : ℝ) (hx : {Pstr} = 0) (k : Fin {d}) :")
            A(f"    orbA{p}_{oi}_{l} x * x ^ (k : ℕ) = ∑ t, (orbM{p}_{oi}_{l} t k : ℝ) * x ^ (t : ℕ) := by")
            A(f"  unfold orbA{p}_{oi}_{l} orbM{p}_{oi}_{l}")
            A(f"  fin_cases k")
            for k in range(d):
                A(f"  · {SIMP}")
                A(f"    linear_combination ({Q[k]}) * hx")
            A("")
            A(f"theorem orbCoord{p}_{oi}_{l} : ∀ i t, ∑ j, rMat{p}_{l} i j * {n} t j =")
            A(f"    2 * (w{p} i : ℤ) * ∑ k, orbM{p}_{oi}_{l} t k * {n} k i := by")
            A(f"  decide")
            A("")
            A(f"/-- **`B({l}) φ = a_{l}(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/")
            A(f"theorem orbEigen{p}_{oi}_{l} (m : Fin {d}) (i : Fin {h}) :")
            A(f"    ∑ j, ((thetaData{p}.bQ {l} i j : ℚ) : ℝ) * (thetaData{p}.w j * psiAt {n} ({R_} m) j) =")
            A(f"      orbA{p}_{oi}_{l} ({R_} m) * (thetaData{p}.w i * psiAt {n} ({R_} m) i) :=")
            A(f"  bQ_mulVec_eq_of_rows thetaData{p} {l} rMat{p}_{l} rMat{p}_{l}_spec _ _")
            A(f"    (rows_of_coords rMat{p}_{l} w{p} {n} orbM{p}_{oi}_{l} _ _")
            A(f"      (orbM{p}_{oi}_{l}_spec _ ({R_}_eq m)) orbCoord{p}_{oi}_{l}) i")
            A("")
        # the orbit form
        a0 = o["a0"]
        c0 = o["v"][0][a0]
        assert c0 != 0 and all(o["v"][k][a0] == 0 for k in range(1, d))
        A(f"theorem {n}_a0 (x : ℝ) : psiAt {n} x {a0} = {c0} := by")
        A(f"  unfold {n}")
        A(f"  {SIMP}")
        A(f"  ring")
        A("")
        A(f"theorem {n}_a0_ne (x : ℝ) : psiAt {n} x {a0} ≠ 0 := by")
        A(f"  rw [{n}_a0]")
        A(f"  norm_num")
        A("")
        A(f"theorem orbPsi{p}_{oi}_ne_zero (m : Fin {d}) : psiAt {n} ({R_} m) ≠ 0 :=")
        A(f"  psiAt_ne_zero _ _ ({n}_a0_ne _)")
        A("")
        A(f"/-- **The newforms of the orbit**: the normalised theta series of `ψ(α)` at each root. -/")
        A(f"noncomputable def orbForm{p}_{oi} (m : Fin {d}) : CuspForm ((Gamma0 {p}).map (mapGL ℝ)) 2 :=")
        A(f"  orbitForm thetaData{p} (by norm_num) {n} {n}_deg {a0} ({R_} m)")
        A("")
        A(f"theorem orbForm{p}_{oi}_ne_zero (m : Fin {d}) : orbForm{p}_{oi} m ≠ 0 :=")
        A(f"  orbitForm_ne_zero thetaData{p} _ {n} {n}_deg {a0} bQ{p}_one _ ({n}_a0_ne _)")
        A("")
        A(f"theorem coeff_one_orbForm{p}_{oi} (m : Fin {d}) : (qExpansion 1 (orbForm{p}_{oi} m)).coeff 1 = 1 :=")
        A(f"  coeff_one_orbitForm thetaData{p} _ {n} {n}_deg {a0} bQ{p}_one _ ({n}_a0_ne _)")
        A("")
        for l in ells:
            A(f"/-- The coefficient `a_{l}` of the orbit newform at `α` is `a_{l}(α)`. -/")
            A(f"theorem coeff_{l}_orbForm{p}_{oi} (m : Fin {d}) :")
            A(f"    (qExpansion 1 (orbForm{p}_{oi} m)).coeff {l} = (orbA{p}_{oi}_{l} ({R_} m) : ℂ) :=")
            A(f"  coeff_orbitForm_of_eigen thetaData{p} _ {n} {n}_deg {a0} {l} _ _ ({n}_a0_ne _)")
            A(f"    (orbEigen{p}_{oi}_{l} m {a0})")
            A("")
        # trace / one root
        A(f"/-- **The trace form of the orbit**: `Σ_α ⟨ψ(α), e⟩² = 0` iff every conjugate amplitude vanishes. -/")
        A(f"theorem orbTrace{p}_{oi} (e : Fin {h} → ℕ) :")
        A(f"    ∑ m, (psiAt {n} ({R_} m) ⬝ᵥ (fun j ↦ (e j : ℝ))) ^ 2 = 0 ↔")
        A(f"      ∀ m, psiAt {n} ({R_} m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by")
        A(f"  rw [sum_sq_psiAt_natCast_eq_zero_iff _ {R_}_injective,")
        A(f"    forall_psiAt_natCast_eq_zero_iff _ {R_}_injective]")
        A("")
        if d == 2:
            A(f"/-- **Galois conjugation**: one newform of the orbit has `e` on its hyperplane iff both do. -/")
            A(f"theorem orbOne{p}_{oi} (e : Fin {h} → ℕ) (m₀ : Fin 2) :")
            A(f"    psiAt {n} ({R_} m₀) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 ↔")
            A(f"      ∀ m, psiAt {n} ({R_} m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by")
            A(f"  rw [psiAt_natCast_eq_zero_iff_of_irrational _ (irrational_{R_} m₀),")
            A(f"    forall_psiAt_natCast_eq_zero_iff _ {R_}_injective]")
            A("")
        if o["odd"]:
            A(f"/-- The orbit is odd under the mirror `σ = mirror{p}` (`w_{p} = +1`). -/")
            A(f"theorem {n}_odd : ∀ k j, {n} k (mirror{p} j) = -{n} k j := by decide")
            A("")
            A(f"/-- **An odd orbit contains every mirror-invariant `e`** in all its hyperplanes. -/")
            A(f"theorem orbOdd{p}_{oi} (e : Fin {h} → ℕ) (he : e ∘ mirror{p} = e) (m : Fin {d}) :")
            A(f"    psiAt {n} ({R_} m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 :=")
            A(f"  psiAt_natCast_eq_zero_of_odd {n} mirror{p}_involutive {n}_odd e he _")
            A("")

    # ------------------------------------------------------------ spanning
    span_vecs, span_names = [], []
    for o in orbs:
        if o["d"] == 1:
            span_vecs.append(o["vec"])
            span_names.append(o["name"])
        else:
            for k in range(o["d"]):
                span_vecs.append(o["v"][k])
                span_names.append(f"{o['name']} {k}")
    K = len(span_vecs)
    assert K == h - 1
    X, den = solve_cert(span_vecs, h)
    A("/-! ### The equilibrium line and the eigenbasis -/")
    A("")
    A(f"/-- The rational eigenvectors and the orbit vectors `v_k`. -/")
    A(f"def orbInt{p} : Fin {K} → Fin {h} → ℤ := ![" + ", ".join(span_names) + "]")
    A("")
    A(f"theorem orbInt{p}_deg : ∀ k, ∑ j, orbInt{p} k j = 0 := by decide")
    A("")
    A(f"/-- The spanning certificate: `Σ_k X_ik orbInt_k = {den} (δ_i − δ_0)`. -/")
    A(f"def orbX{p} : Fin {h} → Fin {K} → ℤ := {lvecs(X)}")
    A("")
    A(f"theorem orbCert{p} : ∀ i j, ∑ k, orbX{p} i k * orbInt{p} k j =")
    A(f"    {den} * ((if j = i then 1 else 0) - if j = 0 then 1 else 0) := by")
    A(f"  decide")
    A("")
    A(f"/-- **The equilibrium line from the amplitudes**: `e` is constant iff `⟨u, e⟩ = 0` for every")
    A(f"rational eigenvector and every orbit vector `v_k`. -/")
    A(f"theorem mem_eisLine_iff_amps_{p} (e : Fin {h} → ℕ) :")
    A(f"    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin {h} → ℚ)) ↔")
    A(f"      ∀ k, ∑ j, orbInt{p} k j * (e j : ℤ) = 0 := by")
    A(f"  rw [mem_eisLine_iff_of_span (fun k j ↦ (orbInt{p} k j : ℚ))")
    A(f"    (fun k ↦ intCast_mem_degZero (orbInt{p}_deg k))")
    A(f"    (degZero_le_span_of_cert orbInt{p} 0 orbX{p} {den} (by norm_num) orbCert{p})]")
    A(f"  exact forall_congr' fun k ↦ natCast_dotProduct_eq_zero_iff (orbInt{p} k) e")
    A("")
    # orbits statement
    conds, pos = [], 0
    intro_parts, back_parts = [], []
    for o in orbs:
        if o["d"] == 1:
            conds.append(f"∑ j, {o['name']} j * (e j : ℤ) = 0")
            intro_parts.append(f"h {pos}")
            back_parts.append(([pos], None))
            pos += 1
        else:
            conds.append(f"(∀ m, psiAt {o['name']} (orbRoots{p}_{o['idx']} m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0)")
            idxs = list(range(pos, pos + o["d"]))
            intro_parts.append("fun k ↦ by fin_cases k; exacts [" + ", ".join(f"h {i}" for i in idxs) + "]")
            back_parts.append((idxs, o["d"]))
            pos += o["d"]
    A(f"/-- **The equilibrium line is cut out by every newform of level {p}, Galois conjugates included**:")
    A(f"`e` is constant iff `⟨ψ_g, e⟩ = 0` for every newform `g`. -/")
    A(f"theorem mem_eisLine_iff_orbits_{p} (e : Fin {h} → ℕ) :")
    A(f"    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin {h} → ℚ)) ↔")
    A("      " + " ∧\n      ".join(conds) + " := by")
    rws = ",\n    ".join(f"forall_psiAt_natCast_eq_zero_iff _ orbRoots{p}_{o['idx']}_injective" for o in irr)
    A(f"  rw [mem_eisLine_iff_amps_{p},\n    {rws}]")
    A(f"  constructor")
    A(f"  · intro h")
    A(f"    exact ⟨" + ",\n      ".join(f"({x})" if "fun" in x else x for x in intro_parts) + "⟩")
    names = [f"h{i}" for i in range(len(orbs))]
    A(f"  · rintro ⟨" + ", ".join(names) + "⟩ k")
    A(f"    fin_cases k")
    ex = []
    for (idxs, dd), nm in zip(back_parts, names):
        if dd is None:
            ex.append(nm)
        else:
            ex += [f"{nm} {m}" for m in range(dd)]
    A(f"    exacts [" + ", ".join(ex) + "]")
    A("")
    # real cusp basis
    cb = []
    for o in orbs:
        if o["d"] == 1:
            cb.append(f"fun j ↦ ({o['name']} j : ℝ)")
        else:
            cb += [f"psiAt {o['name']} (orbRoots{p}_{o['idx']} {m})" for m in range(o["d"])]
    A(f"/-- **The {h - 1} cusp eigenvectors over `ℝ`**: the rational ones and `ψ(α)` at every root of every orbit. -/")
    A(f"noncomputable def cuspBasis{p} : Fin {K} → Fin {h} → ℝ :=")
    A("  ![" + ",\n    ".join(cb) + "]")
    A("")
    A(f"theorem cuspBasis{p}_deg : ∀ k, cuspBasis{p} k ∈ (degZero : Submodule ℝ (Fin {h} → ℝ)) := by")
    A(f"  intro k")
    A(f"  rw [mem_degZero]")
    A(f"  fin_cases k")
    for o in orbs:
        if o["d"] == 1:
            A(f"  · exact (show ∑ j, ({o['name']} j : ℝ) = 0 by exact_mod_cast (by decide : ∑ j, {o['name']} j = 0))")
        else:
            for m in range(o["d"]):
                A(f"  · exact sum_psiAt {o['name']} {o['name']}_deg (orbRoots{p}_{o['idx']} {m})")
    A("")
    for o in irr:
        s0 = [i for i, nm in enumerate(span_names) if nm.startswith(o["name"] + " ")][0]
        A(f"theorem orbRange{p}_{o['idx']} : Set.range (fun m ↦ psiAt {o['name']} (orbRoots{p}_{o['idx']} m)) ⊆")
        A(f"    Set.range cuspBasis{p} := by")
        A(f"  rintro _ ⟨m, rfl⟩")
        A(f"  fin_cases m")
        A(f"  exacts [" + ", ".join(f"⟨{s0 + m}, rfl⟩" for m in range(o["d"])) + "]")
        A("")
    A(f"theorem degZero_le_span_cuspBasis{p} :")
    A(f"    (degZero : Submodule ℝ (Fin {h} → ℝ)) ≤ Submodule.span ℝ (Set.range cuspBasis{p}) := by")
    A(f"  refine degZero_le_span_of_cert_of_mem cuspBasis{p} orbInt{p} 0 orbX{p} {den} (by norm_num)")
    A(f"    orbCert{p} fun k ↦ ?_")
    A(f"  fin_cases k")
    pos = 0
    for o in orbs:
        if o["d"] == 1:
            A(f"  · exact Submodule.subset_span ⟨{pos}, rfl⟩")
            pos += 1
        else:
            for k in range(o["d"]):
                A(f"  · exact Submodule.span_mono (orbRange{p}_{o['idx']})")
                A(f"      (mem_span_psiAt {o['name']} orbRoots{p}_{o['idx']}_injective {k})")
            pos += o["d"]
    A("")
    A(f"/-- **The equilibrium line is the intersection of the {h - 1} hyperplanes `ψ_g^⊥`**, `g` running")
    A(f"over all newforms of level {p}, Galois conjugates included. -/")
    A(f"theorem eisLine_eq_iInf_{p} :")
    A(f"    (eisLine : Submodule ℝ (Fin {h} → ℝ)) = ⨅ k, hyperplane (cuspBasis{p} k) :=")
    A(f"  eisLine_eq_iInf_hyperplane cuspBasis{p} cuspBasis{p}_deg degZero_le_span_cuspBasis{p}")
    A("")
    A(f"/-- **The full eigenbasis**: the Eisenstein vector `ψ_E = 1/w` (`φ_E = 1`, row sums")
    A(f"`ThetaBrandtData.rowSum`) and the {h - 1} cusp eigenvectors. -/")
    A(f"noncomputable def eigBasis{p} : Fin {h} → Fin {h} → ℝ := Fin.cons (fun j ↦ ((w{p} j : ℝ))⁻¹) cuspBasis{p}")
    A("")
    A(f"/-- **The eigenvectors span `ℝ^{h}`.** -/")
    A(f"theorem span_eigBasis{p} : Submodule.span ℝ (Set.range eigBasis{p}) = ⊤ := by")
    A(f"  refine eq_top_of_degZero_le (degZero_le_span_cuspBasis{p}.trans (Submodule.span_mono ?_))")
    A(f"    (Submodule.subset_span ⟨0, rfl⟩) ?_")
    A(f"  · rintro _ ⟨k, rfl⟩")
    A(f"    exact ⟨k.succ, rfl⟩")
    A(f"  · refine (Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty).ne'")
    A(f"    exact inv_pos.mpr (by exact_mod_cast w{p}_pos' j)")
    A("")
    odd = [o for o in orbs if o["odd"]]
    if odd:
        even_irr = [o for o in irr if not o["odd"]]
        conds2 = []
        for o in orbs:
            if o["odd"]:
                continue
            if o["d"] == 1:
                conds2.append(f"∑ j, {o['name']} j * (e j : ℤ) = 0")
            else:
                conds2.append(f"(∀ m, psiAt {o['name']} (orbRoots{p}_{o['idx']} m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0)")
        A(f"/-- **For a mirror-invariant `e`, the orbits with `w_{p} = −1` cut out the equilibrium line.** -/")
        A(f"theorem mem_eisLine_iff_of_mirror_{p} (e : Fin {h} → ℕ) (he : e ∘ mirror{p} = e) :")
        A(f"    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin {h} → ℚ)) ↔")
        A("      " + " ∧\n      ".join(conds2) + " := by")
        A(f"  rw [mem_eisLine_iff_orbits_{p}]")
        # build iff by tauto-like structure
        A(f"  have hodd : " + " ∧ ".join(
            (f"(∑ j, {o['name']} j * (e j : ℤ) = 0)" if o["d"] == 1 else
             f"(∀ m, psiAt {o['name']} (orbRoots{p}_{o['idx']} m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0)")
            for o in odd) + " :=")
        parts = []
        for o in odd:
            if o["d"] == 1:
                parts.append(f"sum_mul_eq_zero_of_odd mirror{p}_involutive _ (by decide) e he")
            else:
                parts.append(f"orbOdd{p}_{o['idx']} e he")
        A(f"    ⟨" + ", ".join(parts) + "⟩" if len(parts) > 1 else f"    {parts[0]}")
        A(f"  tauto")
        A("")

    # ------------------------------------------------------------ per D
    hdr_lines = []
    if has_level:
        A("/-! ### The Gross points of the corpus's lists -/")
        A("")
        ne_src = {}
        for tag, D, e, _ in data:
            fund, chi, prop = G.fund_chi_prop(p, tag)
            row = []
            hyp = []
            for o in orbs:
                if o["d"] == 1:
                    s = sum(a * b for a, b in zip(o["vec"], e))
                    row.append(("rat", o, s))
                    hyp.append(f"∑ j, {o['name']} j * (emb{p} ({D}) j : ℤ) {'=' if s == 0 else '≠'} 0")
                    continue
                oi, d, n = o["idx"], o["d"], o["name"]
                amps = [sum(o["v"][k][j] * e[j] for j in range(h)) for k in range(d)]
                Astr = fmt_poly(amps)
                A(f"/-- `⟨ψ(x), e({D})⟩ = {Astr}` on the orbit `{o['P']}`. -/")
                A(f"theorem orbAmp{p}_{oi}_{tag} (x : ℝ) :")
                A(f"    psiAt {n} x ⬝ᵥ (fun j ↦ (emb{p} ({D}) j : ℝ)) = {Astr} := by")
                A(f"  rw [emb{p}_{tag}]")
                A(f"  unfold {n}")
                A(f"  {SIMP}")
                A(f"  ring")
                A("")
                R_ = f"orbRoots{p}_{oi}"
                if all(a == 0 for a in amps):
                    A(f"/-- `⟨ψ(α), e({D})⟩ = 0` at every root of `{o['P']}`. -/")
                    A(f"theorem orbOn{p}_{oi}_{tag} (m : Fin {d}) :")
                    A(f"    psiAt {n} ({R_} m) ⬝ᵥ (fun j ↦ (emb{p} ({D}) j : ℝ)) = 0 :=")
                    A(f"  orbAmp{p}_{oi}_{tag} _")
                    A("")
                    row.append(("on", o, amps))
                    hyp.append(f"(∀ m, psiAt {n} ({R_} m) ⬝ᵥ (fun j ↦ (emb{p} ({D}) j : ℝ)) = 0)")
                else:
                    Pp = pari(o["P"])
                    Ap = poly_of(amps)
                    u, v, g = pari.gcdext(Ap, Pp)
                    g = Fraction(str(g))
                    assert pdeg(g) <= 0 and g != 0
                    du = max(pdeg(u) + 1, 1)
                    dv = max(pdeg(v) + 1, 1)
                    uc, vc = pc(u, du), pc(v, dv)
                    sc = lcm(*[c.denominator for c in uc + vc + [g]])
                    uc = [c * sc for c in uc]
                    vc = [c * sc for c in vc]
                    rr = g * sc
                    assert rr.denominator == 1
                    # exact check of the Bezout identity
                    chk = poly_of(uc) * Ap + poly_of(vc) * Pp - int(rr)
                    assert chk == 0
                    A(f"/-- `⟨ψ(α), e({D})⟩ ≠ 0` at every root: `U A + V P = {int(rr)}` with `A = {Astr}`. -/")
                    A(f"theorem orbOff{p}_{oi}_{tag} (m : Fin {d}) :")
                    A(f"    psiAt {n} ({R_} m) ⬝ᵥ (fun j ↦ (emb{p} ({D}) j : ℝ)) ≠ 0 := by")
                    A(f"  rw [orbAmp{p}_{oi}_{tag}]")
                    A(f"  intro h")
                    terms = []
                    us, vs = fmt_poly(uc).replace('x', f'{R_} m'), fmt_poly(vc).replace('x', f'{R_} m')
                    if us != "0":
                        terms.append("h" if us == "1" else f"({us}) * h")
                    if vs != "0":
                        terms.append(f"{R_}_eq m" if vs == "1" else f"({vs}) * {R_}_eq m")
                    A(f"  have : ({int(rr)} : ℝ) = 0 := by")
                    A(f"    linear_combination " + " +\n      ".join(terms))
                    A(f"  norm_num at this")
                    A("")
                    row.append(("off", o, amps))
                    hyp.append(f"(∀ m, psiAt {n} ({R_} m) ⬝ᵥ (fun j ↦ (emb{p} ({D}) j : ℝ)) ≠ 0)")
                    ne_src.setdefault(oi, (tag, D))
            A(f"/-- **`D = {D}`**: `e = {G.vec_str(e)}`; the hyperplanes containing `e(D)`. -/")
            A(f"theorem orbHyper{p}_{tag} :")
            A("    " + " ∧\n    ".join(hyp) + " :=")
            prf = []
            for kind, o, val in row:
                if kind == "rat":
                    prf.append(f"by rw [emb{p}_{tag}]; decide")
                elif kind == "on":
                    prf.append(f"orbOn{p}_{o['idx']}_{tag}")
                else:
                    prf.append(f"orbOff{p}_{o['idx']}_{tag}")
            A("  ⟨" + ",\n    ".join(f"({x})" if x.startswith("by") else x for x in prf) + "⟩" if len(prf) > 1
              else "  " + prf[0])
            A("")
            desc = []
            for kind, o, val in row:
                if kind == "rat":
                    desc.append(f"`⟨{o['name']}, e⟩ = {val}`")
                else:
                    desc.append(f"`{o['P']}`: `({', '.join(str(a) for a in val)})`" +
                                (" (on)" if kind == "on" else " (off)"))
            hdr_lines.append(f"  `D = {D}`: `e = {G.vec_str(e)}`; " + ", ".join(desc) + ";")

        # L-function side
        if len(rat) == 1:
            f0 = rat[0]
            A("/-! ### The L-function side -/")
            A("")
            Lconds = [f"ModularForm.L two_pos cusp{p} 1 * ModularForm.L two_pos (twistChiD {p} hD_fund cusp{p}) 1 = 0"]
            hyps = []
            for o in irr:
                oi = o["idx"]
                Lconds.append(f"(∀ m, ModularForm.L two_pos (orbForm{p}_{oi} m) 1 *\n        "
                              f"ModularForm.L two_pos (twistChiD {p} hD_fund (orbForm{p}_{oi} m)) 1 = 0)")
                hyps.append(f"(hG{oi} : ∀ m, GrossFormulaReal (orbForm{p}_{oi} m) hD_fund w{p}\n      "
                            f"(psiAt {o['name']} (orbRoots{p}_{oi} m)) (emb{p} D))")
            A(f"/-- **Gross's point at the equilibrium ⟺ every central product vanishes** (level {p}): for")
            A(f"every negative fundamental `D` with `χ_D({p}) = −1`, with Gross's Proposition 6.4 for `c_D` and")
            A(f"Gross's formula for every orbit newform (`GrossFormulaReal`, named hypotheses: B. Gross 1987,")
            A(f"Prop. 11.2 and Cor. 11.6, for every newform of prime level), `e(D)` lies on the equilibrium")
            A(f"line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g` of level {p}. -/")
            A(f"theorem mem_eisLine_iff_L_{p} {{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)")
            A(f"    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund ({p} : ZMod D.natAbs) = -1)")
            A(f"    (hP : GrossProp64 {p} latAll{p} hD_fund (grossPoint w{p} (emb{p} D)))")
            A("    " + "\n    ".join(hyps) + " :")
            A(f"    (fun i ↦ (emb{p} D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin {h} → ℚ)) ↔")
            A("      " + " ∧\n      ".join(Lconds) + " := by")
            A(f"  rw [mem_eisLine_iff_orbits_{p}, mul_eq_zero_iff_mem_hyperplane_{p} hD_neg hD_fund hχ hP,")
            A(f"    natCast_mem_hyperplane_iff]")
            # orbit order: rational first? build and_congr chain in orbit order
            terms = []
            for o in orbs:
                if o["d"] == 1:
                    terms.append("Iff.rfl")
                else:
                    oi = o["idx"]
                    terms.append(f"(forall_congr' fun m ↦\n      (mul_eq_zero_iff_of_grossFormulaReal (orbForm{p}_{oi}_ne_zero m)\n"
                                 f"        hD_neg.ne w{p}_pos' (orbPsi{p}_{oi}_ne_zero m) (hG{oi} m)).symm)")
            # rational must come first in orbs for this ordering to match Lconds
            assert orbs[0]["d"] == 1 and all(o["d"] > 1 for o in orbs[1:])
            expr = terms[-1]
            for t in reversed(terms[:-1]):
                expr = f"and_congr {t} ({expr})" if not t.startswith("(") else f"and_congr {t}\n    ({expr})"
            A(f"  exact {expr}")
            A("")
        ev = [o for o in orbs if not o["odd"]]
        rat_ev = [o for o in ev if o["d"] == 1]
        if sigma is not None and odd and len(rat_ev) <= 1:
            assert all(o["d"] > 1 for o in ev[len(rat_ev):])
            if len(rat) != 1:
                A("/-! ### The L-function side -/")
                A("")
            Lconds, hyps, terms = [], [], []
            for o in ev:
                if o["d"] == 1:
                    Lconds.append(f"ModularForm.L two_pos cusp{p} 1 * ModularForm.L two_pos (twistChiD {p} hD_fund cusp{p}) 1 = 0")
                    terms.append("Iff.rfl")
                    continue
                oi = o["idx"]
                Lconds.append(f"(∀ m, ModularForm.L two_pos (orbForm{p}_{oi} m) 1 *\n        "
                              f"ModularForm.L two_pos (twistChiD {p} hD_fund (orbForm{p}_{oi} m)) 1 = 0)")
                hyps.append(f"(hG{oi} : ∀ m, GrossFormulaReal (orbForm{p}_{oi} m) hD_fund w{p}\n      "
                            f"(psiAt {o['name']} (orbRoots{p}_{oi} m)) (emb{p} D))")
                terms.append(f"(forall_congr' fun m ↦\n      (mul_eq_zero_iff_of_grossFormulaReal (orbForm{p}_{oi}_ne_zero m)\n"
                             f"        hD_neg.ne w{p}_pos' (orbPsi{p}_{oi}_ne_zero m) (hG{oi} m)).symm)")
            A(f"/-- **At a mirror-invariant Gross point, the equilibrium is the vanishing of the central")
            A(f"products of the newforms with `w_{p} = −1`** (level {p}): for every negative fundamental `D`")
            A(f"with `e(D) ∘ σ = e(D)`, given Gross's formula for every orbit newform with `w_{p} = −1`")
            A(f"(`GrossFormulaReal`, named hypotheses: B. Gross 1987, Prop. 11.2 and Cor. 11.6, true when")
            if rat_ev:
                A(f"`χ_D({p}) = −1`) and Gross's Proposition 6.4 for `c_D`, `e(D)` lies on the equilibrium line")
            else:
                A(f"`χ_D({p}) = −1`), `e(D)` lies on the equilibrium line")
            A(f"iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for each of these newforms. The newforms with `w_{p} = +1`")
            A(f"are odd under the mirror (`mem_eisLine_iff_of_mirror_{p}`) and drop out. -/")
            A(f"theorem mem_eisLine_iff_L_of_mirror_{p} {{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)")
            if rat_ev:
                A(f"    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund ({p} : ZMod D.natAbs) = -1)")
                A(f"    (hP : GrossProp64 {p} latAll{p} hD_fund (grossPoint w{p} (emb{p} D)))")
            else:
                A(f"    (hD_fund : Int.IsFundamentalDiscr D)")
            A("    " + "\n    ".join(hyps))
            A(f"    (he : emb{p} D ∘ mirror{p} = emb{p} D) :")
            A(f"    (fun i ↦ (emb{p} D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin {h} → ℚ)) ↔")
            A("      " + " ∧\n      ".join(Lconds) + " := by")
            if rat_ev:
                A(f"  rw [mem_eisLine_iff_of_mirror_{p} _ he, mul_eq_zero_iff_mem_hyperplane_{p} hD_neg hD_fund hχ hP,")
                A(f"    natCast_mem_hyperplane_iff]")
            else:
                A(f"  rw [mem_eisLine_iff_of_mirror_{p} _ he]")
            expr = terms[-1]
            for t in reversed(terms[:-1]):
                expr = f"and_congr {t} ({expr})" if not t.startswith("(") else f"and_congr {t}\n    ({expr})"
            A(f"  exact {expr}")
            A("")
        if True:
            # L(g,1) != 0 and twist vanishing instances
            for o in irr:
                if o["odd"]:
                    continue
                oi, d, n = o["idx"], o["d"], o["name"]
                if oi not in ne_src:
                    continue
                tag0, D0 = ne_src[oi]
                fund0 = G.fund_chi_prop(p, tag0)[0]
                A(f"/-- **`L(g, 1) ≠ 0` for the newforms of the orbit `{o['P']}`**, from Gross's formula at")
                A(f"`D = {D0}` (named hypothesis), where `⟨ψ(α), e({D0})⟩ ≠ 0`. -/")
                A(f"theorem L_one_ne_zero_orb{p}_{oi} (m : Fin {d})")
                A(f"    (hG : GrossFormulaReal (orbForm{p}_{oi} m) {fund0} w{p}")
                A(f"      (psiAt {n} (orbRoots{p}_{oi} m)) (emb{p} ({D0}))) :")
                A(f"    ModularForm.L two_pos (orbForm{p}_{oi} m) 1 ≠ 0 :=")
                A(f"  left_ne_zero_of_mul ((mul_eq_zero_iff_of_grossFormulaReal (orbForm{p}_{oi}_ne_zero m)")
                A(f"    (by norm_num) w{p}_pos' (orbPsi{p}_{oi}_ne_zero m) hG).not.mpr (orbOff{p}_{oi}_{tag0} m))")
                A("")
                for tag, D, e, _ in data:
                    amps = [sum(o["v"][k][j] * e[j] for j in range(h)) for k in range(d)]
                    if any(amps):
                        continue
                    fund = G.fund_chi_prop(p, tag)[0]
                    every = "both conjugates" if d == 2 else f"all {d} conjugates"
                    A(f"/-- **`L(g ⊗ χ_{{{D}}}, 1) = 0` for {every} of the orbit `{o['P']}`**, from")
                    A(f"Gross's formula (named hypotheses) at `D = {D0}` and `D = {D}`. -/")
                    A(f"theorem twist_eq_zero_orb{p}_{oi}_{tag} (m : Fin {d})")
                    A(f"    (hG₀ : GrossFormulaReal (orbForm{p}_{oi} m) {fund0} w{p}")
                    A(f"      (psiAt {n} (orbRoots{p}_{oi} m)) (emb{p} ({D0})))")
                    A(f"    (hG : GrossFormulaReal (orbForm{p}_{oi} m) {fund} w{p}")
                    A(f"      (psiAt {n} (orbRoots{p}_{oi} m)) (emb{p} ({D}))) :")
                    A(f"    ModularForm.L two_pos (twistChiD {p} {fund} (orbForm{p}_{oi} m)) 1 = 0 :=")
                    A(f"  (mul_eq_zero.mp ((mul_eq_zero_iff_of_grossFormulaReal (orbForm{p}_{oi}_ne_zero m)")
                    A(f"    (by norm_num) w{p}_pos' (orbPsi{p}_{oi}_ne_zero m) hG).mpr (orbOn{p}_{oi}_{tag} m))).resolve_left")
                    A(f"    (L_one_ne_zero_orb{p}_{oi} m hG₀)")
                    A("")
    A(f"end TauTrack.Corners.Simplex.Q{p}")
    L[hdr_pos:hdr_pos] = hdr_lines
    return "\n".join(L) + "\n"


# ---------------------------------------------------------------- the mirror at 43 and 53

MIRROR = {43: dict(newform="TauTrack.BSDLadder.Newform43", curve="43a1"),
          53: dict(newform="TauTrack.BSDLadder.Level53", curve="53a1")}


def tdet(S):
    return (S[0][0] * (S[1][1] * S[2][2] - S[1][2] ** 2) - S[0][1] * (S[0][1] * S[2][2] - S[1][2] * S[0][2])
            + S[0][2] * (S[0][1] * S[1][2] - S[1][1] * S[0][2]))


def tern_count(S, n):
    """#{y : y^T S y = n} over the box |y_k| <= b_k, b_k minimal with A_kk n < det (b_k + 1)^2
    (the bound of GrossPrime.SmallD.tf_box)."""
    d = tdet(S)
    A = [S[1][1] * S[2][2] - S[1][2] ** 2, S[0][0] * S[2][2] - S[0][2] ** 2, S[0][0] * S[1][1] - S[0][1] ** 2]
    assert d > 0 and min(A) > 0 and S[1][1] > 0 and S[2][2] > 0
    bs = []
    for k in range(3):
        b = 0
        while not (A[k] * n < d * (b + 1) ** 2):
            b += 1
        bs.append(b)
    cnt = 0
    for x in range(-bs[0], bs[0] + 1):
        for y in range(-bs[1], bs[1] + 1):
            for z in range(-bs[2], bs[2] + 1):
                v = (x, y, z)
                if sum(S[a][b] * v[a] * v[b] for a in range(3) for b in range(3)) == n:
                    cnt += 1
    return bs, cnt


def tern_forms(p):
    txt = (TT / "TernarySplit" / f"Q{p}Orders.lean").read_text()
    out = {}
    for i, body in re.findall(rf"^def S{p}_(\d+) : Matrix \(Fin 3\) \(Fin 3\) ℤ := !!\[([^\]]*)\]", txt, re.M):
        out[int(i)] = [[int(x) for x in r.split(",")] for r in body.split(";")]
    return [out[i] for i in range(len(out))]


def gp_mirror(p):
    saved = sys.argv
    sys.argv = ["gross_points", str(TT / "TernarySplit")]
    import gross_points as GP  # noqa: E402
    sys.argv = saved
    h, w, diag, forms = GP.level_data(p)
    return GP.mirror(diag)


def gen_mirror(p, qmax=151):
    w = H.read_w(p)
    h = len(w)
    psi = corpus_psis(p)[0]
    sig = gp_mirror(p)
    assert all(w[sig[i]] == w[i] for i in range(h))
    assert all(psi[sig[j]] == -psi[j] for j in range(h)), "the rational newform is mirror-odd"
    S = tern_forms(p)
    assert len(S) == h
    corpus = [(t, D, e) for t, D, e, src in per_d(p) if src != f"Mirror{p}.lean"]
    new = []
    for q in range(3, qmax + 1):
        if not pari.isprime(q) or q % 4 != 3 or int(pari.kronecker(-q, p)) != -1:
            continue
        if any(D == -q for _, D, _ in corpus):
            continue
        boxes = [tern_count(S[i], q) for i in range(h)]
        new.append((f"m{q}", -q, [c for _, c in boxes], boxes))
    for t, D, e in corpus:
        assert [tern_count(S[i], -D)[1] for i in range(h)] == e
    for _, _, e, _ in new:
        assert all(e[sig[i]] == e[i] for i in range(h)) and sum(a * b for a, b in zip(psi, e)) == 0
    pp = sum(w[i] * psi[i] ** 2 for i in range(h))
    nf = MIRROR[p]["newform"]
    L = []
    A = L.append
    A("/-\nCopyright (c) 2026 The TauTrack contributors. All rights reserved.\n"
      "Released under Apache 2.0 license as described in the file LICENSE.\n-/")
    A("import TauTrack.Corners.Simplex.Orbit")
    A(f"import TauTrack.Corners.Twists.Q{p}GrossSmall")
    A("import TauTrack.GrossPrime.PrimeD")
    A("")
    A("/-!")
    A(f"# Level {p}: the mirror, the Gross points, and the hyperplane of the rank-one newform")
    A("")
    A(f"At level `{p}` there are `{h}` classes, `w = {G.vec_str(w)}`. The rational newform `f = cusp{p}`")
    A(f"(the curve {MIRROR[p]['curve']}) has `w_{p} = +1`, root number `−1`, and Brandt eigenvector")
    A(f"`ψ = psi{p}_0 = {G.vec_str(psi)}` (`Σ_i w_i ψ_i² = {pp}`).")
    A("")
    A(f"* `mul_eq_zero_iff_mem_hyperplane_{p}`: from Gross's formula (`Corners.Twists.gross_formula_{p}`),")
    A(f"  for every negative fundamental `D` with `χ_D({p}) = −1` and Gross's Proposition 6.4 for `c_D`:")
    A(f"  **`L(f, 1) L(f ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ^⊥`**.")
    A(f"* `mirror{p}`: the mirror permutation `σ = {G.vec_str(sig)}` as data (computed in")
    A(f"  `scripts/numerics/convex_hulls/gross_points.py` from the isomorphisms of the norm forms of the")
    A(f"  maximal orders; the mirror in general is not proved here); `mirror{p}_involutive`,")
    A(f"  `w{p}_comp_mirror`: `σ` is an involution preserving the weights; `psi{p}_0_odd`: `ψ ∘ σ = −ψ`.")
    A(f"* `mem_hyperplane_of_mirror_{p}`: **every `σ`-invariant `e` lies on `ψ^⊥`**;")
    A(f"  `mul_eq_zero_of_mirror_{p}`: with Proposition 6.4, `L(f, 1) L(f ⊗ χ_D, 1) = 0` at every")
    A(f"  `σ`-invariant Gross point (the root number of `f` is `−1`).")
    A(f"* `emb{p}_<D>`, `emb{p}_comp_mirror_<D>`: the embedding numbers at the negative prime")
    A(f"  discriminants `D = −q`, `q ≡ 3 mod 4`, `q ≤ {qmax}`, with `χ_D({p}) = −1` (`fund_<D>`: `D` is")
    A(f"  fundamental), and **`e(D) ∘ σ = e(D)` for every listed `D`**, the corpus's included:")
    for t, D, e in corpus:
        A(f"  `D = {D}`: `e = {G.vec_str(e)}` (`Corners.Twists.Q{p}GrossSmall`);")
    for i, (t, D, e, _) in enumerate(new):
        A(f"  `D = {D}`: `e = {G.vec_str(e)}`" + ("." if i == len(new) - 1 else ";"))
    A("")
    A("Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),")
    A("§3 and Prop. 11.2; M. Eichler (1955). No novelty is claimed.")
    A("")
    A("Generated by `scripts/numerics/convex_hulls/gen_orbit_levels.py`.")
    A("-/")
    A("")
    A("open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti")
    A("open scoped MatrixGroups")
    A("")
    A(f"namespace TauTrack.Corners.Simplex.Q{p}")
    A("")
    A("open TauTrack.Corners.Trace TauTrack.Corners.Simplex TauTrack.GrossPrime")
    A(f"open TauTrack.Corners.Twists.Q{p}")
    A(f"open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q{p}")
    A("open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal")
    A("open TauTrack.S75.TwistFricke (chiD)")
    A(f"open {nf}")
    A("")
    A(f"theorem w{p}_pos' : ∀ i, 0 < w{p} i := by decide")
    A("")
    A(f"theorem psi{p}_deg : (fun i ↦ (psi{p}_0 i : ℚ)) ∈ (degZero : Submodule ℚ (Fin {h} → ℚ)) :=")
    A(f"  intCast_mem_degZero (by decide)")
    A("")
    A(f"/-- **The hyperplane of the newform**: `L(f, 1) L(f ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ^⊥`. -/")
    A(f"theorem mul_eq_zero_iff_mem_hyperplane_{p} {{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)")
    A(f"    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund ({p} : ZMod D.natAbs) = -1)")
    A(f"    (hP : GrossProp64 {p} latAll{p} hD_fund (grossPoint w{p} (emb{p} D))) :")
    A(f"    ModularForm.L two_pos cusp{p} 1 * ModularForm.L two_pos (twistChiD {p} hD_fund cusp{p}) 1 = 0 ↔")
    A(f"      (fun i ↦ (emb{p} D i : ℚ)) ∈ hyperplane (fun i ↦ (psi{p}_0 i : ℚ)) := by")
    A(f"  rw [mem_hyperplane]")
    A(f"  exact mul_eq_zero_iff_of_gross_formula (ne_zero_of_heckeSeq isWeightTwoHeckeSeq{p}) hD_neg.ne")
    A(f"    (by norm_num) (gross_formula_{p} hD_neg hD_fund hχ hP)")
    A("")
    A(f"/-- **The mirror** `σ = {G.vec_str(sig)}` (data). -/")
    A(f"def mirror{p} : Fin {h} → Fin {h} := {lvec(sig)}")
    A("")
    A(f"theorem mirror{p}_involutive : ∀ i, mirror{p} (mirror{p} i) = i := by decide")
    A("")
    A(f"theorem w{p}_comp_mirror : w{p} ∘ mirror{p} = w{p} := by decide")
    A("")
    A(f"/-- The newform is odd under the mirror: `ψ ∘ σ = −ψ`. -/")
    A(f"theorem psi{p}_0_odd : ∀ j, psi{p}_0 (mirror{p} j) = -psi{p}_0 j := by decide")
    A("")
    A(f"/-- **Every mirror-invariant point lies on the hyperplane of the newform.** -/")
    A(f"theorem mem_hyperplane_of_mirror_{p} (e : Fin {h} → ℕ) (he : e ∘ mirror{p} = e) :")
    A(f"    (fun i ↦ (e i : ℚ)) ∈ hyperplane (fun i ↦ (psi{p}_0 i : ℚ)) := by")
    A(f"  rw [natCast_mem_hyperplane_iff]")
    A(f"  exact sum_mul_eq_zero_of_odd mirror{p}_involutive psi{p}_0 psi{p}_0_odd e he")
    A("")
    A(f"/-- **The central product vanishes at every mirror-invariant Gross point.** -/")
    A(f"theorem mul_eq_zero_of_mirror_{p} {{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)")
    A(f"    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund ({p} : ZMod D.natAbs) = -1)")
    A(f"    (hP : GrossProp64 {p} latAll{p} hD_fund (grossPoint w{p} (emb{p} D)))")
    A(f"    (he : emb{p} D ∘ mirror{p} = emb{p} D) :")
    A(f"    ModularForm.L two_pos cusp{p} 1 * ModularForm.L two_pos (twistChiD {p} hD_fund cusp{p}) 1 = 0 :=")
    A(f"  (mul_eq_zero_iff_mem_hyperplane_{p} hD_neg hD_fund hχ hP).mpr (mem_hyperplane_of_mirror_{p} _ he)")
    A("")
    for t, D, e in corpus:
        A(f"theorem emb{p}_comp_mirror_{t} : emb{p} ({D}) ∘ mirror{p} = emb{p} ({D}) := by")
        A(f"  rw [emb{p}_{t}]")
        A(f"  decide")
        A("")
    for t, D, e, boxes in new:
        q = -D
        A(f"/-! ### `D = {D}` -/")
        A("")
        A(f"theorem hDq_{t} : ({D} : ℤ) = -(({q} : ℕ) : ℤ) := by norm_num")
        A("")
        A(f"theorem fund_{t} : Int.IsFundamentalDiscr ({D}) :=")
        A(f"  (isPrimeDiscriminant_neg_prime (q := {q}) (by norm_num) (by norm_num) hDq_{t}).isFundamentalDiscr")
        A("")
        for i, (bs, cnt) in enumerate(boxes):
            A(f"/-- `e_{i}({D}) = {cnt}`: the box `|y| ≤ ({bs[0]}, {bs[1]}, {bs[2]})`. -/")
            A(f"theorem emb{p}_{t}_{i} : (ternSet (S{p} {i}) {q}).ncard = {cnt} := by")
            A(f"  rw [ncard_ternSet_eq (S{p} {i}) {q} {bs[0]} {bs[1]} {bs[2]} (tf_box (S{p} {i}) {q} {bs[0]} {bs[1]} {bs[2]}")
            A(f"    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]")
            A(f"  decide +kernel")
            A("")
        A(f"/-- **The embedding numbers at `D = {D}`**: `e = {G.vec_str(e)}`. -/")
        A(f"theorem emb{p}_{t} : emb{p} ({D}) = {lvec(e)} := by")
        A(f"  funext i")
        A(f"  fin_cases i")
        for i in range(h):
            A(f"  · rw [emb{p}, neg_neg]; exact emb{p}_{t}_{i}")
        A("")
        A(f"theorem emb{p}_comp_mirror_{t} : emb{p} ({D}) ∘ mirror{p} = emb{p} ({D}) := by")
        A(f"  rw [emb{p}_{t}]")
        A(f"  decide")
        A("")
    A(f"end TauTrack.Corners.Simplex.Q{p}")
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    args = sys.argv[1:]
    if args and args[0] == "--mirror":
        for p in [int(x) for x in args[1:]]:
            txt = gen_mirror(p)
            path = OUT / f"Mirror{p}.lean"
            path.write_text(txt)
            print(f"wrote {path.relative_to(H.ROOT)} ({len(txt.splitlines())} lines)")
    else:
        for p in [int(x) for x in args]:
            txt = gen(p)
            path = OUT / f"Orbits{p}.lean"
            path.write_text(txt)
            print(f"wrote {path.relative_to(H.ROOT)} ({len(txt.splitlines())} lines)")
