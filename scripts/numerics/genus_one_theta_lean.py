"""Levels 17 and 19: the newforms of 17a1 and 19a1 from theta series, the parametrization of
X_0(p) by theta series, and the Lean tables.

For p in {17, 19} the quaternion algebra ramified at p and infinity has class number 2. With the
left ideal classes I_0, I_1 of a maximal order (quaternion_dual.py), let

  theta_a = theta series of I_1^(-1) I_1,    theta_b = theta series of I_0^(-1) I_1,

modular forms of weight 2 on Gamma_0(p) (even quaternary lattices of determinant p^2), and
phi = theta_a - theta_b.  This script

1. computes the theta series and checks that f = phi/2 = q + ... has a_l(f) = l - #E(F_l)_aff for
   all primes l <= NCHECK, where E is 17a1 = [1, -1, 1, -1, -14] or 19a1 = [0, 1, 1, -9, -15];
2. solves  q dx/dq = f (2y + a1 x + a3)  on E for x = q^(-2) + ... in exact rationals, checks
   that x is integral, and that with W = theta_a D(theta_b) - theta_b D(theta_a) (D = q d/dq)

       x phi^3 = alpha phi^3 + beta theta_a phi^2 + gamma theta_a^2 phi + delta W        (*)

   with (alpha, beta, gamma, delta) = (0, -5, 2, -2) for p = 17 and (-1, -4, 2, -2) for p = 19
   (X_0(p) has genus 1: theta_a/phi has simple poles at the two cusps, and W/phi^3 is its
   derivative with respect to the invariant differential);
3. with F = phi^3, G = the right side of (*), h = F D(G) - G D(F) and
   I = 4G^3 + b2 G^2 F + 2 b4 G F^2 + b6 F^3, checks the weight-28 identity 4h^2 = phi^2 F I for
   the coefficients q^0..q^NCHECK in exact integers;
4. computes the Kronecker data of the identity exactly as tau-track/TauTrack/BSDLadder/
   GenusOneThetaCert.lean does (evaluation at B = 2^W divisible by B^(K+1), l^1 bound below B),
   K = floor(28 (p+1)/12) the Sturm bound of M_28(Gamma_0(p));
5. writes tau-track/TauTrack/BSDLadder/Theta17.lean and Theta19.lean (Gram matrices, tables to
   q^K, packed histograms), and prints the constants used by the hand-written Lean files.

Run from the repository root:  ~/Math/.venv/bin/python scripts/numerics/genus_one_theta_lean.py
"""
import sys
from fractions import Fraction as Fr
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import quaternion_dual as qd

ROOT = Path(__file__).resolve().parents[2] / "tau-track" / "TauTrack"
NCHECK = int(sys.argv[1]) if len(sys.argv) > 1 else 300
HB = 16         # histogram base 2^16

CURVES = {17: [1, -1, 1, -1, -14], 19: [0, 1, 1, -9, -15]}
PARAMS = {17: (0, -5, 2, -2), 19: (-1, -4, 2, -2)}
NAMES = {17: "17a1", 19: "19a1"}


def box(A, n, p):
    bs = []
    for i in range(4):
        b = 0
        while not 2 * n * A[i][i] < p * (b + 1) ** 2:
            b += 1
        bs.append(b)
    return bs


def theta(g, bs, n):
    r = [0] * (n + 1)
    for a in range(-bs[0], bs[0] + 1):
        for b in range(-bs[1], bs[1] + 1):
            qab = g[0][0]*a*a + g[1][1]*b*b + 2*g[0][1]*a*b
            for c in range(-bs[2], bs[2] + 1):
                qabc = qab + g[2][2]*c*c + 2*g[0][2]*a*c + 2*g[1][2]*b*c
                lin = 2*(g[0][3]*a + g[1][3]*b + g[2][3]*c)
                for d in range(-bs[3], bs[3] + 1):
                    q = qabc + g[3][3]*d*d + lin*d
                    assert q >= 0 and q % 2 == 0
                    if q <= 2 * n:
                        r[q // 2] += 1
    return r


def mul(a, b, n):
    c = [0] * (n + 1)
    for i, x in enumerate(a[:n + 1]):
        if x:
            for j in range(n + 1 - i):
                c[i + j] += x * b[j]
    return c


def lin(n, *terms):
    c = [0] * (n + 1)
    for coef, a in terms:
        for i in range(n + 1):
            c[i] += coef * a[i]
    return c


def D(a):
    return [n * x for n, x in enumerate(a)]


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def affine_count(l, cv):
    a1, a2, a3, a4, a6 = cv
    return sum(1 for x in range(l) for y in range(l)
               if (y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % l == 0)


def ldl(G):
    A = [[Fr(v) for v in r] for r in G]
    d, l = [], {}
    for k in range(4):
        d.append(A[k][k])
        assert d[k] > 0
        for j in range(k + 1, 4):
            l[(k, j)] = A[k][j] / d[k]
        for i in range(k + 1, 4):
            for j in range(k + 1, 4):
                A[i][j] -= A[k][i] * A[k][j] / d[k]
    return d, l


def frac(q):
    q = Fr(q)
    return str(q.numerator) if q.denominator == 1 else f"({q.numerator} / {q.denominator})"


def mat(M):
    return "!![" + "; ".join(", ".join(str(int(v)) for v in r) for r in M) + "]"


def wrap(items, indent=4, width=100):
    lines, cur = [], " " * indent
    for idx, it in enumerate(items):
        tok = it + ("," if idx < len(items) - 1 else "")
        if len(cur) + len(tok) + 1 > width and cur.strip():
            lines.append(cur.rstrip())
            cur = " " * indent
        cur += tok + " "
    lines.append(cur.rstrip())
    return "\n".join(lines)


def qexpr(G):
    def t(c, mon):
        return ("(%d)" % c if c < 0 else "%d" % c) + mon
    return " + ".join([t(G[0][0], " * a * a"), t(G[1][1], " * b * b"), t(G[2][2], " * c * c"),
                       t(G[3][3], " * d * d"), t(2*G[0][1], " * a * b"), t(2*G[0][2], " * a * c"),
                       t(2*G[0][3], " * a * d"), t(2*G[1][2], " * b * c"), t(2*G[1][3], " * b * d"),
                       t(2*G[2][3], " * c * d")])


def series(ta, tb, prm, bs, n):
    """phi, W, F, G, h, I and the two sides of the identity, to q^n."""
    al, be, ga, de = prm
    b2, c4, b6 = bs
    phi = lin(n, (1, ta), (-1, tb))
    W = lin(n, (1, mul(ta, D(tb), n)), (-1, mul(tb, D(ta), n)))
    phi2 = mul(phi, phi, n)
    F = mul(phi, phi2, n)
    G = lin(n, (al, F), (be, mul(ta, phi2, n)), (ga, mul(mul(ta, ta, n), phi, n)), (de, W))
    h = lin(n, (1, mul(F, D(G), n)), (-1, mul(G, D(F), n)))
    G2, F2 = mul(G, G, n), mul(F, F, n)
    inner = lin(n, (4, mul(G2, G, n)), (b2, mul(G2, F, n)), (c4, mul(G, F2, n)), (b6, mul(F2, F, n)))
    lhs = [4 * v for v in mul(h, h, n)]
    rhs = mul(phi2, mul(F, inner, n), n)
    return phi, W, F, G, lhs, rhs


def kronecker(sha, shb, prm, bs, K):
    """The numbers of GenusOneThetaCert.lean: (W, eS mod B^(K+1) == 0, mS < B)."""
    al, be, ga, de = prm
    b2, c4, b6 = bs

    def base(sh, B):
        e = sum(x * B ** n for n, x in enumerate(sh))
        d = sum(n * x * B ** n for n, x in enumerate(sh))
        dd = sum(n * n * x * B ** n for n, x in enumerate(sh))
        return e, d, dd

    def run(B, bound):
        ea, da, dda = base(sha, B)
        eb, db, ddb = base(shb, B)
        s = 1 if bound else -1          # sign of subtractions: bounds add
        sc = (lambda c: abs(c)) if bound else (lambda c: c)
        # DV = (e, de)
        def mulv(u, v):
            return (u[0] * v[0], u[1] * v[0] + u[0] * v[1])
        def addv(u, v):
            return (u[0] + v[0], u[1] + v[1])
        def smul(c, u):
            return (sc(c) * u[0], sc(c) * u[1])
        A_, B_ = (ea, da), (eb, db)
        phi = (ea + s * eb, da + s * db)
        Wv = (ea * db + s * eb * da, ea * ddb + s * eb * dda)
        phi2 = mulv(phi, phi)
        F = mulv(phi, phi2)
        T1 = mulv(A_, phi2)
        T2 = mulv(mulv(A_, A_), phi)
        G = addv(addv(addv(smul(al, F), smul(be, T1)), smul(ga, T2)), smul(de, Wv))
        h = F[0] * G[1] + s * G[0] * F[1]
        inner = (4 * (G[0] * G[0] * G[0]) + sc(b2) * (G[0] * G[0] * F[0]) + sc(c4) * (G[0] * (F[0] * F[0]))
                 + sc(b6) * (F[0] * F[0] * F[0]))
        return 4 * (h * h) + s * (phi[0] * phi[0]) * (F[0] * inner)

    mS = run(1, True)
    Wb = mS.bit_length() + 1
    BB = 2 ** Wb
    eS = run(BB, False)
    assert eS % BB ** (K + 1) == 0 and mS < BB
    return Wb


def level(p):
    cv = CURVES[p]
    a1, a2, a3, a4, a6 = cv
    b2, b4, b6 = a1*a1 + 4*a2, 2*a4 + a1*a3, a3*a3 + 4*a6
    prm = PARAMS[p]
    K = 28 * (p + 1) // 12
    Bq, reps, ws, w, G, hs = qd.run(p, verbose=False)
    assert len(reps) == 2
    ga_, gb_ = G[1][1], G[0][1]
    Aa = [[int(p * v) for v in r] for r in qd.inv4(ga_)]
    Ab = [[int(p * v) for v in r] for r in qd.inv4(gb_)]
    assert all(Aa[i][i] < 2 * p and Ab[i][i] < 2 * p for i in range(4))
    ta = theta(ga_, box(Aa, NCHECK, p), NCHECK)
    tb = theta(gb_, box(Ab, NCHECK, p), NCHECK)

    # 1. the newform
    phi = [x - y for x, y in zip(ta, tb)]
    assert all(v % 2 == 0 for v in phi)
    an = [v // 2 for v in phi]
    assert an[0] == 0 and an[1] == 1
    CARD = {}
    for l in range(2, NCHECK + 1):
        if is_prime(l):
            CARD[l] = affine_count(l, cv)
            assert an[l] == l - CARD[l], l
    assert an[p] == 1
    for l in [q for q in range(2, NCHECK) if is_prime(q)]:
        for m in range(1, NCHECK // l + 1):
            e = (0 if l == p else l)
            assert an[l * m] == an[l] * an[m] - (e * an[m // l] if m % l == 0 else 0), (l, m)
    print(f"p = {p}: f = (theta_a - theta_b)/2 = {an[:12]}...; a_l = l - #E(F_l)_aff for l <= {NCHECK}")

    # 2. the parametrization: x = A/q^2, 2y + a1 x + a3 = B/q^3
    M = NCHECK - 1
    hser = [Fr(v) for v in an[1:]]
    A, B = [Fr(1)], [Fr(-2)]
    for n in range(1, M + 1):
        A0, B0 = A + [Fr(0)], B + [Fr(0)]
        A2 = mul(A0, A0, n)
        A3 = mul(A2, A0, n)
        B2 = mul(B0, B0, n)
        rest = (B2[n] - 4 * A3[n] - (b2 * A2[n - 2] if n >= 2 else 0)
                - (2 * b4 * A0[n - 4] if n >= 4 else 0) - (b6 if n == 6 else 0))
        s = sum(hser[k] * B0[n - k] for k in range(1, n + 1))
        a_n = (rest / 4 + s) / (n + 1)
        A.append(a_n)
        B.append((rest - 12 * a_n) / 4)
    assert all(a.denominator == 1 for a in A) and all(b.denominator == 1 for b in B)
    A = [int(a) for a in A]
    ph, Wser, F, Gs, lhs, rhs = series(ta, tb, prm, (b2, 2 * b4, b6), NCHECK)
    xF = mul(A, F[2:], M - 2)
    assert Gs[:M - 1] == xF, "G is not x F"
    assert F[:4] == [0, 0, 0, 8] and Gs[:2] == [0, 8] and ph[:2] == [0, 2]
    print(f"  x = q^-2 * {A[:8]}... is integral and x phi^3 = G to q^{M - 2}")

    # 3. the weight-28 identity
    assert lhs == rhs, "the identity fails"
    print(f"  identity 4h^2 = phi^2 F (4G^3 + {b2} G^2 F + {2*b4} G F^2 + {b6} F^3) holds for q^0..q^{NCHECK}")

    # 4. tables to the Sturm bound and the Kronecker data
    boxes = {"A": box(Aa, K, p), "B": box(Ab, K, p)}
    sh = {"A": theta(ga_, boxes["A"], K), "B": theta(gb_, boxes["B"], K)}
    assert sh["A"] == ta[:K + 1] and sh["B"] == tb[:K + 1]
    for k in "AB":
        b = boxes[k]
        assert max(sh[k]) < 2 ** HB
        assert (2*b[0]+1)*(2*b[1]+1)*(2*b[2]+1)*(2*b[3]+1) < 2 ** HB
    Wb = kronecker(sh["A"], sh["B"], prm, (b2, 2 * b4, b6), K)
    print(f"  K = {K}, evaluation base 2^{Wb}")
    # positivity data: sum_{m=2}^{40} |a_m| (46/125)^(m-1)
    fin = sum(Fr(abs(an[m])) * Fr(46, 125) ** (m - 1) for m in range(2, 41))
    print(f"  sum_(m=2..40) |a_m| (46/125)^(m-1) = {float(fin):.6f}")
    print(f"  point counts: #E(F_2)_aff = {CARD[2]}, #E(F_3)_aff = {CARD[3]}, #E(F_{p})_aff = {CARD[p]}")
    print(f"  a_2, a_3 = {an[2]}, {an[3]}; b2, 2 b4, b6 = {b2}, {2*b4}, {b6}")

    # 5. the Lean file
    blocks = []
    desc = {"A": "I_1⁻¹ I_1", "B": "I_0⁻¹ I_1"}
    for k, g in (("A", ga_), ("B", gb_)):
        Am = Aa if k == "A" else Ab
        d, l = ldl(g)
        b = boxes[k]
        pts = (2*b[0]+1)*(2*b[1]+1)*(2*b[2]+1)*(2*b[3]+1)
        qlines = wrap(qexpr(g).split(" + "), indent=2).replace(",", " +")
        blocks.append(f"""/-- The lattice `{desc[k]}`. -/
def g{k} : EvenQuatGram {p} where
  G := {mat(g)}
  A := {mat(Am)}
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := {frac(d[0])}) (d1 := {frac(d[1])}) (d2 := {frac(d[2])}) (d3 := {frac(d[3])})
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      {" ".join(frac(l[kk]) for kk in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])}) ?_
    simp [Fin.sum_univ_four]
    ring

theorem g{k}_A_lt : ∀ i, g{k}.A i i < 2 * {p} := by decide

theorem g{k}_A_nonneg : ∀ i, 0 ≤ g{k}.A i i := by decide

/-- `r(2m)`, `m ≤ {K}`, for the lattice `{desc[k]}`. -/
def sh{k} : List ℕ := [
{wrap([str(v) for v in sh[k]])}]

/-- The quadratic form of `{desc[k]}` with explicit coefficients. -/
def q{k} (a b c d : ℤ) : ℤ :=
{qlines}

theorem qf_g{k} (a b c d : ℤ) : qf g{k}.G a b c d = q{k} a b c d := by
  simp [qf, q{k}, g{k}]

set_option maxRecDepth 100000 in
/-- **The packed histogram of `{desc[k]}` for `Q ≤ {2*K}`**: the box
`|x| ≤ ({b[0]}, {b[1]}, {b[2]}, {b[3]})` has {pts} points. -/
theorem hist{k} :
    boxPow (2 ^ {HB}) {K} q{k} {b[0]} {b[1]} {b[2]} {b[3]} = pack (2 ^ {HB}) sh{k} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The theta series of `{desc[k]}` up to `q^{K}`.** -/
theorem agree{k} : AgreeTo {K} (thetaZ g{k}) (zN sh{k}) :=
  agree_thetaZ_of_boxPow (by norm_num) g{k} q{k} qf_g{k} {b[0]} {b[1]} {b[2]} {b[3]} sh{k}
    (by decide +kernel) (by decide +kernel) (by norm_num) g{k}_A_nonneg (by decide) (by decide)
    (by decide) (by decide) hist{k}

theorem length_sh{k} : sh{k}.length = {K} + 1 := by decide
""")
    an_list = wrap([str(v) for v in an[:K + 1]])
    (ROOT / "BSDLadder" / f"Theta{p}.lean").write_text(f"""import TauTrack.BSDLadder.KroneckerTheta

/-!
# Two quaternary lattices of level {p} and their theta series up to `q^{K}`

The quaternion algebra ramified at `{p}` and `∞` is `(−{Bq.a}, −{Bq.b})`; a maximal order has two left
ideal classes `I_0`, `I_1` with `#O_r(I_j)ˣ/2 = {ws[0]}, {ws[1]}`. The lattices

* `gA`, the Gram matrix of `I_1⁻¹ I_1` (the right order of `I_1` with twice its norm form),
* `gB`, the Gram matrix of `I_0⁻¹ I_1`,

are even of determinant `{p}²` and level `{p}` (`EvenQuatGram {p}`). Their theta series
`θ_A = Σ r_A(2m) qᵐ`, `θ_B = Σ r_B(2m) qᵐ` are modular forms of weight 2 on `Γ₀({p})`
(`EvenQuatGram.thetaForm`) and span `M₂(Γ₀({p}))` `[script]`.

* `shA`, `shB`: the representation numbers `r(2m)`, `0 ≤ m ≤ {K}`.
* `histA`, `histB`: one kernel computation per lattice: the packed histogram of the form over a
  box containing every vector with `Q ≤ {2*K}`, in base `2¹⁶`, equals the packed table.
* `agreeA`, `agreeB`: `thetaZ gA`, `thetaZ gB` have the coefficients `shA`, `shB` up to `q^{K}`
  (`Kronecker.agree_thetaZ_of_boxPow`).
* `an`, `sh_sub`: `r_A(2m) − r_B(2m) = 2·an[m]` for `m ≤ {K}`, where
  `an = [{", ".join(str(v).replace("-", "−") for v in an[:12])}, …]` are the coefficients of the
  newform of {NAMES[p]}.

`{K} = ⌊28·{p + 1}/12⌋` is Sturm's bound for weight 28 on `Γ₀({p})`.

Generated by `scripts/numerics/genus_one_theta_lean.py` (the ideal classes by
`scripts/numerics/quaternion_dual.py`).
-/

namespace TauTrack.BSDLadder.Level{p}

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

{chr(10).join(blocks)}
/-- The coefficients `a₀, …, a_{K}` of `(θ_A − θ_B)/2`. -/
def an : List ℤ := [
{an_list}]

set_option maxRecDepth 100000 in
/-- `r_A(2m) − r_B(2m) = 2 aₘ` for `m ≤ {K}`. -/
theorem sh_sub : ∀ m ≤ {K}, zN shA m - zN shB m = 2 * zT an m := by decide +kernel

end TauTrack.BSDLadder.Level{p}
""")
    print(f"  wrote Theta{p}.lean")


if __name__ == "__main__":
    for p in (17, 19):
        level(p)
