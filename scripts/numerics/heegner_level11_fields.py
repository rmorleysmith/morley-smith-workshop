"""Heegner points of 11a1 on X_0(11) for the class-number-one fields Q(sqrt(-19)), Q(sqrt(-43)).

Witness for tau-track/TauTrack/Heegner/Level11Neg19.lean and Level11Neg43.lean.

Numerical part (mpmath, 60 digits; assertions are inequalities). For the Heegner forms
[11, 5, 1] (D = -19) and [11, 1, 1] (D = -43), tau_Q = (-b + sqrt(D))/22:
  X(tau_Q) = F4/g^2 from the eta product and Lambert series, and
  Y(tau_Q) from (X + 105) Y = -17 X^2 - 243 X + 859 - Delta/g^6 (the weight-12 identity of
  Level11Identities.lean), with Delta/g^6 = (eta(tau)/eta(11 tau))^12.
Found:  D = -19:  (X, Y) = (-7 + 2 s, 37 + 2 s),      s = sqrt(-19);
        D = -43:  (X, Y) = (53 + 4 s, -347 - 44 s),   s = sqrt(-43).
The values for D = -7, -8 (Level11.lean, Level11Neg8.lean) are recomputed as a check.

Exact part (sympy over Q[s]/(s^2 - D); every claim asserted):
  * the point lies on E : y^2 + y = x^3 - x^2 - 10x - 20, and P + conj(P) = (16, -61);
  * the minus part on the twist E^D : V^2 = U^3 - 4D U^2 - 160 D^2 U - 1264 D^3,
    psi(P - conj P) with psi(x, y) = (4 D x, 4 D s (2 y + 1)):
      D = -19: (1065/4, 33517/8);   D = -43: (769209/16, 675794317/64);
  * the elimination certificate of `heegner_algebra_neg19`, `heegner_algebra_neg43`: with
    nu = (5 + s)/2, resp. (1 + s)/2 (the automorphy factor, of norm 11), Delta = nu^6 g^6 and
    E4(tau) = nu^4 E4(11 tau) give polynomials P1 (degree 5) and P2 (degree 4) in X whose GCD is
    X - X(tau_Q); the Bezout cofactors are computed and the Lean text of the theorem is written
    to heegner_algebra_neg19.lean.txt / heegner_algebra_neg43.lean.txt in the current directory
    when run with the argument `--write`.
Run: ~/Math/.venv/bin/python heegner_level11_fields.py [--write]
"""
import sys

import mpmath as mp
import sympy as sp
from sympy import Rational as Q

x, y, s, e, w, g, bb, aa, DD = sp.symbols('x y s e w g b a D')


def lean(expr, vars_order=None):
    """Lean expression for a polynomial with rational coefficients."""
    expr = sp.expand(expr)
    if expr == 0: return "0"
    terms = expr.as_ordered_terms()
    out = []
    for t in terms:
        c, m = t.as_coeff_Mul()
        ms = []
        if m != 1:
            for f, p in sorted(m.as_powers_dict().items(), key=lambda kv: str(kv[0])):
                ms.append(f"{f}" if p == 1 else f"{f} ^ {p}")
        sign = "-" if c < 0 else "+"
        c = abs(c)
        if c.q == 1:
            cs = str(c.p)
        else:
            cs = f"{c.p} / {c.q}"
        if ms:
            body = " * ".join(ms) if c == 1 else (cs + " * " + " * ".join(ms))
        else:
            body = cs
        out.append((sign, body))
    res = ""
    for i, (sg, bd) in enumerate(out):
        if i == 0:
            res += ("-" if sg == "-" else "") + bd
        else:
            res += f" {sg} {bd}"
    return res

def gen(d, nu, x0, y0, name):
    hs = s**2 - d
    def qr(p):  # quotient and remainder by s^2 - d (in s)
        q_, r_ = sp.div(sp.expand(p), hs, s)
        return sp.expand(q_), sp.expand(r_)
    c4, nu4 = qr(nu**4)
    c6, nu6 = qr(nu**6)
    f = x**3 - x**2 - 10*x - 20
    hE1 = y**2 + y - f
    Qx = -17*x**2 - 243*x + 859
    R = sp.expand(Qx - nu6)
    hA = (x + 105)*y - R
    Ep = -34*x - 56 + 10*y
    Wn = 16*x**2 + 214*x - 260 - 121*y
    hIe = (x - 16)*e - Ep
    hIW = (x - 16)**2*w - Wn
    c0, al, be = Q(299,125), Q(121,250), Q(121,12000)
    mu = nu4/121
    hK = x + c0 - al*e - be*e**2 - mu*(w + c0 - al*e - be*e**2)
    # P1
    q1, P1 = qr((x+105)**2*hE1 - ((x+105)*y + R + x + 105)*hA)
    assert P1.has(y) is False
    # P5
    scale = 1
    P5raw = (x-16)**2*hK + mu*hIW + (1-mu)*(al*(x-16) + be*((x-16)*e + Ep))*hIe
    P5raw = sp.expand(P5raw)
    assert not P5raw.has(e) and not P5raw.has(w)
    den = sp.ilcm(*[sp.Poly(P5raw, x, y, s).coeffs()[i].q for i in range(len(sp.Poly(P5raw, x, y, s).coeffs()))])
    P5 = sp.expand(den*P5raw)
    cof_K = den*(x-16)**2; cof_W = den*mu; cof_e = sp.expand(den*(1-mu)*be), sp.expand(den*(1-mu)*al)
    assert sp.expand(P5 - (cof_K*hK + cof_W*hIW + (cof_e[0]*((x-16)*e + Ep) + cof_e[1]*(x-16))*hIe)) == 0
    # P2: eliminate y^2 then y
    P5p = sp.Poly(P5, y)
    cyy = P5p.coeff_monomial(y**2)
    lin = sp.expand(P5 - cyy*hE1)
    linp = sp.Poly(lin, y)
    assert linp.degree() == 1
    Bc = linp.coeff_monomial(y); Ac = linp.coeff_monomial(1)
    q2, P2 = qr((x+105)*lin - Bc*hA)
    assert not P2.has(y)
    # Bezout over Q(s)/(s^2-d): solve U (deg 2), V (deg 3) with U P1 + V P2 = c (x - x0)
    K = sp.QQ.algebraic_field(sp.sqrt(d))
    rt = sp.sqrt(d)
    p1 = sp.Poly(P1.subs(s, rt), x, domain=K); p2 = sp.Poly(P2.subs(s, rt), x, domain=K)
    U, V, Gc = sp.gcdex(p1, p2)
    Gc = sp.Poly(Gc, x, domain=K)
    assert Gc.degree() == 1, Gc
    # express U, V with s
    def back(p):
        ex = 0
        for (k,), c in p.terms():
            c = sp.nsimplify(K.to_sympy(c) if not isinstance(c, sp.Expr) else c)
            c = sp.expand(c)
            # write c = u + v*sqrt(d)
            v = sp.simplify(c.coeff(rt)) if c.has(rt) else 0
            u = sp.simplify(c - v*rt)
            ex += (u + v*s)*x**k
        return sp.expand(ex)
    Us, Vs = back(sp.Poly(U, x, domain=K)), back(sp.Poly(V, x, domain=K))
    # clear denominators
    allc = sp.Poly(Us, x, s).coeffs() + sp.Poly(Vs, x, s).coeffs()
    L = sp.ilcm(*[c.q for c in allc])
    Us, Vs = sp.expand(L*Us), sp.expand(L*Vs)
    allc = sp.Poly(Us, x, s).coeffs() + sp.Poly(Vs, x, s).coeffs()
    gg = sp.igcd(*[c.p for c in allc])
    Us, Vs = sp.expand(Us/gg), sp.expand(Vs/gg)
    qW, rem = qr(Us*P1 + Vs*P2)
    remp = sp.Poly(rem, x)
    assert remp.degree() == 1
    lead = remp.coeff_monomial(x); const = remp.coeff_monomial(1)
    # rem = lead*(x - x0) with lead in Q(s); multiply by conjugate to make integer
    lp = sp.Poly(lead, s); la, lb = lp.coeff_monomial(1), lp.coeff_monomial(s)
    conj = la - lb*s
    N = sp.expand(la**2 - d*lb**2)
    Us2, Vs2 = sp.expand(conj*Us), sp.expand(conj*Vs)
    # reduce Us2, Vs2 mod s^2-d? keep as is (degree 2 in s) -- reduce to keep linear in s
    Us2 = qr(Us2)[1]; Vs2 = qr(Vs2)[1]
    allc = sp.Poly(Us2, x, s).coeffs() + sp.Poly(Vs2, x, s).coeffs()
    gg = sp.igcd(*[c.p for c in allc] + [N.p if hasattr(N,'p') else int(N)])
    qW2, rem2 = qr(Us2*P1 + Vs2*P2)
    rem2 = sp.expand(rem2)
    cN = sp.Poly(rem2, x).coeff_monomial(x)
    assert cN.is_Rational, cN
    assert sp.expand(rem2 - cN*(x - x0)) == 0, sp.expand(rem2 - cN*(x-x0))
    # normalise by gcd of all integer coefficients
    allc = sp.Poly(Us2, x, s).coeffs() + sp.Poly(Vs2, x, s).coeffs() + [cN]
    gg = sp.igcd(*[c.p for c in allc])
    Us2, Vs2, qW2, cN = sp.expand(Us2/gg), sp.expand(Vs2/gg), sp.expand(qW2/gg), cN/gg
    if cN < 0: Us2, Vs2, qW2, cN = -Us2, -Vs2, -qW2, -cN
    assert sp.expand(cN*(x - x0) - (Us2*P1 + Vs2*P2 - qW2*hs)) == 0
    # y
    ap = sp.Poly(sp.expand(x0 + 105), s); a0, a1 = ap.coeff_monomial(1), ap.coeff_monomial(s)
    cj = a0 - a1*s; Ny = a0**2 - d*a1**2
    tgt = sp.expand(Ny*(y - y0) - cj*hA)
    qx, rx = sp.div(tgt, x - x0, x)
    qs, rs = sp.div(sp.expand(rx), hs, s)
    assert sp.expand(rs) == 0, rs
    assert sp.expand(Ny*(y - y0) - (cj*hA + qx*(x - x0) + qs*hs)) == 0
    # final checks of intermediate identities (as polynomial identities)
    assert sp.expand(P1 - ((x+105)**2*hE1 - ((x+105)*y + R + x + 105)*hA - q1*hs)) == 0
    assert sp.expand(P2 - ((x+105)*(P5 - cyy*hE1) - Bc*hA - q2*hs)) == 0
    assert sp.expand(nu**4 - nu4 - c4*hs) == 0 and sp.expand(nu**6 - nu6 - c6*hs) == 0
    # check target is root, on curve
    assert qr(P1.subs(x, x0))[1] == 0 and qr(P2.subs(x, x0))[1] == 0
    assert qr(hE1.subs({x: x0, y: y0}))[1] == 0 and qr(hA.subs({x: x0, y: y0}))[1] == 0
    P = lambda z: lean(z)
    nuL = P(nu)
    txt = f"""theorem heegner_algebra_{name} {{s g F G E W a b D : ℂ}} (hs : s ^ 2 = {d}) (hg : g ≠ 0)
    (h1 : F = -a / 120 - 299 / 125 * g ^ 2 + 121 / 250 * (g * E) + 121 / 12000 * E ^ 2)
    (h2 : W = -121 / 120 * b - 299 / 125 * g ^ 2 + 121 / 250 * (g * E) + 121 / 12000 * E ^ 2)
    (h3 : F * (g * E) - 16 * (g ^ 2 * (g * E)) = -34 * (F * g ^ 2) - 61 * g ^ 4 + 5 * G)
    (h4 : 2 * D = -34 * (F ^ 2 * g ^ 2) - 485 * (F * g ^ 4) + 1823 * g ^ 6 - F * G -
      105 * (g ^ 2 * G))
    (h5 : 2 * (F ^ 2 * W) - 64 * (F * g ^ 2 * W) + 512 * (g ^ 4 * W) =
      32 * (F ^ 2 * g ^ 2) + 428 * (F * g ^ 4) - 399 * g ^ 6 - 121 * (g ^ 2 * G))
    (h6 : G ^ 2 = g ^ 2 * (4 * F ^ 3 - 4 * F ^ 2 * g ^ 2 - 40 * F * g ^ 4 - 79 * g ^ 6))
    (h7 : D = ({nuL}) ^ 6 * g ^ 6) (h8 : a = ({nuL}) ^ 4 * b) :
    F / g ^ 2 = {P(x0)} ∧ (G / g ^ 4 - 1) / 2 = {P(y0)} := by
  obtain ⟨x, rfl⟩ : ∃ x, F = x * g ^ 2 := ⟨F / g ^ 2, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, G = (2 * y + 1) * g ^ 4 := ⟨(G / g ^ 4 - 1) / 2, by field_simp; ring⟩
  obtain ⟨e, rfl⟩ : ∃ e, E = e * g := ⟨E / g, by field_simp⟩
  obtain ⟨w, rfl⟩ : ∃ w, W = w * g ^ 2 := ⟨W / g ^ 2, by field_simp⟩
  have cancel : ∀ (k : ℕ) (P : ℂ), g ^ k * P = 0 → P = 0 :=
    fun k P h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero k hg)
  have hν4 : ({nuL}) ^ 4 = {P(nu4)} := by linear_combination ({P(c4)}) * hs
  have hν6 : ({nuL}) ^ 6 = {P(nu6)} := by
    linear_combination ({P(c6)}) * hs
  -- the curve
  have hE1 : y ^ 2 + y - (x ^ 3 - x ^ 2 - 10 * x - 20) = 0 :=
    cancel 8 _ (by linear_combination h6 / 4)
  -- `Δ = ν⁶g⁶`, expressing `(x + 105)y` in terms of `x`
  have hA : (x + 105) * y - ({P(R)}) = 0 :=
    cancel 6 _ (by linear_combination (1 / 2 : ℂ) * h4 - h7 - g ^ 6 * hν6)
  -- `E₂*`, `E₄(11z)`, and `E₄(τ) = ν⁴E₄(11τ)`
  have hIe : (x - 16) * e - (-34 * x - 56 + 10 * y) = 0 := cancel 4 _ (by linear_combination h3)
  have hIW : (x - 16) ^ 2 * w - (16 * x ^ 2 + 214 * x - 260 - 121 * y) = 0 :=
    cancel 6 _ (by linear_combination h5 / 2)
  have hK : x + 299 / 125 - 121 / 250 * e - 121 / 12000 * e ^ 2 -
      ({P(nu4)}) / 121 * (w + 299 / 125 - 121 / 250 * e - 121 / 12000 * e ^ 2) = 0 :=
    cancel 2 _ (by linear_combination h1 - ({P(nu4)}) / 121 * h2 - 1 / 120 * h8 - b / 120 * hν4)
  -- degree-5 polynomial in `x` from the curve and `hA`
  have hP1 : {P(P1)} = 0 := by
    linear_combination (x + 105) ^ 2 * hE1 -
      ((x + 105) * y + ({P(R)}) + x + 105) * hA - ({P(q1)}) * hs
  -- eliminate `e, w`, then `y²` via `hE1`, then `y` via `hA` to get a degree-4 polynomial in `x`
  have hP5 : {P(P5)} = 0 := by
    linear_combination {den} * (x - 16) ^ 2 * hK + ({P(sp.expand(den*nu4))}) / 121 * hIW +
      (({P(cof_e[0])}) * ((x - 16) * e + (-34 * x - 56 + 10 * y)) +
        ({P(cof_e[1])}) * (x - 16)) * hIe
  have hP2 : {P(P2)} = 0 := by
    linear_combination (x + 105) * (hP5 - ({P(cyy)}) * hE1) -
      ({P(Bc)}) * hA - ({P(q2)}) * hs
  -- Bézout certificate for `GCD(P1, P2) = x − x₀`
  have hxD : ({cN} : ℂ) * (x - ({P(x0)})) = 0 := by
    linear_combination
      (({P(Us2)}) : ℂ) * hP1 +
      (({P(Vs2)}) : ℂ) * hP2 -
      (({P(qW2)}) : ℂ) * hs
  have hx : x - ({P(x0)}) = 0 := by linear_combination hxD / {cN}
  have hyD : ({Ny} : ℂ) * (y - ({P(y0)})) = 0 := by
    linear_combination
      ({P(cj)}) * hA + ({P(qx)}) * hx + ({P(qs)}) * hs
  have hy : y - ({P(y0)}) = 0 := by linear_combination hyD / {Ny}
  refine ⟨?_, ?_⟩
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hg)]
    linear_combination hx
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero 4 hg)]
    linear_combination hy
"""
    return txt

# --- line wrapping for the Lean text ---
def wrap_line(line, width=100):
    if len(line) <= width: return [line]
    indent = len(line) - len(line.lstrip())
    cont = " " * (indent + 4)
    out = []
    cur = line
    first = True
    while len(cur) > width:
        # find last break position (after ' +' or ' -' or ' *' followed by space) before width
        best = -1
        for i in range(min(width, len(cur) - 1), indent + 8, -1):
            if cur[i] == ' ' and cur[i-1] in '+-' and cur[i-2] == ' ':
                best = i; break
        if best == -1:
            for i in range(min(width, len(cur) - 1), indent + 8, -1):
                if cur[i] == ' ' and cur[i-1] in '*=' and cur[i-2] == ' ':
                    best = i; break
        if best == -1:
            for i in range(min(width, len(cur) - 1), indent + 8, -1):
                if cur[i] == ' ':
                    best = i; break
        assert best != -1, cur
        out.append(cur[:best].rstrip())
        cur = cont + cur[best+1:]
    out.append(cur)
    return out
def wrap(text, width=100):
    res = []
    for line in text.split("\n"):
        res.extend(wrap_line(line, width))
    return "\n".join(res)


# --- numerics ---
def eta(t):
    return mp.exp(2j * mp.pi * t / 24) * mp.qp(mp.exp(2j * mp.pi * t))


def E2f(t):
    qq = mp.exp(2j * mp.pi * t)
    return 1 - 24 * mp.nsum(lambda n: n * qq ** n / (1 - qq ** n), [1, mp.inf])


def E4f(t):
    qq = mp.exp(2j * mp.pi * t)
    return 1 + 240 * mp.nsum(lambda n: n ** 3 * qq ** n / (1 - qq ** n), [1, mp.inf])


def XY(tq):
    gv = eta(tq) ** 2 * eta(11 * tq) ** 2
    ev = E2f(tq) - 11 * E2f(11 * tq)
    F4 = (-E4f(tq) / 120 - mp.mpf(299) / 125 * gv ** 2 + mp.mpf(121) / 250 * gv * ev
          + mp.mpf(121) / 12000 * ev ** 2)
    X = F4 / gv ** 2
    Dg = (eta(tq) / eta(11 * tq)) ** 12
    return X, (-17 * X ** 2 - 243 * X + 859 - Dg) / (X + 105)


# --- exact arithmetic on E and on the twist ---
def red(ex, D):
    return sp.expand(sp.rem(sp.expand(ex), s ** 2 - D, s))


def inv(ex, D):
    p = sp.Poly(red(ex, D), s)
    a0, a1 = p.coeff_monomial(1), p.coeff_monomial(s)
    return (a0 - a1 * s) / (a0 * a0 - D * a1 * a1)


def addE(P, Q_, D):
    (x1, y1), (x2, y2) = P, Q_
    lam = red((y2 - y1) * inv(x2 - x1, D), D)
    x3 = red(lam ** 2 + 1 - x1 - x2, D)
    return (x3, red(-(lam * (x3 - x1) + y1) - 1, D)), lam


DATA = {  # D: (b of the form [11, b, c], (X, Y), minus part on the twist)
    -7: (9, ((1 - s) / 2, -2 - 2 * s), (36, 484)),
    -8: (6, (-3 + s / 2, 3 + Q(3, 2) * s), (-28, 968)),
    -19: (5, (-7 + 2 * s, 37 + 2 * s), (Q(1065, 4), Q(33517, 8))),
    -43: (1, (53 + 4 * s, -347 - 44 * s), (Q(769209, 16), Q(675794317, 64))),
}

if __name__ == "__main__":
    mp.mp.dps = 60
    for D, (bq, (X0, Y0), (U0, V0)) in DATA.items():
        # s = sqrt(D); for D = -8 this is 2 sqrt(-2)
        tq = (-bq + mp.sqrt(-D) * 1j) / 22
        X, Y = XY(tq)
        sv = mp.sqrt(-D) * 1j
        cx, cy = sp.Poly(X0, s), sp.Poly(Y0, s)
        Xe = mp.mpf(cx.coeff_monomial(1)) + mp.mpf(cx.coeff_monomial(s)) * sv
        Ye = mp.mpf(cy.coeff_monomial(1)) + mp.mpf(cy.coeff_monomial(s)) * sv
        assert abs(X - Xe) < mp.mpf("1e-45") and abs(Y - Ye) < mp.mpf("1e-45")
        print(f"D = {D}: X(tau_Q) = {mp.nstr(X, 25)}, Y(tau_Q) = {mp.nstr(Y, 25)}  =  ({X0}, {Y0})")
        # on the curve; plus part; minus part on the twist
        assert red(Y0 ** 2 + Y0 - (X0 ** 3 - X0 ** 2 - 10 * X0 - 20), D) == 0
        Pb = (X0.subs(s, -s), Y0.subs(s, -s))
        plus, _ = addE((X0, Y0), Pb, D)
        assert plus == (16, -61), plus
        minus, _ = addE((X0, Y0), (Pb[0], -Pb[1] - 1), D)
        U, V = red(4 * D * minus[0], D), red(4 * D * s * (2 * minus[1] + 1), D)
        assert (U, V) == (U0, V0), (U, V)
        assert V ** 2 == U ** 3 - 4 * D * U ** 2 - 160 * D ** 2 * U - 1264 * D ** 3
        print(f"   P + conj(P) = (16, -61);  psi(P - conj P) = ({U}, {V}) on E^({D})")
    for d, nu, x0, y0, name in ((-19, (5 + s) / 2, -7 + 2 * s, 37 + 2 * s, "neg19"),
                                (-43, (1 + s) / 2, 53 + 4 * s, -347 - 44 * s, "neg43")):
        txt = wrap(gen(d, nu, x0, y0, name))
        print(f"certificate heegner_algebra_{name}: all identities verified")
        if "--write" in sys.argv:
            open(f"heegner_algebra_{name}.lean.txt", "w").write(txt)
    print("OK")
