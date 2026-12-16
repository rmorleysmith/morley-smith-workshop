"""The exact numbers of the 2-descent files of a rank-two twist (RankTwoTwist/L<N>, P<pair>/Descent*).

For the level N: the cubic m(t) of the field K (the 2-division field of E0), the root X0(t) of the
short cubic f0 of E0 in K, the primes above N (ramified P, unramified Q) with generators and the unit
relating P^2 Q to N, the N-adic root t_N of m at Q, the valuation certificate v_N(Q(t_N)) = 1.
For the pair (N, q): d = -q, W : Y^2 = f(X) = d^3 f0(X/d), T = d X0(t), t = (T^2 + b T + c)/a as a
rational function of T, the linear-combination quotients used in the Lean proofs, the residues at N
and at the chosen q-adic root, the primes above q with their non-membership certificates.

All identities are checked here in exact arithmetic over Q (polynomial division with zero remainder).
Run: ~/Math/.venv/bin/python -I level_numbers.py <pair>
"""
import sys
from fractions import Fraction as Fr

LEVEL = {
    67: dict(m=[5, -3, -1], f0=[-1328, -192, 4], X0=[-4, -6, 2],
             P=[-7, -1, 1], Q=[1, 1, 1], eta=[2, 1, 0]),
    11: dict(m=[2, 0, -2], f0=[-1264, -160, -4], X0=[0, -14, 8],
             P=[-3, 0, 1], Q=[-1, -2, 2], eta=[1, -1, 0]),
    109: dict(m=[-4, 1, 0], f0=[-448, -128, -3], X0=[3, 4, 3],
              P=[21, 9, 7], Q=[-3, 16, -10], eta=[5, -5, 1], pi=[2, 1, 1]),
}


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pscale(a, c):
    return [c * x for x in a]


def pmul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def pdivmod(a, b):
    a = [Fr(x) for x in a]
    b = [Fr(x) for x in trim(b)]
    q = [Fr(0)] * max(1, len(a) - len(b) + 1)
    r = a[:]
    for i in range(len(a) - len(b), -1, -1):
        c = r[i + len(b) - 1] / b[-1]
        q[i] = c
        for j, y in enumerate(b):
            r[i + j] -= c * y
    return trim(q), trim(r)


def compose(p, s):
    """p(s(t)) for polynomials given low-to-high."""
    out = [0]
    pw = [1]
    for c in p:
        out = padd(out, pscale(pw, c))
        pw = pmul(pw, s)
    return out


def ev(p, x, mod=None):
    v = 0
    for c in reversed(p):
        v = v * x + c
        if mod:
            v %= mod
    return v


def monic(c):
    return c + [1]


def show(p, var="θ"):
    terms = []
    for i in range(len(p) - 1, -1, -1):
        c = p[i]
        if c == 0:
            continue
        mono = "" if i == 0 else (var if i == 1 else f"{var} ^ {i}")
        cs = str(c)
        terms.append(cs if not mono else f"{cs} * {mono}")
    return " + ".join(terms).replace("+ -", "- ") or "0"


def run(key):
    N, q = int(key.split("m")[0]), int(key.split("m")[1])
    L = LEVEL[N]
    m, f0, X0 = monic(L["m"]), monic(L["f0"]), L["X0"]
    d = -q
    # f0(X0(t)) = 0 mod m
    _, r = pdivmod(compose(f0, X0), m)
    assert r == [0], r
    fW = [d ** 3 * f0[0], d * d * f0[1], d * f0[2], 1]
    T = pscale(X0, d)
    # t as a rational function of T: t = A(T)/den, from inverting T = d X0(t) in K = Q[T]/(fW)
    # solve t = a2 T^2 + a1 T + a0 mod m by linear algebra on 1, T, T^2 in Q[t]/(m)
    T2 = pdivmod(pmul(T, T), m)[1]
    basis = [[1, 0, 0], (T + [0, 0])[:3], (T2 + [0, 0, 0])[:3]]
    # find a0, a1, a2 with a0*1 + a1*T + a2*T^2 = t
    import itertools
    M = [[Fr(basis[j][i]) for j in range(3)] + [Fr(1 if i == 1 else 0)] for i in range(3)]
    for c in range(3):
        p = next(r_ for r_ in range(c, 3) if M[r_][c] != 0)
        M[c], M[p] = M[p], M[c]
        for r_ in range(3):
            if r_ != c and M[r_][c] != 0:
                f = M[r_][c] / M[c][c]
                M[r_] = [x - f * y for x, y in zip(M[r_], M[c])]
    a = [M[i][3] / M[i][i] for i in range(3)]
    den = 1
    for x in a:
        den = den * x.denominator // __import__("math").gcd(den, x.denominator)
    A = [int(x * den) for x in a]
    print(f"[{key}] f_W = X^3 + {fW[2]} X^2 + {fW[1]} X + {fW[0]};  T = {show(T)}")
    print(f"  θ = ({show(A[::-1][::-1], 'T')}) / {den}")
    # checks: m(A(T)/den) = c1(T) fW(T), and T - dX0(A/den) = c2(T) fW(T)
    tT = [Fr(x, den) for x in A]
    c1, r1 = pdivmod(compose(m, tT), fW)
    assert r1 == [0]
    c2, r2 = pdivmod(padd([0, 1], pscale(compose(T, tT), -1)), fW)
    assert r2 == [0]
    print("  m(θ(T)) = c1 * fW, c1 =", c1)
    print("  T - Tpoly(θ(T)) = c2 * fW, c2 =", c2)
    # ev identity: A(e(t)) - den t = c3(t) m(t), e(t) = T as poly of t
    c3, r3 = pdivmod(padd(compose(A, T), [0, -den]), m)
    assert r3 == [0]
    print("  A(T(θ)) - den θ = c3 * m, c3 =", c3)
    # primes above N
    P, Q = L["P"], L["Q"]
    PPQ = pdivmod(pmul(pmul(P, P), Q), m)[1]
    print("  P^2 Q mod m =", PPQ)
    # N-adic root at Q
    roots = [x for x in range(N) if ev(m, x, N) == 0]
    tN = [x for x in roots if ev(Q, x, N) == 0]
    print("  roots of m mod N:", roots, " root at Q:", tN, " m'(tN) =", ev([m[1], 2 * m[2], 3], tN[0]))
    # q-adic data
    rq = [x for x in range(q) if ev(m, x, q) == 0]
    print("  roots of m mod q:", rq)
    return dict(fW=fW, T=T, A=A, den=den, c1=c1, c2=c2, c3=c3)


def level_data(N):
    """The numbers of L<N>/Local<N>.lean: P^2 Q = N v, the cofactor w = N/Q, the root theta_Q at Q,
    e0 = X0(theta_Q), f0(X0) = c m, and the non-membership combinations of P and Q."""
    import cypari2
    pari = cypari2.Pari()
    L = LEVEL[N]
    m = monic(L["m"])
    M = show(m, "y")
    P, Q, X0 = L["P"], L["Q"], L["X0"]
    v = pari(f"lift(Mod({show(pmul(pmul(P, P), Q), 'y')}, {M}) / {N})")
    vl = [int(v.polcoef(i)) for i in range(3)]
    c, r = pdivmod(padd(pmul(pmul(P, P), Q), pscale(vl, -N)), m)
    assert r == [0]
    print(f"[L{N}] P^2 Q = {N} ({show(vl)}) + ({show([int(x) for x in c])}) m")
    w = pari(f"lift(Mod({N}, {M}) / Mod({show(Q, 'y')}, {M}))")
    wl = [int(w.polcoef(i)) for i in range(3)]
    c, r = pdivmod(padd(pmul(Q, wl), [-N]), m)
    assert r == [0]
    tN = [x for x in range(N) if ev(m, x, N) == 0 and ev(Q, x, N) == 0][0]
    print(f"[L{N}] w = N/Q = {show(wl)} (≡ {ev(wl, tN, N)}), Q w - N = ({show([int(x) for x in c])}) m")
    print(f"[L{N}] thetaQ ≡ {tN}, m'(thetaQ) = {3 * tN * tN + 2 * m[2] * tN + m[1]}, P(thetaQ) ≡ {ev(P, tN, N)}")
    c, r = pdivmod(compose(monic(L["f0"]), X0), m)
    assert r == [0]
    print(f"[L{N}] e0 = X0(thetaQ) ≡ {ev(X0, tN, N)}, f0(X0) = ({show([int(x) for x in c])}) m")
    tP = [x for x in range(N) if ev(m, x, N) == 0 and ev(P, x, N) == 0][0]

    def combo(a, pi, root):
        n = ev(a, root, N)
        n = n - N if n > N // 2 else n
        x = pari(f"lift(Mod({show(a, 'y')} - ({n}), {M}) / Mod({show(pi, 'y')}, {M}))")
        beta = [-int(x.polcoef(i)) for i in range(3)]
        kk, rr = pdivmod(padd(padd(a, pmul(beta, pi)), [-n]), m)
        assert rr == [0]
        return n, show(beta), show([int(x) for x in kk])
    print(f"[L{N}] P ∉ (Q): n, β, k =", combo(P, Q, tN))
    print(f"[L{N}] Q ∉ (P): n, β, k =", combo(Q, P, tP))


def descent_data(key):
    """Every number of the files P<key>/Descent*.lean beyond `run`: the place N (root e of f, the
    double root, f'(e)), the place q (chosen root of m with the unit eta non-good there), the primes
    above q with their product relation and the non-membership combinations."""
    import math
    import cypari2
    pari = cypari2.Pari()
    N, q = int(key.split("m")[0]), int(key.split("m")[1])
    L = LEVEL[N]
    m = monic(L["m"])
    X0 = L["X0"]
    d = -q
    fW = [d ** 3 * monic(L["f0"])[0], d * d * monic(L["f0"])[1], d * monic(L["f0"])[2], 1]
    M = show(m, "y")
    out = {}
    # place N: theta_Q root at the unramified prime Q, e0 = X0(theta_Q), eW = d e0
    tN = [x for x in range(N) if ev(m, x, N) == 0 and ev(L["Q"], x, N) == 0][0]
    e0 = ev(X0, tN, N)
    eW = (d * e0) % N
    roots = [x for x in range(N) if ev(fW, x, N) == 0]
    dbl = [x for x in roots if x != eW]
    fp = (3 * eW * eW + 2 * fW[2] * eW + fW[1]) % N
    assert len(dbl) == 1 and fp != 0
    out["N"] = dict(thetaQ=tN, e0=e0, eW=eW, double_root=dbl[0], fprime_e=fp, eW_lincomb=d ** 3)
    # place q: g(U) = f(qU)/q^3, u = -X0(theta_q) (e = q u), k = g'(u); eta = theta + 2
    g = [fW[0] // q ** 3, fW[1] // q ** 2, fW[2] // q, 1]
    assert [fW[0], fW[1], fW[2]] == [g[0] * q ** 3, g[1] * q ** 2, g[2] * q]
    eta = L["eta"]
    sq = {(x * x) % q for x in range(1, q)}
    choices = []
    for r in range(q):
        if ev(m, r, q) != 0:
            continue
        mp = (3 * r * r + 2 * m[2] * r + m[1]) % q
        u = (-ev(X0, r, q)) % q
        k = (3 * u * u + 2 * g[2] * u + g[1]) % q
        et = ev(eta, r, q)
        good = et in sq or (et * pow(k, -1, q)) % q in sq if k else None
        choices.append(dict(root=r, mprime=mp, u=u, k=k, eta=et, eta_good=good))
    out["q"] = dict(g=g, roots=choices)
    uq = pscale(X0, -1)
    cu, ru = pdivmod(compose(g, uq), m)
    assert ru == [0]
    print(f"[{key}] u = {show(uq)}, g(u) = ({show([int(x) for x in cu])}) m")
    print(f"[{key}] place N:", out["N"])
    print(f"[{key}] g = U^3 + {g[2]} U^2 + {g[1]} U + {g[0]}")
    for c in choices:
        print(f"[{key}] place q root:", c)
    # primes above q
    K = pari.nfinit(M)
    dec = pari.idealprimedec(K, q)
    bnf = pari.bnfinit(M, 1)
    gens = []
    for P in dec:
        ok, gen = pari.bnfisprincipal(bnf, P, 1)
        if any(int(x) for x in ok):
            raise SystemExit("non-principal prime")
        gp = pari.lift(pari.nfbasistoalg(K, gen))
        gl = [int(gp.polcoef(i)) for i in range(3)]
        # vanish root mod q
        rt = [r for r in range(q) if ev(m, r, q) == 0 and ev(gl, r, q) == 0]
        nrm = int(pari.norm(pari.Mod(gp, M)))
        gens.append(dict(gen=gl, norm=nrm, root=rt))
        print(f"[{key}] prime above q:", show(gl), "norm", nrm, "theta ≡", rt)
    prod = pmul(pmul(gens[0]["gen"], gens[1]["gen"]), gens[2]["gen"])
    v = pari(f"lift(Mod({show(prod, 'y')}, {M}) / {q})")
    vl = [int(v.polcoef(i)) for i in range(3)]
    quo, r = pdivmod(padd(prod, pscale(vl, -q)), m)
    assert r == [0]
    print(f"[{key}] product = {q} * ({show(vl)}),  product - {q} v = ({show([int(c) for c in quo])}) m")

    def combo(a, pi, root):
        n = ev(a, root, q)
        n = n - q if n > q // 2 else n
        x = pari(f"lift(Mod({show(a, 'y')} - ({n}), {M}) / Mod({show(pi, 'y')}, {M}))")
        beta = [-int(x.polcoef(i)) for i in range(3)]
        kk, rr = pdivmod(padd(padd(a, pmul(beta, pi)), [-n]), m)
        assert rr == [0]
        return n, show(beta), show([int(c) for c in kk])
    for i, a in enumerate(gens):
        for j, b in enumerate(gens):
            if i != j:
                print(f"[{key}] π{i+1} ∉ (π{j+1}): n, β, k =", combo(a["gen"], b["gen"], b["root"][0]))
    return out


def two_adic_data(key):
    """The numbers of P<key>/Descent2.lean.  In the base change of A = Q[T]/(f) to a 2-adic field,
    β = A(T)/den (the generator θ) satisfies m(β) = 0 and T = Tβ(β) = t0 + t1 β + t2 β²; this prints
    T² in the basis 1, β, β², the inverse relations D·β, D·β² in the basis 1, T, T² with their
    determinant, the quotients of the identities den³ m(A/den) = Q f and
    den² T − (t0 den² + t1 den A + t2 A²) = Q2 f, and the residues of the point systems:
    x − T has β- and β²-coordinates (−t1, −t2), and at a root x of f the corrected representative
    x − T + fCofactor(x) has coordinates computed here as polynomials in x.
    For level 11, (2) = (θ)³ and η = 1 − β is treated modulo 4 (Index11.Descent); for level 109,
    the classes π = θ² + θ + 2 and πη = θ² + 3θ − 6 are checked modulo 8 for every system."""
    import math
    import itertools
    N, q = int(key.split("m")[0]), int(key.split("m")[1])
    L = LEVEL[N]
    m = monic(L["m"])
    d = -q
    f0 = monic(L["f0"])
    fW = [d ** 3 * f0[0], d * d * f0[1], d * f0[2], 1]
    a2, a4 = fW[2], fW[1]
    R = run(key)
    A, den = R["A"], R["den"]
    Tb = pscale(L["X0"], d)          # T as a polynomial in β
    Tb = Tb + [0] * (3 - len(Tb))
    kq, T2 = pdivmod(pmul(Tb, Tb), m)
    T2 = [int(x) for x in T2] + [0] * (3 - len(T2))
    print(f"[{key}] Tβ = {show(Tb, 'β')};  T² = {show(T2, 'β')} + ({show([int(x) for x in kq], 'β')}) m(β)")
    from fractions import Fraction as F
    cols = [[F(1), F(0), F(0)], [F(Tb[0]), F(Tb[1]), F(Tb[2])], [F(T2[0]), F(T2[1]), F(T2[2])]]
    Mx = [[cols[j][i] for j in range(3)] + [F(1 if i == 2 else 0)] for i in range(3)]
    for c in range(3):
        pr = next(r_ for r_ in range(c, 3) if Mx[r_][c] != 0)
        Mx[c], Mx[pr] = Mx[pr], Mx[c]
        for r_ in range(3):
            if r_ != c and Mx[r_][c] != 0:
                fct = Mx[r_][c] / Mx[c][c]
                Mx[r_] = [x - fct * y for x, y in zip(Mx[r_], Mx[c])]
    x = [Mx[i][3] / Mx[i][i] for i in range(3)]
    den2 = 1
    for v in x:
        den2 = den2 * v.denominator // math.gcd(den2, v.denominator)
    B = [int(v * den2) for v in x]
    print(f"[{key}] {den}·β = {show(A, 'T')};  {den2}·β² = {show(B, 'T')}")
    D = den * den2 // math.gcd(den, den2)
    a = [D // den * c for c in A]
    b = [D // den2 * c for c in B]
    print(f"[{key}] common: {D}·β = {show(a, 'T')};  {D}·β² = {show(b, 'T')}")
    print(f"[{key}] T-coords: const = {D} c0 + {a[0]} c1 + {b[0]} c2; T: {a[1]} c1 + {b[1]} c2;"
          f" T²: {a[2]} c1 + {b[2]} c2")
    det = a[1] * b[2] - a[2] * b[1]
    print(f"[{key}] det = {det}")
    print(f"[{key}] point system: coordinates of x − T at β, β²: {-Tb[1]}, {-Tb[2]}"
          f"  (mod 8: {(-Tb[1]) % 8}, {(-Tb[2]) % 8})")
    P = A
    m0, m1, m2 = m[0], m[1], m[2]
    lhs = padd(padd(padd(pmul(pmul(P, P), P), pscale(pmul(P, P), m2 * den)),
                    pscale(P, m1 * den * den)), [m0 * den ** 3])
    Q, r = pdivmod(lhs, fW)
    assert r == [0]
    print(f"[{key}] P³ + {m2}·{den}·P² + {m1}·{den}²·P + {m0}·{den}³ = ({show([int(x) for x in Q], 'T')}) f")
    t0, t1, t2 = Tb
    lhs2 = padd(padd(padd(pscale(pmul(P, P), -t2), pscale(P, -t1 * den)), [0, den * den]),
                [-t0 * den * den])
    Q2, r2 = pdivmod(lhs2, fW)
    assert r2 == [0]
    print(f"[{key}] {den}²·T − ({t0}·{den}² + {t1}·{den}·P + {t2}·P²) = ({show([int(x) for x in Q2], 'T')}) f")
    # x − T + fCofactor(x) = x − T + T² + (x + a2) T + (x² + a2 x + a4), coordinates in x
    tor = [[-Tb[0] + T2[0] + a2 * Tb[0] + a4, 1 + Tb[0] + a2, 1],
           [-Tb[1] + T2[1] + a2 * Tb[1], Tb[1], 0],
           [-Tb[2] + T2[2] + a2 * Tb[2], Tb[2], 0]]
    print(f"[{key}] x − T + fCofactor x = ({show(tor[0], 'x')}) + ({show(tor[1], 'x')}) β"
          f" + ({show(tor[2], 'x')}) β²")
    if N != 109:
        return
    roots8 = [r_ for r_ in range(8) if ev(fW, r_, 8) == 0]
    print(f"[{key}] roots of f modulo 8: {roots8}")
    systems = [("point", (-Tb[1] % 8, -Tb[2] % 8))] + \
        [(f"root x ≡ {r_}", (ev(tor[1], r_, 8), ev(tor[2], r_, 8))) for r_ in roots8]

    def forms(alpha):
        # alpha * (U + V β + W β²)², coefficient of U^i V^j W^k at each power of β
        out = [{}, {}, {}]
        mon = {(2, 0, 0): [1], (0, 2, 0): [0, 0, 1], (0, 0, 2): [0, 0, 0, 0, 1],
               (1, 1, 0): [0, 2], (1, 0, 1): [0, 0, 2], (0, 1, 1): [0, 0, 0, 2]}
        for e, poly in mon.items():
            rem = pdivmod(pmul(alpha, poly), m)[1]
            rem = [int(x) for x in rem] + [0] * (3 - len(rem))
            for i in range(3):
                out[i][e] = rem[i]
        return out

    def ev_form(g, a_, b_, c_):
        return sum(cf * a_ ** e[0] * b_ ** e[1] * c_ ** e[2] for e, cf in g.items()) % 8

    classes = {"pi": L["pi"], "pieta": [int(x) for x in pdivmod(pmul(L["pi"], L["eta"]), m)[1]]}
    for name, alpha in classes.items():
        g = forms(alpha)
        print(f"[{key}] {name} = {show(alpha, 'θ')}: forms {g}")
        trip = list(itertools.product(range(8), repeat=3))
        one_odd = not any(ev_form(g[0], *t) == 1 and ev_form(g[1], *t) == 0 and ev_form(g[2], *t) == 0
                          for t in trip)
        one_even = all(all(c_ % 2 == 0 for c_ in t) for t in trip
                       if ev_form(g[0], *t) in (0, 4) and ev_form(g[1], *t) == 0 and ev_form(g[2], *t) == 0)
        print(f"     one: odd {one_odd}, even {one_even}")
        assert one_odd and one_even
        for sname, (R1, R2) in systems:
            odd = not any(ev_form(g[1], *t) == R1 and ev_form(g[2], *t) == R2 for t in trip)
            even = all(all(c_ % 2 == 0 for c_ in t) for t in trip
                       if (ev_form(g[1], *t), ev_form(g[2], *t)) in ((0, 0), ((4 * R1) % 8, (4 * R2) % 8)))
            print(f"     {sname}: (R1, R2) = ({R1}, {R2}), odd {odd}, even {even}")
            assert odd and even

if __name__ == "__main__":
    for key in sys.argv[1:]:
        if key.startswith("L"):
            level_data(int(key[1:]))
        elif key.startswith("two:"):
            two_adic_data(key[4:])
        else:
            run(key)
            descent_data(key)
