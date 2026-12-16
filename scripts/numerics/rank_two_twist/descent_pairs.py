"""Which local conditions cut the 2-Selmer group of each rank-two twist E = E0 (x) chi_{-q}
to dimension 2 (the sizing step of the descents in tau-track/TauTrack/RankTwoTwist/P*).

For each pair: the short model W : Y^2 = f(X) = X^3 + aX^2 + bX + c of E with integral
coefficients, its cubic field K = Q[X]/(f) (class number, units, fundamental unit), the
factorisation in K of 2, N, q, the subgroup G of K(S, 2) of square norm, the Kummer images
of the two generators (which span Sel_2 when Sha[2] = 0), and, for every subset of the local
conditions at N, q and the real place, the dimension of G cut by them.  The local images at
odd p are spanned by the Kummer images of sampled points of E(Q_p); the square class of an
element of a completion K_P (odd residue characteristic) is (v_P mod 2, residue a square).

Run: ~/Math/.venv/bin/python -I descent_pairs.py [key ...]
"""
import sys, itertools, random
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
gp = lambda s: pari(s)

BASE = {11: [0, -1, 1, -10, -20], 19: [0, 1, 1, -9, -15], 67: [0, 1, 1, -12, -21],
        109: [1, -1, 0, -8, -7]}
PAIRS = {"19m83": (19, 83), "11m47": (11, 47), "11m103": (11, 103), "67m83": (67, 83),
         "67m131": (67, 131), "109m59": (109, 59), "109m67": (109, 67)}


def rank_vecs(vs):
    """Rank over F_2 of a list of 0/1 tuples."""
    rows = [list(v) for v in vs]
    r, col, n = 0, 0, (len(rows[0]) if rows else 0)
    while r < len(rows) and col < n:
        piv = next((i for i in range(r, len(rows)) if rows[i][col] % 2), None)
        if piv is None:
            col += 1
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col] % 2:
                rows[i] = [(a + b) % 2 for a, b in zip(rows[i], rows[r])]
        r += 1
        col += 1
    return r


def in_span(v, vs):
    return rank_vecs(vs + [v]) == rank_vecs(vs)


def analyse(key):
    N, q = PAIRS[key]
    E0 = gp(f"ellinit({BASE[N]})")
    Et = gp(f"ellminimalmodel(ellinit(elltwist({BASE[N]}, {-q})))")
    coeffs = [int(gp(f"{Et}.a{i}")) for i in (1, 2, 3, 4, 6)]
    print(f"== {key}: E = {coeffs}, conductor {gp(f'ellglobalred({Et})[1]')}")
    a1, a2, a3, a4, a6 = coeffs
    # W : Y^2 = X^3 + b2 X^2 + 8 b4 X + 16 b6  (X = 4x + b2/... ), the integral short model
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    fpol = gp(f"x^3 + {b2}*x^2 + {8 * b4}*x + {16 * b6}")
    print("  W: Y^2 =", fpol, " (X = 4x, Y = 8y + 4(a1 x + a3))")
    print("  disc f =", gp(f"factor(poldisc({fpol}))"))
    rk = gp(f"ellrank({Et})")
    print("  ellrank [r, R, s]:", rk[0], rk[1], rk[2], " gens:", rk[3])
    gens = [gp(f"[4*({P}[1]), 8*({P}[2]) + 4*({a1}*({P}[1]) + {a3})]") for P in rk[3]]
    print("  generators on W:", gens)
    pol = gp(f"polredabs(subst({fpol}, x, y))")
    K = gp(f"bnfinit({pol}, 1)")
    print("  K: polredabs", pol, " disc", gp(f"{K}.disc"), " h", gp(f"{K}.no"),
          " fu", gp(f"lift({K}.fu)"), " N(fu)", gp(f"norm(Mod({K}.fu[1], {pol}))"))
    roots = gp(f"nfroots({K}, {fpol})")
    T = gp(f"Mod({roots[0]}, {pol})")
    print("  T =", gp(f"lift(Mod({T}, {pol}))"))
    S = [2, N, q]
    primes = []
    for p in S:
        dec = gp(f"idealprimedec({K}, {p})")
        for P in dec:
            g = gp(f"bnfisprincipal({K}, {P})")
            gen = gp(f"nfbasistoalg({K}, {g}[2])")
            primes.append((p, P, gen))
        print(f"  ({p}) =", [(int(P[2]), int(P[3])) for P in dec], "  [e, f]",
              " generators:", [gp(f"lift({gen})") for (pp, P, gen) in primes if pp == p])
    basis = [gp(f"Mod(-1, {pol})"), gp(f"{K}.fu[1]")] + [gen for (_, _, gen) in primes]
    names = ["-1", "eps"] + [f"pi[{p}:{i}]" for i, (p, _, _) in enumerate(primes)]

    def elt(vec):
        x = gp(f"Mod(1, {pol})")
        for k, b in zip(vec, basis):
            if k:
                x = x * b
        return x

    def normvec(vec):
        n = gp(f"norm({elt(vec)})")
        return tuple([0 if n > 0 else 1] + [int(gp(f"valuation({n}, {p})")) % 2 for p in S])

    modprs = {id(P): pari.nfmodprinit(K, P) for (_, P, _) in primes}

    def loc_class(x, p):
        out = []
        for (pp, P, gen) in primes:
            if pp != p:
                continue
            v = int(pari.nfeltval(K, x, P))
            u = x / gen ** v
            r = pari.nfmodpr(K, u, modprs[id(P)])
            out += [v % 2, 0 if pari.issquare(r) else 1]
        return tuple(out)

    def real_sign(x):
        rr = gp(f"polroots({pol})")
        real = [r for r in rr if abs(float(gp(f"imag({r})"))) < 1e-20][0]
        return 0 if float(gp(f"real(subst(lift({x}), y, {real}))")) > 0 else 1

    def kummer(X):
        return gp(f"Mod({X}, {pol}) - {T}")

    # local images at odd p from sampled points
    local = {}
    for p in (N, q):
        k = 2 if int(gp(f"#polrootspadic({fpol}, {p}, 5)")) == 3 else (
            1 if int(gp(f"#polrootspadic({fpol}, {p}, 5)")) == 1 else 0)
        img, rnd = [], random.Random(p)
        tries = 0
        while rank_vecs(img) < k and tries < 20000:
            tries += 1
            rts = pari.polrootspadic(fpol, p, 20)
            if len(rts) and rnd.random() < 0.7:
                e = pari.truncate(rts[rnd.randrange(len(rts))])
                X = e + pari(p) ** rnd.randint(0, 5) * rnd.randint(-3000, 3000)
            else:
                X = gp(f"{rnd.randint(-3000, 3000)} * {p}^{rnd.randint(-2, 3)}")
            fx = gp(f"subst({fpol}, x, {X})")
            if fx == 0:
                continue
            v = int(pari.valuation(fx, p))
            t = fx / pari(p) ** v
            if v % 2 or pari.kronecker(pari.numerator(t) * pari.denominator(t), p) != 1:
                continue
            img.append(loc_class(kummer(X), p))
        local[p] = img
        print(f"  local image at {p}: dim {rank_vecs(img)} (expected {k})")
    # G: square norm
    allvecs = list(itertools.product([0, 1], repeat=len(basis)))
    G = [v for v in allvecs if not any(normvec(v))]
    print("  #G =", len(G), " (dim", rank_vecs(list(G)), ")")
    # Kummer images of the generators
    sel = []
    for P in gens:
        x = kummer(P[0])
        vec = []
        for (pp, PP, gen) in primes:
            vec.append(int(gp(f"nfeltval({K}, {x}, {PP})")))
        print("   gen", P, "valuations at S:", vec)
        sel.append(x)
    conds = {"N": lambda x: loc_class(x, N), "q": lambda x: loc_class(x, q), "inf": real_sign}

    def ok(x, c):
        if c == "inf":
            return real_sign(x) == 0
        p = N if c == "N" else q
        return in_span(loc_class(x, p), local[p])

    for P, x in zip(gens, sel):
        print("   gen", P, "local ok:", {c: ok(x, c) for c in conds})
    for r in range(0, 4):
        for sub in itertools.combinations(conds, r):
            cut = [v for v in G if all(ok(elt(v), c) for c in sub)]
            print(f"  conditions {sub}: #G' = {len(cut)}")
    # parity data: which valuation coordinates are free in G
    for i, nm in enumerate(names):
        print(f"   basis {nm}: {gp(f'lift({basis[i]})')}, norm {gp(f'norm({basis[i]})')}")


if __name__ == "__main__":
    for key in (sys.argv[1:] or [k for k in PAIRS if k != "19m83"]):
        analyse(key)
