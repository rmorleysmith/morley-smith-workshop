"""The order of Sha of the inert quadratic twists as a squared lattice amplitude (exact).

Setting.  E is an optimal elliptic curve of prime conductor p with root number +1 and L(E, 1) != 0, and psi its
Brandt eigenvector on the left ideal classes O_1, ..., O_h of the maximal orders of B_{p,oo}, with weights
w_i = |O_i^x|/2 and Gross's ternary lattices S_i, all read from tau-track/TauTrack/TernarySplit.  For a negative
fundamental discriminant D with p inert in Q(sqrt D):

  e_i(D) = #{y in Z^3 : y^T S_i y = |D|} = #Emb(O_D, O_i)       (Gross's point, all embeddings),
  t_D    = sum_i psi_i e_i(D)                                    (the amplitude, normalised as in the Lean
                                                                  theorems GrossPrime.gross_formula_*).

The exact quantities computed for every such D with |D| <= DMAX:

  M_D = - sum_{a=1}^{|D|-1} chi_D(a) x^-({a/|D|, oo})            (Birch's twisted sum of the integral modular
                                                                  symbol x^- of E, PARI's msfromell, exact);
  u_D = the scaling factor of a change of variables from the twist model
        W_D : y^2 = x^3 + (b2 D/4) x^2 + (b4 D^2/2) x + b6 D^3/4 to a global minimal model of E^D (exact);
  c(E^D) = prod_l c_l(E^D), #E^D(Q)_tors (exact: Tate's algorithm and the torsion subgroup, PARI).

Asserted identities.

  (W)  r_E M_D = t_D^2 / (4 #E(Q)_tors Q(E))   for every D, exactly (rationals),
       with Q(E) = c(E)/#E(Q)_tors^2 = L(E, 1)/Omega(E) (Sha(E) = 1) and r_E the normalising rational of x^-,
       recognised once per curve from sqrt|D| L(E^D, 1) = r_E M_D Omega^-(E).  This is Gross's formula
       (Gross 1987, Prop. 11.2; corpus GrossPrime.gross_formula) in modular-symbol form, at every D.
  (S)  Sha_an(E^D) := Q(E^D) #tors(E^D)^2 / c(E^D),  Q(E^D) = r_E M_D / (|u_D| c_oo(E)),
       is the square of an integer at every D with t_D != 0 (Cassels), and
       #Sha_an(E^D) c(E^D) / #tors(E^D)^2 = kappa_E t_D^2 lambda(D),
       kappa_E = 1/(2 #E(Q)_tors Q(E)),  lambda(D) = 1/(2 c_oo(E) |u_D|),  exactly.
  (R)  t_D = 0 exactly when M_D = 0; there PARI's analytic rank of E^D is recorded (2 in every case found).

Recognised floats (tolerances explicit, used for recognition only, never as proof):
  - L(E, 1)/Omega(E) = Q(E), to 1e-30;
  - sqrt|D| Omega(E^D) = |u_D| c_oo(E^D) Omega^-(E) / c_oo(E)... in the form sqrt|D| Omega(E^D) / Omega^-(E) = |u_D|
    (c_oo(E^D) = c_oo(E) since Delta(E^D) = D^6 Delta(E)/u_D^12), to 1e-25, Omega^-(E) the least positive
    imaginary period of the Neron lattice (the period relation, Section 2 of docs/CORNERS-SHA-AMPLITUDE.md);
  - sqrt|D| L(E^D, 1) = r_E M_D Omega^-(E), PARI's lfun, to 1e-20 relative;
  - Sha_an(E^D) from PARI's lfun and ellbsd agrees with the exact value of (S), to 1e-12 relative.

Run from the workshop root (cypari2; about ten minutes at DMAX = 1000):
    python -I scripts/numerics/corners/sha_amplitude/sha_amplitude.py [DMAX] [--table FILE]

References (recalled): B. Gross, Heights and the special values of L-series (1987), Prop. 11.2; B. J. Birch, Elliptic
curves over Q: a progress report (1971) and Yu. Manin (1972) for the twisted modular-symbol sum; J.-L. Waldspurger
(1981); W. Kohnen and D. Zagier (1981); J. W. S. Cassels (1962) for the square; J. Tate (1975) for c_l.
"""
import glob
import os
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from math import gcd, isqrt

import cypari2

pari = cypari2.Pari()
pari.allocatemem(3 * 10 ** 9)
pari.default("realprecision", 57)

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", ".."))
TS = os.path.join(ROOT, "tau-track", "TauTrack", "TernarySplit")

# (p, eigenline index in TernarySplit, Cremona label, minimal Weierstrass coefficients)
CURVES = [
    (11, 0, "11a1", [0, -1, 1, -10, -20]),
    (17, 0, "17a1", [1, -1, 1, -1, -14]),
    (19, 0, "19a1", [0, 1, 1, -9, -15]),
    (67, 0, "67a1", [0, 1, 1, -12, -21]),
    (73, 0, "73a1", [1, -1, 0, 4, -3]),
    (89, 0, "89b1", [1, 1, 0, 4, 5]),
    (109, 0, "109a1", [1, -1, 0, -8, -7]),
    (113, 0, "113a1", [1, 1, 1, 3, -4]),
]

MSUM = pari("(M,x,D)->my(m=-D);-sum(a=1,m-1,kronecker(D,a)*mseval(M,x,[a/m,oo]))")
MINMODEL = pari("(W)->my(v);my(e=ellminimalmodel(W,&v));[e,v]")
LOCALC = pari("(E)->my(g=ellglobalred(E));vector(#g[5],i,[g[4][i,1],g[5][i][4]])")


def mat(s):
    rows = [r.strip() for r in s.replace("\n", " ").split(";")]
    return [[int(x) for x in r.split(",")] for r in rows]


def load(p):
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TS}/Q{p}[A-Z]*.lean")))
    w = [int(x) for x in re.search(rf"def w{p} : Fin \d+ → ℕ := !\[(.*?)\]", src).group(1).split(",")]
    S = [mat(re.search(rf"def S{p}_{i} : Matrix \(Fin 3\) \(Fin 3\) ℤ := !!\[(.*?)\]", src, re.S).group(1))
         for i in range(len(w))]
    psis = {}
    for c in range(4):
        m = re.search(rf"def psi{p}_{c} : Fin \d+ → ℤ := !\[(.*?)\]", src)
        if m:
            psis[c] = [int(x) for x in m.group(1).split(",")]
    return w, S, psis


def ternary_counts(S, top):
    g = pari.matrix(3, 3, [x for r in S for x in r])
    v = pari.qfrep(g, top, 0)
    return [1] + [2 * int(x) for x in v]


def rat(x):
    return Fr(int(pari.numerator(x)), int(pari.denominator(x)))


def is_square(q):
    return q.denominator == 1 and q.numerator >= 0 and isqrt(q.numerator) ** 2 == q.numerator


def vp(n, l):
    n = abs(n)
    if n == 0:
        return 99
    k = 0
    while n % l == 0:
        n //= l
        k += 1
    return k


def close(a, b, rel):
    a, b = float(a), float(b)
    return abs(a - b) <= rel * max(1.0, abs(a), abs(b))


def main():
    args = [a for a in sys.argv[1:]]
    table = None
    if "--table" in args:
        k = args.index("--table")
        table = args[k + 1]
        del args[k:k + 2]
    dmax = int(args[0]) if args else 1000
    rows = []
    summary = []
    for p, c, label, coeffs in CURVES:
        w, S, psis = load(p)
        psi = psis[c]
        h = len(w)
        E = pari.ellinit(coeffs)
        gr = pari.ellglobalred(E)
        assert int(gr[0]) == p and int(pari.ellrootno(E)) == 1, label
        assert [int(x) for x in pari.ellminimalmodel(E)[:5]] == coeffs, label
        torsE = int(pari.elltors(E)[0])
        cE = int(gr[2])
        QE = Fr(cE, torsE ** 2)  # Sha(E) = 1
        coo = 2 if E.disc() > 0 else 1
        om = E.omega()
        OmE = om[0] * coo
        assert close(pari.lfun(E, 1) / OmE, QE.numerator / QE.denominator, 1e-30), label
        # Omega^-: least positive imaginary period of the Neron lattice
        Om_minus = abs(om[1].imag()) * (1 if E.disc() > 0 else 2)
        deg = int(pari.ellmoddegree(E))
        # Mestre's identity <psi, psi> = deg(phi_E) #E(Q)_tors for a primitive psi (STRUCTURES 1.314(5))
        g = 0
        for x in psi:
            g = gcd(g, x)
        assert g == 1 and sum(wi * x * x for wi, x in zip(w, psi)) == deg * torsE, label
        b2, b4, b6 = (rat(E[5]), rat(E[6]), rat(E[7]))
        a2E = int(pari.ellap(E, 2))
        assert (a2E % 2 == 0) == (coeffs[0] % 2 == 0), label
        M, xm = pari.msfromell(E, -1)[:2]
        tern = [ternary_counts(Si, dmax) for Si in S]
        rE = None
        kappa = 1 / (2 * torsE * QE)
        nD = nzero = 0
        for n in range(3, dmax + 1):
            D = -n
            if not int(pari.isfundamental(D)) or int(pari.kronecker(D, p)) != -1:
                continue
            nD += 1
            e = [tern[i][n] for i in range(h)]
            t = sum(psi[i] * e[i] for i in range(h))
            MD = rat(MSUM(M, xm, D))
            # the twist model W_D and its global minimal model
            WD = [0, b2 * D / 4, 0, b4 * D * D / 2, b6 * D ** 3 / 4]
            mm = MINMODEL(pari.ellinit([pari(f"{x.numerator}/{x.denominator}") for x in WD]))
            ED = pari.ellinit(mm[0])
            uD = abs(rat(mm[1][0]))
            grD = pari.ellglobalred(ED)
            NED = int(grD[0])
            cD = int(grD[2])
            locc = {int(x[0]): int(x[1]) for x in LOCALC(ED)}
            assert eval("*".join(map(str, locc.values())) or "1") == cD, (label, D)
            torsD = int(pari.elltors(ED)[0])
            odd = n // 2 ** vp(n, 2)
            assert NED % (p * odd * odd) == 0 and 2 ** vp(NED, 2) == NED // (p * odd * odd), (label, D)
            assert (n % 2 == 1) == (vp(NED, 2) == 0), (label, D)
            assert (2 if ED.disc() > 0 else 1) == coo
            omD = ED.omega()[0] * coo
            # (recognised) the period relation sqrt|D| Omega(E^D) = |u_D| Omega^-(E)
            assert close(pari.sqrt(n) * omD / Om_minus, float(uD), 1e-25), (label, D)
            lam = 1 / (2 * coo * uD)
            # the 2-adic rule: u_D = 2 exactly when 8 | D and E is supersingular at 2 (a_2(E) even)
            assert uD == (2 if n % 8 == 0 and a2E % 2 == 0 else 1), (label, D, uD)
            if t == 0:
                assert MD == 0, (label, D, MD)
                rk = int(pari.ellanalyticrank(ED)[0])
                nzero += 1
                rows.append(dict(label=label, p=p, D=D, e=e, t=0, MD=MD, u=uD, N=NED, c=cD, locc=locc,
                                 tors=torsD, sha=None, rank=rk, lam=lam))
                continue
            LD = pari.lfun(ED, 1)
            if rE is None:
                rE = Fr(str(pari.bestappr(pari.sqrt(n) * LD / (MD.numerator / MD.denominator * Om_minus), 1000)))
                assert MD != 0
            # (recognised) Birch's sum: sqrt|D| L(E^D, 1) = r_E M_D Omega^-(E)
            assert close(pari.sqrt(n) * LD, (rE * MD).numerator / (rE * MD).denominator * Om_minus, 1e-20), (label, D)
            # (W) exact: Gross's formula in modular-symbol form
            assert rE * MD == Fr(t * t) / (4 * torsE * QE), (label, D, t, MD)
            QD = rE * MD / (uD * coo)
            sha = QD * torsD ** 2 / cD
            assert is_square(sha), (label, D, sha)
            # (S) the formula
            assert sha * cD / torsD ** 2 == kappa * t * t * lam, (label, D)
            # (recognised) PARI's own BSD quotient
            sha_float = LD / pari.ellbsd(ED)
            assert close(sha_float, sha.numerator, 1e-12), (label, D, sha_float, sha)
            rows.append(dict(label=label, p=p, D=D, e=e, t=t, MD=MD, u=uD, N=NED, c=cD, locc=locc,
                             tors=torsD, sha=int(sha), rank=0, lam=lam))
        summary.append((label, p, w, psi, torsE, QE, kappa, rE, nD, nzero))
        print(f"{label}: p = {p}, w = {w}, psi = {psi}, #tors = {torsE}, Q(E) = {QE}, kappa_E = {kappa}, "
              f"r_E = {rE}, {nD} discriminants |D| <= {dmax}, {nzero} with t_D = 0", flush=True)
    report(rows, summary, dmax)
    if table:
        with open(table, "w") as f:
            f.write("# curve\tD\tD mod 8\tt_D\tM_D\tu_D\tlambda\tN(E^D)\tc_l(E^D)\t#tors\t#Sha_an\trank\te(D)\n")
            for r in rows:
                cl = ",".join(f"{l}:{v}" for l, v in sorted(r["locc"].items()) if v != 1) or "1"
                f.write(f"{r['label']}\t{r['D']}\t{r['D'] % 8}\t{r['t']}\t{r['MD']}\t{r['u']}\t{r['lam']}\t{r['N']}\t"
                        f"{cl}\t{r['tors']}\t{r['sha'] if r['sha'] is not None else '-'}\t{r['rank']}\t"
                        f"{' '.join(map(str, r['e']))}\n")


def report(rows, summary, dmax):
    print()
    # lambda(D) by D mod 8
    lam_by = defaultdict(Counter)
    for r in rows:
        lam_by[r["label"]][(r["D"] % 8, str(r["lam"]))] += 1
    for lab, cnt in lam_by.items():
        print(f"lambda(D) at {lab} (D mod 8, lambda): count", dict(sorted(cnt.items())))
    # rank-two list
    zeros = [(r["label"], r["D"], r["rank"]) for r in rows if r["t"] == 0]
    print(f"\nt_D = 0 at {len(zeros)} pairs; PARI analytic ranks: {dict(Counter(z[2] for z in zeros))}")
    for lab in [s[0] for s in summary]:
        zs = [z[1] for z in zeros if z[0] == lab]
        print(f"  {lab} ({len(zs)}): {zs}")
    nz = [r for r in rows if r["t"] != 0]
    print(f"\n{len(nz)} pairs with t_D != 0; #Sha_an is the square of an integer at all of them.")
    for lab in [s[0] for s in summary]:
        sh = Counter(r["sha"] for r in nz if r["label"] == lab)
        print(f"  {lab}: #Sha_an distribution {dict(sorted(sh.items()))}")
    # s_D = t_D / 2 (e_i(D) is even, y -> -y); exact identity s_D^2 = u_D #Sha c / #tors^2 at kappa_E = 1/2
    print("\nprimes l: l | s_D (s_D = t_D/2) against l | #Sha, l | c(E^D), l | #tors(E^D), l | u_D")
    for l in (2, 3, 5, 7, 11, 13):
        a = sum(1 for r in nz if (r["t"] // 2) % l == 0)
        b = sum(1 for r in nz if r["sha"] % l == 0)
        both = sum(1 for r in nz if (r["t"] // 2) % l == 0 and r["sha"] % l == 0)
        cc = sum(1 for r in nz if r["c"] % l == 0)
        tt = sum(1 for r in nz if r["tors"] % l == 0)
        s_not_sha = [(r["label"], r["D"]) for r in nz if (r["t"] // 2) % l == 0 and r["sha"] % l != 0]
        sha_not_s = [(r["label"], r["D"]) for r in nz if r["sha"] % l == 0 and (r["t"] // 2) % l != 0]
        print(f"  l = {l}: l | s_D at {a}; l | #Sha at {b} (both: {both}); l | c at {cc}; l | #tors at {tt}; "
              f"l | s_D, l not | #Sha: {len(s_not_sha)}; l | #Sha, l not | s_D: {len(sha_not_s)}")
    # exact: c(E^D), #tors(E^D) and u_D are powers of 2, so the odd part of #Sha is the square of the odd part
    # of s_D, and 2 v2(s_D) = v2(u_D) + v2(#Sha) + v2(c) - 2 v2(#tors) (kappa_E = 1/2 at all eight curves)
    def odd(n):
        n = abs(n)
        return n // 2 ** vp(n, 2)
    for r in nz:
        sd = r["t"] // 2
        assert odd(r["c"]) == 1 and odd(r["tors"]) == 1 and odd(int(r["u"])) == 1, r
        assert odd(r["sha"]) == odd(sd) ** 2, r
        lhs = 2 * vp(sd, 2)
        rhs = vp(int(r["u"]), 2) + vp(r["sha"], 2) + vp(r["c"], 2) - 2 * vp(r["tors"], 2)
        assert lhs == rhs, r
    print("  exact at every pair: c(E^D), #tors(E^D), u_D are powers of 2; odd part of #Sha = (odd part of s_D)^2;")
    print("  2 v2(s_D) = v2(u_D) + v2(#Sha) + v2(c(E^D)) - 2 v2(#tors(E^D)).")
    # the corner effect
    print("\nGross's point on the corners (|O_D^x| = 2): e(D) supported on classes of one weight w > 1")
    psi_of = {s[0]: s[3] for s in summary}
    for s in summary:
        lab, p, w = s[0], s[1], s[2]
        for wc in sorted(set(w) - {1}):
            sel = [r for r in rows if r["label"] == lab and r["D"] < -4
                   and all(r["e"][i] == 0 or w[i] == wc for i in range(len(w)))]
            for r in sel:
                # e_i = w_i m_i (m_i the optimal embeddings modulo O_i^x), so w | s_D = (w/2) sum_i psi_i m_i
                assert all(r["e"][i] % wc == 0 for i in range(len(w)))
                assert (r["t"] // 2) % wc == 0, r
                supp = [i for i in range(len(w)) if r["e"][i]]
                if len(supp) == 1:
                    # a single class c: Eichler gives m_c = 2 h(D), so s_D = psi_c w_c h(D)
                    hD = int(pari.qfbclassno(r["D"]))
                    assert r["t"] // 2 == psi_of[lab][supp[0]] * wc * hD, r
            hits = sum(1 for r in sel if r["sha"] is not None and r["sha"] % (wc * wc) == 0)
            ds = [(r["D"], r["t"] // 2, r["sha"]) for r in sel]
            print(f"  {lab}, w = {wc}: {len(sel)} discriminants (D, s_D, #Sha); w^2 | #Sha at {hits}: {ds}")
    # a broader corner statistic: the share of Gross's point on the corner classes
    print("\n3 | s_D against the mass of Gross's point on the hexagonal classes (w = 3)")
    for s in summary:
        lab, w = s[0], s[2]
        if 3 not in w:
            continue
        sub = [r for r in nz if r["label"] == lab and r["D"] < -4]
        k3 = sum(1 for r in sub if (r["t"] // 2) % 3 == 0)
        print(f"  {lab}: 3 | s_D at {k3} of {len(sub)}; 9 | #Sha at "
              f"{sum(1 for r in sub if r['sha'] % 9 == 0)}")


if __name__ == "__main__":
    main()
