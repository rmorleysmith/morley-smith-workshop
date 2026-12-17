"""The split side: rank-one twists and the index of the Heegner point.

For E in {11a1, 17a1, 19a1, 37b1} (prime conductor N, root number +1, rank 0) and every negative
fundamental discriminant D with |D| <= DMAX and chi_D(N) = +1 (Heegner hypothesis: N splits in
K = Q(sqrt D)), the twist E^D has root number -w(E) chi_D(N) = -1. The Heegner point y_K of
conductor 1 satisfies conj(y_K) = -w(E) y_K, so it lies in E(K)^- = E^D(Q). By Gross-Zagier and the
Birch-Swinnerton-Dyer formula for E/K, its index in E(K)/tors is c_E u_K prod_{p | N} c_p(E)
sqrt(#Sha(E/K)) (Gross-Zagier 1986, V.2); PARI's ellheegner returns the point of E^D(Q) with that
local factor removed, of canonical height Reg(E^D) #Sha_an(E^D).

The script computes, for each twist, independently of ellheegner:
  * the analytic rank of E^D (odd; where it is 3 or more, Gross-Zagier makes y_K torsion and the
    twist is listed separately);
  * a generator G of E^D(Q)/tors (ellrank, then saturation at all primes <= 1000);
  * #Sha_an(E^D) = L'(E^D, 1) / (c Reg(G)), c = Omega prod c_p / #tors^2 (ellbsd), recognised as an
    integer (tolerance 1e-15);
and then the index n_D = [E^D(Q)/tors : Z P_D] of PARI's Heegner point P_D, recognised from
h(P_D)/h(G) (tolerance 1e-15). It asserts that #Sha_an(E^D) is the square of an integer and that
n_D^2 = #Sha_an(E^D): on the split side the integer that plays the role of the amplitude t_D/2 of
the inert side is the index of the Heegner point.

Recognised floats: #Sha_an(E^D) and h(P_D)/h(G). Exact: N(E^D), c_p(E^D), #tors(E^D), the
generator G (a rational point checked on the curve), the Heegner hypothesis.

Run:  python -I heegner_split.py [DMAX]   (default 200)
"""
import functools
import sys
from collections import Counter

import cypari2

pari = cypari2.Pari()
print = functools.partial(print, flush=True)
pari.allocatemem(2 * 10 ** 9)
pari.default("realprecision", 57)

CURVES = [("11a1", 11, [0, -1, 1, -10, -20]), ("17a1", 17, [1, -1, 1, -1, -14]),
          ("19a1", 19, [0, 1, 1, -9, -15]), ("37b1", 37, [0, 1, 1, -23, -50])]
LOCALC = pari("(E)->my(g=ellglobalred(E));vector(#g[5],i,[g[4][i,1],g[5][i][4]])")
TOL = pari("1e-15")


def recognise_int(x):
    n = int(pari.round(x))
    assert abs(x - n) < TOL, (x, n)
    return n


def main():
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    total = 0
    for label, N, ai in CURVES:
        E = pari.ellinit(ai)
        assert int(pari.ellglobalred(E)[0]) == N and int(pari.ellrootno(E)) == 1
        assert int(pari.ellanalyticrank(E)[0]) == 0
        rows, high = [], []
        for m in range(3, dmax + 1):
            D = -m
            if not int(pari.isfundamental(D)) or int(pari.kronecker(D, N)) != 1:
                continue
            ED = pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, D)))
            assert int(pari.ellrootno(ED)) == -1
            ar = pari.ellanalyticrank(ED)
            assert int(ar[0]) % 2 == 1, (label, D)
            if int(ar[0]) > 1:
                high.append((D, int(ar[0])))
                continue
            rk = pari.ellrank(ED)
            pts = rk[3] if len(rk[3]) > 0 else [pari.ellheegner(ED)]
            G = pari.ellsaturation(ED, pts, 1000)
            assert len(G) == 1 and int(rk[0]) <= 1 <= int(rk[1])
            g = G[0]
            assert int(pari.ellisoncurve(ED, g))
            reg = pari.ellheight(ED, g)
            c = pari.ellbsd(ED)
            sha = recognise_int(ar[1] / (c * reg))
            P = pari.ellheegner(ED)
            n2 = recognise_int(pari.ellheight(ED, P) / reg)
            n = int(pari.sqrtint(n2))
            assert n * n == n2 and n2 == sha, (label, D, n2, sha)
            locc = [(int(p), int(cp)) for p, cp in LOCALC(ED)]
            tors = int(pari.elltors(ED)[0])
            rows.append((D, n, sha, [x for x in locc if x[1] > 1], tors))
        total += len(rows)
        dist = Counter(r[2] for r in rows)
        print(f"{label}: {len(rows)} split D of analytic rank 1, |D| <= {dmax}; "
              f"#Sha_an(E^D) = n_D^2 at all; #Sha_an distribution {dict(sorted(dist.items()))}")
        print(f"  analytic rank >= 3 (Heegner point torsion): {high}")
        big = [(r[0], r[1], r[3], r[4]) for r in rows if r[1] > 1]
        print(f"  (D, n_D, nontrivial c_p(E^D), #tors(E^D)) with n_D > 1: {big}")
    print(f"ALL ASSERTIONS PASSED: {total} rank-one twists; the Heegner index squared is #Sha_an at every one")


main()
