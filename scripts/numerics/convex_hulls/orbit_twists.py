"""Numerical cross-check: which twisted central values vanish, orbit by orbit.

For every level p of gen_orbit_levels.py and every D with an embedding vector in the corpus (or in
Corners/Simplex/Mirror{p}.lean), compute with PARI the central values L(g, 1) and L(g x chi_D, 1)
for every newform g of level p (every Galois conjugate, lfunmf + lfuntwist), and compare the
vanishing of L(g, 1) L(g x chi_D, 1) with the amplitudes <v_k, e(D)> of the orbit eigenvector
(exact integers, from hecke_orbits.py): Gross's formula says the product vanishes exactly when every
amplitude of the orbit vanishes.

The amplitudes are exact; the L-values are floating point and are only printed (threshold 1e-12
for "zero"), never asserted.

With --orders, the orders of vanishing at s = 1 (lfunorderzero) of the vanishing twisted
L-functions of the newforms with w_p = -1, and of L(g, s) for the newforms with w_p = +1.

Usage (from the repository root):
    python scripts/numerics/convex_hulls/orbit_twists.py 43 53 67 73 89 109 113
    python scripts/numerics/convex_hulls/orbit_twists.py --orders 43 53 67 73 89 109 113
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hecke_orbits as H  # noqa: E402
import gen_orbit_levels as GO  # noqa: E402

pari = H.pari
EPS = 1e-12


def level(p):
    w, h, r, B, orbs = H.level(p, verbose=False)
    data = GO.per_d(p)
    mf = pari.mfinit([p, 2, 1], 0)
    basis = pari.mfeigenbasis(mf)
    fields = pari.mffields(mf)
    print(f"level {p}: orbits {[o['P'] for o in orbs]}, w_p {[o['AL'] for o in orbs]}")
    Ls = []
    for k, F in enumerate(basis):
        L = pari.lfunmf(mf, F)
        Ls.append([L] if int(pari.poldegree(fields[k])) == 1 else list(L))
    for k, o in enumerate(orbs):
        vals = [float(pari.real(pari.lfun(L, 1))) for L in Ls[k]]
        print(f"  orbit {k} ({o['P']}): L(g, 1) = {[f'{x:.6f}' for x in vals]}")
    rows = []
    for tag, D, e, src in data:
        line = [f"  D = {D:5d}"]
        for k, o in enumerate(orbs):
            amps = [sum(o["v"][t][j] * e[j] for j in range(h)) for t in range(o["d"])]
            zero_amp = all(a == 0 for a in amps)
            prods = []
            for L in Ls[k]:
                a = abs(complex(pari.lfun(L, 1)))
                b = abs(complex(pari.lfun(pari.lfuntwist(L, D), 1)))
                prods.append((a, b))
            zero_L = [a * b < EPS for a, b in prods]
            match = all(z == zero_amp for z in zero_L)
            twist0 = sum(b < EPS for _, b in prods)
            line.append(f"o{k}: amps {tuple(amps)} {'on ' if zero_amp else 'off'} "
                        f"L(g x chi_D,1)=0 for {twist0}/{len(prods)} {'match' if match else 'MISMATCH'}")
            rows.append(match)
        print("; ".join(line))
    print(f"  {sum(rows)}/{len(rows)} orbit rows match")


def orders(p):
    """Order of vanishing at s = 1 of L(g x chi_D, s) for the newforms g with w_p = -1 and the listed
    D where every amplitude of g vanishes (the even-rank twists), and of L(g, s) for w_p = +1."""
    w, h, r, B, orbs = H.level(p, verbose=False)
    data = GO.per_d(p)
    mf = pari.mfinit([p, 2, 1], 0)
    basis = pari.mfeigenbasis(mf)
    fields = pari.mffields(mf)
    for k, o in enumerate(orbs):
        L = pari.lfunmf(mf, basis[k])
        Ls = [L] if int(pari.poldegree(fields[k])) == 1 else list(L)
        if o["AL"] == 1:
            print(f"  {p} orbit {k} ({o['P']}, w = +1): ord_(s=1) L(g, s) = "
                  f"{[int(pari.lfunorderzero(x)) for x in Ls]}")
            continue
        for tag, D, e, src in data:
            amps = [sum(o["v"][t][j] * e[j] for j in range(h)) for t in range(o["d"])]
            if any(amps):
                continue
            ords = [int(pari.lfunorderzero(pari.lfuntwist(x, D))) for x in Ls]
            print(f"  {p} orbit {k} ({o['P']}, w = -1), D = {D}: ord_(s=1) L(g x chi_D, s) = {ords}")


if __name__ == "__main__":
    args = sys.argv[1:]
    if args and args[0] == "--orders":
        for p in [int(x) for x in args[1:]]:
            orders(p)
    else:
        for p in [int(x) for x in args]:
            level(p)
