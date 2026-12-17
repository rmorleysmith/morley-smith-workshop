"""The first amplitude t_D over all inert discriminants (docs/RANK-BEYOND-THREE.md, sections 4 and 5).

For each level p in {11, 17, 19, 37, 67, 109} and every fundamental D < 0 with chi_D(p) = -1 and |D| <= X:
t_D = sum over types tau of m_tau psi_tau r_tau(|D|), from the theta series of Gross's ternary lattices
(gross_data.Level; psi computed from scratch and matched to the corpus vector).

Asserted (exact):
  1. Gross's point: at |D| <= 400, the CM orbit (cm_points.CMOrbit: Pic(O_D) acting by ideals) gives the same t_D
     and the same counts per type.
  2. Torsion precision (Eisenstein congruence): for each odd prime ell dividing #E(Q)_tors, the eigenfunction
     F = w psi is constant mod ell on types, F = Fbar (mod ell) with ell not dividing Fbar, so
         t_D = 2 Fbar h(D)  (mod ell)       (|D| > 4),
     and t_D = 0 forces ell | h(D). (The function F is constant mod the torsion order: STRUCTURES 1.334(4).)
  3. Against the ranks of twist_rank_search.py (if its TSV is given), at every D it covers: t_D != 0 implies lo = 0
     (Gross's formula gives L(E^D, 1) != 0, and Kolyvagin gives rank 0); lo >= 2 implies t_D = 0 (the same two
     theorems, contrapositive). Counted, not asserted: t_D = 0 with lo < 2 (points not found).
Reported (floats only for display): the histogram of t_D at small |t|, the count of t_D = 0 against X^{3/4}, and the
residue classes of the vanishing D.

Run from the workshop root:
    python -I scripts/numerics/rank_ladder/amplitude_statistics.py <p> <X> <outfile.npz> [<ranks.tsv>]
"""
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import gross_data  # noqa: E402
import cm_points  # noqa: E402

pari = gross_data.pari


def main():
    p, X, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    ranks = sys.argv[4] if len(sys.argv) > 4 else None
    L = gross_data.Level(p)
    counts = L.theta_counts(X)
    tors = int(pari.elltors(L.E)[0])
    Ds, ts, hs = [], [], []
    for d in range(3, X + 1):
        D = -d
        if d % p == 0 or not int(pari.isfundamental(D)) or int(pari.kronecker(D, p)) != -1:
            continue
        t = L.amplitude_from_counts(counts, d)
        Ds.append(D)
        ts.append(t)
        hs.append(int(pari.qfbclassno(D)))
    Ds, ts, hs = np.array(Ds), np.array(ts, dtype=np.int64), np.array(hs, dtype=np.int64)
    # 1. Gross's point by ideals, small |D|
    nchk = 0
    for D in Ds[np.abs(Ds) <= 400]:
        if D >= -4:
            continue
        o = cm_points.CMOrbit(L, int(D))
        o.check_orbit(counts)
        nchk += 1
    # 2. torsion precision
    ells = [int(q) for q in pari.factor(tors)[0]] if tors > 1 else []
    for ell in ells:
        if ell == 2:
            continue
        Fbar = L.F[0] % ell
        assert Fbar != 0 and all((f - L.F[0]) % ell == 0 for f in L.F), (p, ell, L.F)
        big = np.abs(Ds) > 4
        assert np.all(((ts[big] - 2 * Fbar * hs[big]) % ell) == 0), (p, ell)
        assert np.all(hs[big][ts[big] == 0] % ell == 0)
    # 3. ranks
    rk, covered = {}, 0
    if ranks:
        for line in open(ranks):
            if line.startswith("#last") or line.startswith("#done"):
                covered = max(covered, int(line.split()[1]))
            elif not line.startswith("#"):
                fam, D, pi, lo, hi = line.split("\t")[:5]
                rk[int(D)] = (int(lo), int(hi))
    stat = Counter()
    for D, t in zip(Ds, ts):
        if -int(D) > covered:
            continue
        lo, hi = rk.get(int(D), (0, 0))
        if t != 0:
            assert lo == 0, (p, D, t, lo, hi)
        if lo >= 2:
            assert t == 0, (p, D, t, lo, hi)
        stat[(bool(t == 0), lo, hi)] += 1
    np.savez_compressed(out, D=Ds, t=ts, h=hs)
    z = ts == 0
    print(f"p = {p}: {len(Ds)} inert D with |D| <= {X}; {nchk} Gross points checked by ideals; torsion {tors}; "
          f"F = {L.F}; psi = {L.psi}")
    print(f"  t_D = 0 at {int(z.sum())} D; X^(3/4) = {X ** 0.75:.0f}; smallest: {list(Ds[z][:12])}")
    hist = Counter(int(t) for t in ts if abs(t) <= 40)
    print("  histogram of t_D (|t| <= 40):", sorted(hist.items()))
    if ranks:
        print("  (t_D = 0, lo, hi) counts:", sorted(stat.items()))


if __name__ == "__main__":
    main()
