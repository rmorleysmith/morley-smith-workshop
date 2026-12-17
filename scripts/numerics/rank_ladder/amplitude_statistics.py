"""The first amplitude t_D over all inert discriminants (docs/RANK-BEYOND-THREE.md, sections 4 and 5).

For each level p in {11, 17, 19, 37, 67, 109} and every fundamental D < 0 with chi_D(p) = -1 and |D| <= X:
t_D = sum over types tau of m_tau psi_tau r_tau(|D|), from the theta series of Gross's ternary lattices
(gross_data.Level; psi computed from scratch and matched to the corpus vector).

Asserted (exact):
  1. Gross's point: at |D| <= 400, the CM orbit (cm_points.CMOrbit: Pic(O_D) acting by ideals) gives the same t_D
     and the same counts per type.
  2. Torsion precision (the Eisenstein congruence of Mazur 1977 at prime level): for each prime power q = ell^a
     exactly dividing #E(Q)_tors, the eigenfunction F = w psi is constant mod q on types, F = Fbar (mod q) with
     ell not dividing Fbar, so
         t_D = 2 Fbar h(D)  (mod 2q)       (|D| > 4),
     and t_D = 0 forces q | h(D) (5 | h at 11, 4 | h at 17, 3 | h at 19 and 37). (STRUCTURES 1.334(4).)
  3. Against the ranks of twist_rank_search.py (if its TSV is given), at every D it covers: t_D != 0 implies lo = 0
     (Gross's formula gives L(E^D, 1) != 0, and Kolyvagin gives rank 0); lo >= 2 implies t_D = 0 (the same two
     theorems, contrapositive). Counted, not asserted: t_D = 0 with lo < 2 (points not found).
  4. The weight-3/2 Hecke relation (Shimura, Kohnen's plus space; Gross 1987, section 12): with c(n) the n-th
     coefficient sum_tau m_tau psi_tau r_tau(n) (every n, not only fundamental), for odd primes ell != p and
     ell^2 |D| <= X:  c(ell^2 |D|) = (a_ell - chi_D(ell)) c(|D|).  So the amplitudes of the orders of conductor f
     (the coefficients at f^2 |D|, Moebius-corrected) are multiples of t_D: they vanish when t_D does, and cannot
     separate rungs.
Reported (floats only for display):
  * the histogram of t_D at small |t|; the count of t_D = 0 against X^{3/4} (Conrey-Keating-Rubinstein-Snaith) with
    a log-log slope over dyadic ranges;
  * the local structure near 0: for each class (number of prime factors of D; q | h(D) for the prime powers q of
    assertion 2), the lattice step g (gcd of the non-zero t_D in the class), the counts N(t = k g), k = -3..3, by
    ranges of |D|, and the 2-adic valuations of the non-zero t_D;
  * divisibility: the frequency of ell | t_D (t_D = 0 included) for small ell, beside 1/ell and the Poonen-Rains
    prediction P(dim Sel_ell >= 2 | even parity) (Poonen-Rains, J. Amer. Math. Soc. 25 (2012));
  * residue classes: the frequency of t_D = 0 by chi_D(q) for q = 2, 3, 5, 7 and by D mod 8, beside the ratio
    predicted if P(t_D = 0) is proportional to the inverse square root of the Euler factor of L(E^D, s) at q, s = 1
    (a smooth density of t_D near 0, t_D^2 proportional to L(E^D, 1)).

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
    tors = L.tors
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
    # 2. torsion precision: for each prime power ell^a exactly dividing #E(Q)_tors
    ells = []
    if tors > 1:
        fa = pari.factor(tors)
        for i in range(len(fa[0])):
            ell, a = int(fa[0][i]), int(fa[1][i])
            q = ell ** a
            Fbar = L.F[0] % q
            assert Fbar % ell != 0 and all((f - L.F[0]) % q == 0 for f in L.F), (p, q, L.F)
            big = np.abs(Ds) > 4
            # t_D = 2 sum_sigma F(x^sigma) = 2 Fbar h(D)  (mod 2 q)
            assert np.all(((ts[big] - 2 * Fbar * hs[big]) % (2 * q)) == 0), (p, q)
            assert np.all(hs[big][ts[big] == 0] % q == 0)
            ells.append(q)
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
    # 4. Hecke relation in weight 3/2
    nhecke = 0
    for D in Ds:
        d = -int(D)
        for ell in (3, 5, 7, 11, 13):
            if ell == p or ell * ell * d > X:
                continue
            cD = L.amplitude_from_counts(counts, d)
            c2 = L.amplitude_from_counts(counts, ell * ell * d)
            assert c2 == (L.a(ell) - int(pari.kronecker(int(D), ell))) * cD, (p, D, ell, c2, cD)
            nhecke += 1
    np.savez_compressed(out, D=Ds, t=ts, h=hs)
    z = ts == 0
    print(f"p = {p}: {len(Ds)} inert D with |D| <= {X}; {nchk} Gross points checked by ideals; torsion {tors}; "
          f"F = {L.F}; psi = {L.psi}")
    print(f"  t_D = 0 at {int(z.sum())} D; X^(3/4) = {X ** 0.75:.0f}; smallest: {list(Ds[z][:12])}")
    hist = Counter(int(t) for t in ts if abs(t) <= 40)
    print("  histogram of t_D (|t| <= 40):", sorted(hist.items()))
    print(f"  Hecke relation c(ell^2 |D|) = (a_ell - chi_D(ell)) c(|D|) asserted at {nhecke} pairs (D, ell)")
    if ranks:
        print("  (t_D = 0, lo, hi) counts:", sorted(stat.items()))
    report(p, L, Ds, ts, hs, X, ells)


def poonen_rains(ell):
    """P(dim Sel_ell >= 2 | even parity) in the Poonen-Rains model."""
    c = 1.0
    for j in range(0, 60):
        c /= 1.0 + float(ell) ** (-j)
    return 1.0 - 2.0 * c


def report(p, L, Ds, ts, hs, X, ells):
    d = -Ds
    z = ts == 0
    # density against X^{3/4}
    rows = []
    Y = X
    while Y >= X // 32 and Y > 1000:
        rows.append((Y, int((z & (d <= Y)).sum()), int((d <= Y).sum())))
        Y //= 2
    rows.reverse()
    print("  zeros up to Y: " + ", ".join(f"Y={Y}: {nz}/{n}" for Y, nz, n in rows))
    if len(rows) >= 2 and rows[0][1] > 0:
        slope = np.log(rows[-1][1] / rows[0][1]) / np.log(rows[-1][0] / rows[0][0])
        loc = [np.log(rows[i + 1][1] / rows[i][1]) / np.log(rows[i + 1][0] / rows[i][0]) for i in range(len(rows) - 1)]
        print(f"  log-log slope of #zeros: {slope:.3f} overall, local {', '.join(f'{s:.3f}' for s in loc)} "
              f"(CKRS: 3/4 up to a power of log X)")
    # local structure near 0, by class
    odd = list(ells)  # the prime powers q of assertion 2
    om = np.array([int(pari.omega(int(D))) for D in Ds])
    hcl = np.ones(len(Ds), dtype=bool)
    for e in odd:
        hcl &= (hs % e == 0)
    print("  near 0, by class (omega(D), " + (" and ".join(f"{e} | h" for e in odd) if odd else "-") +
          "): step g, N(k g) for k = -3..3 in 4 < |D| <= X/4 | X/4 < |D| <= X, v2 of non-zero t_D")
    for o in sorted(set(int(x) for x in om)):
        for hc in ([True, False] if odd else [True]):
            sel = (om == o) & (hcl == hc) & (d > 4)
            nz = ts[sel & ~z]
            if len(nz) == 0:
                continue
            g = int(np.gcd.reduce(nz))
            rows = []
            for lo_, hi_ in [(4, X // 4), (X // 4, X)]:
                s2 = sel & (d > lo_) & (d <= hi_)
                rows.append([int((ts[s2] == k * g).sum()) for k in range(-3, 4)])
            v2 = Counter(int((int(x) & -int(x)).bit_length() - 1) for x in nz)
            print(f"    omega = {o}, class {hc}: {int(sel.sum())} D, g = {g}, {rows[0]} | {rows[1]}, "
                  f"v2: {sorted(v2.items())}")
    # divisibility of t_D by small primes
    out = []
    for e in (3, 5, 7, 11, 13):
        if e == p:
            continue
        sel = (d > 4) if e not in odd else (d > 4) & (hs % e == 0)
        fr = float((ts[sel] % e == 0).mean())
        fr_nz = float((ts[sel & ~z] % e == 0).mean())
        out.append(f"ell={e}{' (| tors, within ell | h)' if e in odd else ''}: {fr:.4f} with zeros, "
                   f"{fr_nz:.4f} without (1/ell = {1 / e:.4f}, Poonen-Rains {poonen_rains(e):.4f})")
    print("  frequency of ell | t_D: " + "; ".join(out))
    # residue classes
    parts = []
    for q in (2, 3, 5, 7):
        if q == p:
            continue
        chi = np.array([int(pari.kronecker(int(D), q)) for D in Ds])
        fr = {s: (z & (chi == s)).sum() / max(1, (chi == s).sum()) for s in (-1, 0, 1)}
        aq = L.a(q)
        # Euler factor of L(E^D, s) at q, at s = 1: (1 - a_q chi/q + chi^2/q)^(-1); a smooth density of t_D at 0
        # with t_D^2 proportional to L(E^D, 1) predicts P(t_D = 0) proportional to (Euler factor)^(-1/2)
        e = {s: 1 - aq * s / q + s * s / q for s in (-1, 1)}
        parts.append(f"chi_D({q}) [a_{q} = {aq}]: " + ", ".join(
            f"{s:+d}: {int((z & (chi == s)).sum())}/{int((chi == s).sum())}" for s in (-1, 0, 1)) +
            f"; ratio P(+1)/P(-1) = {fr[1] / fr[-1]:.3f}, Euler-factor prediction {(e[1] / e[-1]) ** 0.5:.3f}")
    m8 = d % 8
    parts.append("|D| mod 8: " + ", ".join(f"{r}: {int((z & (m8 == r)).sum())}/{int((m8 == r).sum())}"
                                           for r in sorted(set(int(x) for x in m8))))
    print("  zeros by residue class: " + "; ".join(parts))


if __name__ == "__main__":
    main()
