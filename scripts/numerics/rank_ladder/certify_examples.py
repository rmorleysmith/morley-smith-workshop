"""The rank-4 and rank-5 twists found by twist_rank_search.py / twist_rank_targeted.py (docs/RANK-BEYOND-THREE.md,
section 2): certification of each example.

For each (family, D) (or (32a2, n) for the congruent-number curve E_n : y^2 = x^3 - n^2 x):
  1. PARI's ellrank on E^D: asserted lo = hi = r. The lower bound is unconditional (r points of E^D(Q), checked on
     the curve here, with non-zero regulator); the upper bound is PARI's 2-descent with the Cassels-Tate pairing,
     which uses class groups of the 2-division field computed under GRH.
  2. Asserted: r = pi_D (mod 2), the root number of E^D is (-1)^r, and the conductor of E^D is N D^2 (N prime to D;
     for the congruent family, the conductor is printed).
  3. For an inert D (pi_D = 0) of a prime-level family: t_D = 0 asserted from Gross's ternary theta series
     (gross_data.Level), as Gross's formula and Kolyvagin's theorem require for rank >= 2. For the congruent-number
     curve with pi = 0: Tunnell's amplitude (A_n - 2 B_n, or C_n - 2 D_n for n even) asserted to vanish. For a split D (pi_D = 1):
     the Heegner point y_D is torsion, since a non-torsion y_D would give rank E(K) = 1 (Kolyvagin), while
     rank E(K) = rank E(Q) + rank E^D(Q) = r >= 3 (printed, not computed).
  4. Where the conductor is at most LMAX: ellanalyticrank and the analytic order of Sha from ellbsd and the
     regulator of the points after saturation at the primes <= 200 (ellsaturation) (floats: printed, not asserted).

Run from the workshop root:
    python -I scripts/numerics/rank_ladder/certify_examples.py <family>:<D or n>[,<family>:<D or n> ...] [<LMAX>]
"""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cypari2  # noqa: E402

import gross_data  # noqa: E402

pari = gross_data.pari
CURVES = {"11a1": 11, "17a1": 17, "19a1": 19, "37b1": 37, "67a1": 67, "109a1": 109}


def reps(m, a, b, c):
    """#{(x, y, z) in Z^3 : a x^2 + b y^2 + c z^2 = m}."""
    from math import isqrt
    n = 0
    z = 0
    while c * z * z <= m:
        y = 0
        while c * z * z + b * y * y <= m:
            r = m - c * z * z - b * y * y
            if r % a == 0:
                x2 = r // a
                x = isqrt(x2)
                if x * x == x2:
                    n += (1 if x == 0 else 2) * (1 if y == 0 else 2) * (1 if z == 0 else 2)
            y += 1
        z += 1
    return n


def tunnell_amplitude(n):
    """Tunnell's definite amplitude of the congruent-number curve E_n (n squarefree): A_n - 2 B_n for n odd,
    C_n - 2 D_n for n even (Tunnell 1983; corpus STRUCTURES 1.285). L(E_n, 1) = 0 iff it vanishes."""
    if n % 2:
        return reps(n, 1, 2, 8) - 2 * reps(n, 1, 2, 32)
    return reps(n // 2, 1, 4, 8) - 2 * reps(n // 2, 1, 4, 32)


def main():
    items = [tuple(x.split(":")) for x in sys.argv[1].split(",")]
    lmax = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10 ** 11
    levels = {}
    for fam, key in items:
        key = int(key)
        t0 = time.time()
        if fam == "32a2":
            n = key
            assert int(pari.issquarefree(n))
            coeffs = [0, 0, 0, -n * n, 0]
            pi = 1 if n % 8 in (5, 6, 7) else 0
            label = f"E_{n} (congruent-number curve)"
        else:
            p = CURVES[fam]
            D = key
            assert D < 0 and int(pari.isfundamental(D)) and D % p != 0
            pi = 1 if int(pari.kronecker(D, p)) == 1 else 0
            coeffs = [int(c) for c in pari.elltwist(gross_data.CURVES[p], D)[:5]]
            label = f"{fam} (x) chi_{D}"
        E = pari.ellinit(coeffs)
        r = pari.ellrank(E)
        lo, hi = int(r[0]), int(r[1])
        pts = r[3]
        assert lo == hi, (fam, key, lo, hi)
        rank = lo
        assert all(int(pari.ellisoncurve(E, P)) for P in pts) and len(pts) == rank
        if rank:
            pts = pari.ellsaturation(E, pts, 200)  # saturated at the primes <= 200
        reg = pari.ellheightmatrix(E, pts).matdet() if rank else 1
        assert abs(float(reg)) > 1e-6
        assert rank % 2 == pi and int(pari.ellrootno(E)) == (-1) ** rank, (fam, key)
        N = int(pari.ellglobalred(E)[0])
        if fam != "32a2":
            assert N == CURVES[fam] * D * D, (fam, D, N)
        line = f"{label}: pi = {pi}, rank {rank} (ellrank lo = hi), conductor {N}"
        if fam == "32a2" and pi == 0:
            assert tunnell_amplitude(n) == 0, n
            line += "; Tunnell's amplitude = 0"
        if fam != "32a2":
            if pi == 0:
                if p not in levels:
                    levels[p] = gross_data.Level(p)
                L = levels[p]
                counts = L.theta_counts(-D)
                t = L.amplitude_from_counts(counts, -D)
                assert t == 0, (fam, D, t)
                line += "; t_D = 0"
            else:
                line += "; y_D torsion (Kolyvagin, rank E(K) >= 3)"
        if N <= lmax:
            ar = pari.ellanalyticrank(E)
            sha = None
            if int(ar[0]) == rank:
                fact = 1
                for i in range(2, rank + 1):
                    fact *= i
                sha = float(ar[1]) / fact / (float(pari.ellbsd(E)) * float(reg))
            line += f"; analytic rank {int(ar[0])}, L^(r)(1)/r! = {float(ar[1]) / max(1, fact):.6g}, " \
                    f"Sha_an = {sha:.4f}" if sha is not None else f"; analytic rank {int(ar[0])}"
        line += f"  ({time.time() - t0:.0f}s)"
        print(line, flush=True)


if __name__ == "__main__":
    main()
