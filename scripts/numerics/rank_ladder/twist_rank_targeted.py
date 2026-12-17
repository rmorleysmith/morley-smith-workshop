"""Targeted search for twists of rank 4 and 5 (docs/RANK-BEYOND-THREE.md, section 2).

Large ranks among the twists E^D go with large Mestre-Nagao sums
    S(D) = sum over primes q <= Q, q not dividing 2ND, of  -a_q(E^D) log(q) / q,   a_q(E^D) = chi_D(q) a_q(E).
For each block of fundamental D < 0 prime to N with |D| in [X1, X2) and a prescribed parity bit pi_D
(pi = 0: chi_D(N) = -1, even rank; pi = 1: chi_D(N) = +1, odd rank), the K largest S(D) are kept and PARI's ellrank
is run on them. For the congruent-number family (32a2) the twists are E_n : y^2 = x^3 - n^2 x, n squarefree, with the
parity bit pi = [n = 5, 6, 7 (mod 8)], and S uses a_q(E_n) = chi_n(q) a_q(E_1) (chi_n the character of Q(sqrt n)
for odd q, which agrees with that of Q(sqrt -n) on the q with a_q(E_1) != 0, q = 1 mod 4).

Asserted at every D examined: lo <= hi and hi = pi_D (mod 2) (2-Selmer parity). The scores are floats; they only
choose which D to examine, and nothing is concluded from them. Output: a TSV of the D with hi >= 4 and, per block of
10^6, the counts of (lo, hi) among the examined D; a rerun skips the blocks already recorded.

Run from the workshop root:
    python -I scripts/numerics/rank_ladder/twist_rank_targeted.py <family> <pi> <X1> <X2> <K per 10^6> <outfile>
"""
import math
import sys
import time

import numpy as np
import cypari2

pari = cypari2.Pari()
pari.allocatemem(1 * 10 ** 9)

CURVES = {"11a1": [0, -1, 1, -10, -20], "17a1": [1, -1, 1, -1, -14], "19a1": [0, 1, 1, -9, -15],
          "37b1": [0, 1, 1, -23, -50], "67a1": [0, 1, 1, -12, -21], "109a1": [1, -1, 0, -8, -7],
          "32a2": [0, 0, 0, -1, 0]}
Q = 400


def primes_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


def squarefree_mask(lo, hi, plist):
    """mask[k] = (lo + k is squarefree), lo >= 1."""
    m = np.ones(hi - lo, dtype=bool)
    for p in plist:
        q = int(p) * int(p)
        if q >= hi:
            break
        start = (-lo) % q
        m[start::q] = False
    return m


def main():
    fam, pi, X1, X2, Kper, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), \
        sys.argv[6]
    E = pari.ellinit(CURVES[fam])
    N = int(pari.ellglobalred(E)[0])
    qs = [int(q) for q in primes_upto(Q) if N % int(q)]
    aq = {q: int(pari.ellap(E, q)) for q in qs}
    sieve_primes = primes_upto(int(math.isqrt(X2)) + 2)
    done = set()
    try:  # resume: skip the blocks already recorded
        for line in open(out):
            if line.startswith("#block"):
                done.add(int(line.split()[1]))
    except FileNotFoundError:
        pass
    f = open(out, "a")
    total = {}
    B = 10 ** 6
    for b0 in range(X1, X2, B):
        b1 = min(b0 + B, X2)
        if b0 in done:
            continue
        counts = {}
        t0 = time.time()
        d = np.arange(b0, b1, dtype=np.int64)
        if fam == "32a2":
            ok = squarefree_mask(b0, b1, sieve_primes)
            if pi == 1:
                ok &= np.isin(d % 8, [5, 6, 7])
            else:
                ok &= np.isin(d % 8, [1, 2, 3])
            Dchar = d  # character of Q(sqrt n) at odd q: Legendre (n/q)
        else:
            sf = squarefree_mask(b0, b1, sieve_primes)
            # D = -d fundamental: d = 3 (mod 4) squarefree, or d = 4m with m = 1, 2 (mod 4) squarefree
            ok = sf & (d % 4 == 3)
            m4 = (d % 4 == 0)
            mm = d // 4
            idx = np.nonzero(m4 & np.isin(mm % 4, [1, 2]))[0]
            if len(idx):
                lo_m, hi_m = int(mm[idx[0]]), int(mm[idx[-1]]) + 1
                sfm = squarefree_mask(max(lo_m, 1), hi_m, sieve_primes)
                ok[idx] = sfm[mm[idx] - max(lo_m, 1)]
            ok &= (d % N != 0)
            Dchar = -d
            leg = np.zeros(N, dtype=np.int64)
            for r in range(1, N):
                leg[r] = 1 if pow(r, (N - 1) // 2, N) == 1 else -1
            chiN = leg[Dchar % N]
            ok &= (chiN == (1 if pi == 1 else -1))
        S = np.zeros(len(d))
        for q in qs:
            if aq[q] == 0:
                continue
            if q == 2:
                if fam == "32a2":
                    continue
                r8 = Dchar % 8
                chi = np.where(r8 == 1, 1, np.where(r8 == 5, -1, 0))
            else:
                leg = np.zeros(q, dtype=np.int64)
                for r in range(1, q):
                    leg[r] = 1 if pow(r, (q - 1) // 2, q) == 1 else -1
                chi = leg[Dchar % q]
            S -= chi * aq[q] * math.log(q) / q
        cand = np.nonzero(ok)[0]
        K = max(1, Kper * (b1 - b0) // 10 ** 6)
        top = cand[np.argsort(-S[cand])[:K]]
        for k in top:
            dd = int(d[k])
            if fam == "32a2":
                Et = pari.ellinit([0, 0, 0, -dd * dd, 0])
                key = dd
            else:
                Et = pari.ellinit(pari.elltwist(CURVES[fam], -dd))
                key = -dd
            r = pari.ellrank(Et)
            lo, hi = int(r[0]), int(r[1])
            assert lo <= hi and hi % 2 == pi, (fam, key, lo, hi)
            counts[(lo, hi)] = counts.get((lo, hi), 0) + 1
            if hi >= 4:
                f.write(f"{fam}\t{key}\t{pi}\t{lo}\t{hi}\t{S[k]:.3f}\n")
                f.flush()
        f.write(f"#block {b0} {b1} {sorted(counts.items())} {time.time() - t0:.0f}s\n")
        f.flush()
        for k, c in counts.items():
            total[k] = total.get(k, 0) + c
    f.close()
    print(fam, pi, X1, X2, "(this run)", sorted(total.items()))


if __name__ == "__main__":
    main()
