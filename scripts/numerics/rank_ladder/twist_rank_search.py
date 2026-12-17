"""Ranks in the twist families of the rank ladder (docs/RANK-BEYOND-THREE.md, section 2).

For a newform f of prime level N with sign +1 and L(f, 1) != 0 (the optimal curves 11a1, 17a1, 19a1, 37b1, 67a1,
109a1), and every fundamental D < 0 prime to N with |D| <= X, the twist E^D is examined:
  * the parity bit pi_D = [chi_D(N) = +1] (N splits in Q(sqrt D)); the sign of E^D is chi_D(-N) = -chi_D(N);
  * PARI's ellrank: a lower bound lo (independent points found) and an upper bound hi (2-descent with the
    Cassels-Tate pairing) for rank E^D(Q).
For the congruent-number family (twists of 32a2: E_n : y^2 = x^3 - n^2 x, n squarefree), the same with
sign -1 exactly for n = 5, 6, 7 (mod 8).

Asserted:
  1. each base curve has prime conductor N (32 for 32a2), root number +1 and analytic rank 0 (PARI);
  2. at every D, the root number of E^D is (-1)^pi_D (Birch's lemma; checked against ellrootno at |D| <= 2000);
  3. at every D, hi = pi_D (mod 2) (the 2-Selmer parity theorem of Dokchitser-Dokchitser, with Sha[2] of
     even dimension), and lo <= hi.
Floats are not used. Output: a TSV of every D with hi >= 2 (family, D, pi, lo, hi) and the counts by (pi, lo, hi),
written to the file named on the command line; the run resumes from the last D written.

Run from the workshop root:
    python -I scripts/numerics/rank_ladder/twist_rank_search.py <family> <X> <outfile> [<Xstart>]
"""
import os
import sys
import time

import cypari2

pari = cypari2.Pari()
pari.allocatemem(1 * 10 ** 9)

CURVES = {"11a1": [0, -1, 1, -10, -20], "17a1": [1, -1, 1, -1, -14], "19a1": [0, 1, 1, -9, -15],
          "37b1": [0, 1, 1, -23, -50], "67a1": [0, 1, 1, -12, -21], "109a1": [1, -1, 0, -8, -7],
          "32a2": [0, 0, 0, -1, 0]}


def base(fam):
    E = pari.ellinit(CURVES[fam])
    N = int(pari.ellglobalred(E)[0])
    assert (N == 32) if fam == "32a2" else (int(pari.isprime(N)) == 1 and str(N) == fam[:-2]), fam
    assert int(pari.ellrootno(E)) == 1 and int(pari.ellanalyticrank(E)[0]) == 0, fam
    return E, N


def items(fam, N, X, start):
    """(key, D, pi, model) for the family, |D| or n from start to X."""
    if fam == "32a2":
        for n in range(start, X + 1):
            if not pari.issquarefree(n):
                continue
            pi = 1 if n % 8 in (5, 6, 7) else 0
            yield n, int(pari.quaddisc(-n)), pi, [0, 0, 0, -n * n, 0]
    else:
        for d in range(max(start, 3), X + 1):
            D = -d
            if d % N == 0 or not pari.isfundamental(D):
                continue
            pi = 1 if int(pari.kronecker(D, N)) == 1 else 0
            yield d, D, pi, None


def main():
    fam, X, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    start = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    E, N = base(fam)
    counts = {}
    if os.path.exists(out):  # resume
        for line in open(out):
            if line.startswith("#last"):
                start = max(start, int(line.split()[1]) + 1)
            elif line.startswith("#count"):
                _, pi, lo, hi, c = line.split()
                counts[(int(pi), int(lo), int(hi))] = int(c)
    f = open(out, "a")
    t0, last = time.time(), None
    for key, D, pi, model in items(fam, N, X, start):
        Et = pari.ellinit(model) if model else pari.ellinit(pari.elltwist(E, D))
        if key <= 2000:
            assert int(pari.ellrootno(Et)) == (-1) ** pi, (fam, D)
        r = pari.ellrank(Et)
        lo, hi = int(r[0]), int(r[1])
        assert lo <= hi and hi % 2 == pi, (fam, D, lo, hi, pi)
        counts[(pi, lo, hi)] = counts.get((pi, lo, hi), 0) + 1
        if hi >= 2:
            f.write(f"{fam}\t{D if model is None else key}\t{pi}\t{lo}\t{hi}\n")
        last = key
        if time.time() - t0 > 60:
            f.write(f"#last {last}\n")
            for k, c in sorted(counts.items()):
                f.write(f"#count {k[0]} {k[1]} {k[2]} {c}\n")
            f.flush()
            t0 = time.time()
    if last is not None:
        f.write(f"#last {last}\n")
        for k, c in sorted(counts.items()):
            f.write(f"#count {k[0]} {k[1]} {k[2]} {c}\n")
    f.write(f"#done {X}\n")
    f.close()
    print(fam, "done to", X, sorted(counts.items()))


if __name__ == "__main__":
    main()
