"""Does the image of Gross's theta element in Z[G_q] vanish more often at rank 4 than at rank 2?
(docs/RANK-BEYOND-THREE.md, section 3.2.)

For an inert D and an odd prime q | h(D), G_q is the q-part of Pic(O_D) and the image of theta = sum F(x^sigma) sigma
in Z[G_q] is the vector of coset sums of F over the cosets of the prime-to-q part. It vanishes identically exactly
when theta(chi) = 0 for every character chi of Pic(O_D) of q-power order (trivial character included); by Gross's
formula that is the vanishing of L(E/K, chi, 1) for those chi.

Asserted: for a prime q dividing #E(Q)_tors, no coset sum is 0 mod q (F is constant mod q, Fbar != 0 mod q, and
each coset has h(D)/|G_q| points, prime to q), so the image never vanishes identically.
Counted (looked at): identical vanishing at the given rank-4 discriminants and at the first n rank-2 discriminants
with |D| > 10^5 of a twist_rank_search.py table.

Run from the workshop root:
    python -I scripts/numerics/rank_ladder/odd_part_projection.py <p> <ranks.tsv> <D1,D2,... (rank 4)> <n>
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gross_data  # noqa: E402
import cm_points  # noqa: E402

pari = gross_data.pari


def coset_sums(o, q):
    vs = [int(pari.valuation(n, q)) for n in o.cyc]
    idx = [i for i in range(len(vs)) if vs[i] > 0]
    sums = {}
    for pt, Fv in zip(o.points, o.F):
        e = tuple(pt["expo"][i] % q ** vs[i] for i in idx)
        sums[e] = sums.get(e, 0) + Fv
    return sums


def main():
    p, ranks, r4, n2 = int(sys.argv[1]), sys.argv[2], [int(x) for x in sys.argv[3].split(",")], int(sys.argv[4])
    L = gross_data.Level(p)
    tors_primes = [int(x) for x in pari.factor(L.tors)[0]] if L.tors > 1 else []
    r2 = []
    for line in open(ranks):
        if line.startswith("#"):
            continue
        fam, D, pi, lo, hi = line.split()[:5]
        if lo == hi == "2" and int(D) < -10 ** 5:
            r2.append(int(D))
    for tag, Ds in (("rank 4", r4), ("rank 2", r2[:n2])):
        tally = {}
        for D in Ds:
            o = cm_points.CMOrbit(L, D)
            for q in [int(x) for x in pari.factor(o.h)[0]] if o.h > 1 else []:
                if q == 2:
                    continue
                sums = coset_sums(o, q)
                if q in tors_primes:
                    assert all(v % q != 0 for v in sums.values()), (p, D, q, sums)
                zero = all(v == 0 for v in sums.values())
                tally.setdefault(q, [0, 0])
                tally[q][0] += zero
                tally[q][1] += 1
                if tag == "rank 4":
                    print(f"p = {p}, D = {D}, h = {o.h} {o.cyc}, q = {q}: image in Z[G_q] "
                          f"{'vanishes' if zero else 'does not vanish'}", flush=True)
        print(f"p = {p}, {tag} ({len(Ds)} D): identical vanishing / tested, by q: "
              + ", ".join(f"{q}: {a}/{b}" for q, (a, b) in sorted(tally.items())), flush=True)


if __name__ == "__main__":
    main()
