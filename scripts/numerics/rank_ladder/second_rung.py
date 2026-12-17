"""What distinguishes rank 2 from rank 4 on the definite side (docs/RANK-BEYOND-THREE.md, section 3).

For a level p, a prime ell (the Kolyvagin prime of the construction) and inert discriminants D (chi_D(p) = -1):

  * the Galois orbit of Gross's point (cm_points.CMOrbit), and the first amplitude t_D = 2 lambda(1);
  * the genus amplitudes theta(chi_{D1}) for D = D1 D2 (cm_points.genus_components), with the signs of E^{D1}, E^{D2};
  * the augmentation order of theta = sum F(x^sigma) sigma in Z_(q)[Pic(O_D)] for odd q | h(D)
    (cm_points.augmentation_order);
  * Kolyvagin's derived amplitudes lambda(c) and lambda(c1 c2) mod ell (cm_points.derived_amplitude), for
    Kolyvagin primes c of ell: c inert in K, c != p, ell | c + 1, ell | a_c(E).

Asserted: the orbit check of cm_points (t_D from ideals = t_D from the ternary theta series); the Hecke relation on
every conductor-m fibre (sum = prod a_{c_i} F(x^sigma)); lambda(c) = 0 mod ell for each of the four smallest
Kolyvagin primes c (the parity of the definite side: complex conjugation inverts the generator and fixes F); the
genus amplitude vanishes whenever E^{D1} and E^{D2} both have sign -1; rho-bar_{E, ell} is surjective (ell = 3: the
3-division polynomial has Galois group S_4).
Looked at: which lambda(c1 c2) are non-zero mod ell (Sweeting, arXiv 2012.11771, Theorem D: the least number of
Kolyvagin primes with lambda(m) != 0 in O/I_m is max(r+, r-), here rank E^D when Sha is finite; lambda(m) = 0 in
O/I_m implies lambda(m) = 0 mod ell, since ell divides every generator a_c, c + 1 of I_m).

Run from the workshop root:
    python -I scripts/numerics/rank_ladder/second_rung.py <p> <ell> <npairs> <D1,D2,...>
"""
import itertools
import sys
import time

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import gross_data  # noqa: E402
import cm_points  # noqa: E402

pari = gross_data.pari


def kolyvagin_primes(L, p, D, ell, count, bound=2000):
    out = []
    for c in range(3, bound):
        if c == p or not int(pari.isprime(c)) or (c + 1) % ell or L.a(c) % ell:
            continue
        if int(pari.kronecker(D, c)) != -1:
            continue
        out.append(c)
        if len(out) == count:
            break
    return out


def surjective_mod3(E):
    f = pari.elldivpol(E, 3)
    return int(pari.polgalois(f / pari.pollead(f))[0]) == 24


def main():
    p, ell, npairs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    Ds = [int(x) for x in sys.argv[4].split(",")]
    L = gross_data.Level(p)
    if ell == 3:
        assert surjective_mod3(L.curve()), "rho-bar_3 not surjective"
    Xc = max(-D for D in Ds)
    counts = L.theta_counts(Xc)
    for D in Ds:
        t0 = time.time()
        Et = pari.ellinit(pari.elltwist(gross_data.CURVES[p], D))
        r = pari.ellrank(Et)
        o = cm_points.CMOrbit(L, D)
        tD = o.check_orbit(counts)
        line = [f"p = {p}, D = {D}: ellrank [{int(r[0])}, {int(r[1])}], h = {o.h} {o.cyc}, t_D = {tD}"]
        # genus amplitudes
        gens = cm_points.genus_components(o)
        gl = []
        for D1, D2, val in gens:
            w1 = int(pari.ellrootno(pari.ellinit(pari.elltwist(gross_data.CURVES[p], D1))))
            w2 = int(pari.ellrootno(pari.ellinit(pari.elltwist(gross_data.CURVES[p], D2)))) if D2 != 1 else 1
            if w1 == -1 and w2 == -1:
                assert val == 0, (D, D1, D2, val)
            gl.append(f"({D1})({D2}): theta = {val}, signs ({w1:+d}, {w2:+d})")
        line.append("  genus: " + "; ".join(gl))
        # augmentation orders at odd q | h
        ao = []
        for q in [int(x) for x in pari.factor(o.h)[0]] if o.h > 1 else []:
            if q == 2:
                continue
            k, n = cm_points.augmentation_order(o, q)
            ao.append(f"q = {q} (|G_q| = {n}): theta in I^{k}" + (" (capped)" if k == 6 else ""))
        line.append("  augmentation: " + ("; ".join(ao) if ao else "h(D) has no odd prime factor"))
        # Kolyvagin
        ks = kolyvagin_primes(L, p, D, ell, 8)
        singles = []
        for c in ks[:4]:
            lam, tot = cm_points.derived_amplitude(o, [c], ell)
            assert lam == 0, (D, c, tot)
            singles.append(c)
        pairs = []
        for cs in sorted(itertools.combinations(ks, 2), key=lambda t: (t[0] + 1) * (t[1] + 1))[:npairs]:
            lam, tot = cm_points.derived_amplitude(o, list(cs), ell)
            pairs.append((cs, lam))
        nz = sum(1 for _, lam in pairs if lam)
        line.append(f"  Kolyvagin primes of {ell}: {ks}; lambda(c) = 0 mod {ell} at {singles}; "
                    f"lambda(c1 c2) mod {ell}: " + ", ".join(f"{a}*{b}:{lam}" for (a, b), lam in pairs)
                    + f"  [{nz} of {len(pairs)} non-zero]  ({time.time() - t0:.0f}s)")
        print("\n".join(line), flush=True)


if __name__ == "__main__":
    main()
