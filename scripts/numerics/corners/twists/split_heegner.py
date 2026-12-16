"""Heegner points at the elliptic points of X0(p) for the split corners (229, 277, 389, 433).

For a prime p split in K = Q(sqrt D), D in {-3, -4}, the elliptic points of X0(p) of the corner
are the roots of the Heegner forms [p, B, C] of discriminant D.  Their images under the modular
parametrization phi(tau) = sum a_n q^n / n of the optimal curve E lie in E(K); Gross-Zagier (1986)
gives h(y_K) proportional to L'(E, 1) L(E (x) chi_D, 1), so y_K is torsion exactly when one of the
two vanishes.

Asserted (exact): conductors, the number of Heegner forms, the triviality of the torsion of
E(K), and, where phi(tau) is not O, that its recognised rational coordinates lie on E.  Printed:
analytic ranks, root numbers, central values, the lattice coordinates of phi(tau) (floats).

Run: python -I split_heegner.py
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(60)

CURVES = {
    229: [1, 0, 0, -2, -1],
    277: [1, 0, 1, 0, -1],
    389: [0, 1, 1, -2, 0],
    433: [1, 0, 0, 0, 1],
}
NTERMS = 6000


def heegner_roots(p, D):
    """Roots tau = (-B + sqrt D) / (2p) of the forms [p, B, C], B mod 2p, B^2 - 4pC = D."""
    out = []
    for B in range(-p, p):
        if (B * B - D) % (4 * p) == 0:
            C = (B * B - D) // (4 * p)
            out.append((B, C))
    return out


def lattice_coords(z, w1, w2):
    """Real coordinates (x, y) with z = x w1 + y w2."""
    M = pari.matrix(2, 2, [pari.real(w1), pari.real(w2), pari.imag(w1), pari.imag(w2)])
    v = pari.matsolve(M, pari.matrix(2, 1, [pari.real(z), pari.imag(z)]))
    return v[0, 0], v[1, 0]


def main():
    for p, ai in CURVES.items():
        E = pari.ellinit(ai)
        assert int(pari.ellglobalred(E)[0]) == p
        rank = int(pari.ellanalyticrank(E)[0])
        an = pari.ellan(E, NTERMS)
        w1, w2 = E.omega()[0], E.omega()[1]
        print(f"p = {p}: E = {ai}, analytic rank {rank}, root number {int(pari.ellrootno(E))}")
        for D in (-3, -4):
            if pari.kronecker(D, p) != 1:
                continue
            ED = pari.ellinit(pari.elltwist(E, D))
            rD = int(pari.ellanalyticrank(ED)[0])
            LD = pari.lfun(ED, 1)
            forms = heegner_roots(p, D)
            assert len(forms) == 2, forms
            nf = pari.nfinit(f"x^2 - ({D})")
            EK = pari.ellinit(ai, nf)
            torsK = pari.elltors(EK)
            assert int(torsK[0]) == 1  # E(K) has trivial torsion: a torsion Heegner point is O
            print(f"  D = {D}: twist conductor {int(pari.ellglobalred(ED)[0])}, "
                  f"analytic rank of E(x)chi_D = {rD}, L(E(x)chi_D, 1) = {pari.real(LD)}")
            print(f"    E(K) torsion: {torsK[1]}; Heegner forms {forms}")
            for B, C in forms:
                tau = (-B + pari.sqrt(D)) / (2 * p)
                q = pari.exp(2 * pari.Pi() * pari("I") * tau)
                z = sum(an[n - 1] * q**n / n for n in range(1, NTERMS + 1))
                x, y = lattice_coords(z, w1, w2)
                pt = pari.ellztopoint(E, z)
                print(f"    tau = (-{B} + sqrt({D}))/{2 * p}: |q|^N = "
                      f"{float(abs(q) ** NTERMS):.1e}, lattice coords ({float(x):.12f}, {float(y):.12f})")
                if len(pt) == 1:
                    print("      phi(tau) = O (torsion)")
                else:
                    # recognise the coordinates as rationals; the point is then checked exactly
                    P = [pari.bestappr(pari.real(c), 10**6) for c in pt]
                    assert int(pari.ellisoncurve(E, P)) == 1
                    print(f"      phi(tau) = {P} in E(Q), canonical height {pari.ellheight(E, P)}")


if __name__ == "__main__":
    main()
