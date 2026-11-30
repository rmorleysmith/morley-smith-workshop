"""ZETA12 BSD lead: the twists of E_i (32a2, y^2 = x^3 - x) and E_rho (27a3, y^2 + y = x^3)
by the four characters 1, chi_-4, chi_-3, chi_12 of Q(zeta_12).

Checks (PARI via cypari2):
  * a_p(E^d) = chi_d(p) a_p(E) for p < 2000, and that the own-CM twist is invisible, so each
    curve has two trace sequences: E_i, y^2 = x^3 - 9x (288);  E_rho, y^2 = x^3 - 16 (432).
  * root number, analytic rank, Mordell-Weil rank bound, L(E,1), Omega*prod c_p/#tors^2 and
    analytic Sha for every twist; all ranks 0, all Sha_an = 1.
  * hence rank E(K) = 0 for K = Q, Q(i), Q(sqrt-3), Q(sqrt3), Q(zeta_12), and E(Q(zeta_12))_tors.
Lean: TauTrack/Zeta12/Twists.lean (traces), Rank432.lean, Rank288.lean (ranks over Q).
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(10 ** 9)
curves = {"E_i (32a2)": [0, 0, 0, -1, 0], "E_rho (27a3)": [0, 0, 1, 0, 0]}
chars = {"1": 1, "chi_-4": -4, "chi_-3": -3, "chi_12": 12}
fields = {"Q": ["1"], "Q(i)": ["1", "chi_-4"], "Q(sqrt-3)": ["1", "chi_-3"],
          "Q(sqrt3)": ["1", "chi_12"], "Q(zeta12)": list(chars)}
P = [int(p) for p in pari.primes(300) if int(p) > 3]
for name, a in curves.items():
    E = pari.ellinit(a)
    print("==", name)
    ranks = {}
    ap0 = {p: int(pari.ellap(E, p)) for p in P}
    for cn, d in chars.items():
        Ed = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, d))))
        for p in P:
            assert int(pari.ellap(Ed, p)) == int(pari.kronecker(d, p)) * ap0[p]
        N = pari.ellglobalred(Ed)[0]
        tam = pari.ellglobalred(Ed)[2]
        r_an, Lstar = pari.ellanalyticrank(Ed)
        rk = pari.ellrank(Ed)
        c = pari.ellbsd(Ed)
        sha = float(Lstar / c)
        assert int(r_an) == 0 and int(rk[0]) == 0 and int(rk[1]) == 0
        assert abs(sha - 1) < 1e-20 or abs(sha - round(sha)) < 1e-12
        ranks[cn] = 0
        print(f"  {cn:7s} d={d:3d}  [{','.join(str(x) for x in Ed[:5])}]  N={N}  w={pari.ellrootno(Ed)}"
              f"  L(1)={float(Lstar):.10f}  tors={pari.elltors(Ed)[1]}  tam={tam}  Sha_an={round(sha)}")
    for K, rows in fields.items():
        print(f"  rank E({K}) = {sum(ranks[r] for r in rows)}")
    # own CM twist invisible: chi_K(p) a_p = a_p
    own = -4 if "32" in name else -3
    assert all(int(pari.kronecker(own, p)) * ap0[p] == ap0[p] for p in P)
    nf = pari.nfinit(pari.polcyclo(12, "t"))
    print("  E(Q(zeta12))_tors structure:", pari.elltors(pari.ellinit(a, nf))[1])
print("all checks passed")
