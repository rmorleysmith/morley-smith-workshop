"""Detail for the top target E^D = 19a1 twisted by chi_{-23} (exact PARI computations, to look).
Run: systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 ~/Math/.venv/bin/python -I twist19_detail.py
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(38)

E19 = {"19a1": [0, 1, 1, -9, -15], "19a2": [0, 1, 1, -769, -8470], "19a3": [0, 1, 1, 1, 0]}
D = -23
print("isogeny class of 19a1 twisted by -23 (minimal models):")
for lab, a in E19.items():
    E = pari.ellinit(a)
    Et = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, D))))
    print(" ", lab, "tors", pari.elltors(E)[0], "-> twist", list(Et[:5]), "N", pari.ellglobalred(Et)[0],
          "tors", pari.elltors(Et)[0], "c_p", pari.ellglobalred(Et)[2])

Et = pari.ellinit([0, 1, 1, -4937, 140415])
E = pari.ellinit(E19["19a1"])
# 1. a_n(E^D) = chi_{-23}(n) a_n(19a1), n <= 5000, exact
an_t = pari.ellan(Et, 5000)
an_e = pari.ellan(E, 5000)
ok = all(int(an_t[n - 1]) == int(pari.kronecker(D, n)) * int(an_e[n - 1]) for n in range(1, 5001))
print("a_n(E^D) == kronecker(-23, n) a_n(19a1) for n <= 5000:", ok)
print("a_19(E^D) =", an_t[18], " a_23(E^D) =", an_t[22], " a_529 =", an_t[528], " kronecker(-23,-19) =",
      pari.kronecker(D, -19), " root number", pari.ellrootno(Et))
# 2. points, on curve, independence mod 2 via reductions
P1, P2 = [15, 264], [61, 264]
print("P1, P2 on curve:", pari.ellisoncurve(Et, P1), pari.ellisoncurve(Et, P2), " P1+P2 =", pari.elladd(Et, P1, P2))
print("naive heights (PARI ellheight, BSD normalisation):", pari.ellheight(Et, P1), pari.ellheight(Et, P2))
good = []
for p in pari.primes(60):
    p = int(p)
    if 10051 % p == 0:
        continue
    Ep = pari.ellinit(list(Et[:5]), p)
    cyc = pari.ellgroup(Ep)
    n = int(pari.ellcard(Ep))
    if n % 2:
        good.append((p, n, None))
        continue
    # image in E(F_p)/2E(F_p): test P in 2E(F_p) via ellmul by odd part
    def in2(P):
        Q = [pari.Mod(P[0], p), pari.Mod(P[1], p)]
        # P in 2E(F_p) iff the 2-primary component of P is in 2*(2-primary part); use group structure
        m = n
        while m % 2 == 0:
            m //= 2
        R = pari.ellmul(Ep, Q, m)  # projection to 2-primary part
        # 2-primary part is Z/2^a x Z/2^b; R in 2*E[2^inf] iff exists S with 2S = R:
        return pari.ellisdivisible(Ep, R, 2) != 0
    try:
        good.append((p, n, (int(not in2(P1)), int(not in2(P2)))))
    except Exception as ex:
        good.append((p, n, "err " + str(ex)[:40]))
# (the mod-2 independence check is done by brute force in parity_functionals.py)
# the 19a3-twist model and its generators
E3 = pari.ellinit([0, 1, 1, 353, 230])
r3 = pari.ellrank(E3)
print("19a3 twist model [0,1,1,353,230]: ellrank", r3[0], r3[1], r3[2], "points", r3[3],
      "saturated:", pari.ellsaturation(E3, r3[3], 100), "disc", pari.factor(E3.disc()), "tors", pari.elltors(E3)[0])
# 3. Selmer data
r = pari.ellrank(Et)
print("ellrank:", r[0], r[1], r[2], "  #ell2cover =", len(pari.ell2cover(Et)))
# 4. cubic field of the 2-division
b2, b4, b6 = Et[5], Et[6], Et[7]
x = pari("x")
f = 4 * x**3 + b2 * x**2 + 2 * b4 * x + b6
print("2-division cubic:", f, " polredabs:", pari.polredabs(f), " disc:", pari.nfdisc(pari.polredabs(f)))
L = pari.bnfinit(pari.polredabs(f), 1)
print("  class number", L.bnf_get_no(), " unit rank / units:", L.bnf_get_fu())
for q in [2, 19, 23]:
    dec = pari.idealprimedec(L, q)
    print("  primes above", q, ":", [(int(pr[2]), int(pr[3])) for pr in dec], "(e, f)")
# 5. Tamagawa, Kodaira, Sha_an, BSD pieces
g = pari.ellglobalred(Et)
ar = pari.ellanalyticrank(Et)
H = pari.ellheightmatrix(Et, [P1, P2])
print("Tamagawa product", g[2], " L''(1)/2 =", ar[1] / 2, " Reg =", pari.matdet(H), " ellbsd =", pari.ellbsd(Et),
      " Sha_an =", ar[1] / 2 / (pari.ellbsd(Et) * pari.matdet(H)))
# 6. isogenies
print("isogeny matrix of E^D:", pari.ellisomat(Et)[1])
# 7. the 3-torsion field / 3-isogeny kernel field
print("3-division poly factors:", pari.factor(pari.elldivpol(Et, 3))[0])
