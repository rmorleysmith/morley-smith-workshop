import cypari2, math
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
def info(name, pol):
    pol = pari.polredabs(pol)
    K = pari.bnfinit(pol, 1)
    nf = K[6]
    n = int(pari.poldegree(pol)); r1, r2 = int(nf[1][0]), int(nf[1][1]); D = int(nf[2])
    mink = (4/math.pi)**r2 * math.factorial(n)/n**n * math.sqrt(abs(D))
    print(name, pol); print("  sig", (r1, r2), "disc", D, pari.factor(D))
    print("  class group", K[7][0], "unit rank", r1 + r2 - 1, "Minkowski", round(mink, 2))
    print("  bnfcertify", pari.bnfcertify(K))
    return K
L = info("L", pari('x^4 - 4*x^3 - 180*x^2 - 2133*x - 567'))
# K = Q(P): y^2 = (4X^3 - 12X^2 - 360X - 2133)/27 over L with X = 3x  (X root of f)
octK = pari('polresultant(x^4 - 4*x^3 - 180*x^2 - 2133*x - 567, 27*y^2 - (4*x^3 - 12*x^2 - 360*x - 2133), x)')
print(pari.factor(octK))
Kf = info("K=Q(P)", pari.subst(octK, 'y', 'x'))
octK2 = pari('polresultant(x^4 - 4*x^3 - 180*x^2 - 2133*x - 567, 27*y^2 + 3*(4*x^3 - 12*x^2 - 360*x - 2133), x)')
print(pari.factor(octK2))
Kf2 = info("K'=L(sqrt(-3d))", pari.subst(octK2, 'y', 'x'))
# sanity: the 3-division field degree 48
