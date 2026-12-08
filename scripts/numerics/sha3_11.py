"""Numbers for the construction sheet Sha(11a1)[3] (calibration only)."""
import cypari2
pari = cypari2.Pari()
pari.allocatemem(2*10**9)
E = pari.ellinit([0, -1, 1, -10, -20])
print("disc", E[11], "c4", E[9], "c6", E[10])
# a_p and char polys mod 3
ps = [p for p in range(2, 200) if pari.isprime(p)]
rows = []
for p in ps:
    ap = int(pari.ellap(E, p))
    cp = ((-ap) % 3, p % 3)  # x^2 - a_p x + p  -> (coeff of x, const) mod 3
    rows.append((p, ap, ap % 3, p % 3))
print("p, a_p, a_p mod 3, p mod 3")
for r in rows[:30]:
    print(r)
# classify by (trace, det) mod 3
from collections import Counter
print(Counter((r[2], r[3]) for r in rows if r[0] not in (3, 11)))
x = pari('x')
psi3 = pari('3*x^4 - 4*x^3 - 60*x^2 - 237*x - 21')
print("psi3 (pari elldivpol)", pari.elldivpol(E, 3))
print("factor over Q", pari.factor(psi3))
for p in [2, 5, 7, 13, 17, 19, 23]:
    print("mod", p, pari.factormod(psi3, p))
print("polgalois", pari.polgalois(pari('x^4 - 4*x^3 - 180*x^2 - 2133*x - 567')))
f = pari('x^4 - 4*x^3 - 180*x^2 - 2133*x - 567')
print("poldisc f", pari.factor(pari.poldisc(f)))
fr = pari.polredabs(f)
print("polredabs", fr)
K = pari.bnfinit(fr, 1)
print("L: disc", pari.factor(K.nf_get_disc() if hasattr(K,'nf_get_disc') else K[6][2]))
nf = K[6]
print("sign", nf[1], "disc", nf[2], pari.factor(nf[2]))
print("class group", K[7][0])
print("fund units", pari.bnfunits(K)[0] if True else None)
r1, r2 = int(nf[1][0]), int(nf[1][1])
import math
n = 4; D = abs(int(nf[2]))
mink = (4/math.pi)**r2 * math.factorial(n)/n**n * math.sqrt(D)
print("Minkowski bound L", mink, "r1,r2", r1, r2, "unit rank", r1 + r2 - 1)
# octic K = L(y(P)): (2y+a1x+a3)^2 = 4x^3 + b2 x^2 + 2 b4 x + b6 = 4x^3-4x^2-40x-79 with x = X/3
g = pari('x^4 - 4*x^3 - 180*x^2 - 2133*x - 567')
# rnf over L: compute absolute octic via polcompositum style: y^2 = 4(X/3)^3 - 4 (X/3)^2 - 40 X/3 - 79
oct = pari('polresultant(x^4 - 4*x^3 - 180*x^2 - 2133*x - 567, y^2 - (4*x^3 - 12*x^2 - 360*x - 2133)/27, x)')
print("octic (in y)", oct)
oct2 = pari.polredbest(pari.subst(oct, 'y', 'x'))
print("octic polredbest", oct2, pari.factor(oct2))
