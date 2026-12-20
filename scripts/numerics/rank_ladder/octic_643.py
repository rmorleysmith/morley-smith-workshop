"""An upper bound on Sel_3 using Schaefer–Stoll, §§4–7. See CLASS-FIELD-POINTS.
bnfcertify is essential and can take several minutes.
"""

from cypari2 import Pari

P = Pari()
P.allocatemem(350000000, silent=True)
E = P.ellinit([1, -1, 1, -1, -14])
W = P.elltwist(E, -643)
assert int(W.ellglobalred()[0]) == 17 * 643**2
assert [int(W.elllocalred(t)[3]) for t in (17, 643)] == [2, 2]
# If y0=2y+x+1 on E, the field of a nonzero W[3] point is
# Q(x,sqrt(-643)*y0). Eliminate x (named y in the resultant).
x, y = P("x"), P("y")
quartic = E.elldivpol(3).subst("x", y)
assert quartic.polisirreducible() and int(P.polgalois(quartic)[0]) == 24
assert list(P.nfinit(P.polredabs(quartic)).nf_get_sign()) == [2, 1]
raw = P.polresultant(quartic, x**2 + 643 * (4 * y**3 - 3 * y**2 - 2 * y - 55), y)
assert raw.poldegree() == 8 and raw.polisirreducible()
f = P.polredabs(raw)
K = P.bnfinit(f, 1)
assert list(K.nf_get_sign()) == [2, 3] and int(K.bnf_get_tu()[0]) == 2
primes = P.idealprimedec(K, 3)
assert len(primes) == 1 and (int(primes[0][2]), int(primes[0][3])) == (8, 1)
assert list(K.bnf_get_cyc()) == [2]
print("Point field", f, "discriminant", P.nfdisc(f), flush=True)
certified = P.bnfcertify(K)
assert certified == 1
print("Certified class number 2. Anti-invariant unit dimension (2+3-1)-(2+1-1) = 2.")
