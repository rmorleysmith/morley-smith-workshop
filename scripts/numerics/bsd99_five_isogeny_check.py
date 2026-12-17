#!/usr/bin/env python3
"""
Construction sheet for the 5-isogeny descent at E99 (tau-track/TauTrack/Corners/BSD99/,
docs/CORNERS-BSD99-4.md section 3).

E99 : y^2 - 3y = x^3 + 3x^2 - 9   (Lean: Twists.Twist99.curve99 = <0, 3, -3, 0, -9>),
the twist of 11a3 by chi_{-3}. F = Q(sqrt -3), tau its non-trivial automorphism.

Exact assertions (PARI's exact algorithms, integers and rationals only):
 1. E99: conductor 99, Delta = -3^6 * 11, j = -4096/11 = j(11a3); torsion trivial;
    Kodaira I0* at 3 with c_3 = 1, I1 at 11 with c_11 = 1.
 2. The 5-division polynomial has the factor x (x + 3). Over F the points
    P = (0, (3 + 3 sqrt -3)/2) and 2P = (-3, (3 + 3 sqrt -3)/2) have order 5, and
    tau(P) = -P. So ker(phi) = {O, +-P, +-2P} is Z/5 twisted by chi_{-3}.
 3. Velu's quotient E' = E99 / <P> (PARI ellisogeny with kernel polynomial x^2 + 3x) is
    E' = <0, 3, -3, -90, 531>, with x-map (x^5 + 6x^4 + 27x^3 - 162x - 243)/(x^2 + 3x)^2, conductor 99, j(E') = j(11a1) = -122023936/161051, and is the twist of
    11a1 by -3; E' has trivial torsion. The class is a chain E99 -5-> E' -5-> E''.
 4. chi_{-3}(5) = chi_{-3}(11) = -1, so E99(Q_5)[phi] = E99(Q_11)[phi] = 0, and E99(R)[phi] = 0.
 5. F has class number 1 and unit group mu_6; 3 ramifies, 5 and 11 are inert. The S-units
    sqrt(-3), 5, 11 (S = {3, 5, 11}) satisfy tau(a)/a in mu_6, so tau acts trivially on
    O_{F,S}^x / 5. Hence the chi_{-3}-eigenspace of F_S^x / F^x5 is 0, and the descent map of the
    dual isogeny, which lands there, is zero on S-unramified classes.
 6. Analytic rank 0 and the BSD quotient (printed only, never asserted).
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(10**9)

# 1. E99
E = pari.ellinit([0, 3, -3, 0, -9])
gr = pari.ellglobalred(E)
assert gr[0] == 99
assert pari('ellinit([0,3,-3,0,-9]).disc') == -8019 == -(3**6) * 11
assert pari('ellinit([0,3,-3,0,-9]).j') == pari('-4096/11')
assert pari('ellinit([0,-1,1,0,0]).j') == pari('-4096/11')  # 11a3
assert pari.elltors(E)[0] == 1
lr3 = pari.elllocalred(E, 3)
lr11 = pari.elllocalred(E, 11)
assert lr3[1] == -1 and lr3[3] == 1      # I0*, c_3 = 1
assert lr11[1] == 5 and lr11[3] == 1     # I1, c_11 = 1
assert pari.ellap(E, 11) == -1           # non-split at 11

# 2. the kernel
d5 = pari.elldivpol(E, 5)
assert pari('elldivpol(ellinit([0,3,-3,0,-9]),5) % (x^2 + 3*x)') == 0
pari('EF = ellinit([0,3,-3,0,-9], nfinit(y^2+3))')
pari('P = [0, (3 + 3*y)/2]; Q = [-3, (3 + 3*y)/2]')
assert pari('ellisoncurve(EF, P)') == 1 and pari('ellisoncurve(EF, Q)') == 1
assert pari('ellorder(EF, P)') == 5 and pari('ellorder(EF, Q)') == 5
assert pari('ellmul(EF, P, 2) == Q || ellmul(EF, P, 2) == ellneg(EF, Q)') == 1
# tau(P) = (0, (3 - 3 sqrt -3)/2) = -P
assert pari('ellneg(EF, P) == [0, (3 - 3*y)/2]') == 1

# 3. Velu's quotient
iso = pari('ellisogeny(ellinit([0,3,-3,0,-9]), x^2 + 3*x)')
Ep_coeffs = iso[0]
Ep = pari.ellinit(Ep_coeffs)
assert [int(c) for c in Ep_coeffs] == [0, 3, -3, -90, 531]
assert str(iso[1][0]) == 'x^5 + 6*x^4 + 27*x^3 - 162*x - 243'
assert pari.ellglobalred(Ep)[0] == 99
assert pari('ellinit(%s).j' % str(Ep_coeffs)) == pari('-122023936/161051')
assert pari('ellinit([0,-1,1,-10,-20]).j') == pari('-122023936/161051')  # 11a1
twist = pari('ellminimalmodel(elltwist(ellinit([0,-1,1,-10,-20]), -3))')
Epmin = pari.ellminimalmodel(Ep)
assert pari.ellglobalred(twist)[0] == 99
assert [twist[i] for i in range(5)] == [Epmin[i] for i in range(5)]
assert pari.elltors(Ep)[0] == 1
M = pari.ellisomat(E)[1]
assert list(M[0]) == [1, 5, 25]

# 4. local characters
assert pari.kronecker(-3, 5) == -1 and pari.kronecker(-3, 11) == -1

# 5. arithmetic of F = Q(sqrt -3)
bnf = pari('bnfinit(y^2+3)')
assert pari('bnfinit(y^2+3).no') == 1
assert pari('bnfinit(y^2+3).tu[1]') == 6
assert len(pari('idealprimedec(nfinit(y^2+3), 3)')) == 1
assert pari('idealprimedec(nfinit(y^2+3), 3)[1].e') == 2
assert pari('idealprimedec(nfinit(y^2+3), 5)[1].f') == 2
assert pari('idealprimedec(nfinit(y^2+3), 11)[1].f') == 2
# tau(sqrt -3) / sqrt -3 = -1, a unit; 5 and 11 are rational
assert pari('nfeltdiv(nfinit(y^2+3), -y, y)') == pari('nfalgtobasis(nfinit(y^2+3), -1)')

# 6. analytic data (printed only)
print("analytic rank:", pari.ellanalyticrank(E)[0])
print("ellbsd(E99) = Omega * prod c_p / #tors^2:", pari.ellbsd(E))
print("L(E99, 1):", pari.lfun(E, 1))
print("all assertions passed")
