"""Data of the rung-4 modules at 17a1 (x) chi_{-30199}, asserted exactly.

Usage: python gen_rung4_17m30199.py

Checks the constants of
  tau-track/TauTrack/RankLadder/Rung4/Geometric17m30199.lean (embedding numbers, chunks, equilibrium),
  tau-track/TauTrack/RankLadder/Rung4/Curve17m30199.lean (curve, points, functionals modulo 3),
  tau-track/TauTrack/RankLadder/Rung4/Rule17m30199.lean (the twist model).
Integer arithmetic throughout; PARI (cypari2) supplies the class number, ellrank and the point counts,
each re-checked here where it enters a Lean constant.
"""
from fractions import Fraction as Fr
from math import isqrt

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)

D = -30199
assert 30199 == 13 * 23 * 101 and D % 4 == 1
assert int(pari.isfundamental(D)) == 1
assert int(pari.kronecker(D, 17)) == -1          # 17 inert in Q(sqrt D)

# --- the embedding numbers: Gross's lattices of the two maximal orders at 17, w = (3, 1), psi = (1, -1)
S17 = [[[3, 1, -1], [1, 23, 11], [-1, 11, 23]], [[7, 3, 2], [3, 11, -4], [2, -4, 20]]]
W17 = [3, 1]
PSI = [1, -1]


def tf(S, a, b, c):
    return (S[0][0]*a*a + S[1][1]*b*b + S[2][2]*c*c + 2*S[0][1]*a*b + 2*S[0][2]*a*c
            + 2*S[1][2]*b*c)


def tdet(S):
    return (S[0][0]*(S[1][1]*S[2][2] - S[1][2]**2) - S[0][1]*(S[0][1]*S[2][2] - S[1][2]*S[0][2])
            + S[0][2]*(S[0][1]*S[1][2] - S[1][1]*S[0][2]))


def box_ok(S, n, b):
    A = [S[1][1]*S[2][2] - S[1][2]**2, S[0][0]*S[2][2] - S[0][2]**2, S[0][0]*S[1][1] - S[0][1]**2]
    return all(A[k] > 0 for k in range(3)) and tdet(S) > 0 and all(
        A[k]*n < tdet(S)*(b[k] + 1)**2 for k in range(3))


def line_count(S, n, b, c):
    """The quadratic formula on the line (., b, c), as in Rung4.Slices.sliceCount."""
    A = S[0][0]
    B = 2*S[0][1]*b + 2*S[0][2]*c
    C = S[1][1]*b*b + S[2][2]*c*c + 2*S[1][2]*b*c - n
    disc = B*B - 4*A*C
    if disc < 0:
        return 0
    r = isqrt(disc)
    a1, a2 = (r - B) // (2*A), (-r - B) // (2*A)
    return int(tf(S, a1, b, c) == n) + int(a2 != a1 and tf(S, a2, b, c) == n)


n = -D
boxes = [(103, 42, 42), (73, 59, 42)]
cuts = [[0, 21, 42, 63, 85], [0, 30, 60, 90, 119]]
chunks = [[30, 28, 30, 32], [24, 36, 38, 22]]
e = []
for i in range(2):
    S, (b0, b1, b2) = S17[i], boxes[i]
    assert box_ok(S, n, (b0, b1, b2))
    got = []
    for lo, hi in zip(cuts[i], cuts[i][1:]):
        got.append(sum(line_count(S, n, k - b1, c) for k in range(lo, hi) for c in range(-b2, b2 + 1)))
    assert got == chunks[i], got
    brute = sum(1 for a in range(-b0, b0 + 1) for b in range(-b1, b1 + 1) for c in range(-b2, b2 + 1)
                if tf(S, a, b, c) == n)
    assert brute == sum(got)
    e.append(brute)
assert e == [120, 120]
assert sum(p*x for p, x in zip(PSI, e)) == 0                     # t_D = 0
h = int(pari.qfbclassno(D))
assert h == 80
c = [Fr(e[i], 2*W17[i]) for i in range(2)]                       # the Gross point
assert c == [20, 60]
assert sum(c) == (1 - int(pari.kronecker(D, 17))) * h // 2       # Eichler's count, #O_D^x = 2
eq = [Fr(1, W17[i]) / sum(Fr(1, w) for w in W17) for i in range(2)]
assert [80*x for x in eq] == c                                   # 80 times the equilibrium
print("e(-30199) =", e, " t_D = 0,  c_D = (20, 60) = 80 * equilibrium,  h =", h)

# --- the curve
E17 = [1, -1, 1, -1, -14]
t, nn = 1, 7550
d = t*t - 4*nn
assert d == D
tw = [t*E17[0], d*E17[1] - nn*E17[0]**2, d*t*E17[2], d*d*E17[3] - 2*d*nn*E17[0]*E17[2],
      d**3*E17[4] - d*d*nn*E17[2]**2]


def change(E, u, r, s, tt):
    A1, A2, A3, A4, A6 = E
    return [Fr(A1 + 2*s, u), Fr(A2 - s*A1 + 3*r - s*s, u**2), Fr(A3 + r*A1 + 2*tt, u**3),
            Fr(A4 - s*A3 + 2*r*A2 - (tt + r*s)*A1 + 3*r*r - 2*s*tt, u**4),
            Fr(A6 + r*A4 + r*r*A2 + r**3 - tt*A3 - tt*tt - r*tt*A1, u**6)]


curveE = [1, -1, 1, -626985976, 382990407587636]
assert change(tw, 1, -7550, 0, 18875) == curveE                  # varT_smul
Em = pari.ellminimalmodel(pari.elltwist(pari.ellinit(E17), D))
assert [int(x) for x in Em[:5]] == curveE
EE = pari.ellinit(curveE)
assert int(EE[11]) == -(17**4 * 13**6 * 23**6 * 101**6)
assert int(pari.ellglobalred(EE)[0]) == 17 * 30199**2
assert int(pari.elltors(EE)[0]) == 2
lo_hi = pari.ellrank(EE)
assert int(lo_hi[0]) == 4 and int(lo_hi[1]) == 4
u = 11
curveW = [curveE[k] * u**[1, 2, 3, 4, 6][k] for k in range(5)]
assert curveW == [11, -121, 1331, -9179701674616, 678490869456360019796]
PE = [(Fr(-62140), Fr(13521892)), (Fr(63762), Fr(24508693)), (Fr(268485), Fr(139751872)),
      (Fr(41048021, 121), Fr(263336339908, 1331))]
XW = [-7518940, 7715202, 32486685, 41048021]
YW = [17997638252, 32621070383, 186009741632, 263336339908]


def on(E, x, y):
    a1, a2, a3, a4, a6 = E
    return y*y + a1*x*y + a3*y == x**3 + a2*x*x + a4*x + a6


for (x, y), X, Y in zip(PE, XW, YW):
    assert on(curveE, x, y) and X == x*u*u and Y == y*u**3 and on(curveW, X, Y)
WW = pari.ellinit(curveW)
# no 3-torsion: #W(F_5) = 8
assert int(pari.ellcard(pari.ellinit(curveW, 5))) == 8
# the functionals modulo 3: m P_i = e_i T in W(F_p)
F = [(7, 4, [1, 1, 1, 2], (0, 1)), (19, 8, [1, 1, 1, 1], (10, 9)), (41, 16, [1, 1, 2, 0], (7, 1)),
     (43, 16, [1, 2, 1, 1], (16, 28))]
for p, m, ev, T in F:
    Wp = pari.ellinit(curveW, p)
    assert int(pari.ellcard(Wp)) == 3*m
    Tp = [pari.Mod(T[0], p), pari.Mod(T[1], p)]
    assert pari.ellisoncurve(Wp, Tp) and pari.ellmul(Wp, Tp, 3) == [0] and Tp != [0]
    for X, Y, k in zip(XW, YW, ev):
        assert pari.ellmul(Wp, [pari.Mod(X, p), pari.Mod(Y, p)], m) == pari.ellmul(Wp, Tp, k)
M = pari.matrix(4, 4, [x for f in F for x in f[2]])
assert int(pari.matrank(M * pari.Mod(1, 3))) == 4
print("curve, points, functionals modulo 3 at p = 7, 19, 41, 43 and #W(F_5) = 8: checked")
