"""Exact data for the 2-descent on E = 19a1 (x) chi_{-23} (TauTrack/RankTwoTwist/Descent*.lean).

Run:  ~/Math/.venv/bin/python -I descent_data.py   (cypari2; every check is exact and asserted)

E : y^2 + y = x^3 + x^2 - 4937x + 140415.  X = 4x + 32, Y = 8y + 4 gives the model
W : Y^2 = f(X) = X^3 - 92X^2 - 76176X + 11485648 = 46^3 g(X/46), g = X^3 - 2X^2 - 36X + 118 (M19).
K = Q(theta), theta^3 + 2theta^2 + 4theta + 2 = 0 (disc -76), T = -184theta^2 - 230theta - 368.
"""
import cypari2

pari = cypari2.Pari()
gp = lambda s: pari(s)

gp("E = ellinit([0,1,1,-4937,140415])")
gp("W = ellchangecurve(E, [1/2, -8, 0, -1/2])")
assert str(gp("W[1..5]")) == "[0, -92, 0, -76176, 11485648]"
assert gp("W.disc") == gp("-2^12*19^3*23^6")
gp("f = r^3 - 92*r^2 - 76176*r + 11485648")
gp("g = t^3 + 2*t^2 + 4*t + 2")
assert gp("poldisc(f)") == gp("-2^8*19^3*23^6")
assert gp("f") == gp("46^3*subst(r^3 - 2*r^2 - 36*r + 118, r, r/46)")
assert gp("polisirreducible(f)") == 1
# the points X = 92, 276 (x = 15, 61 on E)
assert gp("ellisoncurve(W, [92, 2116])") == 1 and gp("ellisoncurve(W, [276, 2116])") == 1


def quot(num, den, var):
    q, rem = gp(f"divrem({num}, {den}, {var})")
    assert rem == 0, (num, den)
    return q


# DescentModel: theta = (2T^2 + 207T - 126960)/20102 is a root of g; T = -184theta^2 - 230theta - 368
gp("th = (2*r^2 + 207*r - 126960)/20102")
q1 = quot("subst(g, t, th)", "f", "r")
assert q1 == gp("1/1015378162651*r^3 + 35/88293753274*r^2 - 189/7677717676*r - 11359/667627624")
q2 = quot("r - subst(-184*t^2 - 230*t - 368, t, th)", "f", "r")
assert q2 == gp("8/4392287*r + 104/190969")
# Descent19/23: e = T(theta_p) is a root of f; theta(e) = theta_p; g(u) for u = e/23
gp("e = -184*t^2 - 230*t - 368")
assert quot("2*e^2 + 207*e - 126960 - 20102*t", "g", "t") == gp("67712*t + 33856")
assert quot("subst(r^3 - 4*r^2 - 144*r + 944, r, e/23)", "g", "t") == \
    gp("-512*t^3 - 896*t^2 - 1888*t - 936")
assert gp("e - 46*(-4*t^2 - 5*t - 8)") == 0
# DescentPrimes: the primes above 23 and the unit theta + 1
assert quot("(2*t+3)*(2*t^2+3*t+3)*(3*t+1) + 23*(t+1)^2", "g", "t") == gp("12*t + 16")
assert quot("(t+1)*(t^2+t+3) - 1", "g", "t") == 1
gp("K = nfinit(g)")
for elt, n in [("2*t+3", 23), ("2*t^2+3*t+3", 23), ("3*t+1", -23), ("t+1", 1), ("t", -2)]:
    assert gp(f"norm(Mod({elt}, g))") == n, elt
# combinations separating the primes above 23: 3, 7, 20 are prime to 23
assert gp("(2*t^2+3*t+3) - t*(2*t+3)") == 3
assert gp("3*(2*t+3) - 2*(3*t+1)") == 7
assert gp("9*(2*t^2+3*t+3) - (6*t+7)*(3*t+1)") == 20
assert gp("K.disc") == -76 and gp("bnfinit(g).no") == 1 and gp("K.r1") == 1
# 2 = -theta^3/(theta+1)^2: (2) = (theta)^3
assert quot("2*(t+1)^2 + t^3", "g", "t") == 1

# local data at 19: f = (X - e)(X - 15)^2 mod 19, e = 5, f'(5) = 5 mod 19
assert str(gp("factormod(subst(f, r, x), 19)")) == \
    "[Mod(1, 19)*x + Mod(4, 19), 2; Mod(1, 19)*x + Mod(14, 19), 1]"
assert gp("Mod(subst(deriv(f, r), r, 5), 19)") == gp("Mod(5, 19)")
assert gp("Mod(46*3, 19)") == gp("Mod(5, 19)")  # e = 46 e_M19, e_M19 = 3

# local data at 23: theta_23 = 19 is a simple root of g mod 23, u = e/23 = 11, g'(11) = 16,
# theta_23 + 1 = 20 is not a square mod 23
assert gp("Mod(subst(g, t, 19), 23)") == 0 and gp("Mod(subst(deriv(g, t), t, 19), 23)") != 0
assert gp("Mod(-2*(4*19^2 + 5*19 + 8), 23)") == gp("Mod(11, 23)")
assert gp("Mod(3*11^2 - 8*11 - 144, 23)") == gp("Mod(16, 23)")
squares = {int(gp(f"lift(Mod({a}, 23)^2)")) for a in range(23)}
assert 20 not in squares and 1 in squares and 16 in squares
assert all((16 * s) % 23 != 20 for s in squares)

# the local image at 23 in the theta = 19 component: classes of (x - e), by the case analysis
# of Descent23.goodAt23_sub_e23, never contain theta_23 + 1 = 20 (unit, non-square)
print("descent data: all identities and residues verified")
print("  #A(empty, 2) = 2^(1 + 1) = 4 (unit rank 1, class number 1); #Sel_2 <= 4")
