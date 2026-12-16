"""Stage 1 data for E = 19a1 (x) chi_{-23}: y^2 + y = x^3 + x^2 - 4937 x + 140415 (exact, pure Python).

Point counts over F_p, the parity-functional certificates modulo 3 and 13 for P1 = (15, 264),
P2 = (61, 264), and the variable change to the integral twist model of 19a1 by (t, n) = (1, 6).
Run: ~/Math/.venv/bin/python -I curve_data.py
"""
A = (0, 1, 1, -4937, 140415)


def on(p, x, y, a=A):
    a1, a2, a3, a4, a6 = a
    return (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0


def add(p, P, Q, a=A):
    a1, a2, a3, a4, a6 = a
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2 + a1 * x2 + a3) % p == 0:
        return None
    if x1 == x2:
        l = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) * pow(2 * y1 + a1 * x1 + a3, -1, p) % p
    else:
        l = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (l * l + a1 * l - a2 - x1 - x2) % p
    y3 = (-(l + a1) * x3 - (y1 - l * x1) - a3) % p
    return (x3, y3)


def mul(p, n, P):
    R = None
    for _ in range(n):
        R = add(p, R, P)
    return R


def count(p, a=A):
    return sum(1 for x in range(p) for y in range(p) if on(p, x, y, a))


for p in (2, 3, 5, 7, 13, 19):
    print("p", p, "affine points", count(p), "#E(F_p)", count(p) + 1, "trace", p - count(p))
P1, P2 = (15, 264), (61, 264)
for p, m in ((3, 3), (13, 9)):
    Q1 = (P1[0] % p, P1[1] % p)
    Q2 = (P2[0] % p, P2[1] % p)
    print("mod", p, "P1", Q1, "P2", Q2, f"{m}*P1", mul(p, m, Q1), f"{m}*P2", mul(p, m, Q2))
    for T in (mul(p, m, Q1), mul(p, m, Q2)):
        if T is not None:
            print("   T", T, "2T", add(p, T, T))
# exact rational check P1 + P2
print("P1, P2 on E:", on(10 ** 30, *P1), on(10 ** 30, *P2))
# the integral twist of 19a1 = [0,1,1,-9,-15] by (t, n) = (1, 6), t^2 - 4n = -23
t, n = 1, 6
D = t * t - 4 * n
a1, a2, a3, a4, a6 = 0, 1, 1, -9, -15
tw = (t * a1, D * a2 - n * a1 ** 2, D * t * a3, D ** 2 * a4 - 2 * D * n * a1 * a3, D ** 3 * a6 - D ** 2 * n * a3 ** 2)
print("quadraticTwistOf 1 6 of 19a1:", tw)
# variable change (u, r, s, t) = (1, r, s, t) taking tw to A: find by search over small r, t
for r in range(-50, 51):
    for tt in range(-50, 51):
        s = 0
        b = list(tw)
        # Silverman's formulas with u = 1
        na1 = b[0] + 2 * s
        na2 = b[1] - s * b[0] + 3 * r - s * s
        na3 = b[2] + r * b[0] + 2 * tt
        na4 = b[3] - s * b[2] + 2 * r * b[1] - (tt + r * s) * b[0] + 3 * r * r - 2 * s * tt
        na6 = b[4] + r * b[3] + r * r * b[1] + r ** 3 - tt * b[2] - tt * tt - r * tt * b[0]
        if (na1, na2, na3, na4, na6) == A:
            print("variable change u=1, r =", r, "s =", s, "t =", tt)
