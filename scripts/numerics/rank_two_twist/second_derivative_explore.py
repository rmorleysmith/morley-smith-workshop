"""Sizing for the certificate of L''(E, 1) != 0, E = 19a1 (x) chi_{-23}, N = 10051 (floats only).

S = sum_m a_m K(m x), x = 2 pi / sqrt(N), K(y) = int_1^oo log^2 t e^{-yt} dt.
Prints S, K(x), the chord lower bound for K(x), per-m tangent upper bounds for the negative terms
with the best a = 2^k, and the tail bound for several M.
Run: systemd-run --user --scope -p MemoryMax=4G ~/Math/.venv/bin/python -I second_derivative_explore.py
"""
import math
import cypari2

pari = cypari2.Pari()
pari.set_real_precision(40)
gp = lambda s: pari(s)

A = (0, 1, 1, -4937, 140415)
N = 10051
MMAX = 220


def count_affine(p):
    a1, a2, a3, a4, a6 = A
    c = 0
    for x in range(p):
        rhs = (x ** 3 + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - rhs) % p == 0:
                c += 1
    return c


def primes_upto(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, n + 1):
        if s[i]:
            for j in range(i * i, n + 1, i):
                s[j] = False
    return [i for i in range(n + 1) if s[i]]


ap = {}
for p in primes_upto(MMAX):
    ap[p] = p - count_affine(p)
ap[23] = 0  # additive
a = [0] * (MMAX + 1)
a[1] = 1


def apow(p, e):
    if e == 0:
        return 1
    if p in (19, 23):
        return ap[p] ** e
    prev, cur = 1, ap[p]
    for _ in range(e - 1):
        prev, cur = cur, ap[p] * cur - p * prev
    return cur


for n in range(2, MMAX + 1):
    m, r = n, 1
    for p in primes_upto(n):
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        if e:
            r *= apow(p, e)
    a[n] = r
print("a_1..30:", a[1:31])

x = 2 * math.pi / math.sqrt(N)
print("x =", x, " 1/x =", 1 / x, " e^-x =", math.exp(-x))


def K(y):
    return float(gp(f"intnum(t=1,[+oo,{y}],log(t)^2*exp(-{y}*t))"))


Kv = {m: K(m * x) for m in range(1, 200)}
S = sum(a[m] * Kv[m] for m in range(1, 200))
print("S =", S, " K(x) =", Kv[1])
neg = sum(a[m] * Kv[m] for m in range(2, 200) if a[m] < 0)
pos = sum(a[m] * Kv[m] for m in range(2, 200) if a[m] > 0)
print("negative part", neg, " positive part (m>=2)", pos)

L2 = math.log(2)


def tangentK(y, k):
    al, be, w = k * L2 - 1, 2.0 ** (-k), 1 / y
    return math.exp(-y) * ((al + be) ** 2 * w + 2 * be * (al + be) * w * w + 2 * be * be * w ** 3)


def chordsK(y, J):
    w, E, tot = 1 / y, math.exp(-y), 0.0
    for j in range(J):
        c = 2 ** j
        Aj = j * j * w + 2 * j * w * w / c + 2 * w ** 3 / c ** 2
        Bj = (j + 1) ** 2 * w + 2 * (j + 1) * w * w / c + 2 * w ** 3 / c ** 2
        tot += E ** c * Aj - E ** (2 * c) * Bj
    return L2 ** 2 * tot


for J in (6, 7, 8, 9, 10):
    print("chords J =", J, ":", chordsK(x, J))

tot_true, tot_U = 0.0, 0.0
for M in (100, 120, 140, 160, 180):
    tail = 2 * (1 / x) ** 3 * math.exp(-x) ** (M + 1) / ((M + 1) * (1 - math.exp(-x)))
    print("M =", M, " tail bound", tail)
M = 140
worst = []
for m in range(2, M + 1):
    if a[m] < 0:
        best = min(range(0, 12), key=lambda k: tangentK(m * x, k))
        U = tangentK(m * x, best)
        tot_true += -a[m] * Kv[m]
        tot_U += -a[m] * U
        worst.append((-a[m] * (U - Kv[m]), m, best, a[m], Kv[m], U))
print("negative terms, M =", M, ": true", tot_true, " tangent bound", tot_U)
worst.sort(reverse=True)
for w in worst[:12]:
    print("  loss %.4f m %d k %d a %d K %.5f U %.5f" % w)
