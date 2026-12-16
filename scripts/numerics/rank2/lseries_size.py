"""Size of a rigorous L^(r)(1) certificate (to look, nothing asserted).
Root number (-1)^r, Lambda(s) = N^{s/2}(2pi)^{-s}Gamma(s)L(s), psi(t) = f(it/sqrt N):
  Lambda^(r)(1) = 2 * sum_n a_n K_r(n x),  x = 2 pi / sqrt N,  K_r(y) = int_1^oo log^r t e^{-yt} dt,
and L^(r)(1) = x * Lambda^(r)(1) (Lambda(1+u) = (2pi)^{-1} sqrt N ... at s=1 the factor is 1/x and
the lower derivatives of L vanish), so L^(r)(1) = 2 x S, S = sum_n a_n K_r(n x).
Tail bounds: K_r(y) <= r! e^{-y} / y^{r+1};  |a_n| <= n^2 (corpus bound) or |a_n| <= d(n) sqrt n.
Run: systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 ~/Math/.venv/bin/python -I lseries_size.py
"""
import cypari2
import mpmath as mp

pari = cypari2.Pari()
pari.allocatemem(10**9)
mp.mp.dps = 30


def K(r, y):
    return mp.quad(lambda t: mp.log(t) ** r * mp.e ** (-y * t), [1, 2, 10, mp.inf])


def study(name, ainv, r, nmax=3000):
    E = pari.ellinit(ainv)
    N = int(pari.ellglobalred(E)[0])
    an = [int(c) for c in pari.ellan(E, nmax)]
    x = 2 * mp.pi / mp.sqrt(N)
    terms = []
    S = mp.mpf(0)
    neg = mp.mpf(0)
    pos = mp.mpf(0)
    cut = None
    for n in range(1, nmax + 1):
        a = an[n - 1]
        if a == 0:
            terms.append(0)
            continue
        y = n * x
        if y > 60:
            break
        k = K(r, y)
        t = a * k
        S += t
        if t < 0:
            neg += t
        elif n > 1:
            pos += t
        terms.append(t)
    first = an[0] * K(r, x)
    fact = mp.factorial(r)
    # tail bound with |a_n| <= n^2: sum_{n>M} n^2 r! e^{-nx}/(nx)^{r+1}
    def tail_sq(M):
        return sum(n ** 2 * fact * mp.e ** (-n * x) / (n * x) ** (r + 1) for n in range(M + 1, M + 4000))
    def tail_d(M):
        return sum(pari.numdiv(n) * mp.sqrt(n) * fact * mp.e ** (-n * x) / (n * x) ** (r + 1)
                   for n in range(M + 1, M + 4000))
    Msq = next(M for M in range(1, 5000) if tail_sq(M) < abs(S) / 10)
    Md = next(M for M in range(1, 5000) if tail_d(M) < abs(S) / 10)
    print(f"{name}: N = {N}, r = {r}, x = {mp.nstr(x, 8)}")
    print(f"  S = sum a_n K_r(nx) = {mp.nstr(S, 15)};  L^(r)(1) = 2xS = {mp.nstr(2 * x * S, 15)};"
          f"  L^(r)(1)/r! = {mp.nstr(2 * x * S / fact, 15)}")
    print(f"  first term K_r(x) = {mp.nstr(first, 10)}; sum of negative terms = {mp.nstr(neg, 10)};"
          f" sum of positive terms n >= 2 = {mp.nstr(pos, 10)}")
    print(f"  cut-off M with tail < |S|/10: {Msq} (|a_n| <= n^2), {Md} (|a_n| <= d(n) sqrt n);"
          f" nonzero a_n up to M (n^2 bound): {sum(1 for n in range(1, Msq + 1) if an[n - 1] != 0)}")
    return S


study("389a1", [0, 1, 1, -2, 0], 2)
study("5077a1", [0, 0, 1, -7, 6], 3)
study("19a1 x chi_-23", [0, 1, 1, -4937, 140415], 2)
study("11a1 x chi_-47", [0, -1, 1, -22826, 2411880], 2)
