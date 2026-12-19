"""Numerical central jets for the order-three character, including conductor l.
Uses a truncated, symmetrized Mellin integral. See CLASS-FIELD-TABLES.md.
"""

import math

import numpy as np
from class_orders import CURVES, P, norms
from scipy.integrate import cumulative_simpson
from scipy.special import k1


def weights():
    # Let z=4*pi*sqrt(n/C). Integrate w K_0(w) from z to infinity.
    # The second t-derivative adds 4 log^2(w/z). Two tail integrations
    # in log(z) turn z K_1(z) into the corresponding second weight.
    grid = np.linspace(-12, 5, 85001)
    z = np.exp(grid)
    step = grid[1] - grid[0]

    def tail(y):
        return cumulative_simpson(y[::-1], dx=step, initial=0)[::-1]

    w = z * k1(z)
    return grid, w, 8 * tail(tail(w))


def jet(q, l, scale):
    D = -q * l**2
    C = 17 * abs(D)
    m = C * scale
    h, cyc, gen, _ = P.quadclassunit(D)
    assert list(cyc) == [h] and int(h) % 3 == 0
    # Order-three weights on inverse pairs, including the ambiguous classes once.
    b = np.zeros(m + 1, dtype=np.int32)
    for i in range(int(h) // 2 + 1):
        w = 1 if i == 0 or 2 * i == h else 2 if i % 3 == 0 else -1
        r = norms(P.qfbpow(gen[0], i), m)
        if r:
            np.add.at(b, r, w)
    if l != 1:
        b[::l] = 0
    a = P("ecvec")(m)
    for lo in range(1, m + 1, 500000):
        hi = min(lo + 500000, m + 1)
        b[lo:hi] *= np.fromiter(
            (a[j - 1] for j in range(lo, hi)), dtype=np.int32, count=hi - lo
        )
    del a
    c = np.zeros(m + 1, dtype=np.int64)
    for d in range(1, math.isqrt(m) + 1):
        if d % 17 and (l == 1 or d % l):
            c[d * d :: d * d] += (d * int(P.kronecker(-q, d))) * b[
                1 : 1 + m // (d * d)
            ].astype(np.int64)
    del b
    grid, w0, w2 = weights()
    L, L2 = 0.0, 0.0
    for start, end in [(1, m // 2 + 1), (m // 2 + 1, m + 1)]:
        for lo in range(start, end, 500000):
            hi = min(lo + 500000, end)
            j = c[lo:hi].nonzero()[0] + lo
            x = np.log(4 * np.pi * np.sqrt(j / C))
            t = 2 * c[j] / j
            L += t @ np.interp(x, grid, w0)
            L2 += t @ np.interp(x, grid, w2)
        # Convert the normalized completed second derivative to L'' using sign +.
        fac = math.log(C / (4 * math.pi**2)) - 2 * np.euler_gamma
        print(
            q,
            l,
            end - 1,
            "L, second derivative",
            L,
            L2 + (fac**2 - math.pi**2 / 3) * L,
            flush=True,
        )


if __name__ == "__main__":
    P.allocatemem(4900000000, silent=True)
    P("default(threadsize,300000000)")
    P(f"ecvec(m)=Vecsmall(ellan(ellinit({CURVES[17]}),m))")
    jet(139, 1, 18)
    jet(23, 1, 18)
    jet(167, 59, 2)
    jet(167, 149, 1)
