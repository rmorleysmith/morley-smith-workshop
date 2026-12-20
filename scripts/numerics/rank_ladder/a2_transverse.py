"""Exact shell comparisons in Z[w], w²+w+1=0. No numerical differentiation."""

from math import comb, isqrt

LIMIT = 61
SIZE = 16


def mul(a, b):
    x, y = a
    z, t = b
    return x * z - y * t, x * t + y * z - y * t


def moment(points, r):
    x = y = 0
    for a in points:
        b = (1, 0)
        for _ in range(r):
            b = mul(a, b)
        x += b[0]
        y += b[1]
    assert y == 0
    return x


def shells():
    # 2 norm >= x² + y²
    box = range(-isqrt(2 * LIMIT), isqrt(2 * LIMIT) + 1)
    out = {n: [] for n in range(1, LIMIT + 1, 3)}
    for x in box:
        for y in box:
            n = x * x - x * y + y * y
            if (x + y) % 3 == 1 and n <= LIMIT:
                out[n].append((x, y))
    return out


def product(*series):
    a = [1] + [0] * (SIZE - 1)
    for b in series:
        a = [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(SIZE)]
    return a


def check():
    pts = shells()
    R = {k: {n: moment(v, k) for n, v in pts.items()} for k in range(1, 22)}
    assert all(not any(R[k].values()) for k in R if k % 3)
    print(
        "Rotation vanishing for all 14 nonmultiples of three through 21 on 21 shells."
    )
    for k in (3, 5, 7, 9, 11, 15):
        count = 0
        for m in list(pts)[: 21 if k < 7 else 12]:
            for n in list(pts)[: 21 if k < 7 else 12]:
                direct = sum(
                    (2 * x * u - x * v - y * u + 2 * y * v) ** k
                    for x, y in pts[m]
                    for u, v in pts[n]
                )
                pred = 0
                for r in range(3, k + 1, 6):
                    j = (k - r) // 2
                    pred += 2 * comb(k, j) * (m * n) ** j * R[r][m] * R[r][n]
                assert direct == pred
                count += 1
        print(k, count, "ordered shell pairs")
    # Remove q^(1/3) throughout. Determine the constants from coefficient one.
    e = [1] + [
        -504 * sum(d**5 for d in range(1, n + 1) if n % d == 0) for n in range(1, SIZE)
    ]
    eta8 = product(
        *[[1] + [-int(i == j) for i in range(1, SIZE)] for j in range(1, SIZE)] * 8
    )
    delta = [0] + product(eta8, eta8, eta8)[:-1]
    for r in (3, 9, 15, 21):
        m = (r - 3) // 6
        target = [R[r][3 * j + 1] for j in range(SIZE)]
        main = product(eta8, *([e] * m))
        correction = product(eta8, delta, *([e] * max(m - 2, 0)))
        b = target[1] // 3 - main[1]
        assert b == {3: 0, 9: 0, 15: -31752, 21: -2095632}[r]
        assert target == [3 * (a + b * c) for a, c in zip(main, correction)]
        print("R", r, "Delta coefficient", b, "verified terms", SIZE)


if __name__ == "__main__":
    check()
