"""Non-ordinary level-1 eigenforms at l, weights 12 <= k <= l + 1, computed modulo l (VOLUMES-PACKAGE §11).

S_k(SL2(Z)) has the basis f_j = Delta^j E4^a E6^b (j = 1..d, 4a + 6b = k - 12j), upper triangular in q, so it is a
Z-basis-free but unipotent-leading basis modulo every prime. Modulo l, (T_l f)(n) = a_f(l n) because l^(k-1) = 0,
so the matrix of T_l mod l is read off the coefficients a_{f_j}(l n), n = 1..d, through the leading block.
The number of non-ordinary eigenforms over F_l-bar (with multiplicity) is the dimension of the generalised
0-eigenspace of T_l mod l. Checked: (1) the palindrome k <-> l + 3 - k of the non-ordinary weights; (2) the count
against the heuristic sum of 1/l; (3) Delta at 2411 and the predicted partner weight 2402 (only Delta is computed).
All arithmetic is exact modulo l.
Run: ~/Math/.venv/bin/python -I nonordinary_mirror_search.py [LMAX]
"""
import sys
import numpy as np

LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 600


def primes(n):
    s = bytearray([1]) * (n + 1)
    s[:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def mul(a, b, l, M):
    """Product mod l by FFT; entries < l and length M + 1 keep every sum below 2^52, so rounding is exact."""
    assert (M + 1) * (l - 1) ** 2 < 2 ** 50
    n = 1 << (2 * (M + 1) - 1).bit_length()
    c = np.fft.irfft(np.fft.rfft(a.astype(np.float64), n) * np.fft.rfft(b.astype(np.float64), n), n)[: M + 1]
    return np.rint(c).astype(np.int64) % l


def series(l, M):
    n = np.arange(M + 1)
    s3 = np.zeros(M + 1, dtype=np.int64)
    s5 = np.zeros(M + 1, dtype=np.int64)
    for d in range(1, M + 1):
        s3[d::d] = (s3[d::d] + pow(d, 3, l)) % l
        s5[d::d] = (s5[d::d] + pow(d, 5, l)) % l
    E4 = (240 * s3) % l
    E4[0] = 1
    E6 = (-504 * s5) % l
    E6[0] = 1
    # Delta = q prod (1 - q^n)^24, via Euler's pentagonal series to the 24th power
    P = np.zeros(M + 1, dtype=np.int64)
    k = 0
    while True:
        for g in (k * (3 * k - 1) // 2, k * (3 * k + 1) // 2):
            if g <= M:
                P[g] = (P[g] + (-1) ** k) % l
        if k * (3 * k - 1) // 2 > M:
            break
        k += 1
    P[0] = 1
    Q = np.zeros(M + 1, dtype=np.int64)
    Q[0] = 1
    for _ in range(24):
        Q = mul(Q, P, l, M)
    D = np.zeros(M + 1, dtype=np.int64)
    D[1:] = Q[:M]
    return E4, E6, D


def rank_mod(A, l):
    A = [row[:] for row in A]
    r, rows, cols = 0, len(A), len(A[0]) if A else 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c] % l), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], l - 2, l)
        A[r] = [x * inv % l for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] % l:
                f = A[i][c]
                A[i] = [(x - f * y) % l for x, y in zip(A[i], A[r])]
        r += 1
    return r


def matmul(A, B, l):
    return [[sum(A[i][t] * B[t][j] for t in range(len(B))) % l for j in range(len(B[0]))] for i in range(len(A))]


def ab(w):
    for b in (0, 1):
        if w - 6 * b >= 0 and (w - 6 * b) % 4 == 0:
            return (w - 6 * b) // 4, b
    return None


events, expect = [], 0.0
for l in [p for p in primes(LMAX) if p >= 11]:
    kmax = l + 1
    dmax = kmax // 12 + 1
    M = l * dmax + 1
    E4, E6, D = series(l, M)
    Dp = [None, D]
    for j in range(2, dmax + 1):
        Dp.append(mul(Dp[-1], D, l, M))
    G = {}
    E4p = [np.eye(1, M + 1, 0, dtype=np.int64)[0]]
    for a in range(1, kmax // 4 + 1):
        E4p.append(mul(E4p[-1], E4, l, M))
    for w in range(0, kmax - 11, 2):
        if ab(w) is not None:
            a, b = ab(w)
            G[w] = mul(E4p[a], E6, l, M) if b else E4p[a]
    found = []
    for k in range(12, kmax + 1, 2):
        js = [j for j in range(1, k // 12 + 1) if (k - 12 * j) in G]
        d = len(js)
        if d == 0:
            continue
        expect += 1.0 / l
        need = js + [l * m for m in js]
        F = []
        for j in js:
            Dj, Gw = Dp[j], G[k - 12 * j]
            F.append({n: int(np.dot(Dj[: n + 1], Gw[n::-1]) % l) for n in need})
        # leading block L[i][m] = a_{f_i}(m), m = js; T-image block R[i][m] = a_{f_i}(l m)
        Lb = [[int(F[i][m]) for m in js] for i in range(d)]
        Rb = [[int(F[i][l * m]) for m in js] for i in range(d)]
        # matrix of T_l: R = T L  =>  T = R L^{-1}; L is unipotent-triangular mod l (f_j = q^j + ...)
        # solve via augmenting: compute L^{-1} mod l
        n = d
        Aug = [Lb[i][:] + [1 if i == t else 0 for t in range(n)] for i in range(n)]
        # Gauss-Jordan
        for c in range(n):
            piv = next(i for i in range(c, n) if Aug[i][c] % l)
            Aug[c], Aug[piv] = Aug[piv], Aug[c]
            inv = pow(Aug[c][c], l - 2, l)
            Aug[c] = [x * inv % l for x in Aug[c]]
            for i in range(n):
                if i != c and Aug[i][c]:
                    f = Aug[i][c]
                    Aug[i] = [(x - f * y) % l for x, y in zip(Aug[i], Aug[c])]
        Linv = [row[n:] for row in Aug]
        T = matmul(Rb, Linv, l)
        # generalised 0-eigenspace: ranks of T, T^2, ... until they stabilise
        mult, P, r_prev = 0, T, d
        while True:
            r = rank_mod(P, l)
            if r == r_prev:
                break
            mult, r_prev = d - r, r
            P = matmul(P, T, l)
        if mult:
            found.append((k, mult))
    for k, m in found:
        events.append((l, k, m))
    if found:
        ks = {k for k, m in found}
        mirror = all((l + 3 - k) in ks or l + 3 - k > l + 1 or l + 3 - k < 12 for k in ks)
        fm = dict(found)
        assert mirror and all(fm.get(l + 3 - k) == m for k, m in found), (l, found)
        print(f"l = {l:4d}: non-ordinary weights {sorted(found)}; mirror k <-> {l + 3} - k: {mirror}", flush=True)
print(f"\nprimes 11..{LMAX}: {len(events)} non-ordinary (l, k) with 12 <= k <= l + 1; heuristic sum of 1/l over (l, k) with "
      f"S_k != 0: {expect:.2f}")
# Delta at 2411
E4, E6, D = series(2411, 2411 + 1)
assert int(D[2411]) == 0
print(f"Delta at 2411: tau(2411) mod 2411 = {int(D[2411])}; predicted mirror weight 2411 + 3 - 12 = 2402")
print("ALL MIRROR CHECKS PASSED (every non-ordinary weight k has its mirror l + 3 - k with the same multiplicity)")
