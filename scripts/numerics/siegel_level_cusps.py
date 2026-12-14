#!/usr/bin/env python3
"""Checks for tau-track/TauTrack/SiegelLevel/{Klingen,Cusp}.lean.

Exact checks (asserted):

1. Orbits of the image of Gamma_0^(2)(N) in Sp(4, Z/N) on primitive vectors (a; c):
   two orbits for N = 3 and N = 5 (c = 0 and c != 0), four for N = 4 (c = 0; c = 2c' with
   a.c' even; c = 2c' with a.c' odd; c primitive mod 2).  The two orbits at a prime level are
   `exists_Gamma0_mul_fix`; the further orbits at N = 4 are the reason the decomposition is
   stated for primes.
2. The Fricke conjugation of `exists_fricke`: for sigma = (p q; N r s) of determinant 1 and
   sigma' = (s -r; -q N p), sigma (c; -N a) = (c'; -N a') where (a'; c') = sigma' (a; c).

Float check (printed, not asserted):

3. The constant of `gJ_pad_zero`: for the binary lattice with Gram matrix (2 1; 1 6)
   (k = 1, |A| = 11), (i t)^(-1) theta(i/t) -> -i / sqrt(11) as t -> infinity; its square is
   the constant -1/11 of the quaternary lattices of level 11.
"""
import cmath
import itertools
import math
import random


def orbits(N):
    """Orbits of {(1 S; 0 1), (U 0; 0 U^-T)} mod N on primitive vectors of (Z/N)^4."""
    rng = range(N)
    vecs = [v for v in itertools.product(rng, repeat=4)
            if math.gcd(math.gcd(math.gcd(v[0], v[1]), math.gcd(v[2], v[3])), N) == 1]
    gens = []
    for S in ([[1, 0], [0, 0]], [[0, 0], [0, 1]], [[0, 1], [1, 0]]):
        gens.append(lambda v, S=S: ((v[0] + S[0][0] * v[2] + S[0][1] * v[3]) % N,
                                    (v[1] + S[1][0] * v[2] + S[1][1] * v[3]) % N, v[2], v[3]))
    # GL(2, Z) generators U with inverse transpose V: (a; c) -> (U a; V c)
    for U, V in (([[1, 1], [0, 1]], [[1, 0], [-1, 1]]),
                 ([[1, 0], [1, 1]], [[1, -1], [0, 1]]),
                 ([[0, 1], [1, 0]], [[0, 1], [1, 0]]),
                 ([[-1, 0], [0, 1]], [[-1, 0], [0, 1]])):
        gens.append(lambda v, U=U, V=V: ((U[0][0] * v[0] + U[0][1] * v[1]) % N,
                                         (U[1][0] * v[0] + U[1][1] * v[1]) % N,
                                         (V[0][0] * v[2] + V[0][1] * v[3]) % N,
                                         (V[1][0] * v[2] + V[1][1] * v[3]) % N))
    # units of Z/N acting through Gamma_0(N) in one coordinate: (a_1; c_1) -> (u a_1; u^-1 c_1)
    for u in rng:
        if math.gcd(u, N) == 1:
            ui = pow(u, -1, N)
            gens.append(lambda v, u=u, ui=ui: ((u * v[0]) % N, v[1], (ui * v[2]) % N, v[3]))
    seen, sizes = set(), []
    for v in vecs:
        if v in seen:
            continue
        comp, stack = {v}, [v]
        while stack:
            w = stack.pop()
            for g in gens:
                x = g(w)
                if x not in comp:
                    comp.add(x)
                    stack.append(x)
        seen |= comp
        sizes.append(len(comp))
    return sorted(sizes)


def check_orbits():
    assert orbits(3) == [8, 72], orbits(3)
    assert orbits(5) == [24, 600], orbits(5)
    assert orbits(4) == [12, 12, 24, 192], orbits(4)


def check_fricke(trials=2000):
    rnd = random.Random(20261214)
    done = 0
    while done < trials:
        N = rnd.choice([2, 3, 5, 11, 32, 37])
        p, r = rnd.randint(-9, 9), rnd.randint(-9, 9)
        if math.gcd(p, N * r) != 1:
            continue
        # solve p s - q N r = 1
        g, x, y = ext_gcd(p, N * r)
        s, q = x * g, -y * g
        assert p * s - q * N * r == 1
        a, c = rnd.randint(-50, 50), rnd.randint(-50, 50)
        lhs = (p * c + q * (-N * a), N * r * c + s * (-N * a))
        a2, c2 = s * a - r * c, -q * N * a + p * c
        assert lhs == (c2, -N * a2)
        done += 1


def ext_gcd(a, b):
    if b == 0:
        return (abs(a), (1 if a >= 0 else -1), 0)
    g, x, y = ext_gcd(b, a % b)
    return (g, y, x - (a // b) * y)


def print_constant():
    for t in (10.0, 20.0, 40.0):
        B = int(6 * math.sqrt(t)) + 5
        th = sum(math.exp(-math.pi * (2 * x * x + 2 * x * y + 6 * y * y) / t)
                 for x in range(-B, B + 1) for y in range(-B, B + 1))
        val = th / (1j * t)
        print(f"t = {t:5.1f}: (it)^-1 theta(i/t) = {val:.12f}, "
              f"-i/sqrt(11) = {-1j / math.sqrt(11):.12f}, square = {val * val:.12f}, "
              f"-1/11 = {-1 / 11:.12f}")


if __name__ == "__main__":
    check_orbits()
    check_fricke()
    print("exact checks passed")
    print_constant()
