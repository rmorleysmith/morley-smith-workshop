"""S73 §9.5 calibration: helicity of an inviscid Galerkin truncation on T^3 ([Lean] S73/GalerkinHelicity).

Modes S = {k in Z^3 : 0 < |k|^2 <= 3}, closed under k -> -k. A random real divergence-free field
u_k (u_{-k} = conj u_k, k . u_k = 0) is integrated by RK4 under u_k' = -P_k B_k, with
B_k = sum_p i (u_p . (k - p)) u_{k-p}, as in GalerkinEnergy.nonlin. Printed, not asserted:
 (1) H = sum_k u_k . conj(i k x u_k) agrees with the grid mean of u . omega (exact quadrature for a
     trigonometric polynomial of this degree);
 (2) the relative drifts of E and H over t in [0, 2] are at the level of the RK4 error, while
     energy moves between modes (the largest modal change is printed);
 (3) a control: keeping only the terms with |p| < |k - p| of the convolution (no p <-> q pairing)
     breaks both laws.
Run: ~/Math/.venv/bin/python scripts/numerics/s73_galerkin_helicity.py
"""
import itertools

import numpy as np

rng = np.random.default_rng(7)
S = [k for k in itertools.product(range(-1, 2), repeat=3) if 0 < sum(c * c for c in k) <= 3]
idx = {k: n for n, k in enumerate(S)}
K = np.array(S, float)


def leray(k, v):
    return v - (k @ v) / (k @ k) * k


def random_field():
    u = np.zeros((len(S), 3), complex)
    for k in S:
        if idx[tuple(-c for c in k)] < idx[k]:
            continue
        v = rng.normal(size=3) + 1j * rng.normal(size=3)
        v = leray(np.array(k, float), v)
        u[idx[k]] = v
        u[idx[tuple(-c for c in k)]] = v.conj()
    return u


def nonlin(u, mode='full'):
    B = np.zeros_like(u)
    for k in S:
        ka = np.array(k)
        for p in S:
            q = tuple(ka - np.array(p))
            if q not in idx:
                continue
            if mode == 'half' and sum(c * c for c in p) >= sum(c * c for c in q):
                continue
            up, uq = u[idx[p]], u[idx[q]]
            B[idx[k]] += 1j * (up @ np.array(q, float)) * uq
    return B


def field(u, mode='full'):
    B = nonlin(u, mode)
    return -np.array([leray(K[n], B[n]) for n in range(len(S))])


def vort(u):
    return 1j * np.cross(K, u)


def energy(u):
    return float(np.sum(np.abs(u) ** 2))


def helicity(u):
    return float(np.real(np.sum(u * np.conj(vort(u)))))


def grid_helicity(u, N=12):
    x = np.arange(N) * 2 * np.pi / N
    X = np.stack(np.meshgrid(x, x, x, indexing='ij'), -1)
    ph = np.exp(1j * np.tensordot(X, K, axes=([3], [1])))       # N^3 x |S|
    U = np.real(ph @ u)
    W = np.real(ph @ vort(u))
    return float(np.mean(np.sum(U * W, -1)))


def rk4(u, dt, steps, mode='full'):
    for _ in range(steps):
        a = field(u, mode)
        b = field(u + dt / 2 * a, mode)
        c = field(u + dt / 2 * b, mode)
        d = field(u + dt * c, mode)
        u = u + dt / 6 * (a + 2 * b + 2 * c + d)
    return u


u0 = random_field()
print(f"|S| = {len(S)} modes")
print(f"(1) H by Fourier = {helicity(u0):.12f},  grid mean of u.omega = {grid_helicity(u0):.12f}")
E0, H0 = energy(u0), helicity(u0)
u1 = rk4(u0, 0.002, 1000)
modal = np.abs(np.sum(np.abs(u1) ** 2, 1) - np.sum(np.abs(u0) ** 2, 1)).max() / E0
print(f"(2) t = 2: dE/E = {(energy(u1) - E0) / E0:.2e}, dH/|H| = {(helicity(u1) - H0) / abs(H0):.2e}, "
      f"largest modal energy change / E = {modal:.2f}")
u2 = rk4(u0, 0.002, 1000, mode='half')
print(f"(3) control, half the convolution: dE/E = {(energy(u2) - E0) / E0:.2e}, "
      f"dH/|H| = {(helicity(u2) - H0) / abs(H0):.2e}")
