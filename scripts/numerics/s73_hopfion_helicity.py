"""S73 §9.4 (F4, stage 6): helicity of Kamchatnov's Hopfion against the linking of its streamlines.

u = w/(1 + r^2)^3,  w = (2(xz - y), 2(yz + x), 1 - x^2 - y^2 + z^2)   ([Lean] S73/Hopfion.lean).

Exact (sympy), asserted:
 (1) div u = 0;
 (2) A = w/(4(1 + r^2)^2) has curl A = u. So the exponent-2 field is 4x the vector potential of the
     exponent-3 field. On the round S^3, curl X = 2X; stereographic projection carries the flux form
     of X to 4x that of u and X-flat to 8A;
 (3) |w| = 1 + r^2, so A.u = 1/(4(1 + r^2)^3), and the magnetic helicity H(u) = int A.u = pi^2/16;
 (4) the flux of u through the half-plane {y = 0, x > 0} is Phi = pi/4. That half-plane is a Seifert
     surface of the streamline on the z-axis, and every other streamline crosses it once;
 (5) H(u) = lk * Phi^2 with lk = 1 (Moffatt 1969 for flux tubes; Arnold 1974 for the continuous
     version);
 (6) two projected fibres, the unit circle (fibre of (1, 0)) and the fibre of (1, 1)/sqrt 2, link
     once: one transverse crossing of the unit disc, upward. This is checked by exact algebra; the
     Gauss integral is printed, not asserted;
 (7) the kinetic helicity int u.omega is 5 pi^2/16, with u.omega = 4/(1 + r^2)^5 (4 at the origin).
     It measures the linking of the vortex lines, not of the streamlines; omega is not parallel to u.
Run: ~/Math/.venv/bin/python scripts/numerics/s73_hopfion_helicity.py
"""
import numpy as np
import sympy as sp

x, y, z = sp.symbols('x y z', real=True)
R = sp.symbols('R', positive=True)
r2 = x**2 + y**2 + z**2
w = sp.Matrix([2 * (x * z - y), 2 * (y * z + x), 1 - x**2 - y**2 + z**2])
u = w / (1 + r2)**3
A = w / (4 * (1 + r2)**2)


def curl(F):
    return sp.Matrix([sp.diff(F[2], y) - sp.diff(F[1], z),
                      sp.diff(F[0], z) - sp.diff(F[2], x),
                      sp.diff(F[1], x) - sp.diff(F[0], y)])


def radial(f):
    """Integral over R^3 of a function of r alone, given in the variables x, y, z."""
    g = sp.simplify(f.subs({x: R, y: 0, z: 0}))
    assert sp.simplify(f.subs({x: 0, y: 0, z: R}) - g) == 0
    assert sp.simplify(f.subs({x: R / sp.sqrt(3), y: R / sp.sqrt(3), z: R / sp.sqrt(3)}) - g) == 0
    return sp.integrate(4 * sp.pi * R**2 * g, (R, 0, sp.oo))


# (1)
div = sum(sp.diff(u[i], v) for i, v in enumerate((x, y, z)))
assert sp.simplify(div) == 0
# (2)
assert sp.simplify(curl(A) - u) == sp.zeros(3, 1)
# (3)
assert sp.simplify(w.dot(w) - (1 + r2)**2) == 0
assert sp.simplify(A.dot(u) - 1 / (4 * (1 + r2)**3)) == 0
Hm = radial(A.dot(u))
assert sp.simplify(Hm - sp.pi**2 / 16) == 0
# (4)
X, Z = sp.symbols('X Z', real=True)
Phi = sp.integrate(sp.integrate(u[1].subs({y: 0, x: X, z: Z}), (Z, -sp.oo, sp.oo)), (X, 0, sp.oo))
assert sp.simplify(Phi - sp.pi / 4) == 0
# (5)
assert sp.simplify(Hm - Phi**2) == 0
# (6) fibres through (1, 0) and (1, 1)/sqrt 2, projected: sigma(z, w) = (Re z, Im z, Re w)/(1 - Im w)
t = sp.symbols('t', real=True)
s2 = sp.sqrt(2)
C2 = sp.Matrix([sp.cos(t), sp.sin(t), sp.cos(t)]) / (s2 - sp.sin(t))
crossings = [tt for tt in (sp.pi / 2, 3 * sp.pi / 2)]           # zeros of the third coordinate
inside = [tt for tt in crossings if sp.simplify(C2[0]**2 + C2[1]**2).subs(t, tt) < 1]
assert inside == [3 * sp.pi / 2]
assert sp.simplify(sp.diff(C2[2], t).subs(t, 3 * sp.pi / 2)) > 0   # upward through the unit disc
# the streamline direction: the velocity of the projected flow line is (1/2) w ([Lean])
dC2 = sp.diff(C2, t)
assert sp.simplify(dC2 - w.subs({x: C2[0], y: C2[1], z: C2[2]}) / 2) == sp.zeros(3, 1)
# (7)
om = curl(u)
hk = sp.simplify(u.dot(om))
assert sp.simplify(hk - 4 / (1 + r2)**5) == 0
Hk = radial(hk)
assert sp.simplify(Hk - 5 * sp.pi**2 / 16) == 0
assert sp.simplify(om.cross(u)) != sp.zeros(3, 1)


def gauss_link(P, Q):
    dP = np.roll(P, -1, 0) - P
    dQ = np.roll(Q, -1, 0) - Q
    mP = P + dP / 2
    mQ = Q + dQ / 2
    D = mP[:, None, :] - mQ[None, :, :]
    cr = np.cross(dP[:, None, :], dQ[None, :, :])
    return (D * cr).sum(-1).__truediv__(np.linalg.norm(D, axis=-1)**3).sum() / (4 * np.pi)


ts = np.linspace(0, 2 * np.pi, 1500, endpoint=False)
C1n = np.stack([np.cos(ts), np.sin(ts), 0 * ts], 1)
C2n = np.stack([np.cos(ts), np.sin(ts), np.cos(ts)], 1) / (np.sqrt(2) - np.sin(ts))[:, None]
print("div u = 0, curl A = u, A = w/(4(1+r^2)^2)                      [exact]")
print(f"magnetic helicity int A.u = {Hm},  flux Phi = {Phi},  H = Phi^2 * 1  [exact]")
print(f"kinetic helicity int u.omega = {Hk},  u.omega = 4/(1+r^2)^5        [exact]")
print("lk(unit circle, fibre of (1,1)/sqrt2) = +1 by one upward crossing  [exact]")
print(f"Gauss integral of the same pair (float, not asserted): {gauss_link(C1n, C2n):.6f}")
