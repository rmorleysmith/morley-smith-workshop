"""Round 11 of the D = -4 lift (TauTrack/ShimuraKohnen/LiftAdjoint.lean): the constant of stage
(d), checked against the norms of shk_kz_constant.py before any of it is proved.

Stage (c) (`lift_adjoint`, proved): for h in S+_{19/2} and f in S_18,
    int_D Phi h(z) conj f(z) y^18 dmu = int_D sum_mu h_mu(tau) conj (Phi* f)_mu(tau) v^{19/2} dmu,
    (Phi* f)_mu(tau) = int_D sqrt(v) K_mu(tau, z) f(z) y^18 dmu(z)     (`adjMu`).

Stage (d) (the unfolding, by hand): the e(u)-coefficient of (Phi* f)_0(u + iv) is b e^{-2 pi v}
with
    b = 2^9 8! / pi^9 * L(f x chi_{-4}, 9).
Steps: the u-integral keeps the forms of discriminant 16; their four SL2(Z)-classes [0, 4, c],
c mod 4, carry the genus weight chi_{-4}(c) and trivial stabilisers, so the D-integral unfolds to
H; z -> z - c/4 and sum_c chi(c) e(-nc/4) = -2i chi_{-4}(n) give -2i f_chi; with x = t y the
Gaussian int e^{-4 pi v t^2} dt = 1/(2 sqrt v) cancels sqrt v, and the Mellin transform along the
ray y(t + i) is i^9 8! (2 pi)^{-9} L(f_chi, 9) (t + i)^{-9} (rotation of the contour).

Exact (asserted): with L = 2 (pi/2)^9 / 8! * S (`L_deltaE6_chiNeg4_nine`), b = 2 S identically.

Floats (printed, never asserted): if Phi* f = beta h with beta = b / c(4) (dimension one; this
needs Phi* f holomorphic, which is the open step), then stage (c) with Phi h = -4096 Delta E_6
(`deltaE6`) reads
    -4096 <f, f> = beta * int_D (|h0|^2 + |h1|^2) v^{19/2} dmu,
which is Kohnen-Zagier at D = -4 (c(4) = -2). Both sides are printed.
"""
import os
import runpy

import mpmath as mp
import sympy as sp

here = os.path.dirname(os.path.abspath(__file__))
g = runpy.run_path(os.path.join(here, "shk_kz_constant.py"))

L = g["Lser"]
ff = g["ff"]
Ih = g["Ih"]
c4 = g["c"][4]
assert c4 == -2

S = L * mp.factorial(8) / (2 * (mp.pi / 2) ** 9)
b = 2 ** 9 * mp.factorial(8) / mp.pi ** 9 * L
# b = 2^9 8!/pi^9 * 2 (pi/2)^9/8! * S = 2 S, exactly
assert sp.simplify(2 ** 9 * sp.factorial(8) / sp.pi ** 9 * 2 * (sp.pi / 2) ** 9 /
                   sp.factorial(8)) == 2

print()
print("S = sum chi(j) tau18(j) G8(pi j/2)      :", mp.nstr(S, 20))
print("b = 2^9 8!/pi^9 L(f x chi_-4, 9)        :", mp.nstr(b, 20))
print("b / (2 S)                               :", mp.nstr(b / (2 * S), 20))
beta = b / c4
lhs = -4096 * mp.mpf(ff)
rhs = beta * mp.mpf(Ih)
print("-4096 <f, f>                            :", mp.nstr(lhs, 15))
print("(b / c(4)) int_D (|h0|^2+|h1|^2) v^19/2 :", mp.nstr(rhs, 15))
print("ratio                                   :", mp.nstr(lhs / rhs, 15))
