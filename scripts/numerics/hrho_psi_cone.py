"""The cross character on the cone: Psi(alpha) = chi(alpha mod 12) alpha^2 s5(alpha) s7(alpha).

HodgeRho, round 6 (lane C). For alpha = c0 + c1 z + c2 z^2 + c3 z^3 in Z[zeta_12] with N(alpha)
prime to 6, Psi(alpha) = prim_i(N_1 alpha) prim_rho(N_2 alpha) (hrho_psi_local.py) differs from
alpha^2 sigma_5(alpha) sigma_7(alpha) by a root of unity u(alpha), and u(alpha) depends only on
the coordinates of alpha mod 12. This is the Lean `psiC_coord` (PsiCrossCone.lean), whose
`chiC` is u as a function of the residues.

Checked: every c in [-7, 7]^4 with N prime to 6 (the residues -7 = 5, -6 = 6, -5 = 7 mod 12
repeat inside the box). Exact arithmetic in the basis 1, z, z^2, z^3 (z^4 = z^2 - 1).

Run: ~/Math/.venv/bin/python scripts/numerics/hrho_psi_cone.py
"""

from itertools import product

from hrho_psi_local import ZP, gal, mul, norm, psi


def main():
    seen = {}
    checked = 0
    for c in product(range(-7, 8), repeat=4):
        if norm(c) % 2 == 0 or norm(c) % 3 == 0:
            continue
        base = mul(mul(c, c), mul(gal(5, c), gal(7, c)))
        p = psi(c)
        hits = [k for k in range(12) if mul(ZP[k], base) == p]
        assert len(hits) == 1, (c, p, base)
        key = tuple(x % 12 for x in c)
        assert seen.setdefault(key, hits[0]) == hits[0], (c, key)
        checked += 1
    print(f"Psi = zeta^k(c mod 12) * alpha^2 s5 s7: {checked} alpha, {len(seen)} residues mod 12")


if __name__ == "__main__":
    main()
