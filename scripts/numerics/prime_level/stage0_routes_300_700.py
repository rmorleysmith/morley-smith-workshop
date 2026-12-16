"""Stage 0 route & quaternion-side diagnostic for all 13 rank-0 prime-conductor classes (300 < N < 700).

Checks for each of the 13 classes:
  - Quaternion maximal order and ideal class count h (via qalg.Level(N))
  - Distinct Gram matrices r in the optimal Brandt row and normalization denominator nf_den
  - Whether a Fricke-closed basis exists and how large Sturm bounds are for:
      * Eichler isotropic-plane Newform (S = floor(2(N+1)/12) + 1, #primes < S)
      * X0 (wt 8 for wt2_hecke or wt 16 for wt4_fricke)
      * Weight-12/24 Bezout chart (Fricke wt-4, Hecke T_2 wt-2, Hecke T_3 wt-2, Hecke T_5 wt-2)
      * Weight-14 CM base point (Kneg2, Kneg7, Kneg19)
  - 2-descent classification (Neumann-Setzer k, cubic field h=1 vs h=3 vs h=2, Delta>0 vs Delta<0)

Run under the 4 GB cap:
  systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \\
    ~/Math/.venv/bin/python -I scripts/numerics/prime_level/stage0_routes_300_700.py
"""

from __future__ import annotations

import math
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "numerics" / "bocherer389"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import cypari2  # noqa: E402
import qalg  # noqa: E402


CLASSES = [
    # (label, N, ainvs, ns_k, chart, cm_field, a_small, h_cubic, disc_sign, sha_an)
    ("307a1", 307, (0, 0, 1, -8, -9),    None, "wt2_hecke5", "Kneg2",  (0, 0, 4, 0),  3, -1, 1),
    ("307b1", 307, (1, 1, 0, 0, -1),     None, "wt2_hecke2", "Kneg2",  (1, 2, 0, 3),  1, -1, 1),
    ("307c1", 307, (0, 0, 1, 1, -1),     None, "wt2_hecke2", "Kneg2",  (2, 0, 2, 3),  3, -1, 1),
    ("307d1", 307, (0, -1, 1, 2, -1),    None, "wt2_hecke2", "Kneg2",  (2, 2, 0, -3), 3, -1, 1),
    ("353a1", 353, (1, 1, 1, -2, 16),    4,    "wt4_fricke", "Kneg2",  (-1, 2, 2, -2), 0, -1, 1),
    ("431a1", 431, (1, -1, 1, -9, -8),   None, "wt2_hecke2", "Kneg7",  (-1, 3, -3, 2), 1, -1, 1),
    ("443a1", 443, (1, 0, 1, -84, -301), None, "wt2_hecke2", "Kneg7",  (1, -2, 4, -1), 1, +1, 1),
    ("503a1", 503, (1, 0, 0, -210, -1189), None, "wt2_hecke2", "Kneg19", (-1, 1, -4, -3), 1, -1, 1),
    ("503b1", 503, (1, -1, 0, 2, -1),    None, "wt2_hecke2", "Kneg19", (1, 3, -2, 3), 1, -1, 1),
    ("557a1", 557, (0, -1, 1, -268, 1781), None, "wt2_hecke2", "Kneg7", (2, 2, 0, 5), 1, +1, 1),
    ("571a1", 571, (0, -1, 1, -929, -10595), None, "wt2_hecke3", "Kneg7", (0, 2, -2, 2), 2, -1, 4),
    ("593a1", 593, (1, 0, 0, -7, -30),   -6,   "wt4_fricke", "Kneg2",  (-1, -2, 2, 2), 0, -1, 1),
    ("659a1", 659, (0, 1, 1, -372, 2641), None, "wt2_hecke2", "Kneg2", (2, 1, 2, 0),  1, -1, 1),
]


def sturm(N: int, k: int) -> int:
    return (k * (N + 1)) // 12 + 1


def is_prime(n: int) -> bool:
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def main() -> None:
    pari = qalg.pari
    by_N: dict[int, list] = {}
    for row in CLASSES:
        by_N.setdefault(row[1], []).append(row)

    print(f"{'Label':6s} {'N':4s} {'h':3s} {'supp':4s} {'nfDen':5s} {'S_2':4s} {'#p<S':4s} {'M_x0':4s} {'M_bez':5s} {'M_cm14':6s} {'Chart':11s} {'CM':6s} {'Route notes'}")
    print("-" * 115)
    for N, rows in sorted(by_N.items()):
        t0 = time.time()
        L = qalg.Level(N)
        h = L.h
        def to_mat(B):
            return pari.matrix(h, h, [int(B[i][j]) for i in range(h) for j in range(h)])
        B2 = to_mat(L.brandt(2))
        B3 = to_mat(L.brandt(3))
        B5 = to_mat(L.brandt(5))
        B7 = to_mat(L.brandt(7))
        # Precompute row-0 theta r(2) for each class:
        # Actually for each curve, find the 1D simultaneous eigenspace of B2, B3, B5, B7!
        for row in rows:
            label, _, ainvs, ns_k, chart, cm_field, (a2, a3, a5, a7), h_cub, d_sgn, sha_an = row
            E = pari.ellinit(list(ainvs))
            # Verify a2, a3, a5, a7
            assert [int(pari.ellap(E, p)) for p in (2, 3, 5, 7)] == [a2, a3, a5, a7]
            # Simultaneous kernel of (B_p - a_p I)
            I = pari.matid(h)
            mats = [B2 - a2 * I, B3 - a3 * I, B5 - a5 * I, B7 - a7 * I]
            flat = [int(M[i, j]) for M in mats for i in range(h) for j in range(h)]
            stacked = pari.matrix(4 * h, h, flat)
            K = pari.matker(stacked, 1)
            assert K.ncols() == 1, f"{label}: eigenspace dim {K.ncols()}"
            # Primitive integer right eigenvector phi (B(m) * phi = a_m * phi):
            phi = [int(K[i, 0]) for i in range(h)]
            g_phi = math.gcd(*[abs(x) for x in phi if x != 0])
            phi = [x // g_phi for x in phi]
            # Left eigenvector psi_j = phi_j / w_j (scaled to primitive integers):
            # Recall L.w[j] = #Aut(O_j) / 2
            ws = [int(x) for x in L.w]
            lcm_w = math.lcm(*ws)
            psi_raw = [phi[j] * (lcm_w // ws[j]) for j in range(h)]
            g_psi = math.gcd(*[abs(x) for x in psi_raw if x != 0])
            psi = [x // g_psi for x in psi_raw]
            assert sum(psi) == 0, f"{label}: sum(psi)={sum(psi)} != 0"
            # Check nf_den across all rows i with psi[i] != 0:
            # Row i has theta combination (1/2) sum_j psi[j] * theta_{L_{ij}} with q^1 coeff = (1/2) sum_j psi[j] * (2 w_j B(1)_{ij}) = w_i * psi[i]!
            #Wait: B(1) = I, so r_{ij}(2) = 2 * w_j * delta_{ij}, hence sum_j psi[j] * r_{ij}(2) = 2 * w_i * psi[i]!
            # Wait: what if we merge isometric Gram matrices in row i? The q^1 coeff is STILL 2 * w_i * psi[i] (or for a left eigenvector v of B(p), sum_k v_k r_k(2) = 2 * sum_{w_k*...}!).
            # Specifically, for row i, coeff_1 of (1/2) sum_j psi[j] theta_{L_{ij}} is w_i * psi[i] = (phi_i / g_phi')!
            min_nf_den = min(abs(ws[i] * psi[i]) for i in range(h) if psi[i] != 0)
            supp = sum(1 for x in psi if x != 0)

            S2 = sturm(N, 2)
            n_primes = sum(1 for p in range(2, S2) if is_prime(p))
            M_x0 = sturm(N, 16 if chart == "wt4_fricke" else 8)
            if chart in ("wt4_fricke", "wt2_hecke2"):
                M_bez = sturm(N, 12)
            else:
                M_bez = sturm(N, 24)
            M_cm14 = sturm(N, 14)

            notes = []
            if ns_k is not None:
                notes.append(f"NS(k={ns_k})")
            if d_sgn > 0:
                notes.append("Delta>0(real cubic)")
            if h_cub == 3:
                notes.append("h_cub=3(odd!)")
            elif h_cub == 2:
                notes.append("h_cub=2,Sha=4")
            if chart not in ("wt4_fricke", "wt2_hecke2"):
                notes.append(f"a2=0->{chart}")
            if cm_field == "Kneg19":
                notes.append("needs Kneg19")
            if min_nf_den > 1:
                notes.append(f"nfDen={min_nf_den}!")
            print(
                f"{label:6s} {N:4d} {h:3d} {supp:4d} {min_nf_den:5d} {S2:4d} {n_primes:4d} "
                f"{M_x0:4d} {M_bez:5d} {M_cm14:6d} {chart:11s} {cm_field:6s} {', '.join(notes) or 'direct T017-style'}"
            )


if __name__ == "__main__":
    main()
