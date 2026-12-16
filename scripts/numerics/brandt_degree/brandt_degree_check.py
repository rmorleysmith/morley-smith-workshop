"""Brandt self-pairing against the modular degree and the Tamagawa number (STRUCTURES 1.314).

For a prime N, an optimal elliptic curve E of conductor N, and the primitive integral Brandt
eigenvector psi of E on the supersingular module (weights w_j = #O_j^x / 2), this checks the
classical identity

    sum_j w_j psi_j^2 = deg(phi_E) * c_N(E),

with psi and w read from the generated Lean modules `TernarySplit/Q{p}Eigen.lean` and
`Q{p}Orders.lean`, and deg(phi_E), c_N(E) from PARI. Integers only.

Run: ~/Math/.venv/bin/python -I brandt_degree_check.py <path to tau-track/TauTrack/TernarySplit>
"""
import re, glob, sys
from math import gcd
from functools import reduce
import cypari2

pari = cypari2.Pari()
pari.allocatemem(10**9)

# Optimal curves (Cremona's labels), by level and by the class index used in Q{p}Eigen.
OPTIMAL = {
    (11, 0): [0, -1, 1, -10, -20], (17, 0): [1, -1, 1, -1, -14], (19, 0): [0, 1, 1, -9, -15],
    (43, 0): [0, 1, 1, 0, 0], (53, 0): [1, -1, 1, 0, 0], (61, 0): [1, 0, 0, -2, 1],
    (67, 0): [0, 1, 1, -12, -21], (73, 0): [1, -1, 0, 4, -3], (89, 0): [1, 1, 0, 4, 5],
    (89, 1): [1, 1, 1, -1, 0], (109, 0): [1, -1, 0, -8, -7], (113, 0): [1, 1, 1, 3, -4],
    (163, 0): [0, 0, 1, -2, 1], (197, 0): [0, 0, 1, -5, 4],
}

D = sys.argv[1]
n = 0
for (p, c), model in OPTIMAL.items():
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{D}/Q{p}[A-Z]*.lean")))
    w = [int(x) for x in re.search(rf"def w{p} : Fin \d+ → ℕ := !\[(.*?)\]", src).group(1).split(",")]
    psi = [int(x) for x in re.search(rf"def psi{p}_{c} : Fin \d+ → ℤ := !\[(.*?)\]", src).group(1).split(",")]
    g = reduce(gcd, psi)
    psi = [x // g for x in psi]
    E = pari.ellinit(model)
    assert int(pari.ellglobalred(E)[0]) == p
    # psi belongs to the isogeny class of E: the Lean eigenvalues of B(ell) on psi are a_ell of E
    ells = [int(x) for x in re.search(rf"def ells{p}_{c} : Fin \d+ → ℕ := !\[(.*?)\]", src).group(1).split(",")]
    aps = [int(x) for x in re.search(rf"def aps{p}_{c} : Fin \d+ → ℤ := !\[(.*?)\]", src).group(1).split(",")]
    assert all(int(pari.ellap(E, l)) == a for l, a in zip(ells, aps)), (p, c)
    deg = int(pari.ellmoddegree(E))
    cN = int(pari.ellglobalred(E)[2])
    lhs = sum(wi * x * x for wi, x in zip(w, psi))
    assert lhs == deg * cN, (p, c, lhs, deg, cN)
    print(f"N = {p}, class {c}: sum w psi^2 = {lhs} = deg {deg} * c_N {cN}")
    n += 1
print(f"ALL {n} BRANDT DEGREE CHECKS PASSED")
