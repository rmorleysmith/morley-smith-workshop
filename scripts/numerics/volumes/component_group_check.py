"""The supersingular lattice and the component group of J_0(p) at p (docs/VOLUMES-PACKAGE.md, section 6).

X = degree-0 sublattice of Z^h with <e_i, e_j> = w_i delta_ij (w_i = #O_i^x / 2), the character group of the
special fibre of J_0(p) with Grothendieck's monodromy pairing (Deligne-Rapoport, Ribet). Its discriminant
(prod w_i) * (sum 1/w_i) is the order of the component group, which Mazur shows is num((p - 1)/12). The weights are
read from the generated Lean modules TernarySplit/Q{p}Orders.lean. Integers only.

The Smith form of the Gram matrix of X, in the basis e_i - e_0, is also checked to be diag(1, ..., 1, n) with
n = num((p - 1)/12): the discriminant group is cyclic, as the component group is (Mazur). This is the matrix case of
the Smith-factor comparison in OpenAI's "Simultaneous adelic comparison and arithmetic tensor geometry" (14 Dec 2026).

Run: ~/Math/.venv/bin/python -I component_group_check.py <path to tau-track/TauTrack/TernarySplit>
"""
import re, glob, sys
from fractions import Fraction as Fr
from math import prod
import cypari2

pari = cypari2.Pari()

D = sys.argv[1]
n = 0
for p in [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]:
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{D}/Q{p}[A-Z]*.lean")))
    w = [int(x) for x in re.search(rf"def w{p} : Fin \d+ → ℕ := !\[(.*?)\]", src).group(1).split(",")]
    disc = prod(w) * sum(Fr(1, x) for x in w)
    assert sum(Fr(1, x) for x in w) == Fr(p - 1, 12)          # the mass, as proved in Lean (mass_units)
    n_p = Fr(p - 1, 12).numerator
    assert disc == n_p, (p, disc)
    h = len(w)
    gram = pari.matrix(h - 1, h - 1, [w[i + 1] * (i == j) + w[0] for i in range(h - 1) for j in range(h - 1)])
    snf = sorted(int(x) for x in pari.matsnf(gram))
    assert snf == [1] * (h - 2) + [n_p], (p, snf)
    print(f"p = {p}: h = {h}, disc(X) = {disc} = num((p-1)/12), Smith form diag(1, ..., 1, {n_p})")
    n += 1
print(f"ALL {n} COMPONENT GROUP CHECKS PASSED")
