"""The supersingular lattice and the component group of J_0(p) at p (docs/VOLUMES-PACKAGE.md, section 6).

X = degree-0 sublattice of Z^h with <e_i, e_j> = w_i delta_ij (w_i = #O_i^x / 2), the character group of the
special fibre of J_0(p) with Grothendieck's monodromy pairing (Deligne-Rapoport, Ribet). Its discriminant
(prod w_i) * (sum 1/w_i) is the order of the component group, which Mazur shows is num((p - 1)/12). The weights are
read from the generated Lean modules TernarySplit/Q{p}Orders.lean. Integers only.

Run: python3 component_group_check.py <path to tau-track/TauTrack/TernarySplit>
"""
import re, glob, sys
from fractions import Fraction as Fr
from math import prod

D = sys.argv[1]
n = 0
for p in [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]:
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{D}/Q{p}[A-Z]*.lean")))
    w = [int(x) for x in re.search(rf"def w{p} : Fin \d+ → ℕ := !\[(.*?)\]", src).group(1).split(",")]
    disc = prod(w) * sum(Fr(1, x) for x in w)
    assert sum(Fr(1, x) for x in w) == Fr(p - 1, 12)          # the mass, as proved in Lean (mass_units)
    assert disc == Fr(p - 1, 12).numerator, (p, disc)
    print(f"p = {p}: h = {len(w)}, disc(X) = {disc} = num((p-1)/12)")
    n += 1
print(f"ALL {n} COMPONENT GROUP CHECKS PASSED")
