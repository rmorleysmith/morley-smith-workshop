"""V12: the Brandt matrices act on the discriminant group of the supersingular lattice as 1 + l (docs/VOLUMES-PACKAGE.md,
sections 6 and 7). Mazur's Eisenstein ideal, read on the lattice.

X = degree-0 vectors in Z^h with <e_i, e_j> = w_i delta_ij. B(m)_ij = r_ij(2m) / (2 w_j), r_ij the representation
numbers of the Gram matrices of I_i^{-1} I_j read from the generated Lean modules TernarySplit/Q{p}Pair*.lean (the
lower triangle is the conjugate lattice, with the same representation numbers). B(m) is self-adjoint for < , > and
fixes the Eisenstein vector E = sum e_i / w_i with eigenvalue sigma(m). The vectors u_i = e_i / w_i - e_0 / w_0
generate the dual X^# modulo X and E, so the claim is: u_i B(l) - (1 + l) u_i is an integer vector for every i and every
prime l != p. Exact arithmetic (PARI qfrep for the representation numbers).

Run: ~/Math/.venv/bin/python -I eisenstein_lattice_check.py <path to tau-track/TauTrack/TernarySplit>
"""
import re, glob, sys
from fractions import Fraction as Fr
import cypari2

pari = cypari2.Pari()
pari.allocatemem(512 * 10**6)
D = sys.argv[1]
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
total = 0
for p in [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]:
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{D}/Q{p}[A-Z]*.lean")))
    w = [int(x) for x in re.search(rf"def w{p} : Fin \d+ → ℕ := !\[(.*?)\]", src).group(1).split(",")]
    h = len(w)
    gram = {}
    for i, j, body in re.findall(rf"def L{p}_(\d+)_(\d+) : EvenQuatGram {p} where\s*G := !!\[(.*?)\]", src, re.S):
        rows = [[int(x) for x in r.split(",")] for r in body.split(";")]
        gram[(int(i), int(j))] = gram[(int(j), int(i))] = pari.matrix(4, 4, [x for r in rows for x in r])
    assert len(gram) == h * h, (p, len(gram))
    lmax = max(PRIMES)
    rep = {k: [0] + [2 * int(c) for c in pari.qfrep(g, lmax, 1)] for k, g in gram.items()}   # rep[k][m] = r(2m)
    n = Fr(p - 1, 12).numerator
    for l in PRIMES:
        if l == p:
            continue
        B = [[Fr(rep[(i, j)][l], 2 * w[j]) for j in range(h)] for i in range(h)]
        assert all(sum(row) == 1 + l for row in B), (p, l)                        # row sums sigma(l)
        assert all(w[i] * B[j][i] == w[j] * B[i][j] for i in range(h) for j in range(h))   # self-adjoint
        for i in range(1, h):
            u = [Fr(0)] * h
            u[i] += Fr(1, w[i]); u[0] -= Fr(1, w[0])
            uB = [sum(u[a] * B[a][b] for a in range(h)) for b in range(h)]
            diff = [uB[b] - (1 + l) * u[b] for b in range(h)]
            assert all(d.denominator == 1 for d in diff), (p, l, i, diff)
            total += 1
    print(f"p = {p}: h = {h}, n = {n}: B(l) = 1 + l on X^#/X for primes l <= {lmax}, l != p")
print(f"ALL {total} EISENSTEIN LATTICE CHECKS PASSED")
