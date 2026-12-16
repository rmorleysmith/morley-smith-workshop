"""Divisor sums and the Eisenstein congruence on the Brandt eigenlines (VOLUMES-PACKAGE §8).

For each generated prime level p and optimal curve E (the eigenline psi of `TernarySplit/Q{p}Eigen.lean`,
weights w_i = #O_i^x/2 from `Q{p}Orders.lean`):

1. The Eisenstein vector of the Brandt module is (1/w_i): its B(m)-eigenvalue is the divisor sum sigma_p(m)
   (row sums, `ClassList.row_sum`). The cusp eigenline is orthogonal to it: sum_i psi_i = 0.
2. The congruence modulus m(psi) = gcd_{i,j} (w_i psi_i - w_j psi_j) is the largest m with
   w_i psi_i = const (mod m), i.e. psi = c * (1/w_i) (mod m): the eigenline is congruent to the Eisenstein vector.
   Checked: m(psi) = #E(Q)_tors, m(psi) | num((p - 1)/12), and a_l(E) = 1 + l (mod m(psi)) for every prime
   l < 200, l != p (Mazur's Eisenstein ideal; the weight-2 form of Ramanujan's tau = sigma_11 (mod 691)).
3. The Gross sums s(D) = sum_i psi_i e_i(D) of `GrossPrime/` (e_i read from the Lean theorems
   `emb{p}_m{q}_{i}`) satisfy s(D) = c * sum_i e_i(D)/w_i (mod m(psi)), where sum_i e_i(D)/w_i is the
   Eisenstein (class-number) part: it equals 2 h(D)/u_D when chi_D(p) = -1, u_D = #O_D^x/2 (Eichler, Gross 1987 Prop. 1.4).

Integers and rationals only. Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/volumes/eisenstein_congruence_check.py tau-track/TauTrack
"""
import re, glob, sys
from fractions import Fraction
from math import gcd
from functools import reduce
import cypari2

pari = cypari2.Pari()
pari.allocatemem(10**9)

OPTIMAL = {
    (11, 0): [0, -1, 1, -10, -20], (17, 0): [1, -1, 1, -1, -14], (19, 0): [0, 1, 1, -9, -15],
    (43, 0): [0, 1, 1, 0, 0], (53, 0): [1, -1, 1, 0, 0], (61, 0): [1, 0, 0, -2, 1],
    (67, 0): [0, 1, 1, -12, -21], (73, 0): [1, -1, 0, 4, -3], (89, 0): [1, 1, 0, 4, 5],
    (89, 1): [1, 1, 1, -1, 0], (109, 0): [1, -1, 0, -8, -7], (113, 0): [1, 1, 1, 3, -4],
    (163, 0): [0, 0, 1, -2, 1], (197, 0): [0, 0, 1, -5, 4],
}
GROSS_CLASS = {11: 0, 17: 0, 19: 0, 67: 0, 73: 0, 89: 0, 109: 0, 113: 0}  # eigenline used in GrossPrime

T = sys.argv[1]
TS = f"{T}/TernarySplit"
GP = f"{T}/GrossPrime"


def vec(src, name, typ):
    return [int(x) for x in re.search(rf"def {name} : Fin \d+ → {typ} := !\[(.*?)\]", src).group(1).split(",")]


def primes(b):
    return [int(x) for x in pari.primes(b)]


n_checks = 0
data = {}
for (p, c), model in OPTIMAL.items():
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TS}/Q{p}[A-Z]*.lean")))
    w = vec(src, f"w{p}", "ℕ")
    psi = vec(src, f"psi{p}_{c}", "ℤ")
    g = reduce(gcd, psi)
    psi = [x // g for x in psi]
    E = pari.ellinit(model)
    assert int(pari.ellglobalred(E)[0]) == p
    assert sum(psi) == 0, (p, c)  # orthogonal to the Eisenstein vector (1/w_i) for the pairing sum w_i x_i y_i
    wpsi = [wi * x for wi, x in zip(w, psi)]
    m = reduce(gcd, [abs(a - wpsi[0]) for a in wpsi])
    tors = int(pari.elltors(E)[0])
    num = Fraction(p - 1, 12).numerator
    assert m == tors, (p, c, m, tors)
    assert num % m == 0, (p, c, m, num)
    if m > 1:
        for l in primes(200):
            if l != p:
                assert (int(pari.ellap(E, l)) - 1 - l) % m == 0, (p, c, l)
    data[(p, c)] = (w, psi, m, wpsi[0] % m if m > 1 else 0)
    print(f"p = {p:3d}, class {c}: m(psi) = {m} = #E(Q)_tors;  num((p-1)/12) = {num};  "
          f"w*psi = {wpsi[0] % m if m > 1 else 0} * (1,...,1) mod {m}")
    n_checks += 1

# Gross sums against their Eisenstein part.
pat = re.compile(r"theorem emb(\d+)_m(\d+)_(\d+) : \(ternSet \(S\d+ \d+\) \d+\)\.ncard = (\d+)")
emb = {}
for f in glob.glob(f"{GP}/Q*GrossPrimeD.lean"):
    for P, q, i, v in pat.findall(open(f).read()):
        emb.setdefault((int(P), int(q)), {})[int(i)] = int(v)
for (p, q), e in sorted(emb.items()):
    w, psi, m, cst = data[(p, GROSS_CLASS[p])]
    e = [e[i] for i in range(len(w))]
    s = sum(x * y for x, y in zip(psi, e))
    eis = sum(Fraction(ei, wi) for ei, wi in zip(e, w))
    D = -q
    h = int(pari.qfbclassno(D))
    u = {-3: 3, -4: 2}.get(D, 1)
    assert int(pari.kronecker(D, p)) == -1
    assert eis == Fraction(2 * h, u), (p, q, eis, h)
    if m > 1:
        # s = c * eis (mod m), with c = w_i psi_i (mod m)
        assert (Fraction(s) - cst * eis).numerator % m == 0, (p, q, s, cst, eis, m)
    n_checks += 1
print(f"Gross sums: {len(emb)} pairs, sum e_i/w_i = 2h(D)/u_D at every one, and s = c * 2h(D)/u_D (mod #E(Q)_tors)")
print(f"ALL {n_checks} EISENSTEIN CONGRUENCE CHECKS PASSED")
