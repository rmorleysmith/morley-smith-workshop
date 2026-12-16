"""Eichler's optimal-embedding theorem, checked exactly at the 13 corner levels.

For a prime p, the maximal orders O_1, ..., O_h of the quaternion algebra ramified at p and infinity (one for each
left ideal class, read from tau-track/TauTrack/TernarySplit), and an imaginary quadratic order O_d of discriminant d
with p not dividing d:

    (E1)  sum_i #Emb(O_d, O_i) / |O_i^x|  =  (1 - (d/p)) h(d) / |O_d^x|,
    (E2)  sum_i m_i(d)                     =  (1 - (d/p)) h(d),

where Emb(O_d, O_i) is the set of optimal embeddings (phi(K) meets O_i exactly in phi(O_d)), m_i(d) is the number of
its orbits under conjugation by O_i^x (each orbit has |O_i^x|/|O_d^x| elements), and h(d) = #Pic(O_d).

An optimal embedding is determined by the image x of the generator (delta + sqrt d)/2, delta = d mod 2: an element of
O_i with trd x = delta and nrd x = (delta^2 - d)/4 such that (x - a)/k is not in O_i for any k > 1 and integer a.
The quaternary form q_ii = 2 nrd has Gram matrix S with trd(x y-bar) = x^T S y; trd x = <x, 1>. Any unit u may stand
for 1, since left multiplication by u-bar is an isometry of O_i taking u to 1.

The vector (m_i(d))_i is Gross's point e_D (Gross 1987, section 1). At p = 11 the script also prints e_D for D = -3
and D = -67: both are 2 e_c on the hexagonal class c, with |O_D^x|/2 = 3 and 1, which is the factor 3^2 = 9 between
Sha(11a1 x chi_-67) = 9 and Sha(11a1 x chi_-3) = 1 in Gross's formula.

References (recalled): M. Eichler (1955); M.-F. Vigneras, Arithmetique des algebres de quaternions (1980), III.5;
J. Voight, Quaternion Algebras (2021), ch. 30; B. Gross, Heights and the special values of L-series (1987), section 1.

Run from the workshop root:
    python -I scripts/numerics/corners/embeddings/optimal_embeddings.py tau-track/TauTrack/TernarySplit
"""
import glob
import re
import sys
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)
TS = sys.argv[1]
VARS = "abcd"
LEVELS = [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]
DISCS = [d for d in range(-3, -104, -1) if d % 4 in (0, 1)]


def grams(p):
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TS}/Q{p}[A-Z]*.lean")))
    m = re.search(rf"def w{p} : Fin (\d+) → ℕ := !\[(.*?)\]", src)
    h, w = int(m.group(1)), [int(x) for x in m.group(2).split(",")]
    out = []
    for i in range(h):
        body = re.search(rf"def q{p}_{i}_{i} \(a b c d : ℤ\) : ℤ :=\s*\n\s*(.*)", src).group(1)
        S = [[Fraction(0)] * 4 for _ in range(4)]
        for coef, x, y in re.findall(r"\(?(-?\d+)\)? \* ([abcd]) \* ([abcd])", body):
            a, b = VARS.index(x), VARS.index(y)
            if a == b:
                S[a][a] += int(coef)
            else:
                S[a][b] += Fraction(int(coef), 2)
                S[b][a] += Fraction(int(coef), 2)
        assert all(S[a][b].denominator == 1 for a in range(4) for b in range(4))
        out.append([[int(S[a][b]) for b in range(4)] for a in range(4)])
    return w, out


def bil(S, x, y):
    return sum(x[a] * S[a][b] * y[b] for a in range(4) for b in range(4))


def optimal_embeddings(S, d):
    G = pari.matrix(4, 4, [S[a][b] for a in range(4) for b in range(4)])
    U = pari.qfminim(G, 2)
    one = [int(t) for t in U[2][0]]
    assert bil(S, one, one) == 2
    delta = d % 2
    n = (delta * delta - d) // 4
    V = pari.qfminim(G, 2 * n)[2]
    count = 0
    for c in range(len(V)):
        x0 = [int(t) for t in V[c]]
        for s in (1, -1):
            x = [s * t for t in x0]
            if bil(S, x, x) != 2 * n or bil(S, x, one) != delta:
                continue
            if any(all((x[t] - a * one[t]) % k == 0 for t in range(4))
                   for k in range(2, 2 * n + 3) for a in range(k)):
                continue
            count += 1
    return count


pairs = 0
for p in LEVELS:
    w, Ss = grams(p)
    for d in DISCS:
        if d % p == 0:
            continue
        emb = [optimal_embeddings(S, d) for S in Ss]
        hd = int(pari.qfbclassno(d))
        od = {-3: 6, -4: 4}.get(d, 2)
        kr = int(pari.kronecker(d, p))
        assert sum(Fraction(emb[i], 2 * w[i]) for i in range(len(w))) == Fraction((1 - kr) * hd, od), (p, d)
        m = [Fraction(emb[i] * od, 2 * w[i]) for i in range(len(w))]
        assert all(x.denominator == 1 for x in m) and sum(m) == (1 - kr) * hd, (p, d, m)
        if kr == 1:
            assert all(x == 0 for x in m)
        pairs += 1
w, Ss = grams(11)
for D in (-3, -67):
    od = {-3: 6}.get(D, 2)
    print(f"p = 11, w = {w}: e_{{{D}}} =", [optimal_embeddings(S, D) * od // (2 * wi) for S, wi in zip(Ss, w)],
          f", |O_D^x|/2 = {od // 2}")
print(f"EICHLER OPTIMAL-EMBEDDING IDENTITY (E1) AND (E2) HOLD: {pairs} pairs (p, d), 13 levels, -103 <= d <= -3")
