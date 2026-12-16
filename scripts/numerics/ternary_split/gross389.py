import os as _os
HERE = _os.path.dirname(_os.path.abspath(__file__))
REPO = _os.path.abspath(_os.path.join(HERE, '..', '..', '..'))
OUT = _os.environ.get('TERNARY_OUT', _os.path.join(HERE, 'out'))
_os.makedirs(OUT, exist_ok=True)
"""389: Gross's ternary relation and the integral-weight route (theta times the unary theta).

For each Gross lattice S_i (Gram 2S_i of trd(x conj y)), the quaternary lattice S_i + <1>
(Gram 2S_i (+) (2)) should be an EvenQuatGram (8p): A = 8p G^-1 even integral, det G = (8p)^2.
Then sum_i a_i theta_{S_i} theta_1 is a weight-2 form on Gamma0(8p), Sturm bound 2(p+1).
"""
import sys, time, json
sys.path.insert(0, REPO + '/scripts/numerics/bocherer389')
from fractions import Fraction as Fr
from math import isqrt
import qalg
from qalg import pari, pmat

p = int(sys.argv[1]) if len(sys.argv) > 1 else 389
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
T0 = time.time()
def say(*a): print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)

Q = qalg.Level(p)
h = Q.h
say("h =", h, "w =", Q.w)
B2 = pmat(Q.brandt(2))
E = pari.ellinit([0, 1, 1, -2, 0]) if p == 389 else None
a2 = int(pari.ellap(E, 2)) if E is not None else None
K = pari.matker(B2 - a2*pari.matid(h))
assert int(pari.matsize(K)[1]) == 1
phi = [Fr(int(pari.numerator(K[i, 0])), int(pari.denominator(K[i, 0]))) for i in range(h)]
a = [phi[i] / Q.w[i] for i in range(h)]
say("a2 =", a2, "phi =", [str(x) for x in phi])

gl = Q.gross_lattices()
Gs = [g for _, g in gl]  # Gram of trd(x conj y) = 2S
def from_p(Mp):
    n = int(pari.matsize(Mp)[0])
    return [[int(Mp[i, j]) for j in range(n)] for i in range(n)]
Gs = [from_p(g) if not isinstance(g, list) else g for g in Gs]
N = 8 * p
ok = True
quat = []
for G in Gs:
    G4 = [row + [0] for row in G] + [[0, 0, 0, 2]]
    Gp = pmat(G4)
    det = int(pari.matdet(Gp))
    A = pari.matadjoint(Gp) * N / det
    Aint = [[A[i, j] for j in range(4)] for i in range(4)]
    integral = all(pari.denominator(x) == 1 for row in Aint for x in row)
    even = integral and all(int(Aint[i][i]) % 2 == 0 for i in range(4))
    evenG = all(G4[i][i] % 2 == 0 for i in range(4))
    ok = ok and integral and even and evenG and det == N * N
    quat.append((G4, [[int(x) for x in row] for row in Aint] if integral else None, det))
say("all Gross lattices give EvenQuatGram", N, ":", ok)

# theta counts R_i(n), n <= NMAX
R = []
for G in Gs:
    r = [0] * (NMAX + 1); r[0] = 1
    for _, q in qalg.short_vectors(G, 2 * NMAX):
        r[q // 2] += 1
    R.append(r)
rel = [sum(a[i] * R[i][n] for i in range(h)) for n in range(NMAX + 1)]
say("Gross relation sum_i a_i R_i(n) = 0 for n <=", NMAX, ":", all(x == 0 for x in rel))
# weight-2 version: multiply by theta_1 = sum q^{x^2}
th1 = [0] * (NMAX + 1)
for x in range(-isqrt(NMAX), isqrt(NMAX) + 1):
    th1[x * x] += 1
rel2 = [sum(rel[k] * th1[n - k] for k in range(n + 1)) for n in range(NMAX + 1)]
say("weight-2 relation vanishes to", NMAX, ":", all(x == 0 for x in rel2))
say("Sturm bound for M_2(Gamma0(8p)):", 2 * (p + 1), "; for weight 3/2 on Gamma0(4p) via squares:",
    3 * (4 * p * 3 // 2 * (p + 1) // p) // 12)
# distinct ternary theta series (types) and the collapsed weights
types = {}
for i in range(h):
    key = tuple(R[i][:400])
    types.setdefault(key, []).append(i)
say("distinct ternary theta series (to q^400):", len(types))
coll = [(idx, str(sum(a[i] for i in idx))) for idx in types.values()]
say("type weights:", coll)
json.dump({'p': p, 'a': [str(x) for x in a], 'S2': Gs, 'types': list(types.values()),
           'quat': [q[0] for q in quat], 'A': [q[1] for q in quat]},
          open(f'{OUT}/gross{p}.json', 'w'))
say("done")
