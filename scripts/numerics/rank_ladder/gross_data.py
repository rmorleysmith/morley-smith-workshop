"""Gross's data at the six levels of the rank ladder, built from scratch (docs/RANK-BEYOND-THREE.md).

For p in {11, 17, 19, 37, 67, 109}: the types of maximal orders of B_{p,oo} (quat.all_types), the Brandt eigenvector
psi of the optimal curve of sign +1 on the types, and Gross's ternary lattices S = {y in Z + 2R : trd y = 0}.

psi is computed here, not read. The Brandt matrix B(2) acts on functions on left ideal classes by
(B phi)(i) = sum of phi over the three 2-neighbours of i. Since the newform has sign +1, its eigenfunction phi_E is
even under the mirror (Gross 1987, section 2; asserted in scripts/numerics/corners/equilibrium/
voronoi_configurations.py), so it is a function on types, and B(2) acts on such functions through the 2-neighbours
R' of R_tau: (B phi)(tau) = sum phi(type R'). Asserted: the eigenspace for a_2(E) is a line. Gross's coefficient
vector is psi_i = phi_E(i)/w_i (w_i = |O_i^x|/2), made primitive; asserted: sum over classes of psi_i = 0 (orthogonal
to the Eisenstein vector), and psi agrees up to sign with the corpus vector psi_{p}_0 of tau-track/TauTrack/
TernarySplit where that exists (all levels but 37).

The amplitude of a fundamental D < 0 with chi_D(p) = -1 is, in the corpus normalisation (STRUCTURES 1.315),
    t_D = sum over left ideal classes i of psi_i e_i(D),   e_i(D) = #{y in S_i : nrd y = |D|} = #Emb(O_D, O_i),
so t_D = sum over types tau of m_tau psi_tau r_tau(|D|), with m_tau = 1 for a doubled type and 2 otherwise.
For D < -4 this is the sum of the eigenfunction F = w psi over the 2 h(D) CM points of discriminant D (both
orientations), each orientation contributing sum_{sigma in Pic(O_D)} F(x^sigma).
"""
import glob
import os
import re
from math import gcd
from fractions import Fraction as Fr

import cypari2

import quat

pari = quat.pari
CURVES = {11: [0, -1, 1, -10, -20], 17: [1, -1, 1, -1, -14], 19: [0, 1, 1, -9, -15], 37: [0, 1, 1, -23, -50],
          67: [0, 1, 1, -12, -21], 109: [1, -1, 0, -8, -7]}
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".."))
TS = os.path.join(ROOT, "tau-track", "TauTrack", "TernarySplit")


def ap_odd(a, q):
    """a_q of y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6 at an odd prime q of good reduction."""
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    h = (q - 1) // 2
    s = 0
    for x in range(q):
        f = (4 * x * x * x + b2 * x * x + 2 * b4 * x + b6) % q
        if f:
            s += 1 if pow(f, h, q) == 1 else -1
    return -s


class Level:
    def __init__(self, p):
        self.p = p
        self.A, self.orders, self.book = quat.all_types(p)
        self.T = len(self.orders)
        self.units = [u for _, u, _ in self.orders]
        self.w = [u // 2 for u in self.units]
        self.mult = [1 if d else 2 for _, _, d in self.orders]
        self.grams = [quat.int_gram(self.A, R) for R, _, _ in self.orders]
        # No long-lived ellinit object is kept: PARI caches data inside it, and with cypari2 that has led to double
        # frees. Every query builds a fresh curve from the coefficients.
        E = pari.ellinit(CURVES[p])
        assert int(pari.ellglobalred(E)[0]) == p and int(pari.ellrootno(E)) == 1
        self.tors = int(pari.elltors(E)[0])
        del E
        self._ap = {}
        self.psi = self._psi()
        self.F = [self.w[t] * self.psi[t] for t in range(self.T)]  # the eigenfunction on types (CM-point weights)
        tern = [self._ternary(R) for R, _, _ in self.orders]
        self.ternary = [t[0] for t in tern]
        self.ternary_basis = [t[1] for t in tern]

    def a(self, q):
        """a_q of the optimal curve. For an odd prime q of good reduction this is counted in Python:
        a_q = -sum_x (f(x)/q), f = 4x^3 + b2 x^2 + 2 b4 x + b6 (no PARI elliptic-curve object is involved)."""
        if q not in self._ap:
            if q == 2 or q == self.p:
                self._ap[q] = int(pari.ellap(pari.ellinit(CURVES[self.p]), q))
            else:
                self._ap[q] = ap_odd(CURVES[self.p], q)
        return self._ap[q]

    def curve(self):
        return pari.ellinit(CURVES[self.p])

    def type_of(self, R):
        t = self.book.identify(quat.int_gram(self.A, R), add=False)
        assert t is not None
        return t

    def _psi(self):
        T = self.T
        B = [[0] * T for _ in range(T)]
        for s, (R, _, _) in enumerate(self.orders):
            for _, R2 in quat.neighbours(self.A, R, 2):
                B[s][self.type_of(R2)] += 1
        a2 = self.a(2)
        M = pari.matrix(T, T, [B[s][t] - (a2 if s == t else 0) for s in range(T) for t in range(T)])
        K = pari.matker(M)
        assert int(pari.matsize(K)[1]) == 1, (self.p, B)
        fn = [Fr(str(K[r, 0])) for r in range(T)]          # the eigenfunction on types
        f = [fn[t] / self.w[t] for t in range(T)]          # Gross's coefficient vector (corpus normalisation)
        den = 1
        for x in f:
            den = den * x.denominator // gcd(den, x.denominator)
        f = [int(x * den) for x in f]
        g = 0
        for x in f:
            g = gcd(g, x)
        f = [x // g for x in f]
        # orthogonal to the Eisenstein vector sum_i e_i / w_i for the pairing <e_i, e_j> = w_i delta_ij
        assert sum(self.mult[t] * f[t] for t in range(T)) == 0, (self.p, f)
        self.B2 = B
        self._check_corpus(f)
        return f

    def _check_corpus(self, v):
        files = sorted(glob.glob(f"{TS}/Q{self.p}[A-Z]*.lean"))
        if not files:
            self.corpus = None
            return
        src = "".join(open(f).read() for f in files)
        m = re.search(rf"def psi{self.p}_0 : Fin (\d+) → ℤ := !\[(.*?)\]", src)
        if not m:
            self.corpus = None
            return
        cpsi = [int(x) for x in m.group(2).split(",")]
        h = int(m.group(1))
        ctype = []
        for i in range(h):
            body = re.search(rf"def q{self.p}_{i}_{i} \(a b c d : ℤ\) : ℤ :=\s*\n\s*(.*)", src).group(1)
            S = [[Fr(0)] * 4 for _ in range(4)]
            for coef, x, y in re.findall(r"\(?(-?\d+)\)? \* ([abcd]) \* ([abcd])", body):
                a, b = "abcd".index(x), "abcd".index(y)
                if a == b:
                    S[a][a] += int(coef)
                else:
                    S[a][b] += Fr(int(coef), 2)
                    S[b][a] += Fr(int(coef), 2)
            G = pari.matrix(4, 4, [int(S[a][b]) for a in range(4) for b in range(4)])
            t = self.book.identify(G, add=False)
            assert t is not None
            ctype.append(t)
        assert sorted(ctype) == sorted(t for t in range(self.T) for _ in range(self.mult[t])), (self.p, ctype)
        sgn = None
        for i, t in enumerate(ctype):
            if v[t] != 0:
                s = cpsi[i] // v[t]
                assert s in (1, -1) and cpsi[i] == s * v[t]
                sgn = sgn or s
                assert s == sgn
            else:
                assert cpsi[i] == 0
        self.corpus = (ctype, cpsi, sgn)

    def _ternary(self, R):
        one = (Fr(1), Fr(0), Fr(0), Fr(0))
        L = quat.span([one] + [tuple(2 * t for t in e) for e in R])
        tr = pari.matrix(1, 4, [int(self.A.trd(e)) for e in L])
        K = pari.matkerint(tr)
        S = [tuple(sum(int(K[c, col]) * L[c][r] for c in range(4)) for r in range(4)) for col in range(3)]
        G = pari.matrix(3, 3, [int(self.A.bil(x, y)) for x in S for y in S])
        return G, S

    def theta_counts(self, X):
        """r_tau(m) = #{y in S_tau : nrd y = m} for 1 <= m <= X, one list per type."""
        out = []
        for G in self.ternary:
            q = [int(v) for v in pari.qfrep(G, X, 1)]
            out.append([0] + [2 * v for v in q])
        return out

    def amplitude_from_counts(self, counts, m):
        return sum(self.mult[t] * self.psi[t] * counts[t][m] for t in range(self.T))
