"""CM points on the supersingular configurations: the Galois orbit of Gross's point, and Kolyvagin's derived
amplitudes (docs/RANK-BEYOND-THREE.md, sections 3 and 5).

Setting: p prime (the level), R_1, ..., R_T the types of maximal orders of B_{p,oo} (gross_data.Level), F the Brandt
eigenfunction on types of the optimal curve of sign +1. D < 0 fundamental with chi_D(p) = -1, K = Q(sqrt D),
omega = (delta + sqrt D)/2, delta = D mod 2.

1. Base point. y in Gross's ternary lattice S_tau with nrd y = |D| (exact enumeration), x = (y + delta)/2 in R_tau:
   phi(omega) = x is an (optimal) embedding O_D -> R_tau.
2. The Galois orbit over K. For each class [a, b, c] of Pic(O_D), the ideal a Z + ((-b + sqrt D)/2) Z goes to the
   left R_tau-ideal I = R_tau a + R_tau ((-b - delta)/2 + x); its right order R_sigma contains phi(O_D), and its type
   is the configuration of the CM point x^sigma. Asserted (`check_orbit`): sum_sigma [type = tau] * 2 =
   m_tau r_tau(|D|) / w_tau (the h(D) points of one orientation and their mirror images give every optimal
   embedding orbit), hence 2 sum_sigma F(x^sigma) = t_D (the corpus amplitude).
3. Conductor m = c_1 ... c_k, c_i distinct primes inert in K. The CM points of conductor m over x^sigma are the left
   R_sigma-ideals J of norm m with R_sigma/J cyclic (one line mod each c_i); Gal(K_m/K_1) = (O_K/m)^x/(Z/m)^x acts by
   J -> J phi(beta) + m R_sigma (Shimura reciprocity on the level structure; the inverse action would only change
   signs below). For each c_i a generator beta_i of (O_K/c_i)^x/(Z/c_i)^x, = 1 mod the other c_j, gives
   g_i; Kolyvagin's derivative D_m = prod_i sum_{e=0}^{c_i} e g_i^e, and the derived amplitude
       lambda(m) = sum_{sigma in Pic(O_D)} sum_{e_1..e_k} e_1 ... e_k F(type of g_1^{e_1} ... g_k^{e_k} J_sigma)
   (Sweeting's lambda(m): the trace to K of D_m applied to the CM points of conductor m). For Kolyvagin primes of
   the prime ell (ell | c_i + 1 and ell | a_{c_i}), lambda(m) mod ell does not depend on the base ideals J_sigma,
   since every fibre sum is a multiple of some a_{c_i} (the Hecke relation, asserted in `fibre`).
"""
from fractions import Fraction as Fr
from math import gcd, isqrt

import numpy as np

import quat

pari = quat.pari


class OrderZ:
    """An order with integral structure constants on its basis."""

    def __init__(self, A, basis):
        self.A, self.basis = A, basis
        M = pari.matrix(4, 4, [pari(str(basis[c][r])) for r in range(4) for c in range(4)])
        self.Minv = M ** -1
        self.C = np.zeros((4, 4, 4), dtype=object)
        for i in range(4):
            for j in range(4):
                v = self.coords(A.mul(basis[i], basis[j]))
                self.C[i, j, :] = v
        self.G = np.array([[int(A.bil(x, y)) for y in basis] for x in basis], dtype=object)
        self.conjM = np.array([self.coords(A.conj(b)) for b in basis], dtype=object).T  # column i = conj(e_i)

    def coords(self, x):
        v = self.Minv * pari.matrix(4, 1, [pari(str(t)) for t in x])
        out = [Fr(str(v[r, 0])) for r in range(4)]
        assert all(t.denominator == 1 for t in out), "not in the order"
        return [int(t) for t in out]

    def mul(self, u, v):
        """product of coordinate vectors."""
        u = np.array(u, dtype=object)
        v = np.array(v, dtype=object)
        return (np.multiply.outer(u, v)[:, :, None] * self.C).sum(axis=(0, 1))

    def right_mult_matrix(self, v):
        """matrix of y -> y v (columns = images of basis vectors)."""
        return np.array([self.mul(np.eye(4, dtype=int)[i].astype(object), v) for i in range(4)], dtype=object).T

    def nrd(self, u):
        u = np.array(u, dtype=object)
        return int(u @ self.G @ u) // 2


def hnf(cols):
    """HNF basis (4 x 4 integer numpy array, columns) of the lattice spanned by the given integer columns."""
    cols = np.array(cols, dtype=object)
    M = pari.matrix(4, cols.shape[1], [int(cols[r, c]) for r in range(4) for c in range(cols.shape[1])])
    H = pari.mathnf(M)
    assert int(pari.matsize(H)[1]) == 4
    return np.array([[int(H[r, c]) for c in range(4)] for r in range(4)], dtype=object)


def right_order_gram(Rz, J, m):
    """Gram matrix (trd(x y-bar)) of O_R(J) = J-bar J / m for a left ideal J of norm m (columns of J, R-coords)."""
    prods = []
    for a in range(4):
        ca = Rz.conjM @ J[:, a]
        for b in range(4):
            prods.append(Rz.mul(ca, J[:, b]))
    H = hnf(np.array(prods, dtype=object).T)
    G = H.T @ Rz.G @ H
    assert all(int(g) % (m * m) == 0 for g in G.flat)
    G = G // (m * m)
    return pari.matrix(4, 4, [int(G[r, c]) for r in range(4) for c in range(4)])


def ternary_rep(G3, n):
    """One y in Z^3 with y^T G3 y = 2 n (G3 positive definite, even), by exact enumeration; None if none."""
    G = [[Fr(int(G3[r, c])) for c in range(3)] for r in range(3)]
    Gi = pari.matrix(3, 3, [int(G3[r, c]) for r in range(3) for c in range(3)]) ** -1
    # y^T G y = 2n forces y_i^2 <= 2n (G^{-1})_{ii}
    b1 = isqrt(int(2 * n * Fr(str(Gi[1, 1])))) + 1
    b2 = isqrt(int(2 * n * Fr(str(Gi[2, 2])))) + 1
    for y2 in range(-b2, b2 + 1):
        for y1 in range(-b1, b1 + 1):
            # y^T G y = G00 y0^2 + 2 y0 (G01 y1 + G02 y2) + rest
            a = G[0][0]
            bb = 2 * (G[0][1] * y1 + G[0][2] * y2)
            cc = G[1][1] * y1 * y1 + 2 * G[1][2] * y1 * y2 + G[2][2] * y2 * y2 - 2 * n
            disc = bb * bb - 4 * a * cc
            if disc < 0:
                continue
            s = isqrt(int(disc))
            if s * s != disc:
                continue
            for sg in (1, -1):
                y0 = (-bb + sg * s) / (2 * a)
                if y0.denominator == 1:
                    return [int(y0), y1, y2]
    return None


class CMOrbit:
    def __init__(self, L, D, verbose=False):
        """L: gross_data.Level; D fundamental < -4 with chi_D(p) = -1."""
        assert int(pari.isfundamental(D)) and D < -4 and int(pari.kronecker(D, L.p)) == -1
        self.L, self.D = L, D
        A = L.A
        delta = D % 2
        n = (delta * delta - D) // 4
        self.delta, self.n = delta, n
        # 1. base point
        for tau in range(L.T):
            G3 = L.ternary[tau]
            y = ternary_rep(G3, -D)
            if y is not None:
                break
        assert y is not None
        self.tau0 = tau
        Sb = L.ternary_basis[tau]
        yq = tuple(sum(y[c] * Sb[c][r] for c in range(3)) for r in range(4))
        x = tuple((yq[r] + (delta if r == 0 else 0)) / 2 for r in range(4))
        assert A.trd(x) == delta and A.nrd(x) == n
        R = L.orders[tau][0]
        self.x = x
        Rz = OrderZ(A, R)
        Rz.coords(x)  # x in R
        # 2. the Galois orbit over K: Pic(O_D)
        cu = pari.quadclassunit(D)
        self.h = int(cu[0])
        self.cyc = [int(c) for c in cu[1]]
        gens = [cu[2][i] for i in range(len(self.cyc))]
        elems = [((), pari.qfbred(pari.Qfb(1, delta, (delta - D) // 4)))]
        for gi, ci in zip(gens, self.cyc):
            new = []
            for e, f in elems:
                g = f
                for k in range(ci):
                    new.append((e + (k,), g))
                    g = pari.qfbred(pari.qfbcomp(g, gi))
            elems = new
        assert len(elems) == self.h
        self.points = []
        for e, f in elems:
            a, b = int(f[0]), int(f[1])
            g = tuple(Fr((-b - delta), 2) * (1 if r == 0 else 0) + x[r] for r in range(4))
            I = quat.span([A.mul(e_, (Fr(a), Fr(0), Fr(0), Fr(0))) for e_ in R] + [A.mul(e_, g) for e_ in R])
            assert quat.nrd_ideal(A, R, I) == a
            Rs = quat.right_order(A, R, I)
            t = L.type_of(Rs)
            self.points.append(dict(expo=e, form=(a, b), order=Rs, type=t))
        self.F = [L.F[pt["type"]] for pt in self.points]

    def check_orbit(self, counts):
        """counts = L.theta_counts output (covering |D|)."""
        L = self.L
        for tau in range(L.T):
            k = sum(1 for pt in self.points if pt["type"] == tau)
            r = counts[tau][-self.D]
            assert r % L.w[tau] == 0
            assert 2 * k == L.mult[tau] * r // L.w[tau], (self.D, tau, k, r)
        tD = L.amplitude_from_counts(counts, -self.D)
        assert 2 * sum(self.F) == tD, (self.D, sum(self.F), tD)
        return tD

    # ---- conductor m ----
    def generators(self, cs):
        """beta_i in O_K = Z[omega] (as (u, v): u + v omega) generating (O_K/c_i)^x/(Z/c_i)^x, = 1 mod c_j (j != i)."""
        D, delta = self.D, self.delta
        # omega^2 = delta omega + (D - delta^2)/4 ... omega satisfies w^2 - delta w - (D - delta)/4... use x directly
        out = []
        m = 1
        for c in cs:
            m *= c
        for i, c in enumerate(cs):
            assert int(pari.kronecker(D, c)) == -1
            # find u + v omega generating F_{c^2}^x / F_c^x (order c + 1)
            found = None
            for u in range(c):
                for v in range(1, c):
                    if self._is_gen(u, v, c):
                        found = (u, v)
                        break
                if found:
                    break
            # CRT: = found mod c, = (1, 0) mod others
            other = m // c
            uu = int(pari.chinese(pari.Mod(found[0], c), pari.Mod(1, other)).lift())
            vv = int(pari.chinese(pari.Mod(found[1], c), pari.Mod(0, other)).lift())
            out.append((uu, vv))
        return out

    def _is_gen(self, u, v, c):
        # arithmetic in F_c[w]/(w^2 - delta w - (D - delta^2)/4 ... ) : omega^2 = delta omega + (D - delta)/4
        d0 = (self.D - self.delta) // 4  # omega^2 = delta*omega + d0  (check: omega = (delta + sqrt D)/2)
        def mul(p, q):
            a, b = p
            cc, dd = q
            # (a + b w)(cc + dd w) = a cc + (a dd + b cc) w + b dd w^2
            return ((a * cc + b * dd * d0) % c, (a * dd + b * cc + b * dd * self.delta) % c)
        def pw(p, e):
            r = (1, 0)
            while e:
                if e & 1:
                    r = mul(r, p)
                p = mul(p, p)
                e >>= 1
            return r
        order = c + 1
        for q in [int(t) for t in pari.factor(order)[0]]:
            if pw((u % c, v % c), order // q)[1] == 0:
                return False
        return True

    def fibre(self, pt, cs, gens):
        """The F-values on the CM points of conductor m = prod cs over the point pt, as a numpy array indexed by
        (e_1, ..., e_k), e_i mod c_i + 1, from an arbitrary base ideal."""
        L, A = self.L, self.L.A
        m = 1
        for c in cs:
            m *= c
        Rz = pt.get("Rz")
        if Rz is None:
            Rz = OrderZ(A, pt["order"])
            pt["Rz"] = Rz
        xc = Rz.coords(self.x)
        one = Rz.coords((Fr(1), Fr(0), Fr(0), Fr(0)))
        # phi(beta) = u + v x
        mats = []
        for (u, v) in gens:
            bv = [u * one[r] + v * xc[r] for r in range(4)]
            mats.append(Rz.right_mult_matrix(bv))
        # base ideal: J0 = R z + m R with z = 0 mod c_i-line for each i: find z with m | nrd(z), z not in c_i R
        rng = np.random.default_rng(abs(self.D) * 7919 + m)
        parts = []
        for c in cs:
            while True:
                z = [int(t) for t in rng.integers(0, c, 4)]
                if any(z) and Rz.nrd(z) % c == 0:
                    parts.append(z)
                    break
        z = [int(pari.chinese([pari.Mod(parts[i][r], cs[i]) for i in range(len(cs))]).lift()) if len(cs) > 1
             else parts[0][r] for r in range(4)]
        # J0 = span{e_i z} + m R
        cols = [Rz.mul(np.eye(4, dtype=int)[i].astype(object), z) for i in range(4)] + \
               [m * np.eye(4, dtype=int)[:, i].astype(object) for i in range(4)]
        J0 = hnf(np.array(cols, dtype=object).T)
        det = abs(int(pari.matdet(pari.matrix(4, 4, [int(J0[r, c]) for r in range(4) for c in range(4)]))))
        assert det == m * m, (det, m)
        shape = tuple(c + 1 for c in cs)
        vals = np.zeros(shape, dtype=np.int64)
        # walk the grid: apply g_i successively
        def apply(J, M):
            cols = [M @ J[:, a] for a in range(4)] + [m * np.eye(4, dtype=int)[:, i].astype(object) for i in range(4)]
            return hnf(np.array(cols, dtype=object).T)
        seen = {}
        def walk(J, idx, k):
            if k == len(cs):
                key = tuple(int(t) for t in J.flat)
                assert key not in seen, "orbit not free"
                seen[key] = 1
                G = right_order_gram(Rz, J, m)
                t = L.book.identify(G, add=False)
                assert t is not None
                vals[idx] = L.F[t]
                return
            Jc = J
            for e in range(cs[k] + 1):
                walk(Jc, idx + (e,), k + 1)
                Jc = apply(Jc, mats[k])
            assert all(int(a) == int(b) for a, b in zip(Jc.flat, J.flat)), "generator order is not c + 1"
        walk(J0, (), 0)
        return vals


def derived_amplitude(orbit, cs, ell, return_fibres=False):
    """lambda(m) mod ell for m = prod cs (Kolyvagin primes for ell), and the Hecke check on each fibre."""
    gens = orbit.generators(cs)
    E = orbit.L.E
    total = 0
    fibres = []
    for pt, Fv in zip(orbit.points, orbit.F):
        vals = orbit.fibre(pt, cs, gens)
        # Hecke: summing over the last axis gives a_c * (values one level down); at the bottom, a_c * F(pt)
        prod_a = 1
        for c in cs:
            prod_a *= int(pari.ellap(E, c))
        assert int(vals.sum()) == prod_a * Fv, (orbit.D, cs, vals.sum(), Fv)
        idx = [np.arange(c + 1, dtype=np.int64) for c in cs]
        lam = vals.astype(object)
        for ax, c in enumerate(cs):
            lam = np.tensordot(idx[ax].astype(object), lam, axes=([0], [0]))
        total += int(lam)
        fibres.append(vals)
    if return_fibres:
        return total % ell, total, fibres
    return total % ell, total
