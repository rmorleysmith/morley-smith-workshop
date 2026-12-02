"""The 2-adic part of the genus-two count over Q(zeta_12)  (CS-FRAMES §11.7).

Parity reads V = E (mod 2) (SiegelCount.Vt_sub_energy), and when E = 2E' it is used up:
V = 2V' with V' V'^H = E'(E' + 2) (Vt_halve). For the family D = tr^2 - 4 det = 3 f^2
(K = Q(zeta_12), p = (1 + i), p^2 = (2), v_p(e) = v_2(det E)) this script asserts:

  (a) local obstruction: if D = 12 mod 32 and tr E = 0 mod 4 (equivalently v_2(det E) = 0), the
      equations V = conj(E) (2), b z = conj(b) x + (c - a) y, V V^H = E(E + 4) have no solution
      mod 8 (exhaustive over residue classes of E); for tr E = 2 mod 4 (v_2(det E) = 1) they do;
  (b) for t <= TMAX: N(E) = 0 whenever v_2(det E) is 0 or odd (direct count);
  (c) for t <= TMAX and v_2(det E) even >= 2, the good generators per ideal n (as in
      siegel_count_cyclotomic.py) number 4 or 0 when v_2(det E) = 2 and 12 when v_2(det E) >= 4;
      weight 0 occurs only when f/2 has an odd prime factor.

So at 2 the weights carry no character: they are fixed by v_2(det E). The split 4 / 0 comes from odd
primes dividing the conductor f/2 of Z[i][e]. Exact arithmetic; PARI through cypari2.
"""
import os, itertools, math
from collections import Counter
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'siegel_count_cyclotomic.py')).read()
src = src.split("from collections import Counter\nfor FAM, TMAX")[0]
src = src.replace("os.path.dirname(os.path.abspath(__file__))",
                  repr(os.path.dirname(os.path.abspath(__file__))))
src = src.replace("        WEIGHTS[(v2, good-g0)]+=1\n", "        WEIGHTS[(v2, good-g0)]+=1\n        LOG.append(good-g0)\n")
exec(src)
LOG = []; WEIGHTS = Counter()

# (a) residue classes mod 8
Mo = 8
def mul(u, v): return ((u[0]*v[0]-u[1]*v[1]) % Mo, (u[0]*v[1]+u[1]*v[0]) % Mo)
def add(*us): return (sum(u[0] for u in us) % Mo, sum(u[1] for u in us) % Mo)
def cjm(u): return (u[0] % Mo, (-u[1]) % Mo)
G = [(p, q) for p in range(Mo) for q in range(Mo)]
res = Counter()
for a, c in itertools.product(range(Mo), repeat=2):
    if (a - c) % 2: continue
    for b in G:
        if ((a-c)**2 + 4*(b[0]**2 + b[1]**2)) % 32 != 12: continue
        cls = ((a + c) // 2) % 2
        Bc = cjm(b)
        T00 = add(((a*(a+4)) % Mo, 0), mul(b, Bc)); T11 = add(mul(Bc, b), ((c*(c+4)) % Mo, 0))
        T01 = add(mul((a, 0), b), mul(b, (c+4, 0)))
        ok = False
        for x in G:
            if (x[0]-a) % 2 or x[1] % 2: continue
            for y in G:
                if (y[0]-b[0]) % 2 or (y[1]+b[1]) % 2: continue
                if add(mul(x, cjm(x)), mul(y, cjm(y))) != T00: continue
                rhs = add(mul(Bc, x), (((c-a)*y[0]) % Mo, ((c-a)*y[1]) % Mo))
                for z in G:
                    if (z[0]-c) % 2 or z[1] % 2 or mul(b, z) != rhs: continue
                    if add(mul(y, cjm(y)), mul(z, cjm(z))) == T11 and add(mul(x, cjm(y)), mul(y, cjm(z))) == T01:
                        ok = True; break
                if ok: break
            if ok: break
        res[(cls, ok)] += 1
assert res[(0, True)] == 0 and res[(0, False)] > 0 and res[(1, False)] == 0 and res[(1, True)] > 0
print(f"(a) D = 12 mod 32: tr = 0 mod 4 -> no solution mod 8 in all {res[(0, False)]} classes; "
      f"tr = 2 mod 4 -> solutions in all {res[(1, True)]} classes")

# (b), (c)
TMAX = 56
zero = Counter(); W = Counter()
for t in range(2, TMAX + 1):
    for f in range(1, t):
        qd = t*t - 3*f*f
        if qd <= 0 or qd % 4: continue
        d = qd // 4; v2d = (d & -d).bit_length() - 1
        oddpart = (f // 2) >> ((f // 2) & -(f // 2)).bit_length() - 1 if f % 2 == 0 else f
        for a in range(t + 1):
            if a*(t - a) - d <= 0: continue
            for b in BN[a*(t - a) - d]:
                c = t - a
                if v2d == 0 or v2d % 2:
                    assert fast_count(a, b, c, True) == 0, (a, b, c)
                    zero[v2d] += 1; continue
                LOG.clear(); g, _, _ = gens_count(a, b, c)
                for w in LOG:
                    if v2d == 2: assert w in (0, 4) and (w == 4 or oddpart > 1), (a, b, c, w)
                    else: assert w == 12, (a, b, c, w)
                    W[(v2d, w, oddpart > 1)] += 1
print(f"(b) t <= {TMAX}: N(E) = 0 for all E with v_2(det E) = 0 or odd: {dict(sorted(zero.items()))}")
print(f"(c) t <= {TMAX}: (v_2(det E), weight, odd prime | f/2) -> #ideals {dict(sorted(W.items()))}")
