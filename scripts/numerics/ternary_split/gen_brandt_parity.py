#!/usr/bin/env python3
"""The theta-series Brandt system at a prime level N = 1 (mod 12) from the corpus lattices.

    gen_brandt_parity.py <N> [--m0 M0]

For N = 1 (mod 12) every unit group O_j^x is {+-1} (w_j = 1, h = (N - 1)/12), so the integrality
`2 | r_ij(2m)` (m != 0) is the parity of the shells (x -> -x, `GrossZagier.even_representationNumber`)
and no quaternion orders are needed. The lattices are `PrimeLevelDuality.Level<N>.g i j`
(`tau-track/TauTrack/GrossZagier/PrimeLevelDuality/Level<N>.lean`, the Gram matrices of
I_i^-1 I_j); the theta series to Sturm's bound are certified by one packed histogram per lattice
(`Kronecker.agree_thetaZ_of_boxPow`). Checks in exact arithmetic (rows, commutation of B(m0) with
Theta to Sturm's bound, a cyclic basis vector of B(m0) with a Krylov certificate modulo a prime)
and writes `Brandt<N>System.lean` into $TERNARY_OUT (default `out/` next to this script), from
`brandt_parity_template.lean`. Run with `~/Math/.venv/bin/python -I` under a 4G memory cap.
"""

import itertools
import math
import os
import re
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from gen_brandt_system import det_mod, inv_mod, is_prime, say, sigmaN, vec  # noqa: E402

REPO = os.path.normpath(os.path.join(HERE, '..', '..', '..'))
SRC = os.path.join(REPO, 'tau-track', 'TauTrack', 'GrossZagier', 'PrimeLevelDuality')
OUT = os.environ.get('TERNARY_OUT', os.path.join(HERE, 'out'))


def main():
    args = sys.argv[1:]
    N = int(args[0])
    opt = {args[i]: args[i + 1] for i in range(1, len(args), 2)}
    m0 = int(opt.get('--m0', 2))
    assert is_prime(N) and N % 12 == 1, 'the parity route needs a prime N = 1 (mod 12)'
    src = open(os.path.join(SRC, f'Level{N}.lean')).read()
    G, A = {}, {}
    pat = rf'def g_(\d+)_(\d+) : EvenQuatGram {N} where\n  G := !!\[([^\]]*)\]\n  A := !!\[([^\]]*)\]'
    for m in re.finditer(pat, src):
        key = (int(m.group(1)), int(m.group(2)))
        G[key] = [[int(x) for x in r.split(',')] for r in m.group(3).split(';')]
        A[key] = [[int(x) for x in r.split(',')] for r in m.group(4).split(';')]
    h = (N - 1) // 12
    assert len(G) == h * h, (len(G), h)
    bound = 2 * (N + 1) // 12 + 1
    M = bound - 1
    say(f'level {N}: h = {h}, w_j = 1, Sturm bound {bound}')

    # theta tables by enumeration of the box of agree_thetaZ_of_boxPow
    def qf(g, x):
        return sum(x[a] * g[a][b] * x[b] for a in range(4) for b in range(4))

    def bnd(a):
        b = 0
        while not 2 * M * a < N * (b + 1) ** 2:
            b += 1
        return b
    tab, box = {}, {}
    for i in range(h):
        for j in range(i, h):
            g = G[(i, j)]
            bs = [bnd(A[(i, j)][k][k]) for k in range(4)]
            cnt = [0] * (M + 1)
            for x in itertools.product(*[range(-b, b + 1) for b in bs]):
                q = qf(g, x)
                if q <= 2 * M:
                    cnt[q // 2] += 1
            tab[(i, j)], box[(i, j)] = cnt, bs
    T = lambda i, j: tab[(i, j)] if i <= j else tab[(j, i)]
    B = 2 ** max(12, max((math.prod(2 * b + 1 for b in bs)).bit_length() for bs in box.values()))
    assert all(x < B for t in tab.values() for x in t)

    # rows, integrality, commutation
    for m in range(1, bound):
        for i in range(h):
            assert all(T(i, j)[m] % 2 == 0 for j in range(h))
            assert sum(T(i, j)[m] for j in range(h)) == 2 * sigmaN(N, m), (i, m)
    rowRhs = [(N - 1) // 12] + [2 * sigmaN(N, m) for m in range(1, bound)]
    Bm = [[T(i, k)[m0] // 2 for k in range(h)] for i in range(h)]
    for m in range(bound):
        for i in range(h):
            for j in range(h):
                assert sum(Bm[i][k] * T(k, j)[m] for k in range(h)) == \
                    sum(Bm[j][k] * T(k, i)[m] for k in range(h))
    say(f'B({m0}) =', Bm)

    # the cyclic vector
    def krylov(v):
        cols, x = [], [int(t == v) for t in range(h)]
        for _ in range(h):
            cols.append(x)
            x = [sum(Bm[i][l] * x[l] for l in range(h)) for i in range(h)]
        return [[cols[k][i] for k in range(h)] for i in range(h)]
    found = next(((v, p, K) for v in range(h) for K in [krylov(v)]
                  for p in [q for q in range(3, 1000) if is_prime(q)] if det_mod(K, p)), None)
    assert found, 'no cyclic basis vector'
    v, p, K = found
    C = inv_mod(K, p)
    say(f'cyclic vector e_{v}, certificate modulo {p}')

    t = str(N)
    H = f'Fin {h}'
    tables = []
    for i in range(h):
        for j in range(i, h):
            g, bs = G[(i, j)], box[(i, j)]
            co = lambda x: str(x) if x >= 0 else f'({x})'
            terms = [f'{co(g[a][a])} * {"abcd"[a]} * {"abcd"[a]}' for a in range(4)] + \
                [f'{co(g[a][b] + g[b][a])} * {"abcd"[a]} * {"abcd"[b]}'
                 for a in range(4) for b in range(a + 1, 4)]
            bb = ' '.join(map(str, bs))
            tables.append(f'''
/-- The quadratic form of `g {i} {j}`. -/
def q{t}_{i}_{j} (a b c d : ℤ) : ℤ :=
  {" + ".join(terms)}

theorem qf_q{t}_{i}_{j} (a b c d : ℤ) : qf g_{i}_{j}.G a b c d = q{t}_{i}_{j} a b c d := by
  simp [qf, q{t}_{i}_{j}, g_{i}_{j}]

/-- `r(2m)`, `m ≤ {M}`, for `g {i} {j}`. -/
def sh{t}_{i}_{j} : List ℕ := [{", ".join(map(str, tab[(i, j)]))}]

theorem hist{t}_{i}_{j} : boxPow {B} {M} q{t}_{i}_{j} {bb} = pack {B} sh{t}_{i}_{j} := by
  decide +kernel

theorem agree{t}_{i}_{j} : AgreeTo {M} (thetaZ g_{i}_{j}) (zN sh{t}_{i}_{j}) :=
  agree_thetaZ_of_boxPow (by norm_num) g_{i}_{j} q{t}_{i}_{j} qf_q{t}_{i}_{j} {bb} sh{t}_{i}_{j}
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist{t}_{i}_{j}
''')
    shUp = '![' + ',\n    '.join(
        '![' + ', '.join(f'sh{t}_{i}_{j}' if i <= j else '[]' for j in range(h)) + ']'
        for i in range(h)) + ']'
    cases = ''.join(f'  · exact agree{t}_{i}_{j}\n' if i <= j else '  · exact absurd h (by decide)\n'
                    for i in range(h) for j in range(h))
    sparse_rows = ['[' + ', '.join(f'({k}, {Bm[i][k]})' for k in range(h) if Bm[i][k]) + ']'
                   for i in range(h)]
    mat = '!![' + '; '.join(', '.join(str(x) for x in r) for r in Bm) + ']'
    mass = Fraction(N - 1, 12)
    tmpl = open(os.path.join(HERE, 'brandt_parity_template.lean')).read()
    for k, val in (('t', t), ('h', str(h)), ('hm1', str(h - 1)), ('m0', str(m0)), ('v', str(v)),
                   ('p', str(p)), ('M', str(M)),
                   ('gnames', ' '.join(f'g_{i}_{j}' for i in range(h) for j in range(i, h))), ('bound', str(bound)), ('tables', ''.join(tables)),
                   ('shUp', shUp), ('cases', cases), ('b2sp', '![' + ', '.join(sparse_rows) + ']'),
                   ('rowWt', '[' + ', '.join(f'({j}, 1)' for j in range(h)) + ']'),
                   ('rowRhs', '[' + ', '.join(map(str, rowRhs)) + ']'), ('eis0', str(rowRhs[0])),
                   ('kry', '![' + ', '.join(vec(r) for r in K) + ']'),
                   ('kryC', '![' + ', '.join(vec(r) for r in C) + ']'), ('mat', mat),
                   ('mass', str(mass) if mass.denominator == 1 else f'{mass.numerator} / {mass.denominator}'),
                   ('hdr', f'Generated by `scripts/numerics/ternary_split/gen_brandt_parity.py {N}`.')):
        tmpl = tmpl.replace(f'@{k}@', val)
    assert not re.search(r'@[a-zA-Z0-9]+@', tmpl), 'unfilled placeholder'
    os.makedirs(OUT, exist_ok=True)
    open(os.path.join(OUT, f'Brandt{t}System.lean'), 'w').write(tmpl)
    say('wrote', f'Brandt{t}System.lean', 'to', OUT)


if __name__ == '__main__':
    main()
