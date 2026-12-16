#!/usr/bin/env python3
"""The finite checks of the theta-series Brandt system at a prime level (`BrandtTheta.lean`).

    gen_brandt_system.py <N> [--m0 M0] [--v INDEX] [--p PRIME] [--scheme level|q]

Reads the theta table `sh{N}_i_j` (representation numbers `r_ij(2m)`, `m` below Sturm's bound,
`i <= j`) from `tau-track/TauTrack/TernarySplit/Brandt{N}Theta*.lean` and the weights `w{N}` from
`tau-track/TauTrack/TernarySplit/*.lean`, checks in exact arithmetic

  * integrality: `2 w_j | r_ij(2m)` for `0 < m < bound`;
  * the rows: `sum_j r_ij(2m) / (2 w_j) = sigma_1(m)` for `0 < m < bound`, and the mass
    `sum_j 1/(2 w_j) = (N - 1)/24`;
  * the commutation: `B(m0) R(m)` is symmetric for `m < bound` (`R(m)_ij = r_ij(2m)`);
  * the cyclic vector: the Krylov matrix `[v, B(m0) v, ..., B(m0)^(h-1) v]` has a left inverse
    modulo a prime `p` (cypari2 gives the characteristic polynomial of `B(m0)` for the log),

and writes, into $TERNARY_OUT (default `out/` next to this script):

  * `Brandt{N}SystemData.lean`: the sparse rows of `B(m0)`, the row weights, the Eisenstein
    coefficients, the Krylov matrix and its certificate, with their kernel checks;
  * `Brandt{N}SystemCommA.lean`, `Brandt{N}SystemCommB.lean`: `B(m0) Theta = Theta B(m0)` as list
    identities, one declaration per row (B imports A, so Lake builds them one after the other);
  * `Brandt{N}System.lean`: `brandtTheta{N} : BrandtSystem (Fin h) N` from
    `ThetaBrandt.ThetaBrandtData.toBrandtSystem`.

The assembly uses the level-`N` names of `gen_quat389.py` (`latAll{N}`, `qglueAll{N}`, `order{N}`,
`card_units_order{N}`, `rep_latAll{N}`, `shAll{N}`, `w{N}`, `brandt{N}`), so a new prime level whose
orders and theta tables follow them is one run of this script. Run with
`~/Math/.venv/bin/python -I` under a 4G memory cap.

`--scheme q` is for the modules of `gen_quat.py N` (namespace `TauTrack.TernarySplit.Q{N}`): it reads
`Q{N}Theta*.lean` and `w{N}` from `Q{N}Orders.lean`, writes `Q{N}SystemData.lean`,
`Q{N}SystemCommA.lean`, `Q{N}SystemCommB.lean` and `Q{N}System.lean` (from
`brandt_system_q_template.lean`), on top of `Q{N}Brandt.lean`. The default `--scheme level` is the
`Brandt{N}*` layout above, unchanged.
"""

import glob
import math
import os
import re
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.normpath(os.path.join(HERE, '..', '..', '..'))
LEAN = os.path.join(REPO, 'tau-track', 'TauTrack', 'TernarySplit')
OUT = os.environ.get('TERNARY_OUT', os.path.join(HERE, 'out'))


def say(*a):
    print(*a, file=sys.stderr, flush=True)


def sigma(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


def sigmaN(N, n):
    return sigma(n) - (N * sigma(n // N) if n % N == 0 else 0)


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def read_tables(N, pre='Brandt'):
    tabs = {}
    for f in sorted(glob.glob(os.path.join(LEAN, f'{pre}{N}Theta*.lean'))):
        for m in re.finditer(rf'def sh{N}_(\d+)_(\d+) : List ℕ := \[([0-9, ]*)\]', open(f).read()):
            tabs[(int(m.group(1)), int(m.group(2)))] = [int(x) for x in m.group(3).split(',')]
    return tabs


def read_w(N, pat='*.lean'):
    for f in sorted(glob.glob(os.path.join(LEAN, pat))):
        m = re.search(rf'def w{N} : Fin (\d+) → ℕ := !\[([0-9, ]*)\]', open(f).read())
        if m:
            return int(m.group(1)), [int(x) for x in m.group(2).split(',')]
    raise SystemExit(f'w{N} not found')


def det_mod(M, p):
    """Determinant of an integer matrix modulo p (Gaussian elimination)."""
    n = len(M)
    A = [[x % p for x in r] for r in M]
    d = 1
    for c in range(n):
        r = next((r for r in range(c, n) if A[r][c]), None)
        if r is None:
            return 0
        if r != c:
            A[c], A[r] = A[r], A[c]
            d = -d
        d = d * A[c][c] % p
        inv = pow(A[c][c], -1, p)
        for r in range(c + 1, n):
            f = A[r][c] * inv % p
            if f:
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[c])]
    return d % p


def inv_mod(M, p):
    """Inverse of an integer matrix modulo p, entries in [0, p)."""
    n = len(M)
    A = [[x % p for x in r] + [int(i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        r = next(r for r in range(c, n) if A[r][c])
        A[c], A[r] = A[r], A[c]
        inv = pow(A[c][c], -1, p)
        A[c] = [x * inv % p for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]


def vec(xs):
    return '![' + ', '.join(str(x) for x in xs) + ']'


def main():
    args = sys.argv[1:]
    N = int(args[0])
    opt = {args[i]: args[i + 1] for i in range(1, len(args), 2)}
    m0 = int(opt.get('--m0', 2))
    scheme = opt.get('--scheme', 'level')
    assert scheme in ('level', 'q'), scheme
    q = scheme == 'q'
    pre = 'Q' if q else 'Brandt'
    os.makedirs(OUT, exist_ok=True)
    h, w = read_w(N, f'Q{N}Orders.lean') if q else read_w(N)
    tabs = read_tables(N, pre)
    assert len(tabs) == h * (h + 1) // 2, (len(tabs), h)
    bound = 2 * (N + 1) // 12 + 1
    T = lambda i, j: tabs[(i, j)] if i <= j else tabs[(j, i)]
    assert all(len(T(i, j)) >= bound for i in range(h) for j in range(h))
    say(f'level {N}: h = {h}, w = {w}, Sturm bound {bound}')

    # integrality and rows
    for m in range(1, bound):
        for i in range(h):
            assert all(T(i, j)[m] % (2 * w[j]) == 0 for j in range(h)), (i, m)
            assert sum(Fraction(T(i, j)[m], 2 * w[j]) for j in range(h)) == sigmaN(N, m), (i, m)
    assert sum(Fraction(1, 2 * w[j]) for j in range(h)) == Fraction(N - 1, 24)
    c = 1
    for x in w:
        c = c * x // math.gcd(c, x)
    rowWt = [c // w[j] for j in range(h)]
    rowRhs = [c * (N - 1) // 12] + [2 * c * sigmaN(N, m) for m in range(1, bound)]
    for i in range(h):
        assert [sum(rowWt[j] * T(i, j)[m] for j in range(h)) for m in range(bound)] == rowRhs
    say('rows: Eisenstein to the bound; weights', c, '/ w_j')

    # B(m0) and the commutation
    A = [[T(i, k)[m0] // (2 * w[k]) for k in range(h)] for i in range(h)]
    deg = sigmaN(N, m0)
    assert all(sum(r) == deg for r in A)
    for m in range(bound):
        for i in range(h):
            for j in range(i + 1, h):
                assert sum(A[i][k] * T(k, j)[m] for k in range(h)) == \
                    sum(A[j][k] * T(k, i)[m] for k in range(h)), (m, i, j)
    say(f'commutation of B({m0}) with Theta to the bound; nonzero entries per row',
        sorted({sum(1 for x in r if x) for r in A}))
    try:
        import cypari2
        pari = cypari2.Pari()
        cp = pari.charpoly(pari.matrix(h, h, [A[i][k] for i in range(h) for k in range(h)]))
        say('charpoly factors (degree, multiplicity):',
            [(int(pari.poldegree(f)), int(e)) for f, e in zip(*pari.factor(cp))])
    except ImportError:
        say('cypari2 not available; charpoly not factored')

    # the cyclic vector and the certificate
    def krylov(v):
        cols, x = [], [int(t == v) for t in range(h)]
        for _ in range(h):
            cols.append(x)
            x = [sum(A[i][l] * x[l] for l in range(h)) for i in range(h)]
        return [[cols[k][i] for k in range(h)] for i in range(h)]
    vs = [int(opt['--v'])] if '--v' in opt else range(h)
    ps = [int(opt['--p'])] if '--p' in opt else [q for q in range(3, 1000) if is_prime(q)]
    found = None
    for v in vs:
        K = krylov(v)
        for p in ps:
            if det_mod(K, p):
                found = (v, p, K)
                break
        if found:
            break
    assert found, 'no cyclic basis vector'
    v, p, K = found
    C = inv_mod(K, p)
    for a in range(h):
        for j in range(h):
            assert (sum(C[a][l] * K[l][j] for l in range(h)) - int(a == j)) % p == 0
    say(f'cyclic vector e_{v}, certificate modulo {p}; Krylov entries < 10^{len(str(max(map(max, K))))}')

    t = str(N)
    H = f'Fin {h}'
    sparse_rows = ['[' + ', '.join(f'({k}, {A[i][k]})' for k in range(h) if A[i][k]) + ']'
                   for i in range(h)]
    hdr = f'Generated by `scripts/numerics/ternary_split/gen_brandt_system.py {N}' + \
        (' --scheme q`.' if q else '`.')
    ns = f'Q{t}' if q else f'Level{t}'
    dimp = f'Q{t}Brandt' if q else f'Brandt{t}'
    gopen = '' if q else f'TauTrack.TernarySplit.Gross{t} '

    # Data module
    F = [f'''import TauTrack.TernarySplit.{dimp}
import TauTrack.TernarySplit.BrandtTables

/-!
# Level {t}: the finite data of the Brandt system

* `b2sp{t}`: the sparse rows of `B({m0})`; `b2Check{t}`: `r_ik({2 * m0}) = 2 w_k B({m0})_ik` (the table).
* `rowWt{t} = ({c}/w_j)_j`, `rowRhs{t}`; `rowList{t}`: **`Σ_j ({c}/w_j) r_ij(2m)` is `{c * (N - 1) // 12}` at
  `m = 0` and `{2 * c} σ₁(m)` for `0 < m < {bound}`**, for every row `i` (`sigmaCheck{t}`).
* `kry{t}`: the Krylov matrix `(B({m0})^k e_{v})_i`, `k < {h}` (`kry0_{t}`, `krySucc{t}`), and `kryC{t}`
  with **`kryC{t} · kry{t} ≡ 1 (mod {p})`** (`kryCert{t}_a`, one row each).

{hdr}
-/

open Matrix
open scoped ArithmeticFunction.sigma

namespace TauTrack.TernarySplit.{ns}

open {gopen}TauTrack.TernarySplit.BrandtTables

/-- The sparse rows of `B({m0})`: the pairs `(k, B({m0})_ik)` with `B({m0})_ik ≠ 0`. -/
def b2sp{t} : {H} → List ({H} × ℕ) :=
  ![{(",\n    ").join(sparse_rows)}]

''']

    def split(name, binder, stmt, n, doc, arg='i'):
        """One kernel check per row, `name_r`, and `name` over all rows by `fin_cases`."""
        for r in range(n):
            F.append(f'''
theorem {name}_{r} : {stmt(str(r))} := by
  decide +kernel
''')
        F.append(f'''
set_option maxRecDepth 20000 in
/-- {doc} -/
theorem {name} ({arg} : {binder}) : {stmt(arg)} := by
  fin_cases {arg}
''')
        F.append(''.join(f'  · exact {name}_{r}\n' for r in range(n)))

    split(f'b2Check{t}', H,
          lambda i: f'∀ k : {H}, (shAll{t} {i} k).getD {m0} 0 = 2 * w{t} k * sparse (b2sp{t} {i}) k',
          h, f'**The table gives `B({m0})`**: `r_ik({2 * m0}) = 2 w_k B({m0})_ik`.')
    F.append(f'''
/-- The row weights `{c}/w_j`. -/
def rowWt{t} : List ({H} × ℕ) :=
  [{", ".join(f"({j}, {rowWt[j]})" for j in range(h))}]

theorem rowWtCheck{t} : ∀ j : {H}, sparse rowWt{t} j * w{t} j = {c} := by
  decide +kernel

/-- `{c * (N - 1) // 12}, {2 * c} σ₁(1), …, {2 * c} σ₁({bound - 1})`. -/
def rowRhs{t} : List ℕ :=
  [{", ".join(str(x) for x in rowRhs)}]

theorem sigmaCheck{t} : ∀ m < {bound}, rowRhs{t}.getD m 0 = if m = 0 then {c * (N - 1) // 12} else {2 * c} * σ 1 m := by
  decide +kernel
''')
    split(f'rowList{t}', H, lambda i: f'combL rowWt{t} (fun j ↦ shAll{t} {i} j) = rowRhs{t}', h,
          '**Every row of `Θ` is the Eisenstein series to Sturm\'s bound.**')
    F.append(f'''
/-- The Krylov matrix `kry{t} i k = (B({m0})^k e_{v})_i`. -/
def kry{t} : Matrix ({H}) ({H}) ℤ :=
  ![{(",\n    ").join(vec(K[i]) for i in range(h))}]

theorem kry0_{t} : ∀ i : {H}, kry{t} i 0 = if i = {v} then 1 else 0 := by
  decide +kernel
''')
    split(f'krySucc{t}', f'Fin {h - 1}',
          lambda k: (f'∀ i : {H}, kry{t} i (Fin.succ ({k} : Fin {h - 1})) = ((b2sp{t} i).map fun q ↦ '
                     f'(q.2 : ℤ) * kry{t} q.1 (Fin.castSucc ({k} : Fin {h - 1}))).sum'),
          h - 1, f'Column `k + 1` of `kry{t}` is `B({m0})` times column `k`.', arg='k')
    for a in range(h):
        F.append(f'''
/-- Row `{a}` of the certificate. -/
def kryC{t}_{a} : {H} → ℤ :=
  {vec(C[a])}

theorem kryCert{t}_{a} : ∀ j : {H},
    (∑ l : {H}, kryC{t}_{a} l * kry{t} l j - if ({a} : {H}) = j then 1 else 0) % {p} = 0 := by
  decide +kernel
''')
    F.append(f'''
/-- The certificate: `kryC{t} · kry{t} ≡ 1 (mod {p})`. -/
def kryC{t} : {H} → {H} → ℤ :=
  ![{", ".join(f"kryC{t}_{a}" for a in range(h))}]

set_option maxRecDepth 20000 in
theorem kryCert{t} (a j : {H}) :
    (∑ l : {H}, kryC{t} a l * kry{t} l j - if a = j then 1 else 0) % {p} = 0 := by
  fin_cases a
''')
    F.append(''.join(f'  · exact kryCert{t}_{a} j\n' for a in range(h)))
    F.append(f'\nend TauTrack.TernarySplit.{ns}\n')
    open(os.path.join(OUT, f'{pre}{t}SystemData.lean'), 'w').write(''.join(F))

    # Commutation modules
    half = (h + 1) // 2
    for part, rows, imp in (('A', range(half), f'{pre}{t}SystemData'),
                            ('B', range(half, h), f'{pre}{t}SystemCommA')):
        G = [f'''import TauTrack.TernarySplit.{imp}

/-!
# Level {t}: `B({m0}) Θ = Θ B({m0})` to Sturm's bound, rows {rows[0]}–{rows[-1]}

`commRow{t}_i`: for every `j`, `Σ_k B({m0})_ik r_kj(2m) = Σ_k B({m0})_jk r_ki(2m)` for `m < {bound}`, as one
identity of coefficient lists (`BrandtTables.combL`).

{hdr}
-/

namespace TauTrack.TernarySplit.{ns}

open TauTrack.TernarySplit.BrandtTables
''']
        for i in rows:
            G.append(f'''
theorem commRow{t}_{i} : ∀ j : {H},
    combL (b2sp{t} {i}) (fun k ↦ shAll{t} k j) = combL (b2sp{t} j) (fun k ↦ shAll{t} k {i}) := by
  decide +kernel
''')
        if part == 'B':
            G.append(f'''
set_option maxRecDepth 20000 in
/-- **`B({m0}) Θ = Θ B({m0})` to Sturm's bound**, every entry. -/
theorem commAll{t} (i j : {H}) :
    combL (b2sp{t} i) (fun k ↦ shAll{t} k j) = combL (b2sp{t} j) (fun k ↦ shAll{t} k i) := by
  fin_cases i
''')
            G.append(''.join(f'  · exact commRow{t}_{i} j\n' for i in range(h)))
        G.append(f'\nend TauTrack.TernarySplit.{ns}\n')
        open(os.path.join(OUT, f'{pre}{t}SystemComm{part}.lean'), 'w').write(''.join(G))

    # Assembly
    tmpl = open(os.path.join(HERE, 'brandt_system_q_template.lean' if q else
                             'brandt_system_template.lean')).read()
    mass = Fraction(N - 1, 12)
    for k, val in (('t', t), ('h', str(h)), ('m0', str(m0)), ('v', str(v)), ('p', str(p)),
                   ('c', str(c)), ('bound', str(bound)), ('bound1', str(bound - 1)),
                   ('hm1', str(h - 1)), ('mass', f'{mass.numerator} / {mass.denominator}'),
                   ('eis0', str(c * (N - 1) // 12)), ('c2', str(2 * c)), ('hdr', hdr)):
        tmpl = tmpl.replace(f'@{k}@', val)
    assert '@' not in tmpl.replace('@[', ''), 'unfilled placeholder'
    open(os.path.join(OUT, f'{pre}{t}System.lean'), 'w').write(tmpl)
    say('wrote', ', '.join(f'{pre}{t}System{s}.lean' for s in ('Data', 'CommA', 'CommB', '')),
        'to', OUT)


if __name__ == '__main__':
    main()
