#!/usr/bin/env python3
"""The rational eigenlines of the theta Brandt matrices at a prime level p, one per isogeny class of
elliptic curves of conductor p, as a Lean module `Q{p}Eigen.lean` on top of `Q{p}System.lean`.

    gen_quat_eigen.py <p> [--out DIR] [--search B]

Reads the theta table `sh{p}_i_j` (`Q{p}Theta*.lean`) and the weights `w{p}` (`Q{p}Orders.lean`), and
finds with PARI (`ellinit`, `ellglobalred`, `ellminimalmodel`, `ellap`, `ellisomat`, `ellan`) the
elliptic curves of conductor p among the models with `a1, a3 in {0, 1}`, `a2 in {-1, 0, 1}`,
`|a4| <= B`, `|a6| <= 4B` (default `B = 60`), grouped into isogeny classes by their traces. Where
the corpus holds a curve of conductor p with its newform, its model is used (`CORPUS`). For each class
with traces `a_l(E)`:

  * the smallest set of primes `l <= Sturm's bound` for which the common kernel of the integer
    matrices `N_l = r_ij(2l) - 2 a_l(E) w_j delta_ij` (`ThetaBrandtData.eigN`) is a line `Q psi`;
  * `phi_j = w_j psi_j`, an eigenvector of `B(l) = (r_ij(2l)/(2 w_j))` with eigenvalue `a_l(E)`,
    with `sum psi_j = 0`;
  * a line certificate `sum_k C_k N_k = d (psi_{a0} 1 - psi e_{a0}^T)` (`ThetaBrandt.LineCert`),
    from `matinverseimage`;
  * the eigenvalues `lambda_m` of `phi` for `m <= Sturm's bound`, compared with `ellan` (Eichler's
    theorem, numerically to the bound) and, where the corpus has the newform, with its coefficients.

The Lean module proves, with no hypotheses: the kernel statement (`eigenline{p}_c`), `B(m) phi =
lambda_m phi` for every `m` (`brandt{p}_mulVec_phi{p}_c`), `lambda_l = a_l(E)` at the primes below
the bound from point counts (`lam{p}_c_trace`), the cusp form `form{p}_c` on `Gamma0(p)` with
coefficients `lambda_m` and its theta identity on every row; and, at a corpus level, Eichler's
identity `form{p}_c = f` with the corpus newform and `B(m) phi = a_m(E) phi` for every `m` and
`B(l) phi = a_l(E) phi` for every prime `l` (through the corpus modularity theorem).

Run:  systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \\
          ~/Math/.venv/bin/python -I gen_quat_eigen.py <p>
"""
import itertools
import math
import os
import textwrap
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_brandt_system as gbs  # noqa: E402
import cypari2  # noqa: E402

pari = cypari2.Pari()


def say(*a):
    print(*a, file=sys.stderr, flush=True)


# The corpus curves and newforms of prime conductor (Lean names, fully qualified).
CORPUS = {
    11: dict(kind='eta11', imp='TauTrack.Szpiro.EichlerShimura11 TauTrack.RankinSelberg.SymSquare11',
             curve='TauCeti.WorkedExamples.curve11a2', E='TauTrack.S48.E11Q',
             cusp='TauTrack.eta11Form', coeff='TauTrack.newform11_spec', an=None, bound=None,
             mod='TauTrack.Szpiro.EichlerShimura.modularity_E11Q',
             tr='TauTrack.Szpiro.EichlerShimura.frobeniusTrace_curve11a2_eq_newform11',
             at_p='TauTrack.RankinSelberg.newform11_eleven',
             vals=['TauTrack.newform11_zero', 'TauTrack.newform11_one', 'TauTrack.newform11_two'],
             coe=None, file='Szpiro/EichlerShimura11.lean'),
    17: dict(imp='TauTrack.BSDLadder.Curve17a1', curve='TauTrack.BSDLadder.Level17.curve17a1',
             E='TauTrack.BSDLadder.Level17.E17Q', cusp='TauTrack.BSDLadder.Level17.cusp17',
             coeff='TauTrack.BSDLadder.Level17.qExpansion_cusp17_coeff_eq', bound=42,
             an='TauTrack.BSDLadder.Level17.an', mod='TauTrack.BSDLadder.Level17.modularity17',
             tr='TauTrack.BSDLadder.Level17.traces17', coe=None, file='BSDLadder/Curve17a1.lean'),
    19: dict(imp='TauTrack.BSDLadder.Curve19a1', curve='TauTrack.BSDLadder.Level19.curve19a1',
             E='TauTrack.BSDLadder.Level19.E19Q', cusp='TauTrack.BSDLadder.Level19.cusp19',
             coeff='TauTrack.BSDLadder.Level19.qExpansion_cusp19_coeff_eq', bound=46,
             an='TauTrack.BSDLadder.Level19.an', mod='TauTrack.BSDLadder.Level19.modularity19',
             tr='TauTrack.BSDLadder.Level19.traces19', coe=None, file='BSDLadder/Curve19a1.lean'),
    43: dict(imp='TauTrack.BSDLadder.Traces43Honda', curve='TauTrack.BSDLadder.Curve43.curve43a1',
             E='TauTrack.BSDLadder.Curve43.E43Q', cusp='TauTrack.BSDLadder.Newform43.cusp43',
             coeff='TauTrack.BSDLadder.Newform43.qExpansion_cusp43_coeff_eq', bound=73,
             an='TauTrack.BSDLadder.X0FortyThree.an43',
             mod='TauTrack.BSDLadder.Traces43Honda.modularity_E43Q',
             tr='TauTrack.BSDLadder.Traces43Honda.frobeniusTrace_curve43a1_eq',
             coe='TauTrack.BSDLadder.Newform43.coe_newform43', file='BSDLadder/Traces43Honda.lean'),
    53: dict(imp='TauTrack.BSDLadder.Modularity53', curve='TauTrack.BSDLadder.Level53.curve53a1',
             E='TauTrack.BSDLadder.Level53.E53Q', cusp='TauTrack.BSDLadder.Level53.cusp53',
             coeff='TauTrack.BSDLadder.Level53.qExpansion_cusp53_coeff_eq', bound=90,
             an='TauTrack.BSDLadder.Level53.an53', mod='TauTrack.BSDLadder.Level53.modularity_E53Q',
             tr='TauTrack.BSDLadder.Level53.frobeniusTrace_curve53a1_eq',
             coe='TauTrack.BSDLadder.Level53.coe_newform53', file='BSDLadder/Modularity53.lean'),
    61: dict(imp='TauTrack.BSDLadder.Modularity61', curve='TauTrack.BSDLadder.Level61.curve61a1',
             E='TauTrack.BSDLadder.Level61.E61Q', cusp='TauTrack.BSDLadder.Level61.cusp61',
             coeff='TauTrack.BSDLadder.Level61.qExpansion_cusp61_coeff_eq', bound=103,
             an='TauTrack.BSDLadder.Level61.an61', mod='TauTrack.BSDLadder.Level61.modularity_E61Q',
             tr='TauTrack.BSDLadder.Level61.frobeniusTrace_curve61a1_eq',
             coe='TauTrack.BSDLadder.Level61.coe_newform61', file='BSDLadder/Modularity61.lean'),
    67: dict(imp='TauTrack.Level67.Modularity67', curve='TauTrack.Level67.curve67a1',
             E='TauTrack.Level67.E67Q', cusp='TauTrack.Level67.cusp67',
             coeff='TauTrack.Level67.qExpansion_cusp67_coeff_eq', bound=328,
             an='TauTrack.Level67.an67', mod='TauTrack.Level67.modularity_E67Q',
             tr='TauTrack.Level67.traces67', coe=None, file='Level67/Modularity67.lean'),
    73: dict(imp='TauTrack.Level73.Modularity73', curve='TauTrack.Level73.curve73a1',
             E='TauTrack.Level73.E73Q', cusp='TauTrack.Level73.cusp73',
             coeff='TauTrack.Level73.qExpansion_cusp73_coeff_eq', bound=222,
             an='TauTrack.Level73.an73', mod='TauTrack.Level73.modularity_E73Q',
             tr='TauTrack.Level73.traces73', coe=None, file='Level73/Modularity73.lean'),
    109: dict(imp='TauTrack.Level109.Modularity109', curve='TauTrack.Level109.curve109a1',
              E='TauTrack.Level109.E109Q', cusp='TauTrack.Level109.cusp109',
              coeff='TauTrack.Level109.qExpansion_cusp109_coeff_eq', bound=348,
              an='TauTrack.Level109.an109', mod='TauTrack.Level109.modularity_E109Q',
              tr='TauTrack.Level109.traces109', coe=None, file='Level109/Modularity109.lean'),
}
CORPUS_MODEL = {11: (0, -1, 1, -10, -20), 17: (1, -1, 1, -1, -14), 19: (0, 1, 1, -9, -15), 43: (0, 1, 1, 0, 0),
                53: (1, -1, 1, 0, 0), 61: (1, 0, 0, -2, 1), 67: (0, 1, 1, -12, -21),
                73: (1, -1, 0, 4, -3), 109: (1, -1, 0, -8, -7)}


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def curve_classes(p, B):
    found = {}
    for a1, a2, a3 in itertools.product((0, 1), (-1, 0, 1), (0, 1)):
        for a4 in range(-B, B + 1):
            for a6 in range(-4 * B, 4 * B + 1):
                E = pari.ellinit([a1, a2, a3, a4, a6])
                if len(E) == 0:
                    continue
                D = abs(int(E[11]))
                while D % p == 0:
                    D //= p
                if D != 1 or int(pari.ellglobalred(E)[0]) != p:
                    continue
                M = pari.ellminimalmodel(E)
                found[tuple(int(M[k]) for k in range(5))] = True
    ls = [l for l in range(2, 200) if is_prime(l) and l != p]
    cls = {}
    for key in sorted(found):
        E = pari.ellinit(list(key))
        cls.setdefault(tuple(int(pari.ellap(E, l)) for l in ls), []).append(key)
    out = []
    for ap, keys in cls.items():
        rep = CORPUS_MODEL.get(p) if CORPUS_MODEL.get(p) in keys else keys[0]
        E = pari.ellinit(list(rep))
        out.append(dict(rep=rep, curves=keys, iso=len(pari.ellisomat(E)[0]),
                        rank=int(pari.ellanalyticrank(E)[0]), E=E))
    out.sort(key=lambda c: (c['rep'] != CORPUS_MODEL.get(p), c['rep']))
    return out


def rank(M):
    if not M:
        return 0
    return int(pari.matrank(pari.matrix(len(M), len(M[0]), [x for r in M for x in r])))


def kernel_int(M, n):
    """A primitive integer basis of the kernel of the integer matrix M (rows of length n)."""
    K = pari.matker(pari.matrix(len(M), n, [x for r in M for x in r]))
    vs = []
    for c in range(int(pari.matsize(K)[1])):
        v = [Fr(str(K[r, c])) for r in range(n)]
        d = 1
        for x in v:
            d = math.lcm(d, x.denominator)
        v = [int(x * d) for x in v]
        g = 0
        for x in v:
            g = math.gcd(g, x)
        vs.append([x // g for x in v])
    return vs


def line_cert(Ns, psi, a0, n):
    """Integer C_k and d with sum_k C_k N_k = d (psi_a0 1 - psi e_a0^T)."""
    r = len(Ns)
    stack = [row for N in Ns for row in N]               # (r n) x n
    Mt = [[(psi[a0] if i == j else 0) - (psi[i] if j == a0 else 0) for i in range(n)]
          for j in range(n)]                              # M^T
    At = pari.matrix(n, r * n, [stack[c][rr] for rr in range(n) for c in range(r * n)])
    X = pari.matinverseimage(At, pari.matrix(n, n, [x for row in Mt for x in row]))
    assert int(pari.matsize(X)[1]) == n, 'no line certificate'
    Xt = [[Fr(str(X[a, b])) for b in range(n)] for a in range(r * n)]   # X^T: (r n) x n
    d = 1
    for row in Xt:
        for x in row:
            d = math.lcm(d, x.denominator)
    C = [[[int(Xt[k * n + l][i] * d) for l in range(n)] for i in range(n)] for k in range(r)]
    for i in range(n):
        for j in range(n):
            lhs = sum(C[k][i][l] * Ns[k][l][j] for k in range(r) for l in range(n))
            rhs = d * ((psi[a0] if i == j else 0) - (psi[i] if j == a0 else 0))
            assert lhs == rhs
    return C, d


def vec(xs):
    return '![' + ', '.join(str(x) for x in xs) + ']'


def mat(M):
    return '!![' + '; '.join(', '.join(str(x) for x in r) for r in M) + ']'


def lit(x):
    return f'({x})' if x < 0 else str(x)


def main():
    args = sys.argv[1:]
    p = int(args[0])
    opt = {args[k]: args[k + 1] for k in range(1, len(args) - 1, 2)}
    out = opt.get('--out', os.environ.get('TERNARY_OUT', os.path.join(HERE, 'out')))
    B = int(opt.get('--search', 60))
    os.makedirs(out, exist_ok=True)
    n, w = gbs.read_w(p, f'Q{p}Orders.lean')
    tabs = gbs.read_tables(p, 'Q')
    MTH = 2 * (p + 1) // 12
    T = lambda i, j: tabs[(i, j)] if i <= j else tabs[(j, i)]
    primes = [l for l in range(2, MTH + 1) if is_prime(l) and l != p]
    classes = curve_classes(p, B)
    say(f'level {p}: h = {n}, w = {w}, Sturm {MTH}, primes {primes}, {len(classes)} isogeny classes')
    corpus = CORPUS.get(p)
    data = []
    for c, cl in enumerate(classes):
        E = cl['E']
        ap = {l: int(pari.ellap(E, l)) for l in primes}
        Nl = {l: [[T(i, j)[l] - (2 * ap[l] * w[j] if i == j else 0) for j in range(n)]
                  for i in range(n)] for l in primes}
        ells = None
        for r in range(1, len(primes) + 1):
            for S in itertools.combinations(primes, r):
                if rank([row for l in S for row in Nl[l]]) == n - 1:
                    ells = list(S)
                    break
            if ells:
                break
        assert ells, f'no kernel line for class {cl["rep"]}'
        psi = kernel_int([row for l in ells for row in Nl[l]], n)
        assert len(psi) == 1
        psi = psi[0]
        assert sum(psi) == 0
        a0 = min((j for j in range(n) if psi[j]), key=lambda j: (abs(psi[j]), j))
        if psi[a0] < 0:
            psi = [-x for x in psi]
        an = [0] + [int(x) for x in pari.ellan(E, MTH)]
        for m in range(MTH + 1):
            for i in range(n):
                assert sum(T(i, j)[m] * psi[j] for j in range(n)) == 2 * w[i] * psi[i] * an[m], \
                    (c, m, i)
        if corpus:
            assert tuple(cl['rep']) == CORPUS_MODEL[p] or c > 0
        C, d = line_cert([Nl[l] for l in ells], psi, a0, n)
        Dlt = int(E[11])
        c4 = int(E[9])
        assert c4 % p != 0
        data.append(dict(c=c, rep=cl['rep'], curves=cl['curves'], iso=cl['iso'], rank=cl['rank'],
                         ells=ells, aps=[ap[l] for l in ells], psi=psi, a0=a0, C=C, d=d, an=an,
                         Delta=Dlt, traces={l: ap[l] for l in primes},
                         traces_p=int(pari.ellap(E, p)),
                         corpus=corpus if (corpus and tuple(cl['rep']) == CORPUS_MODEL[p]) else None))
        say(f'  class {c}: {cl["rep"]} (+{len(cl["curves"]) - 1} found, isogeny class of '
            f'{cl["iso"]}, rank {cl["rank"]}); l = {ells}, a_l = {[ap[l] for l in ells]}, '
            f'psi = {psi}, a0 = {a0}, d = {d}')
    write(p, n, w, MTH, primes, data, out)


def write(p, n, w, MTH, primes, data, out):
    H = f'Fin {n}'
    imps = sorted({m for e in data if e['corpus'] for m in e['corpus']['imp'].split()})
    F = [f"""import TauTrack.TernarySplit.Q{p}System
import TauTrack.TernarySplit.BrandtEigenline
import TauTrack.TernarySplit.BrandtCurveTrace
""" + ''.join(f'import {m}\n' for m in imps)]
    lines = []
    for e in data:
        X = f'{p}_{e["c"]}'
        a1, a2, a3, a4, a6 = e['rep']
        eq = weq(e['rep'])
        others = [k for k in e['curves'] if k != tuple(e['rep'])]
        lines.append(textwrap.fill(
            f"* `curve{X}`: `{eq}` (`Δ = {e['Delta']}`, conductor {p}; isogeny class of "
            f"{e['iso']} curve{'s' if e['iso'] > 1 else ''}, analytic rank {e['rank']}, "
            f"PARI). Kernel: `B({'), B('.join(map(str, e['ells']))})` with "
            f"`a = {', '.join(map(str, e['aps']))}`."
            + (f" The corpus model of `{e['corpus']['file']}`." if e['corpus'] else ''),
            width=100, subsequent_indent='  ', break_long_words=False, break_on_hyphens=False))
    F.append(f"""
/-!
# Level {p}: the rational eigenlines of the Brandt matrices and the curves of conductor {p}

Let `B(m) = brandt{p} m` be the Brandt matrices of the {n} ideal classes (`Q{p}Brandt.lean`),
`B(m)_ij = r_ij(2m)/(2w_j)`, and `Θ = thetaData{p}` their theta data (`Q{p}System.lean`). For each
isogeny class of elliptic curves of conductor {p} (found by PARI among small models; the module
records one model per class):

{chr(10).join(lines)}

For each class `c`, with `φ = phi{p}_c` (`φ_j = w_j ψ_j`, `ψ = psi{p}_c`, `Σ ψ_j = 0`):

* `trace{p}_c_ℓ`: **`a_ℓ(E)`** for the primes `ℓ ≤ {MTH}`, by counting points
  (`CurveTrace.frobeniusTrace_map_int`); `Δ_curve{p}_c`, `c₄_curve{p}_c`: `Δ = ±{p}ᵏ`, `{p} ∤ c₄`
  (multiplicative reduction at {p}, good reduction elsewhere).
* `eigenline{p}_c`: **the vectors `v` with `B(ℓ) v = a_ℓ(E) v` (for the listed `ℓ`) are exactly the
  multiples of `φ`** (a line certificate `kerCert{p}_c`, `ThetaBrandt.eq_smul_phiOf_of_lineCert`).
* `brandt{p}_mulVec_phi{p}_c`: **`B(m) φ = λ_m φ` for every `m`** (the Brandt matrices commute:
  `commCheck{p}`, `cyclic{p}`); `lam{p}_c_eq`: `λ_m` for `m ≤ {MTH}`; `lam{p}_c_trace`: **`λ_ℓ = a_ℓ(E)`
  for every prime `ℓ ≤ {MTH}`**.
* `form{p}_c`: the cusp form `φ_{{a₀}}⁻¹ Σ_j (φ_j/2w_j) θ_{{L_{{a₀}}j}}` on `Γ₀({p})`;
  `coeff_form{p}_c`: **its `m`-th coefficient is `λ_m`**; `theta_form{p}_c`: **`Σ_j (φ_j/2w_j) θ_{{L_ij}}
  = φ_i · form{p}_c` for every row `i`**.
""" + ("""* At a level where the corpus has the curve and its newform `f` with modularity:
  `form{p}_c_eq`: **Eichler's identity `form{p}_c = f`** (Sturm's bound); `eichler{p}_c`: the theta
  identity with `f`; `brandt{p}_mulVec_LFunction{p}_c`: **`B(m) φ = a_m(E) φ` for every `m`**
  (`a_m(E)` the Dirichlet coefficients of `L(E, s)`); `brandt{p}_mulVec_trace{p}_c`: **`B(ℓ) φ =
  a_ℓ(E) φ` for every prime `ℓ`**.
""".replace('{p}', str(p)) if any(e['corpus'] for e in data) else '') + f"""
Generated by `scripts/numerics/ternary_split/gen_quat_eigen.py {p}`.

Classical links (recalled): H. Brandt (1943) and M. Eichler, *Über die Darstellbarkeit von
Modulformen durch Thetareihen* (1955): Eichler's theorem that the theta series of a Brandt
eigenvector is the newform; B. Gross, *Heights and the special values of L-series* (1987), §4–§5,
for the eigenvector of an elliptic curve of prime conductor; A. Pizer (1980); J. Sturm (1987).
No novelty is claimed.
-/

open Matrix ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauTrack.TernarySplit.Q{p}

open TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.CurveTrace
""")
    for l in primes:
        if l > 3:
            F.append(f"""
instance factPrime{p}_{l} : Fact (Nat.Prime {l}) := ⟨by norm_num⟩
""")
    for e in data:
        F.append(class_text(p, n, w, MTH, primes, e))
    F.append(f'\nend TauTrack.TernarySplit.Q{p}\n')
    open(os.path.join(out, f'Q{p}Eigen.lean'), 'w').write(''.join(F))
    say('wrote', f'Q{p}Eigen.lean', 'to', out)


def weq(a):
    a1, a2, a3, a4, a6 = a

    def term(c, s):
        if c == 0:
            return ''
        sg = ' + ' if c > 0 else ' − '
        c = abs(c)
        return sg + (s if c == 1 else f'{c}{s}' if s else f'{c}')
    lhs = 'y²' + term(a1, 'xy') + term(a3, 'y')
    rhs = 'x³' + term(a2, 'x²') + term(a4, 'x') + term(a6, '')
    return f'{lhs} = {rhs}'


def class_text(p, n, w, MTH, primes, e):
    X = f'{p}_{e["c"]}'
    H = f'Fin {n}'
    r = len(e['ells'])
    a0 = e['a0']
    cp = e['corpus']
    curve_def = (f"abbrev curve{X} : WeierstrassCurve ℤ := {cp['curve']}\n\n"
                 f"theorem curve{X}_eq : curve{X} = ⟨{', '.join(map(str, e['rep']))}⟩ := rfl\n"
                 if cp else
                 f"abbrev curve{X} : WeierstrassCurve ℤ := ⟨{', '.join(map(str, e['rep']))}⟩\n")
    others = [k for k in e['curves'] if k != tuple(e['rep'])]
    F = [f"""
/-! ## Class {e['c']}: `{weq(e['rep'])}` -/

/-- **The curve** `{weq(e['rep'])}` of conductor {p}{' (the corpus model)' if cp else ''}.""" +
         (f" Other models found in its isogeny class: {', '.join('`[' + ', '.join(map(str, k)) + ']`' for k in others)}." if others else '') +
         f""" -/
{curve_def}
theorem Δ_curve{X} : curve{X}.Δ = {e['Delta']} := by decide

theorem c₄_curve{X} : ¬ ({p} : ℤ) ∣ curve{X}.c₄ := by decide
"""]
    for l in primes:
        F.append(f"""
/-- `a_{l}(E) = {e['traces'][l]}`. -/
theorem trace{X}_{l} :
    (curve{X}.map (Int.castRingHom (ZMod {l}))).frobeniusTrace = {e['traces'][l]} := by
  rw [frobeniusTrace_map_int, Nat.card_eq_fintype_card]
  decide +kernel
""")
    C = e['C']
    F.append(f"""
/-- `ψ = φ/w` for the curve `curve{X}`. -/
def psi{X} : {H} → ℤ := {vec(e['psi'])}

/-- **The eigenvector** `φ_j = w_j ψ_j`. -/
def phi{X} : {H} → ℚ := fun j ↦ (w{p} j : ℚ) * psi{X} j

theorem phiOf{X} : thetaData{p}.phiOf psi{X} = phi{X} := rfl

/-- The primes `ℓ` of the kernel. -/
def ells{X} : Fin {r} → ℕ := {vec(e['ells'])}

/-- `a_ℓ(E)` at those primes. -/
def aps{X} : Fin {r} → ℤ := {vec(e['aps'])}

/-- `r_ij(2ℓ) − 2 a_ℓ w_j δ_ij` from the theta table. -/
def kerN{X} (k : Fin {r}) : Matrix ({H}) ({H}) ℤ :=
  fun i j ↦ ((shAll{p} i j).getD (ells{X} k) 0 : ℤ) - if i = j then 2 * aps{X} k * (w{p} j : ℤ) else 0

/-- The line certificate. -/
def kerC{X} : Fin {r} → Matrix ({H}) ({H}) ℤ :=
  ![{(','+chr(10)+'    ').join(mat(Ck) for Ck in C)}]

theorem kerCert{X} : LineCert kerN{X} kerC{X} {e['d']} psi{X} {a0} := by
  decide +kernel

theorem kerVec{X} : ∀ k i, ∑ j, kerN{X} k i j * psi{X} j = 0 := by
  decide +kernel

theorem sum_psi{X} : ∑ j, psi{X} j = 0 := by decide

theorem psi{X}_ne : psi{X} {a0} ≠ 0 := by decide

theorem ells{X}_le : ∀ k, ells{X} k ≤ {MTH} := by decide

theorem ells{X}_ne : ∀ k, ells{X} k ≠ 0 := by decide

theorem eigN{X} (k : Fin {r}) : thetaData{p}.eigN (ells{X} k) (aps{X} k) = kerN{X} k := by
  ext i j
  show (r2 (latAll{p} i j) (ells{X} k) : ℤ) - (if i = j then 2 * aps{X} k * (w{p} j : ℤ) else 0) = _
  rw [rep_latAll{p} i j (ells{X}_le k)]
  rfl

theorem heig{X} (k : Fin {r}) :
    thetaData{p}.bQ (ells{X} k) *ᵥ thetaData{p}.phiOf psi{X} =
      (aps{X} k : ℚ) • thetaData{p}.phiOf psi{X} :=
  thetaData{p}.bQ_mulVec_phiOf (by rw [eigN{X}]; exact kerVec{X} k)

theorem hline{X} (v : {H} → ℚ) (hv : ∀ k, thetaData{p}.bQ (ells{X} k) *ᵥ v = (aps{X} k : ℚ) • v) :
    ∃ c : ℚ, v = c • thetaData{p}.phiOf psi{X} := by
  have h : LineCert (fun k ↦ thetaData{p}.eigN (ells{X} k) (aps{X} k)) kerC{X} {e['d']} psi{X} {a0} := by
    rw [show (fun k ↦ thetaData{p}.eigN (ells{X} k) (aps{X} k)) = kerN{X} from funext eigN{X}]
    exact kerCert{X}
  exact thetaData{p}.eq_smul_phiOf_of_lineCert (by decide) psi{X}_ne h v hv

theorem hcomm{X} (k : Fin {r}) (m : ℕ) (hm : m ≠ 0) :
    Commute (thetaData{p}.bQ (ells{X} k)) (thetaData{p}.bQ m) :=
  thetaData{p}.commute_bQ_of_cyclic prime_{p} commCheck{p} cyclic{p} (ells{X}_ne k) hm
""")
    # the kernel statement
    conds = [f"brandt{p} {l} *ᵥ v = ((curve{X}.map (Int.castRingHom (ZMod {l}))).frobeniusTrace : ℚ) • v"
             for l in e['ells']]
    stmt = (' ∧\n      '.join(f'({c})' if r > 1 else c for c in conds))
    trs = ', '.join(f'trace{X}_{l}' for l in e['ells'])
    if r == 1:
        fwd = f"""    exact hline{X} v fun k ↦ by
      fin_cases k
      exact hv"""
        bwd = f"""    rw [Matrix.mulVec_smul, ← phiOf{X}, show brandt{p} {e['ells'][0]} = thetaData{p}.bQ (ells{X} 0) from rfl,
      heig{X} 0, smul_comm]
    rfl"""
    else:
        hs = ['hv' + '.2' * k + ('.1' if k < r - 1 else '') for k in range(r)]
        fwd = f"""    exact hline{X} v fun k ↦ by
      fin_cases k
""" + '\n'.join(f'      · exact {h}' for h in hs)
        bwd = '    refine ⟨' + ', '.join('?_' for _ in range(r)) + '⟩\n' + '\n'.join(
            f"""    · rw [Matrix.mulVec_smul, ← phiOf{X}, show brandt{p} {l} = thetaData{p}.bQ (ells{X} {k}) from rfl,
        heig{X} {k}, smul_comm]
      rfl""" for k, l in enumerate(e['ells']))
    lam_list = e['an']
    F.append(f"""
/-- **The eigenline of `curve{X}`**: `ker (B(ℓ) − a_ℓ(E))` for `ℓ ∈ {{{', '.join(map(str, e['ells']))}}}` is `ℚ φ`. -/
theorem eigenline{X} (v : {H} → ℚ) :
    ({stmt}) ↔ ∃ c : ℚ, v = c • phi{X} := by
  rw [{trs}]
  constructor
  · intro hv
{fwd}
  · rintro ⟨c, rfl⟩
{bwd}

/-- The eigenvalues `λ_m = (B(m)φ)_{{{a0}}}/φ_{{{a0}}}`. -/
noncomputable def lam{X} (m : ℕ) : ℚ := thetaData{p}.lam psi{X} {a0} m

/-- **`B(m) φ = λ_m φ` for every `m`.** -/
theorem brandt{p}_mulVec_phi{X} (m : ℕ) : brandt{p} m *ᵥ phi{X} = lam{X} m • phi{X} :=
  thetaData{p}.mulVec_phiOf_eq psi{X}_ne sum_psi{X} heig{X} hline{X} hcomm{X} m

/-- `λ_0, …, λ_{MTH}` (PARI's `ellan` of `curve{X}`, checked against the theta table). -/
def lamList{X} : List ℤ := {('[' + ', '.join(map(str, lam_list)) + ']')}

theorem rowCheck{X} : ∀ m ≤ {MTH},
    ∑ j, ((shAll{p} {a0} j).getD m 0 : ℤ) * psi{X} j = 2 * (w{p} {a0} : ℤ) * psi{X} {a0} * lamList{X}.getD m 0 := by
  decide +kernel

theorem lam{X}_eq (m : ℕ) (hm : m ≤ {MTH}) : lam{X} m = lamList{X}.getD m 0 := by
  refine thetaData{p}.lam_eq_of_sum psi{X}_ne ?_
  have e : ∀ j, (r2 (thetaData{p}.L {a0} j) m : ℤ) = ((shAll{p} {a0} j).getD m 0 : ℤ) := fun j ↦ by
    rw [show thetaData{p}.L {a0} j = latAll{p} {a0} j from rfl, rep_latAll{p} {a0} j hm]
  simp only [e]
  exact rowCheck{X} m hm

/-- **`λ_ℓ = a_ℓ(E)` for every prime `ℓ ≤ {MTH}`.** -/
theorem lam{X}_trace (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hle : ℓ ≤ {MTH}) :
    lam{X} ℓ = (curve{X}.map (Int.castRingHom (ZMod ℓ))).frobeniusTrace := by
  have hp := hℓ.out
  interval_cases ℓ
""")
    for l in range(MTH + 1):
        if l in primes:
            F.append(f"  · rw [lam{X}_eq {l} (by norm_num), trace{X}_{l}]\n    rfl\n")
        else:
            F.append("  · exact absurd hp (by norm_num)\n")
    F.append(f"""
/-- **The cusp form of `curve{X}`** on `Γ₀({p})`: `φ_{a0}⁻¹ Σ_j (φ_j/2w_j) θ_{{L_{a0}j}}`. -/
noncomputable def form{X} : CuspForm ((Gamma0 {p}).map (mapGL ℝ)) 2 :=
  thetaData{p}.eigenForm prime_{p} psi{X} sum_psi{X} {a0}

/-- **The coefficients of `form{X}` are the eigenvalues `λ_m`.** -/
theorem coeff_form{X} (m : ℕ) : (qExpansion 1 form{X}).coeff m = ((lam{X} m : ℚ) : ℂ) :=
  thetaData{p}.coeff_eigenForm prime_{p} psi{X}_ne sum_psi{X} heig{X} hline{X} hcomm{X} m

/-- **The theta identity of the eigenline**: `Σ_j (φ_j/2w_j) θ_{{L_ij}} = φ_i · form{X}`, every row. -/
theorem theta_form{X} (i : {H}) (τ : ℍ) :
    ∑ j, ((phi{X} j : ℂ) / (2 * w{p} j)) * (latAll{p} i j).thetaForm τ = (phi{X} i : ℂ) * form{X} τ :=
  thetaData{p}.theta_eq_smul_eigenForm prime_{p} psi{X}_ne sum_psi{X} heig{X} hline{X} hcomm{X} i τ
""")
    if cp and cp.get('kind') == 'eta11':
        F.append(eta11_text(p, MTH, X, H, a0, cp, e))
    elif cp:
        coe_rw = f"rw [{cp['coe']}] at h2\n  " if cp['coe'] else ''
        F.append(f"""
theorem lamList{X}_corpus : ∀ m ≤ {MTH}, {cp['an']}.getD m 0 = lamList{X}.getD m 0 := by
  decide

/-- **Eichler's identity at level {p}**: `form{X}` is the corpus newform `{cp['cusp'].split('.')[-1]}`. -/
theorem form{X}_eq : form{X} = {cp['cusp']} :=
  thetaData{p}.eigenForm_eq_of_coeff prime_{p} psi{X}_ne sum_psi{X} heig{X} hline{X} hcomm{X} _
    fun m hm ↦ by
      have hm' : m ≤ {MTH} := by simp only [sturmN] at hm; omega
      rw [{cp['coeff']} m (by omega), show thetaData{p}.lam psi{X} {a0} m = lam{X} m from rfl,
        lam{X}_eq m hm', ← lamList{X}_corpus m hm']
      norm_cast

/-- **Eichler's theta identity**: `Σ_j (φ_j/2w_j) θ_{{L_ij}} = φ_i f` on `ℍ`, every row `i`. -/
theorem eichler{X} (i : {H}) (τ : ℍ) :
    ∑ j, ((phi{X} j : ℂ) / (2 * w{p} j)) * (latAll{p} i j).thetaForm τ =
      (phi{X} i : ℂ) * {cp['cusp']} τ := by
  rw [← form{X}_eq]
  exact theta_form{X} i τ

/-- `λ_m = a_m(E)`, the Dirichlet coefficients of `L(E, s)`, for every `m`. -/
theorem lam{X}_LFunction (m : ℕ) : lam{X} m = ({cp['E']}.LFunction m : ℤ) := by
  have h1 := thetaData{p}.lam_eq_coeff prime_{p} psi{X}_ne sum_psi{X} heig{X} hline{X} hcomm{X}
    form{X}_eq m
  have h2 := {cp['mod']} m
  {coe_rw}exact_mod_cast h1.trans h2.symm

/-- **`B(m) φ = a_m(E) φ` for every `m`**: the Brandt matrices act on the eigenline of `curve{X}` by
the coefficients of `L(E, s)`. -/
theorem brandt{p}_mulVec_LFunction{X} (m : ℕ) :
    brandt{p} m *ᵥ phi{X} = (({cp['E']}.LFunction m : ℤ) : ℚ) • phi{X} := by
  rw [brandt{p}_mulVec_phi{X}, lam{X}_LFunction]

/-- **`B(ℓ) φ = a_ℓ(E) φ` for every prime `ℓ`** (`a_ℓ(E) = ℓ + 1 − #E(𝔽_ℓ)`). -/
theorem brandt{p}_mulVec_trace{X} (ℓ : ℕ) [Fact ℓ.Prime] :
    brandt{p} ℓ *ᵥ phi{X} =
      ((curve{X}.map (Int.castRingHom (ZMod ℓ))).frobeniusTrace : ℚ) • phi{X} := by
  have h1 := thetaData{p}.lam_eq_coeff prime_{p} psi{X}_ne sum_psi{X} heig{X} hline{X} hcomm{X}
    form{X}_eq ℓ
  have h2 := {cp['tr']} ℓ
  {coe_rw}have e : lam{X} ℓ = (curve{X}.map (Int.castRingHom (ZMod ℓ))).frobeniusTrace := by
    exact_mod_cast h1.trans h2.symm
  rw [brandt{p}_mulVec_phi{X}, e]
""")
    return ''.join(F)


def eta11_text(p, MTH, X, H, a0, cp, e):
    """Level 11: the corpus newform is `η(z)²η(11z)²` with coefficients `newform11 n`, and
    Eichler-Shimura is stated for `p ≠ 11`; `a_11 = 1` by counting points."""
    vals = ', '.join(cp['vals'])
    pts = p - e['traces_p']
    return f"""
theorem lamList{X}_corpus : ∀ m ≤ {MTH}, (TauTrack.newform11 m : ℤ) = lamList{X}.getD m 0 := by
  intro m hm
  interval_cases m <;> simp [{vals}, lamList{X}]

/-- **Eichler's identity at level {p}**: `form{X}` is the corpus newform `η(z)²η({p}z)²`. -/
theorem form{X}_eq : form{X} = {cp['cusp']} :=
  thetaData{p}.eigenForm_eq_of_coeff prime_{p} psi{X}_ne sum_psi{X} heig{X} hline{X} hcomm{X} _
    fun m hm ↦ by
      have hm' : m ≤ {MTH} := by simp only [sturmN] at hm; omega
      rw [{cp['coeff']} m, show thetaData{p}.lam psi{X} {a0} m = lam{X} m from rfl,
        lam{X}_eq m hm', ← lamList{X}_corpus m hm']
      norm_cast

/-- **Eichler's theta identity**: `Σ_j (φ_j/2w_j) θ_{{L_ij}} = φ_i η(τ)²η({p}τ)²`, every row `i`. -/
theorem eichler{X} (i : {H}) (τ : ℍ) :
    ∑ j, ((phi{X} j : ℂ) / (2 * w{p} j)) * (latAll{p} i j).thetaForm τ =
      (phi{X} i : ℂ) * {cp['cusp']} τ := by
  rw [← form{X}_eq]
  exact theta_form{X} i τ

theorem lam{X}_newform (m : ℕ) : lam{X} m = TauTrack.newform11 m := by
  have h1 := thetaData{p}.lam_eq_coeff prime_{p} psi{X}_ne sum_psi{X} heig{X} hline{X} hcomm{X}
    form{X}_eq m
  rw [{cp['coeff']} m] at h1
  exact_mod_cast h1

/-- `λ_m = a_m(E)`, the Dirichlet coefficients of `L(E, s)`, for every `m`. -/
theorem lam{X}_LFunction (m : ℕ) : lam{X} m = ({cp['E']}.LFunction m : ℤ) := by
  rw [lam{X}_newform, {cp['mod']} m]

/-- **`B(m) φ = a_m(E) φ` for every `m`**: the Brandt matrices act on the eigenline of `curve{X}` by
the coefficients of `L(E, s)`. -/
theorem brandt{p}_mulVec_LFunction{X} (m : ℕ) :
    brandt{p} m *ᵥ phi{X} = (({cp['E']}.LFunction m : ℤ) : ℚ) • phi{X} := by
  rw [brandt{p}_mulVec_phi{X}, lam{X}_LFunction]

/-- `a_{p}(E) = {e['traces_p']}`: split multiplicative reduction, {pts} affine points over `𝔽_{p}`. -/
theorem trace{X}_{p} :
    (curve{X}.map (Int.castRingHom (ZMod {p}))).frobeniusTrace = {e['traces_p']} := by
  rw [frobeniusTrace_map_int, Nat.card_eq_fintype_card]
  decide +kernel

/-- **`B(ℓ) φ = a_ℓ(E) φ` for every prime `ℓ`** (`a_ℓ(E) = ℓ + 1 − #E(𝔽_ℓ)`). -/
theorem brandt{p}_mulVec_trace{X} (ℓ : ℕ) [Fact ℓ.Prime] :
    brandt{p} ℓ *ᵥ phi{X} =
      ((curve{X}.map (Int.castRingHom (ZMod ℓ))).frobeniusTrace : ℚ) • phi{X} := by
  have e : lam{X} ℓ = (curve{X}.map (Int.castRingHom (ZMod ℓ))).frobeniusTrace := by
    rw [lam{X}_newform]
    by_cases h : ℓ = {p}
    · subst h
      rw [trace{X}_{p}, {cp['at_p']}]
    · rw [{cp['tr']} ℓ h]
  rw [brandt{p}_mulVec_phi{X}, e]
"""


if __name__ == '__main__':
    main()
