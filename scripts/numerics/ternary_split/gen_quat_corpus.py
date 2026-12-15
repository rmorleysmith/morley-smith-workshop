#!/usr/bin/env python3
"""Match the quaternary lattices of the corpus at a prime level p with the generated lattices
`I_i^-1 I_j` (`latAll{p} i j`, `Q{p}Brandt.lean`), as a Lean module `Q{p}Corpus.lean`.

    gen_quat_corpus.py <p> [--out DIR]

The corpus theta modules (`CORPUS_THETA`) certify theta tables `AgreeTo B (thetaZ g) (zN sh)` for
their lattices `g : EvenQuatGram p`. For each `g` this script computes its theta series with PARI
(`qfrep`) to Sturm's bound `2(p + 1)/12`, finds the pairs `i <= j` whose table `shAll{p} i j` is the
same, and checks with `qfisom` which of them are isometric to `g` (reported in the docstring, not
used in Lean). The Lean module proves, for the first isometric pair (else the first matching pair),

    rep_corpus{p}_k (m) : g.lattice.representationNumber (2 m) =
      (latAll{p} i j).lattice.representationNumber (2 m)

for every `m`, from the two tables and Sturm's bound (`ThetaCompare.representationNumber_eq_of_tables`).

Run:  systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \\
          ~/Math/.venv/bin/python -I gen_quat_corpus.py <p>
"""
import os
import re
import sys
import textwrap

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_brandt_system as gbs  # noqa: E402
import cypari2  # noqa: E402

pari = cypari2.Pari()
REPO = os.path.normpath(os.path.join(HERE, '..', '..', '..'))
TT = os.path.join(REPO, 'tau-track', 'TauTrack')

# Corpus theta modules at prime levels (paths under tau-track/TauTrack).
CORPUS_THETA = {
    17: 'BSDLadder/Theta17.lean',
    19: 'BSDLadder/Theta19.lean',
    43: 'BSDLadder/Theta43.lean',
    53: 'BSDLadder/Theta53.lean',
    61: 'BSDLadder/Theta61.lean',
    67: 'Level67/Theta67.lean',
    73: 'Level73/Theta73.lean',
    109: 'Level109/Theta109.lean',
}


def say(*a):
    print(*a, file=sys.stderr, flush=True)


def namespace_of(text):
    return re.search(r'^namespace (\S+)', text, re.M).group(1)


def module_of(rel):
    return 'TauTrack.' + rel[:-len('.lean')].replace('/', '.')


def gram_defs(text, p):
    out = {}
    for m in re.finditer(rf'def (\w+) : EvenQuatGram {p} where\n  G := !!\[([^\]]*)\]', text):
        out[m.group(1)] = [[int(x) for x in r.split(',')] for r in m.group(2).split(';')]
    return out


def find_gram(name, theta_text, p):
    """The Gram matrix and fully qualified name of the corpus lattice `name`."""
    defs = gram_defs(theta_text, p)
    if name in defs:
        return defs[name], f'{namespace_of(theta_text)}.{name}', None
    for imp in re.findall(r'^import (TauTrack\.\S+)', theta_text, re.M):
        path = os.path.join(TT, *imp.split('.')[1:]) + '.lean'
        text = open(path).read()
        defs = gram_defs(text, p)
        if name in defs:
            return defs[name], f'{namespace_of(text)}.{name}', imp
    raise SystemExit(f'{name} not found in the imports')


def pmat(G):
    return pari.matrix(4, 4, [x for r in G for x in r])


def theta(G, B):
    v = pari.qfrep(pmat(G), B, 1)
    return [1] + [2 * int(v[k]) for k in range(B)]


def main():
    args = sys.argv[1:]
    p = int(args[0])
    opt = {args[k]: args[k + 1] for k in range(1, len(args) - 1, 2)}
    out = opt.get('--out', os.environ.get('TERNARY_OUT', os.path.join(HERE, 'out')))
    os.makedirs(out, exist_ok=True)
    rel = CORPUS_THETA[p]
    text = open(os.path.join(TT, rel)).read()
    ns = namespace_of(text)
    MTH = 2 * (p + 1) // 12
    tabs = {ij: sh[:MTH + 1] for ij, sh in gbs.read_tables(p, 'Q').items()}
    ours = {}
    for f in sorted(os.listdir(gbs.LEAN)):
        if re.fullmatch(rf'Q{p}Pair\d+\.lean', f):
            for m in re.finditer(rf'def L{p}_(\d+)_(\d+) : EvenQuatGram {p} where\n  G := !!\[([^\]]*)\]',
                                 open(os.path.join(gbs.LEAN, f)).read()):
                ours[(int(m.group(1)), int(m.group(2)))] = [[int(x) for x in r.split(',')]
                                                            for r in m.group(3).split(';')]
    assert set(ours) == set(tabs)
    rows = []
    for m in re.finditer(r'theorem (\w+) : AgreeTo (\d+) \(thetaZ (\w+)\) \(zN (\w+)\)', text):
        agree, bound, g, sh = m.group(1), int(m.group(2)), m.group(3), m.group(4)
        assert bound >= MTH
        G, gq, gimp = find_gram(g, text, p)
        th = theta(G, MTH)
        same = sorted(ij for ij, t in tabs.items() if t == th)
        assert same, f'{g}: no generated lattice with the same theta series'
        iso = [ij for ij in same if pari.qfisom(pmat(G), pmat(ours[ij])) != 0]
        rows.append(dict(agree=f'{ns}.{agree}', g=gq, short=g, ij=(iso or same)[0], same=same, iso=iso))
        say(f'{g}: theta = I_i^-1 I_j for {same}; isometric (qfisom) for {iso}')
    write(p, MTH, rel, rows, out)


def write(p, MTH, rel, rows, out):
    PARA = textwrap.fill(
        f"The quaternary lattices with certified theta tables in `{rel}` are matched with the "
        f"lattices `latAll{p} i j` of the generated maximal-order data (`Q{p}Brandt.lean`; Brandt, "
        f"Eichler, Pizer, Gross): each has the theta series of the pair `(i, j)` named first below, "
        f"for every coefficient (`rep_corpus{p}_k`), by comparing the two tables below Sturm's bound "
        f"(`ThetaCompare.representationNumber_eq_of_tables`; Sturm 1987). The other pairs with the "
        f"same theta series to Sturm's bound, and the pairs that PARI's `qfisom` finds isometric, are "
        f"recorded below; the isometries are not proved here.", width=100, break_on_hyphens=False)
    L = [f"""/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TernarySplit.Q{p}Brandt
import TauTrack.TernarySplit.BrandtThetaCompare
import {module_of(rel)}

/-!
# The corpus lattices of level {p} among the lattices `I_i⁻¹I_j`

Generated by `scripts/numerics/ternary_split/gen_quat_corpus.py {p}`.

{PARA}

""" + '\n'.join(textwrap.fill(
    f"`{r['short']}`: theta series of `({r['ij'][0]},{r['ij'][1]})`; the same theta series "
    f"for {', '.join(f'`({a},{b})`' for a, b in r['same'])}; isometric to "
    f"{', '.join(f'`({a},{b})`' for a, b in r['iso']) or 'none of them'}.",
    width=100, initial_indent='* ', subsequent_indent='  ', break_on_hyphens=False)
    for r in rows) + f"""
-/

namespace TauTrack.TernarySplit.Q{p}

open TauTrack.TernarySplit.ThetaCompare
"""]
    for k, r in enumerate(rows):
        i, j = r['ij']
        L.append(f"""
/-- **`{r['short']}` has the theta series of `I_{i}⁻¹I_{j}`**: equal representation numbers
`r(2m)` for every `m`. -/
theorem rep_corpus{p}_{k} (m : ℕ) :
    {r['g']}.lattice.representationNumber (2 * m) =
      (latAll{p} {i} {j}).lattice.representationNumber (2 * m) :=
  representationNumber_eq_of_tables (by norm_num) _ _
    {r['agree']} (agreeAll{p} {i} {j})
    (by norm_num) (by norm_num) (by decide +kernel) m
""")
    L.append(f'\nend TauTrack.TernarySplit.Q{p}\n')
    path = os.path.join(out, f'Q{p}Corpus.lean')
    open(path, 'w').write(''.join(L))
    print('wrote', path)


if __name__ == '__main__':
    main()
