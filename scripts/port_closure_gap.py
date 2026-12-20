#!/usr/bin/env python3
"""Modules a converted file saw as a plain file but no longer sees as a module.

usage: port_closure_gap.py [--apply] TauTrack/X.lean ...

Plain-file semantics: every module in the full transitive import closure is visible.
Module semantics: the direct imports, then only `public import`s transitively.
With --apply, the gap is added to the file as private `import M` lines (they give this
file the old view without re-exporting anything)."""
import os, re, sys, functools

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tau-track')
PK = os.path.join(ROOT, '.lake', 'packages')
SRC = [ROOT, os.path.join(PK, 'mathlib'), os.path.join(PK, 'TauCeti'), os.path.join(PK, 'batteries'),
       os.path.join(PK, 'aesop'), os.path.join(PK, 'Qq'), os.path.join(PK, 'proofwidgets'),
       os.path.join(PK, 'plausible'), os.path.join(PK, 'importGraph'), os.path.join(PK, 'LeanSearchClient')]
IMP = re.compile(r'^\s*(public\s+)?(meta\s+)?import\s+(all\s+)?([A-Za-z_][A-Za-z0-9_.]*)\s*(?:--.*)?$')


@functools.lru_cache(None)
def header(mod):
    """-> (is_module, [(public, name)])"""
    rel = mod.replace('.', '/') + '.lean'
    for s in SRC:
        p = os.path.join(s, rel)
        if os.path.exists(p):
            break
    else:
        return (False, [])
    ismod, out = False, []
    for l in open(p, errors='ignore'):
        if re.match(r'^\s*module\s*$', l):
            ismod = True
        m = IMP.match(l)
        if m:
            out.append((bool(m.group(1)), m.group(4)))
        elif re.match(r'^\s*(namespace|section|theorem|def|/--|open|@\[expose\]|public section|noncomputable)', l):
            break
    return (ismod, out)


def exists(mod):
    rel = mod.replace('.', '/') + '.lean'
    return any(os.path.exists(os.path.join(s, rel)) for s in SRC)


def full(mods):
    seen, st = set(), list(mods)
    while st:
        m = st.pop()
        if m in seen:
            continue
        seen.add(m)
        st += [n for _, n in header(m)[1]]
    return seen


def visible(mods):
    seen, st = set(), list(mods)
    while st:
        m = st.pop()
        if m in seen:
            continue
        seen.add(m)
        ismod, imps = header(m)
        st += [n for pub, n in imps if pub or not ismod]
    return seen


def main():
  apply = '--apply' in sys.argv
  for f in [a for a in sys.argv[1:] if a != '--apply']:
      p = os.path.join(ROOT, f)
      lines = open(p).read().split('\n')
      direct, last = [], None
      for i, l in enumerate(lines):
          m = IMP.match(l)
          if m:
              direct.append(m.group(4)); last = i
      gap = sorted(full(direct) - visible(direct))
      gap = [g for g in gap if not g.startswith(('Lean', 'Init', 'Std', 'Lake')) and exists(g)]
      # minimise: add the largest gap modules first, skip any already made visible
      vis = visible(direct)
      gap.sort(key=lambda g: -len(visible([g])))
      chosen = []
      for g in gap:
          if g in vis:
              continue
          chosen.append(g)
          vis |= visible([g])
      gap = sorted(chosen)
      print(f, len(gap))
      if apply and gap:
          lines[last + 1:last + 1] = [f'import {g}' for g in gap]
          open(p, 'w').write('\n'.join(lines))


if __name__ == '__main__':
    main()
