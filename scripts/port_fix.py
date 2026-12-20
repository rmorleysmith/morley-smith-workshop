#!/usr/bin/env python3
"""Bulk import fixer for the module port (see scripts/port_notes.md).

usage: port_fix.py DECLS_TSV LOGFILE [--dry]

Reads a `lake build` log, and for every failing TauTrack file:
  * `Unknown identifier/constant `X``           -> `public import <module of X>`
  * `Expected a definition with an exposed body`, `Invalid rewrite argument ... but `F ..``,
    `The expected type `F ..` is not an inductive type`, `Not a definitional equality`,
    `Type mismatch`, `change` / `rfl` / `decide` failures
                                                 -> `import all <module of each constant named
                                                     in the message>`
DECLS_TSV is `name<TAB>module` for Mathlib / Tau Ceti (dumped by Lean); TauTrack names are
indexed here by a namespace-aware regex scan.
"""
import re, sys, os, collections

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tau-track')
decls = collections.defaultdict(set)
suffix = collections.defaultdict(set)
ddecls = collections.defaultdict(set)   # definitions only (def / opaque / inductive)
dsuffix = collections.defaultdict(set)


def add(n, m, kind='thm'):
    decls[n].add(m)
    parts = n.split('.')
    for k in range(1, min(len(parts), 4)):
        suffix['.'.join(parts[-k:])].add(m)
    if kind != 'thm':
        ddecls[n].add(m)
        for k in range(1, min(len(parts), 4)):
            dsuffix['.'.join(parts[-k:])].add(m)


for line in open(sys.argv[1]):
    n, m, *k = line.rstrip('\n').split('\t')
    add(n, m, k[0] if k else 'thm')

DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|nonrec|partial|unsafe)\s+)*'
                  r'(?:def|abbrev|theorem|lemma|structure|class|instance|inductive|opaque)\s+([^\s:({\[]+)')
CLOSURE = None
if os.environ.get('PORT_LAYERS'):
    CLOSURE = {l.split()[1] for l in open(os.environ['PORT_LAYERS']) if l.strip()}
for dp, _, fs in os.walk(os.path.join(ROOT, 'TauTrack')):
    for f in fs:
        if not f.endswith('.lean'):
            continue
        p = os.path.join(dp, f)
        mod = os.path.relpath(p, ROOT)[:-5].replace('/', '.')
        if CLOSURE is not None and mod not in CLOSURE:
            continue
        ns = []
        for l in open(p, errors='ignore'):
            mm = re.match(r'^\s*namespace\s+(\S+)', l)
            if mm:
                ns.append(mm.group(1)); continue
            mm = re.match(r'^\s*end\s+(\S+)\s*$', l)
            if mm and ns and ns[-1] == mm.group(1):
                ns.pop(); continue
            mm = DECL.match(l)
            if mm:
                nm = mm.group(1).removeprefix('_root_.')
                kind = 'thm' if re.search(r'\b(theorem|lemma)\s', l) else 'def'
                add('.'.join(ns + [nm]) if ns else nm, mod, kind)


def resolve(x, uniq=True):
    x = re.sub(r'\.(mp|mpr|1|2|symm|le|ge|trans|elim|out)$', '', x)
    if x in decls:
        return decls[x]
    if x in suffix and (len(suffix[x]) == 1 or not uniq):
        return suffix[x]
    return set()


dry0 = '--dry' in sys.argv
log = open(sys.argv[2], errors='ignore').read()
blocks = re.split(r'\n(?=error: |warning: |✖ |⚠ |info: )', log)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import port_closure_gap as G
bymod_tok = collections.defaultdict(set)   # module -> name components
for n, ms in decls.items():
    for m in ms:
        for c in n.split('.'):
            bymod_tok[m].add(c)
_gap = {}
def gap_of(f):
    if f not in _gap:
        direct = [mm.group(4) for l in open(os.path.join(ROOT, f)) for mm in [G.IMP.match(l)] if mm]
        _gap[f] = G.full(direct) - G.visible(direct)
    return _gap[f]
_full = {}
def full_of(f):
    if f not in _full:
        direct = [mm.group(4) for l in open(os.path.join(ROOT, f)) for mm in [G.IMP.match(l)] if mm and mm.group(1)]
        _full[f] = G.full(direct)
    return _full[f]
need = collections.defaultdict(lambda: [set(), set(), set()])  # file -> [public imports, import all]
unres = collections.defaultdict(list)
for b in blocks:
    mm = re.match(r'error: (?:\./)*(TauTrack/\S+?\.lean):\d+:\d+: (.*)', b, re.S)
    if not mm:
        continue
    f, msg = mm.group(1), mm.group(2)
    mod = f[:-5].replace('/', '.')
    u = re.match(r'Unknown (?:identifier|constant) `([^`]+)`', msg)
    if u:
        xs = re.sub(r'\.(mp|mpr|1|2)$', '', u.group(1)).split('.')
        src = open(os.path.join(ROOT, f)).read()
        x = xs[-1]
        if len(xs) > 1 and re.search(r'^private .*\b' + re.escape(xs[0]) + r'\b', src, re.M):
            x = xs[0]
        pat = re.compile(r'^((?:@\[[^\]]*\]\s*)*)private ((?:noncomputable )?(?:def|abbrev|theorem|lemma|instance|structure|inductive) ' + re.escape(x) + r'\b)', re.M)
        if pat.search(src):
            if '--dry' not in sys.argv:
                open(os.path.join(ROOT, f), 'w').write(pat.sub(r'\1\2', src))
            print(f, 'unprivate', x)
            continue
        ms = resolve(u.group(1)) - {mod}
        if ms:
            need[f][0].add(sorted(ms)[0])
        else:
            unres[f].append(msg.split('\n')[0][:160])
        continue
    if 'exported from the current module' in msg and 'definitional equality' in msg:
        ln = int(re.match(r'error: (?:\./)*TauTrack/\S+?\.lean:(\d+):', b).group(1))
        P = os.path.join(ROOT, f); src = open(P).read().split('\n')
        seen = 0
        for i in range(ln - 1, min(ln + 40, len(src))):
            if re.match(r'^(theorem|lemma|def|instance|@\[|/--|noncomputable)', src[i]) and not src[i].startswith('/--'):
                seen += 1
            if re.search(r':=\s*rfl\s*$', src[i]) or (re.match(r'^\s*rfl\s*$', src[i]) and src[i-1].rstrip().endswith(':=')):
                if '--dry' not in sys.argv:
                    src[i] = re.sub(r':=\s*rfl\s*$', ':= by rfl', src[i])
                    src[i] = re.sub(r'^(\s*)rfl\s*$', r'\1by rfl', src[i]); open(P, 'w').write('\n'.join(src))
                print(f, 'by-rfl line', i + 1)
                break
            if seen >= 2:
                unres[f].append('exported rfl: no `:= rfl` found'); break
        continue
    # (f) an exported definition body that needs an unexposed imported definition
    if re.search(r'definitional|Type mismatch|type mismatch|not exposed|tactic failed|failed to synthesize', msg):
        ln = int(re.match(r'error: (?:\./)*TauTrack/\S+?\.lean:(\d+):', b).group(1))
        P = os.path.join(ROOT, f); src = open(P).read().split('\n')
        for i in range(ln - 1, max(ln - 300, -1), -1):
            l = src[i]
            if re.match(r'^(@\[[^\]]*\]\s*)?(private\s+|protected\s+)?(noncomputable\s+)?(theorem|lemma|example)\b', l):
                break
            if re.match(r'^(@\[[^\]]*\]\s*)?(protected\s+)?(noncomputable\s+)?(def|abbrev|instance)\b', l):
                if 'no_expose' in l or (i > 0 and 'no_expose' in src[i - 1]):
                    break
                if i > 0 and re.match(r'^@\[(.*)\]\s*$', src[i - 1]):
                    src[i - 1] = src[i - 1].replace('@[', '@[no_expose, ', 1)
                elif l.startswith('@['):
                    src[i] = l.replace('@[', '@[no_expose, ', 1)
                else:
                    src[i] = '@[no_expose] ' + l
                if not dry0:
                    open(P, 'w').write('\n'.join(src))
                print(f, 'no_expose line', i + 1)
                break
            if re.match(r'^(end|namespace|section)\b', l):
                break
    if re.search(r'definitional|tactic failed|Type mismatch', msg) and re.search(r'ℂ|Complex', msg):
        need[f][1] |= {'Mathlib.Basic.Complex.Basic', 'Mathlib.Basic.Real.Basic', 'Mathlib.Data.Int.Cast.Lemmas'}
    if 'failed to synthesize' in msg:
        P = os.path.join(ROOT, f); src = open(P).read()
        if re.search(r'^private instance', src, re.M):
            if not dry0:
                open(P, 'w').write(re.sub(r'^private instance', 'instance', src, flags=re.M))
            print(f, 'unprivate instances')
            continue
    if re.search(r'definitional|tactic failed|Type mismatch', msg) and re.search(r'√|ℝ|Real', msg):
        need[f][1].add('Mathlib.Basic.Real.Basic')
    if re.search(r'\(deterministic\) timeout at `(whnf|isDefEq|elaborator)`', msg):
        ln = int(re.match(r'error: (?:\./)*TauTrack/\S+?\.lean:(\d+):', b).group(1))
        P = os.path.join(ROOT, f); src = open(P).read().split('\n')
        for i in range(ln - 1, max(ln - 400, -1), -1):
            if re.match(r'^(@\[[^\]]*\]\s*)?(private\s+|protected\s+)?(noncomputable\s+)?(theorem|lemma|def|abbrev|instance)\b', src[i]):
                j = i
                while j > 0 and src[j - 1].startswith('@['):
                    j -= 1
                if j > 0 and src[j - 1].rstrip().endswith('-/'):
                    k = j - 1
                    while k > 0 and not src[k].startswith('/-'):
                        k -= 1
                    j = k
                if j > 0 and src[j - 1].startswith('set_option maxHeartbeats'):
                    break
                src.insert(j, 'set_option maxHeartbeats 1000000 in')
                if not dry0:
                    open(P, 'w').write('\n'.join(src))
                print(f, 'maxHeartbeats before line', j + 1)
                break
        continue
    rw1 = re.search(r'Invalid rewrite argument: .* but\s+`([^` ]+)` is a value', msg, re.S)
    if rw1:
        ms = {m for m in (set(ddecls.get(rw1.group(1), ())) | set(dsuffix.get(rw1.group(1), ()))) & full_of(f)
              if m.startswith(('Mathlib', 'TauCeti', 'TauTrack')) and m != mod}
        if 0 < len(ms) <= 3:
            need[f][1] |= ms
            continue
    nx = re.search(r'not exposed:\n((?:\s+\S+ ↦ \d+\n?)+)', msg)
    if nx:
        for nm in re.findall(r'^\s+(\S+) ↦', nx.group(1), re.M):
            for m in resolve(nm, uniq=False) - {mod}:
                need[f][1].add(m)
        continue
    fld = re.search(r'does not contain `([^`]+)`', msg)
    if fld:
        ms = resolve(fld.group(1)) - {mod}
        if not ms:
            fn = re.search(r'Invalid field `([^`]+)`', msg)
            if fn:
                ms = {m for m in resolve(fn.group(1), uniq=False) & full_of(f) if m != mod}
                ms = set(sorted(ms)[:1]) if len(ms) <= 3 else set()
        if ms:
            need[f][0].add(sorted(ms)[0]); continue
    if re.search(r'exposed body|Invalid rewrite argument|not an inductive type|definitional equality|'
                 r'Type mismatch|tactic failed|failed|unsolved goals|Invalid simp|made no progress|'
                 r'not a structure|unfold', msg):
        toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_'.₀-₉]*[A-Za-z0-9_'₀-₉]", msg))
        srcw = set(re.findall(r"[A-Za-z_][A-Za-z0-9_'.₀-₉]*", open(os.path.join(ROOT, f)).read()))
        got = False
        for t in toks:
            t = re.sub(r'\.(mp|mpr|1|2)$', '', t)
            last = t.split('.')[-1]
            if len(last) < 3 or (t not in srcw and last not in srcw and not re.search(r'exposed|not unfolded', msg)):
                continue
            ms = set(ddecls.get(t, ())) or set(dsuffix.get(t, ()))
            ms = {m for m in ms & full_of(f) if m.startswith(('Mathlib', 'TauCeti', 'TauTrack')) and m != mod}
            if 0 < len(ms) <= 3:
                need[f][1] |= ms; got = True
        # definitions named anywhere in the file, declared in Tau Ceti / TauTrack modules
        if re.search(r'definitional|tactic failed|Type mismatch|not an inductive|made no progress|unfold|exposed', msg):
            for w in srcw:
                ms = set(ddecls.get(w, ())) or (set(dsuffix.get(w, ())) if len(w) >= 6 else set())
                ms = {m for m in ms & full_of(f) if m.startswith(('TauCeti', 'TauTrack')) and m != mod}
                if 0 < len(ms) <= 2:
                    need[f][1] |= ms; got = True
        # lemmas / simp sets / tactic extensions that used to arrive through a private import
        if re.search(r'unsolved goals|made no progress|failed|Type mismatch|definitional', msg):
            toks2 = {t.split('.')[-1] for t in toks if len(t.split('.')[-1]) >= 4}
            if 'Prime' in msg:
                toks2.add('isNat_prime_2')
            cands = [m for m in gap_of(f) if bymod_tok[m] & toks2 and not m.startswith(('Lean', 'Init', 'Std', 'Lake'))]
            cands.sort(key=lambda m: -len(bymod_tok[m] & toks2))
            for m in cands[:12]:
                need[f][2].add(m); got = True
        if not got:
            unres[f].append(msg.split('\n')[0][:160])
        continue
    unres[f].append(msg.split('\n')[0][:160])

dry = '--dry' in sys.argv
# a file that failed in the previous round as well, with a lemma / instance / simp-set class
# error, gets the whole old view back: private `import` of the minimised closure gap
prev = set()
if os.environ.get('PORT_PREV_FAIL'):
    prev = {l.strip() for l in open(os.environ['PORT_PREV_FAIL']) if l.strip()}
for f in sorted(set(need) | set(unres)):
    if f[:-5].replace('/', '.') in prev and not dry:
        r = __import__('subprocess').run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'port_closure_gap.py'), '--apply', f], capture_output=True, text=True)
        print('gap', r.stdout.strip())
        G.header.cache_clear()
for f, (pub, al, priv) in sorted(need.items()):
    p = os.path.join(ROOT, f)
    lines = open(p).read().split('\n')
    have = set()
    last = None
    for i, l in enumerate(lines):
        mm = re.match(r'\s*(public\s+)?(meta\s+)?import\s+(all\s+)?(\S+)', l)
        if mm:
            have.add((bool(mm.group(3)), mm.group(4))); last = i
    oldfull = G.full([mm.group(4) for l in lines for mm in [G.IMP.match(l)] if mm and mm.group(1)])
    ok = lambda m: not m.startswith('TauTrack') or m in oldfull
    pub, al, priv = {m for m in pub if ok(m)}, {m for m in al if ok(m)}, {m for m in priv if ok(m)}
    new = [f'public import {m}' for m in sorted(pub) if (False, m) not in have and (True, m) not in have]
    new += [f'import all {m}' for m in sorted(al) if (True, m) not in have]
    new += [f'import {m}' for m in sorted(priv) if (False, m) not in have and (True, m) not in have]
    if not new:
        unres[f].append('(no new imports; previous fix insufficient)')
        continue
    print(f, '+', new)
    if not dry and last is not None:
        lines[last + 1:last + 1] = new
        open(p, 'w').write('\n'.join(lines))
print('\nUNRESOLVED:')
for f, ms in sorted(unres.items()):
    for m in ms[:3]:
        print(' ', f, '|', m)
