#!/usr/bin/env python3
"""Port Lean files of tau-track to the module system.

  scripts/port_modules.py closure <Module> [--layers]   list the TauTrack import closure, bottom-up
  scripts/port_modules.py convert <Module>              convert every plain file in that closure
  scripts/port_modules.py convert-files <file>...       convert the files named

A plain file becomes a module file as follows: `module` after the leading copyright comment,
every `import` made a `public import`, and `@[expose] public section` after the module docstring
(or after the imports when there is none). Nothing else is changed. Run from the repository root.
"""
import pathlib, re, sys

ROOT = pathlib.Path("tau-track")
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)\s*$")

def path(mod):
    return ROOT / (mod.replace(".", "/") + ".lean")

def imports(mod):
    out = []
    for line in path(mod).read_text().splitlines():
        m = IMPORT.match(line)
        if m and m.group(1).startswith("TauTrack."):
            out.append(m.group(1))
    return out

def closure(root):
    """Modules of the closure with their depth, in an order where imports come first."""
    depth, order = {}, []
    def visit(m):
        if m in depth:
            return depth[m]
        depth[m] = 0  # guards against cycles
        d = 1 + max((visit(i) for i in imports(m)), default=-1)
        depth[m] = d
        order.append(m)
        return d
    sys.setrecursionlimit(100000)
    visit(root)
    return order, depth

def is_module(text):
    return re.search(r"^module\s*$", text, flags=re.M) is not None

def convert(text):
    lines = text.split("\n")
    i, n = 0, len(lines)
    # leading comment block(s) and blank lines
    while i < n:
        t = lines[i].strip()
        if t == "":
            i += 1
        elif t.startswith("/-") and not t.startswith("/-!") and not t.startswith("/--"):
            while i < n and "-/" not in lines[i]:
                i += 1
            i += 1
        elif t.startswith("--"):
            i += 1
        else:
            break
    first = i
    # import block
    last_import = None
    while i < n:
        t = lines[i].strip()
        if IMPORT.match(t) or re.match(r"^(public\s+)?(meta\s+)?import\s", t):
            if not t.startswith("public"):
                lines[i] = "public " + t
            last_import = i
            i += 1
        elif t == "":
            i += 1
        else:
            break
    if last_import is None:  # a file with no imports
        last_import = first - 1
    # module docstring directly after the imports
    j = last_import + 1
    while j < n and lines[j].strip() == "":
        j += 1
    insert_at = last_import + 1
    if j < n and lines[j].lstrip().startswith("/-!"):
        k = j
        while k < n and "-/" not in lines[k]:
            k += 1
        insert_at = k + 1
    out = lines[:first] + ["module", ""] + lines[first:insert_at] + ["", "@[expose] public section"] + lines[insert_at:]
    return "\n".join(out)

def convert_paths(paths):
    done = skipped = 0
    for p in paths:
        text = p.read_text()
        if is_module(text):
            skipped += 1
            continue
        if not any(IMPORT.match(l.strip()) for l in text.splitlines()):
            print("no imports:", p)
        p.write_text(convert(text))
        done += 1
    print(f"converted {done}, already modules {skipped}")

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "closure":
        order, depth = closure(sys.argv[2])
        if "--layers" in sys.argv:
            for m in order:
                print(depth[m], m)
        else:
            print("\n".join(order))
    elif cmd == "convert":
        order, _ = closure(sys.argv[2])
        convert_paths([path(m) for m in order])
    elif cmd == "convert-files":
        convert_paths([pathlib.Path(f) for f in sys.argv[2:]])
