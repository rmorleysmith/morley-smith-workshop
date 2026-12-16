"""Which local conditions cut the 2-Selmer group of E = 19a1 (x) chi_{-23} to dimension 2."""
import cypari2, itertools
pari = cypari2.Pari()
pari.allocatemem(10**9)
pari.set_real_precision(60)
gp = lambda s: pari(s)
gp("g = y^3+2*y^2+4*y+2")
gp("f = x^3 - 23*x^2 - 4761*x + 717853/4")
gp("T = Mod(-46*y^2 - 115/2*y - 92, g)")
names = ["-1", "u=y+1", "th=y", "p19a=y+3", "p19b=4y+3", "q1=2y+3", "q2=2y^2+3y+3", "q3=2y^2+2y+3"]
elts = ["-1", "y+1", "y", "y+3", "4*y+3", "2*y+3", "2*y^2+3*y+3", "2*y^2+2*y+3"]
for n, e in zip(names, elts):
    print(n, "norm", gp(f"norm(Mod({e}, g))"))
# 23-adic roots of g
r23 = gp("polrootspadic(g, 23, 30)")
print("23-adic roots of g mod 23:", [gp(f"lift(Mod(truncate({r}), 23))") for r in r23])
r19 = gp("polrootspadic(g, 19, 30)")
print("19-adic roots of g:", r19)
def padic_class(val, p):
    # val: t_PADIC ; returns (v mod 2, legendre of unit part)
    v = int(gp(f"valuation(({val}), {p})"))
    u = gp(f"lift(Mod(truncate(({val}) / {p}^{v}), {p}))")
    return (v % 2, int(gp(f"kronecker({u}, {p})")))
def ev(expr, root):
    return gp(f"subst(lift(Mod({expr}, g)), y, {root})")
# local image at 23: kappa(T_j)
roots = [gp(f"subst(lift(T), y, {r})") for r in r23]
print("23-adic roots e_i of f (valuations):", [int(gp(f"valuation({e},23)")) for e in roots])
img23 = {((0,1),(0,1),(0,1))}
for j in range(3):
    comp = []
    for i in range(3):
        if i != j:
            comp.append(padic_class(gp(f"({roots[j]}) - ({roots[i]})"), 23))
        else:
            prod = gp(f"(({roots[j]}) - ({roots[(j+1)%3]})) * (({roots[j]}) - ({roots[(j+2)%3]}))")
            comp.append(padic_class(prod, 23))
    img23.add(tuple(comp))
print("local image at 23:", img23)
def cls23(vec):
    expr = "*".join(f"({e})^{k}" for e, k in zip(elts, vec) if k) or "1"
    return tuple(padic_class(ev(expr, r), 23) for r in r23)
# real embedding
rr = gp("polroots(g)")
real = [r for r in rr if abs(float(gp(f"imag({r})"))) < 1e-30][0]
print("real root of g", real)
def sign_real(vec):
    expr = "*".join(f"({e})^{k}" for e, k in zip(elts, vec) if k) or "1"
    return float(gp(f"real(subst(lift(Mod({expr}, g)), y, {real}))")) > 0
def normsq(vec):
    expr = "*".join(f"({e})^{k}" for e, k in zip(elts, vec) if k) or "1"
    return bool(gp(f"issquare(norm(Mod({expr}, g)))"))
# candidates with even valuations at 2 and 19 (indices 2,3,4 zero)
cands = []
for vec in itertools.product([0,1], repeat=8):
    if vec[2] or vec[3] or vec[4]:
        continue
    if normsq(vec):
        cands.append(vec)
print("norm-square candidates (even at 2,19):", len(cands))
c23 = [v for v in cands if cls23(v) in img23]
print("after 23:", len(c23), c23)
creal = [v for v in cands if sign_real(v)]
print("after real only:", len(creal), creal)
both = [v for v in c23 if sign_real(v)]
print("after 23 and real:", len(both), both)
# the points
for xw in ("23", "69"):
    print("x - T for x =", xw, gp(f"idealfactor(nfinit(g), {xw} - T)"))
