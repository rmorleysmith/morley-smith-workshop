"""T011: Phi_2(j0, Y) for j0 = j(P) on X0(37); irreducible mod l exactly when a_l(E0) is odd; never at a supersingular l (15 Dec 2026)."""
import cypari2
gp = cypari2.Pari(); gp.allocatemem(10**9)
j0 = "(-7*137^3*2083^3)"
gp("Phi2 = polmodular(2);")             # in x, y
print("Phi2(-3375,-3375) =", gp("subst(subst(Phi2,x,-3375),y,-3375)"))
gp(f"g = subst(Phi2, x, {j0});")         # cubic in y
print("Phi2(j0, y) irreducible over Q:", gp("polisirreducible(g)"), " Galois:", gp("polgalois(g)")[3])
print("core(disc Phi2(j0,y)) =", gp("core(poldisc(g))"))
gp("E0 = ellinit([1,1,1,-208083,-36621194]); h = elldivpol(E0,2);")
gp("Lg = polredabs(nfsplitting(g)); Lh = polredabs(nfsplitting(polredabs(h)));")
print("same splitting field as Q(E0[2]):", gp("Lg == subst(Lh, variable(Lh), variable(Lg))") == 1)
mism = []; tot = irr = 0; ss_root = []
for l in gp("primes([5, 30000])"):
    l = int(l)
    if int(gp(f"ellglobalred(E0)[1] % {l}")) == 0 or int(gp(f"poldisc(g) % {l}")) == 0: continue
    tot += 1
    gl = gp(f"polisirreducible(g * Mod(1,{l}))") == 1
    a = int(gp(f"ellap(E0,{l})"))
    if gl: irr += 1
    if gl != (a % 2 == 1): mism.append(l)
    if a == 0: ss_root.append((l, gl))
print("good l:", tot, " Phi2(j0,y) irreducible mod l:", irr, " mismatches with a_l odd:", mism[:5])
print("supersingular l and irreducibility (all must be False):", ss_root[:10])
assert not mism and all(not g_ for _, g_ in ss_root)
assert gp("Lg == subst(Lh, variable(Lh), variable(Lg))") == 1
print("ALL CHECKS PASSED")
