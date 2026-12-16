\\ T_l on the eta powers behind the colored-partition congruences (VOLUMES-PACKAGE §10).
\\ For eta(24z/g)^s (g = gcd(24, s)): its newform component G, the multiplicity of x in charpoly(T_l) mod l, and whether
\\ T_l G = 0 exactly (CM, supersingular at the inert prime l) or only mod l (non-ordinary, no CM).
\\ Expected (16 Dec 2026): exactly 0 for (s, l) = (4, 5), (6, 7), (10, 11), (26, 47); only mod l for (12, 19), (18, 23),
\\ (22, 61), where a(19) = 836 = 44*19 for eta(2z)^12, the newform of level 4 and weight 6.
\\ Run under cypari2: read("nonordinary_check.gp"); then comp2(12, 19) etc.
comp2(s, l) = {
  my(g = gcd(24, s), m = 24 / g, F = mffrometaquo([m, s]), mf = mfinit(F, 1), V = mftonew(mf, F));
  for (i = 1, #V,
    my(M = V[i][1], d = V[i][2], G = V[i][3], P = mfparams(G), mfn = mfinit([M, P[2], P[3]], 0), T = mfheckemat(mfn, l), c = mftobasis(mfn, G), v = T * c, den = denominator(c), cp = charpoly(T), z = 0);
    while (polcoef(cp, z) % l == 0 && z < poldegree(cp), z++);
    printf("s = %d, l = %d: component level %d, B(%d); new space dim %d; T_%d charpoly has x^%d mod %d; denominator of coordinates prime to l: %d; T_l G = 0 mod l: %d; T_l G = 0 exactly: %d\n",
      s, l, M, d, mfdim(mfn), l, z, l, den % l != 0, content(v * den) % l == 0 || v == 0, v == 0));
}
