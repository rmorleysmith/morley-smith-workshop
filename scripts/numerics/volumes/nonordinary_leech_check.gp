\\ Non-ordinary primes of Delta, the Leech and E8 lattices, M24 cycle shapes, Hida's gaps and Ogg's primes
\\ (VOLUMES-PACKAGE §11).  Exact integers; every claim below is an error() if it fails.
\\ Run under cypari2 (4 GB cap):  read("nonordinary_leech_check.gp"); runall()

\\ 1. Leech, E8^3 and Delta.  theta(N) = E4^3 + (R_N - 720) Delta for a Niemeier lattice with R_N roots.
part1(M) = {
  my(t = vector(M, n, ramanujantau(n)), E4 = 1 + 240 * sum(n = 1, M, sigma(n, 3) * 'q^n) + O('q^(M + 1)), D = 'q * eta('q + O('q^(M + 1)), 0)^24);
  my(E3 = E4^3, L = E3 - 720 * D);
  for (n = 1, M, if (polcoef(D, n, 'q) != t[n], error("tau")));
  if ([polcoef(L, 1, 'q), polcoef(L, 2, 'q), polcoef(L, 3, 'q), polcoef(L, 4, 'q)] != [0, 196560, 16773120, 398034000], error("Leech shells"));
  for (n = 1, M,
    my(r = polcoef(L, n, 'q));
    if (691 * r != 65520 * (sigma(n, 11) - t[n]), error("Leech = E12 - (65520/691) Delta at ", n));
    if (r % 65520, error("65520 | r_Leech")));
  printf("1. theta_Leech = E4^3 - 720 Delta = E12 - (65520/691) Delta to q^%d; Leech shells 0, 196560, 16773120, 398034000; 65520 | r_Leech(n)\n", M);
  printf("   so tau(n) = (r_{E8^3}(n) - r_Leech(n))/720: Delta counts the difference between two lattices of one genus\n");
}

\\ 2. Non-ordinary primes of Delta up to X, and the same set read on the Leech and E8^3 shells.
part2(X) = {
  my(S = List(), T = List());
  forprime (l = 2, X,
    my(t = ramanujantau(l));
    if (t % l == 0, listput(S, l));
    if (l >= 7,
      my(rL = 65520 * (sigma(l, 11) - t) / 691, rE = (65520 * sigma(l, 11) + 432000 * t) / 691);
      if ((rL - rE) % l == 0, listput(T, l))));
  S = Vec(S); T = Vec(T);
  if (S != [2, 3, 5, 7, 2411], error("non-ordinary set ", S));
  if (T != [7, 2411], error("Leech reading ", T));
  printf("2. tau(l) = 0 (mod l) for primes l <= %d exactly at l = %s; for l >= 7 this is r_Leech(l) = r_{E8^3}(l) (mod l): %s\n", X, S, T);
  printf("   tau(2411) = %d = 2411 * %d;  tau(2411)/2411 mod 2411 = %d\n", ramanujantau(2411), ramanujantau(2411) / 2411, (ramanujantau(2411) / 2411) % 2411);
}

\\ 3. M24: for (l + 1) | 24 the element of order l has cycle shape 1^a l^a, a = 24/(l + 1), and Delta = eta(z)^a eta(lz)^a mod l.
\\    The newform eta(z)^a eta(lz)^a of level l and weight a has |a_l| = l^((a-2)/2) (a even) or l^((a-1)/2) (a odd, character of
\\    conductor l).  So l | a_l exactly when a >= 3: l = 2, 3, 5, 7 non-ordinary; l = 11 (a = 2, 11a1) and 23 (a = 1) ordinary.
part3(M) = {
  my(D = 'q * eta('q + O('q^(M + 1)), 0)^24);
  foreach ([2, 3, 5, 7, 11, 23], l,
    my(a = 24 / (l + 1), g = 'q * eta('q + O('q^(M + 1)), 0)^a * subst(eta('q + O('q^(M \ l + 2)), 0), 'q, 'q^l)^a + O('q^(M + 1)), al = polcoef(g, l, 'q));
    for (n = 1, M, if ((polcoef(D, n, 'q) - polcoef(g, n, 'q)) % l, error("Delta = eta_g mod ", l, " at ", n)));
    my(want = if (a % 2 == 0, l^((a - 2) / 2), l^((a - 1) / 2)));
    if (abs(al) != want, error("|a_l| at ", l, ": ", al));
    if ((ramanujantau(l) - al) % l, error("tau(l) = a_l mod l"));
    printf("3. l = %2d: shape 1^%d %d^%d, weight %d, Delta = eta_g (mod %d) to q^%d; a_l(eta_g) = %d; %s\n", l, a, l, a, a, l, M, al, if (al % l == 0, "non-ordinary", "ordinary")));
}

\\ 4. E8 shells: tau(n) = (S8(n) - 480 n^4 sigma_3(n))/144, S8(n) = sum of <r, x>^8 over the vectors x of norm 2n, r a root.
\\    So for l >= 5: Delta is non-ordinary at l iff l | S8(l) (the shell of norm 2l is an 8-design mod l).
part4(nmax) = {
  my(C = matrix(8, 8, i, j, if (i == j, 2, 0)));
  foreach ([[1, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [2, 4]], e, C[e[1], e[2]] = -1; C[e[2], e[1]] = -1);
  if (matdet(C) != 1, error("E8 Cartan"));
  my(V = qfminim(C, 2 * nmax, , 2)[3], S = vector(nmax), cnt = vector(nmax), r = C[1, ]);
  for (j = 1, #V, my(x = V[, j], n = (x~ * C * x) / 2, ip = r * x); S[n] += 2 * ip^8; cnt[n] += 2);
  for (n = 1, nmax,
    if (cnt[n] != 240 * sigma(n, 3), error("E8 shell ", n));
    if ((S[n] - 480 * n^4 * sigma(n, 3)) != 144 * ramanujantau(n), error("moment at ", n)));
  printf("4. E8 shells n <= %d: sizes 240 sigma_3(n) and S8(n) = 480 n^4 sigma_3(n) + 144 tau(n); S8(l) mod l for l = 5, 7, 11: %d, %d, %d\n", nmax, S[5] % 5, S[7] % 7, S[11] % 11);
}

\\ 5. Hida's gaps: the number of l-ordinary eigenforms in S_k(SL2(Z)) (over F_l-bar) is d - ord_x(charpoly T_l mod l).
\\    It depends only on k mod (l - 1) (k >= 4), it is 0 for l <= 7 (X_1(l) has genus 0), and summed over one period of even k it
\\    equals dim S_2(Gamma_1(l)) when every weight-2 form on Gamma_1(l) is l-ordinary.
ordcount(k, l) = {
  my(mf = mfinit([1, k], 1), d = mfdim(mf));
  if (d == 0, return(0));
  my(cp = Mod(1, l) * charpoly(mfheckemat(mf, l)), v = 0);
  while (v < d && polcoef(cp, v) == 0, v++);
  d - v;
}
part5(K) = {
  foreach ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31], l,
    my(P = lcm(l - 1, 2), oc = vector(K, k, if (k % 2 == 0 && k >= 4, ordcount(k, l), -1)), g1 = mfdim([l, 2, -1], 1), per);
    for (k = 4, K - P, if (k % 2 == 0 && oc[k] != oc[k + P], error("periodicity at l = ", l, ", k = ", k)));
    per = sum(k = K - P + 1, K, if (k % 2 == 0, oc[k], 0));
    if (l <= 7 && vecmax(oc) > 0, error("ordinary form at l = ", l));
    if (l >= 5 && per != (mfdim([l, 2], 1) + g1) / 2, error("period sum at l = ", l));
    printf("5. l = %2d: genus X_1(l) = %d; ordinary counts periodic in k mod %d for 4 <= k <= %d; sum over one period of even k = %d; weights 12..30: %s\n",
      l, g1, P, K, per, vector(10, i, oc[10 + 2 * i])));
}

\\ 6. Ogg: all supersingular j-invariants of characteristic p lie in F_p exactly for the 15 primes dividing |Monster|.
\\    The number of supersingular j is h(p), the class number of the maximal order of B_{p,oo} (our Brandt modules).
sscount(p) = {
  my(c = 0);
  for (j = 0, p - 1,
    my(E = if (j == 0, ellinit([0, 0, 0, 0, 1], p), if (j == 1728 % p, ellinit([0, 0, 0, 1, 0], p), ellinit([0, 0, 0, 3 * j * (1728 - j), 2 * j * (1728 - j)^2], p))));
    if (ellap(E, p) % p == 0, c++));
  c;
}
part6(P) = {
  my(monster = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71], hit = List());
  forprime (p = 5, P,
    my(h = p \ 12 + [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0][p % 12], c = sscount(p));
    if (c == h, listput(hit, p)));
  hit = Vec(hit);
  if (hit != select(x -> x >= 5, monster), error("Ogg ", hit));
  printf("6. primes 5 <= p <= %d with every supersingular j in F_p: %s (the Monster primes >= 5)\n", P, hit);
}

\\ 7. The balance: sum_{k even, 4 <= k <= l + 1} dim S_k(SL2(Z)) = (g0(l) + g1(l))/2 for every prime 5 <= l <= P
\\    (g0, g1 the genera of X_0(l), X_1(l)).  With Hida's periodicity, the number of l-non-ordinary level-1 eigenforms of
\\    weight <= l + 1 equals the number of ordinary weight-2 slots on Gamma_1(l) that are missing.
dimS1(k) = if (k < 12 || k % 2, 0, k \ 12 - (k % 12 == 2));
part7(P) = {
  forprime (l = 5, P,
    if (sum(k = 4, l + 1, if (k % 2 == 0, dimS1(k), 0)) != (mfdim([l, 2], 1) + mfdim([l, 2, -1], 1)) / 2, error("balance at ", l)));
  printf("7. sum_{4 <= k <= l+1} dim S_k(SL2(Z)) = (genus X_0(l) + genus X_1(l))/2 for every prime 5 <= l <= %d\n", P);
}

runall() = {
  part1(1500); part2(100000); part3(1500); part4(11); part5(140); part6(400); part7(3000);
  print("ALL NON-ORDINARY / LEECH CHECKS PASSED");
}
