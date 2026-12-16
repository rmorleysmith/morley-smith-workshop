\\ Sums of k squares: theta^k = divisor-sum (Eisenstein) part + cusp part on Gamma_0(4) (VOLUMES-PACKAGE §10).
\\ Exact rationals.  Asserts, for even k = 2w <= 32:
\\   - k <= 8: no cusp part (Jacobi's divisor-sum formulas);
\\   - the denominator of the Eisenstein part is numerator((2^w - 1) B_w / w) for w even, and the Euler number |E_{w-1}|
\\     for w odd (= numerator of 2 L(1 - w, chi_{-4}) up to sign): 17, 31, 691, 43*127, 257*3617 and 5, 61, 1385, ...;
\\   - k = 10: cusp part = (8/5) sum_{alpha in Z[i]} alpha^4 q^{N alpha} (Liouville);
\\   - k = 12: cusp part = 16 eta(2z)^12 (the weight-6 newform of level 4).
\\ Run under cypari2: read("sums_of_squares_split.gp"); checkall()
split(k) = {
  my(F = mfpow(mfTheta(), k), P = mfparams(F), full = mfinit([P[1], P[2], P[3]], 4), dE = mfdim([P[1], P[2], P[3]], 3));
  my(c = mftobasis(full, F), B = mfbasis(full));
  [mflinear(B, vector(#B, i, if (i <= dE, c[i], 0))), mflinear(B, vector(#B, i, if (i > dE, c[i], 0))), mfdim([P[1], P[2], P[3]], 1)];
}
checkall() = {
  my(M = 300);
  for (w = 1, 16,
    my(S = split(2 * w), ce = mfcoefs(S[1], M), cc = mfcoefs(S[2], M), den = denominator(ce), want);
    want = if (w % 2 == 0, numerator((2^w - 1) * bernfrac(w) / w), abs(eulerfrac(w - 1)));
    if (w <= 4, if (S[3] != 0 || cc != vector(M + 1), error("cusp part at k = ", 2 * w)));
    if (w >= 2 && abs(numerator(want)) != den, error("denominator at k = ", 2 * w, ": ", den, " vs ", want));
    printf("k = %2d: dim cusp %d, denominator of the divisor-sum part %d %s\n", 2 * w, S[3], den, if (den > 1, Str("= ", factor(den)), "")));
  my(S10 = split(10)[2], S12 = split(12)[2], a4 = vector(M + 1), e12 = mfcoefs(mffrometaquo([2, 12]), M));
  for (a = -20, 20, for (b = -20, 20, my(n = a^2 + b^2); if (n <= M, a4[n + 1] += real((a + b * I)^4))));
  if (mfcoefs(S10, M) != 8 / 5 * a4, error("k = 10"));
  if (mfcoefs(S12, M) != 16 * e12, error("k = 12"));
  print("k = 10: cusp part = (8/5) sum alpha^4 q^{N alpha} over Z[i];  k = 12: cusp part = 16 eta(2z)^12  (to q^", M, ")");
  print("ALL SUMS-OF-SQUARES CHECKS PASSED");
}
