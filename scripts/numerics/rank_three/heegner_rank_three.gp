\\ Rank three by Heegner points (docs/RANK-THREE.md).  For an optimal curve E of prime conductor N and a
\\ fundamental D < 0 with the Heegner hypothesis (D a square mod 4N), the Heegner point is
\\   y_D = sum over the h(D) classes of phi(tau_Q),   phi(tau) = sum_n a_n/n q^n  in  C/Lambda_E,
\\ with one form Q = [A, B, C] per class, N | A, B = beta (mod 2N).  Gross-Zagier: L'(E/K, 1) = c * h(y_D), with
\\ L(E/K, s) = L(E, s) L(E^D, s).  So, for E of rank 0 (sign +1), the twist E^D (sign -1) has analytic rank >= 3
\\ exactly when y_D is torsion; for E of sign -1, L'(E, 1) = 0 exactly when y_D is torsion and L(E^D, 1) != 0.
\\ Curves are given by their Weierstrass coefficients (PARI elldata is not needed).
\\ Floats are looked at (torsion order found by rounding), the analytic ranks are PARI's.

default(realprecision, 60);

heegnerforms(N, D) = {
  my(h = qfbclassno(D), beta = -1, L = List(), R = List(), a = 0);
  for (b = 0, 2 * N - 1, if ((b^2 - D) % (4 * N) == 0, beta = b; break));
  if (beta < 0, error("no Heegner root"));
  while (#L < h,
    a++; my(A = N * a);
    forstep (B = beta - 2 * N * ceil(A / N), A, 2 * N,
      if (abs(B) <= A && (B^2 - D) % (4 * A) == 0,
        my(C = (B^2 - D) / (4 * A));
        if (gcd([A, B, C]) == 1,
          my(r = qfbred(Qfb(A, B, C)));
          if (!setsearch(Set(R), r), listput(R, r); listput(L, [A, B, C]))))));
  Vec(L);
}

\\ the Heegner point as [x, y] with z = x w1 + y w2, together with the smallest m <= 120 making m z a lattice point
heegnerz(E, N, D) = {
  my(F = heegnerforms(N, D), taus = [(-f[2] + sqrt(D)) / (2 * f[1]) | f <- F]);
  my(imin = vecmin([imag(t) | t <- taus]), M = ceil(70 / (2 * Pi * imin)), an = ellan(E, M), z = 0);
  for (i = 1, #taus, my(q = exp(2 * Pi * I * taus[i])); z += sum(n = 1, M, an[n] / n * q^n));
  my(w = E.omega, xy = matsolve([real(w[1]), real(w[2]); imag(w[1]), imag(w[2])], [real(z), imag(z)]~));
  my(m = 0);
  for (k = 1, 120, my(v = k * xy); if (abs(v[1] - round(v[1])) + abs(v[2] - round(v[2])) < 1e-25, m = k; break));
  [#F, M, xy~, m];
}

isheegnerD(N, D) = isfundamental(D) && D < -4 && gcd(D, N) == 1 && issquare(Mod(D, 4 * N));

\\ the twist family of a rank-0 curve: for every Heegner D in [-X, -5], torsion of y_D against the analytic rank of E^D
family(lbl, ai, X) = {
  my(E = ellinit(ai), N = ellglobalred(E)[1], out = List(), bad = 0);
  for (d = 5, X, my(D = -d);
    if (isheegnerD(N, D),
      my(H = heegnerz(E, N, D), Et = ellinit(elltwist(E, D)), ar = ellanalyticrank(Et)[1]);
      my(tors = (H[4] > 0));
      if (tors != (ar >= 3), bad++);
      if (tors || ar >= 3, listput(out, [D, H[1], H[4], ar]))));
  printf("%s: Heegner D in [-%d, -5]: rank >= 3 twists (D, h(D), torsion order of y_D, analytic rank) = %s; mismatches %d\n",
    lbl, X, Vec(out), bad);
  if (bad, error("torsion of y_D and rank >= 3 disagree for ", lbl));
}

\\ 5077a1 itself (sign -1): y_D torsion for every Heegner D tried, while L(E^D, 1) != 0
rank3curve(lbl, ai, X) = {
  my(E = ellinit(ai), N = ellglobalred(E)[1], res = List());
  printf("%s: root number %d, analytic rank %s, ellrank %s\n", lbl, ellrootno(E), ellanalyticrank(E), ellrank(E)[1..2]);
  for (d = 5, X, my(D = -d);
    if (isheegnerD(N, D),
      my(H = heegnerz(E, N, D), Et = ellinit(elltwist(E, D)), LD = ellanalyticrank(Et));
      listput(res, [D, H[1], H[4], LD[1], LD[2]]);
      if (H[4] == 0, error("y_D not torsion at ", D))));
  printf("  Heegner D (D, h(D), torsion order of y_D, analytic rank of E^D, L(E^D,1)): %s\n", Vec(res));
}

runall() = {
  rank3curve("5077a1", [0, 0, 1, -7, 6], 250);
  family("11a1", [0, -1, 1, -10, -20], 1500);
  family("17a1", [1, -1, 1, -1, -14], 1200);
  family("19a1", [0, 1, 1, -9, -15], 1200);
  family("37b1", [0, 1, 1, -23, -50], 800);
  family("67a1", [0, 1, 1, -12, -21], 600);
  family("109a1", [1, -1, 0, -8, -7], 500);
  print("ALL RANK-THREE HEEGNER CHECKS PASSED");
}
