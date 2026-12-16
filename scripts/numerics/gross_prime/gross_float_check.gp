\\ Rows [N, q, s, n] from the Lean instances, one per line in gross_rows.gp, extracted from
\\ tau-track/TauTrack/GrossPrime/Q*GrossPrimeD.lean (gross_formula_{N}_m{q}: sqrt q L(f,1)L(f x chi_-q,1) = 2 pi^2 <f,f> s^2/n).
\\ <f,f> is the integral over Gamma_0(N)\\H; PARI's mfpetersson is <f,f>/(N+1).
\\ Independent float check of the Lean Gross's-formula instances (floats looked at, not asserted).
default(realprecision, 30);
E11 = ellinit([0,-1,1,-10,-20]); w = E11.omega;
area11 = abs(imag(w[1] * conj(w[2])));
side(N) = {
  my(mf = mfinit([N, 2], 0), B = mfeigenbasis(mf), out = List());
  for (i = 1, #B,
    my(F = B[i], c = mfcoefs(F, 30));
    if (type(c[3]) != "t_INT", next);
    my(L = lfunmf(mf, F), v = lfun(L, 1));
    if (abs(v) < 1e-10, next);
    listput(out, [F, v, mfpetersson(mfsymbol(mf, F)), c[3]]));
  Vec(out);
}
twistL(F, N, D) = {
  my(M = ceil(40 * sqrt(N * D^2)) + 200, A = mfcoefs(F, M));
  my(L = lfuncreate([vector(M, m, A[m + 1] * kronecker(D, m)), 0, [0, 1], 2, N * D^2, 1]));
  lfun(L, 1);
}
s11 = side(11); scale = (area11 / (4 * Pi^2)) / s11[1][3];
print("level 11: area/(4 pi^2) = ", area11 / (4 * Pi^2), ";  mfpetersson = ", s11[1][3], ";  ratio = ", scale);
rows = readvec("gross_rows.gp");
worst = 0.;
{
forvec(lv = [[1, 1]], 0);
my(levels = Set(vector(#rows, i, rows[i][1])));
for (j = 1, #levels,
  my(N = levels[j], S = side(N));
  for (k = 1, #S,
    my(F = S[k][1], LF = S[k][2], pet = S[k][3] * (N + 1), ok = 0, bad = 0);
    for (i = 1, #rows,
      my(r = rows[i]); if (r[1] != N, next);
      my(q = r[2], s = r[3], n = r[4], Lt = twistL(F, N, -q));
      my(lhs = sqrt(q) * LF * Lt, rhs = 2 * Pi^2 * pet * s^2 / n);
      my(good = if (s, abs(lhs / rhs - 1) < 1e-8, abs(Lt) < 1e-12));
      if (s, worst = max(worst, abs(lhs / rhs - 1)));
      if (good, ok++, bad++; print("   MISMATCH N=", N, " D=-", q, " lhs=", lhs, " rhs=", rhs)));
    print("N=", N, " (a2 = ", S[k][4], "): ", ok, " agree, ", bad, " disagree")));
print("worst relative error over the nonzero cases: ", worst);
}
