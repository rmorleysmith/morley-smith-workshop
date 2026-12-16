\\ Gross sums against BSD for the curve and its twist (VOLUMES-PACKAGE §8).  Floats are looked at, not asserted:
\\ Sha_an is rounded.  For each nonzero Lean instance [p, q, s, n] of gross_rows.gp (E optimal of conductor p,
\\ E^D its twist by D = -q), it prints s^2 * tors(E) * tors(E^D)^2 / (Sha(E) c(E) Sha(E^D) c(E^D)), which is 4 at
\\ all 63 nonzero pairs (16 Dec 2026): (s/2)^2 = Sha(E) c(E) Sha(E^D) c(E^D) / (tors(E) tors(E^D)^2).
\\ Run from this folder:  gp -q gross_sha_lookup.gp   (or through cypari2's read()).
default(realprecision, 30);
base = Map([11, [0,-1,1,-10,-20]; 17, [1,-1,1,-1,-14]; 19, [0,1,1,-9,-15]; 67, [0,1,1,-12,-21]; 73, [1,-1,0,4,-3]; 89, [1,1,0,4,5]; 109, [1,-1,0,-8,-7]; 113, [1,1,1,3,-4]]);
shaan(E) = {
  my(L = lfun(lfuncreate(E), 1), om = E.omega[1] * if (E.disc > 0, 2, 1), c = ellglobalred(E)[3], t = elltors(E)[1]);
  [L * t^2 / (om * c), c, t];
}
rows = readvec("gross_rows.gp");
{
my(cur = 0, E, sE);
for (i = 1, #rows,
  my(p = rows[i][1], q = rows[i][2], s = rows[i][3]);
  if (p != cur, cur = p; E = ellinit(mapget(base, p)); sE = shaan(E));
  if (s == 0, next);
  my(Et = ellinit(ellminimalmodel(ellinit(elltwist(E, -q)))), sT = shaan(Et));
  my(R = s^2 * sE[3] * sT[3]^2 / (round(sE[1]) * sE[2] * round(sT[1]) * sT[2]));
  printf("%4d %4d  s=%3d  Sha(E^D)=%-3d c(E^D)=%-2d tors(E^D)=%d | Sha(E)=%d c(E)=%d tors(E)=%d | s^2 tE tD^2/(ShaE cE ShaD cD) = %s  [Sha_an(E^D) float %.6f]\n", p, q, s, round(sT[1]), sT[2], sT[3], round(sE[1]), sE[2], sE[3], R, sT[1]));
}
