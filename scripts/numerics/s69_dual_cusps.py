r"""S69 stage 5(c): the dual Shimura integral, cusp by cusp.

The functional equation of stage 5(b) is Lambda_I(phi_eta, 2 - s) = 144^{-1} Lambda_I(phi', s), with
phi'(c, d) = 144 [144 | d] G(c), G(c) = sum_{r mod 144} eta(r) e(rc/144) (Lean: DualWeight). So
Lambda_I(phi', s) = 144^2 pi^{-s} Gamma(s) J(s), J(s) = int_{Gamma_0(144)\H} f1 conj(f2) y^2 S(z) dmu,
S(z) = sum_{(c,d)} G(c) conj(cz + d) y^s |cz + d|^{-2s}.

Unfolding. Write (c, d) = m (c0, d0) with (c0, d0) primitive, the bottom row of tau in SL2(Z); group
the tau by the cusp kappa = tau^{-1}(oo) of Gamma_0(144). With h = width and (f | tau^{-1})(z) =
sum_lam alpha_lam e(lam z), (f2 | tau^{-1}) = sum beta_lam e(lam z):
    J(s) = 2 Gamma(s+1) (4 pi)^{-s-1} D'(s),
    D'(s) = sum_kappa A_kappa(s) h_kappa sum_lam alpha_lam conj(beta_lam) lam^{-s-1},
    A_kappa(s) = sum_{m >= 1} m^{1-2s} G(-m c_kappa).
The functional equation with W = -1 (Lambda(psi, 4 - s) = W Lambda(psi, s), conductor 20736) is equivalent to
    D'(s) = -144 L(psi, s + 1),
i.e. for every N:   sum_{kappa, m, lam: m^2 lam = N} G(-m c_kappa) m^3 h_kappa alpha_lam conj(beta_lam) = -144 psi_N.
(Here Lambda_I(phi_eta, s) = (144^{s-1}/4) Lambda(psi, s + 1), from shimuraLambda_eta_eq and the stage-0 identity.)

What is computed (floats at 80 digits with PARI; printed, not asserted):
- eta(gamma tau) = exp(pi i ((a+d)/(12c) - s(d,c))) e^{-pi i/4} sqrt(c tau + d) eta(tau), checked against PARI's eta;
- f | gamma for every eta quotient f and gamma in SL2(Z), c > 0, exactly in form: delta gamma = gamma' U with U upper
  triangular, so f | gamma = const * prod eta((A z + B)/D)^{r}, expanded as PARI power series;
- the cusp table of Gamma_0(144): width, first m with G(-m c) != 0, exponent classes of f1 | tau^{-1}, f2 | tau^{-1};
- the identity above for N <= NMAX: only the six width-one cusps 1/12, 5/12, 7/12, 11/12, 1/36, 7/36 contribute;
- the structure there: f2 | gamma = chi_{-3}(d) f2, and f1 | gamma = u g1 + v g5 (g1, g5 the parts of f1 on n = 1, 5
  mod 12); f2 lives on n = 1, 3, 7, 9 mod 12, so only u pairs, and the sum of chi_{-3}(d) u is -2i over the four
  cusps of denominator 12 and -2i over the two of denominator 36. With A_12 = -24i L(2s-1, chi_{-4})(1 + 3^{2-2s}) and
  A_36 = -48i L(2s-1, chi_{-4}) this gives -48 L(...)(1 + 9 * 9^{-s}) - 96 L(...) = -144 L(2s-1, eta) (eta = chi_{-4}
  with the 3-part removed), times sum a_n b_n n^{-s-1}: the right side;
- the support facts behind it: a_n lives on n = 1, 5 mod 12, real on 1 and imaginary on 5 (so f1(z + 1/4) = i f1,
  f1(z + 1/3) = -f1/2 + (i sqrt 3/2) conj-coefficient f1); b_n lives on n = 1, 3, 7, 9 mod 12 with b_{3n} = b_3 b_n;
- the Fricke involution: f1 | W_144 = -((1 + i sqrt 2)/sqrt 3) conj-coefficient f1 (Lean: EtaFricke.f1Form_fricke).

Run: ~/Math/.venv/bin/python scripts/numerics/s69_dual_cusps.py [NMAX]
"""
import sys
from fractions import Fraction as Fr
from math import gcd

import cypari2

pari = cypari2.Pari()
pari.set_real_precision(80)
pari.allocatemem(2 * 10 ** 9)
pari('etamult(a,b,c,d)=exp(Pi*I*((a+d)/(12*c)-sumdedekind(d,c)))*exp(-Pi*I/4)')
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 150

rF1 = {3: 2, 6: -1, 12: 2, 36: -2, 72: 5, 144: -2}
rF2 = {12: 2, 24: -1, 48: 2, 9: -2, 18: 5, 36: -2}
rF3 = {3: 2, 6: -1, 12: 2, 4: -2, 8: 5, 16: -2}
rF4 = {12: 2, 24: -1, 48: 2, 1: -2, 2: 5, 4: -2}
r2 = {2: 3, 6: 3}
W24 = pari('exp(2*Pi*I/24)')
SQM2 = W24 ** 3 + W24 ** 9                     # sqrt(-2)
F1COMB = [(rF1, 1 - SQM2 / 2), (rF2, 2 - SQM2), (rF3, SQM2 / 2), (rF4, SQM2)]
F1CONJ = [(rF1, 1 + SQM2 / 2), (rF2, 2 + SQM2), (rF3, -SQM2 / 2), (rF4, -SQM2)]


def egcd(a, b):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def slash_eta(r, g, lam_max):
    """(f | g)(z) for f = prod eta(delta z)^{r_delta}, g = (a, b, c, d), c > 0: dict lam -> coefficient of e(lam z)."""
    a, b, c, d = g
    const = pari(1)
    lam0 = Fr(0)
    facs = []
    for dl, rr in r.items():
        A, x, y = egcd(dl * a, c)
        B = x * dl * b + y * d
        D = -(c // A) * dl * b + (dl * a // A) * d
        assert A * D == dl
        k0 = B // D
        B -= k0 * D
        gi = [[x + k0 * (c // A), y - k0 * (dl * a // A)], [-(c // A), dl * a // A]]
        gp = [[gi[1][1], -gi[0][1]], [-gi[1][0], gi[0][0]]]
        assert gp[1][0] == c // A > 0
        mult = pari('etamult(%d,%d,%d,%d)' % (gp[0][0], gp[0][1], gp[1][0], gp[1][1]))
        const *= (mult / pari('sqrt(%d)' % D)) ** rr * pari('exp(2*Pi*I*%d*%d/(24*%d))' % (rr, B, D))
        lam0 += Fr(rr * A, 24 * D)
        facs.append((A, B, D, rr))
    L = 1
    for A, B, D, rr in facs:
        den = Fr(A, D).denominator
        L = L * den // gcd(L, den)
    T = int((lam_max - lam0) * L) + 2
    if T < 1:
        return {}
    ser = pari('1 + O(t^%d)' % T)
    for A, B, D, rr in facs:
        e = int(Fr(A, D) * L)
        P = pari('eta(X + O(X^%d))^%d' % (T // e + 2, rr))
        ser = ser * pari.subst(P, 'X', pari('exp(2*Pi*I*%d/%d)*t^%d' % (B, D, e)))
    out = {}
    for j in range(T):
        lam = lam0 + Fr(j, L)
        if lam > lam_max:
            break
        co = pari.polcoef(ser, j, 't') * const
        if abs(co) > 1e-40:
            out[lam] = co
    return out


def comb_slash(comb, g, lam_max):
    out = {}
    for r, cf in comb:
        for k, v in slash_eta(r, g, lam_max).items():
            out[k] = out.get(k, 0) + cf * v
    return {k: v for k, v in out.items() if abs(v) > 1e-40}


def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def chi3(n):
    return 0 if n % 3 == 0 else (1 if n % 3 == 1 else -1)


def eta_w(n):
    return 0 if n % 3 == 0 else chi4(n)


GTAB = [sum(eta_w(r) * pari('exp(2*Pi*I*%d/144)' % ((r * cc) % 144)) for r in range(144)) for cc in range(144)]
print('1. G(12K) / (24 i) for K = 0..11 (Lean: gaussEta_twelve_mul gives chi4(K)(1 - 3[3 | K])):',
      [int(pari.round(pari.imag(GTAB[12 * K]) / 24)) for K in range(12)])
print('   G(c) = 0 unless 12 | c: max |G(c)| over c not divisible by 12:',
      float(max(abs(GTAB[cc]) for cc in range(144) if cc % 12)))

print('2. eta multiplier vs PARI eta at tau = 0.3 + 1.1i, |ratio - 1|:')
for g in [(0, -1, 1, 0), (2, 1, 7, 4), (5, -2, 8, -3), (7, 3, 9, 4)]:
    v = pari('my(t=0.3+1.1*I,w=(%d*t+%d)/(%d*t+%d)); eta(w,1)/(etamult(%d,%d,%d,%d)*sqrt(%d*t+%d)*eta(t,1))'
             % (g[0], g[1], g[2], g[3], g[0], g[1], g[2], g[3], g[2], g[3]))
    print('   ', g, float(abs(v - 1)))

GINF = (1, 0, 144, 1)                  # in Gamma_0(144): the expansion at infinity
a_ser = comb_slash(F1COMB, GINF, NMAX)
b_ser = slash_eta(r2, GINF, NMAX)
an = [0] * (NMAX + 1)
bn = [0] * (NMAX + 1)
for k, v in a_ser.items():
    an[int(k)] = v
for k, v in b_ser.items():
    bn[int(k)] = v
print('3. f1 = q + ...: support of a_n mod 12:', sorted({n % 12 for n in range(1, NMAX + 1) if abs(an[n]) > 1e-30}),
      '; max |Im a_n| for n = 1 (12):', float(max(abs(pari.imag(an[n])) for n in range(1, NMAX + 1) if n % 12 == 1)),
      '; max |Re a_n| for n = 5 (12):', float(max(abs(pari.real(an[n])) for n in range(1, NMAX + 1) if n % 12 == 5)))
print('   f2 = q - 3q^3 + ...: support of b_n mod 12:',
      sorted({n % 12 for n in range(1, NMAX + 1) if abs(bn[n]) > 1e-30}),
      '; max |b_{3n} - b_3 b_n|:', float(max(abs(bn[3 * n] - bn[3] * bn[n]) for n in range(1, NMAX // 3 + 1))))

psi = [0] * (NMAX + 1)                # L(psi, s) = (1 + 27 9^{-s}) L(2s - 3, chi_{-4}) sum a_n b_n n^{-s}
for n in range(1, NMAX + 1):
    for m in range(1, NMAX + 1):
        if n * m * m > NMAX:
            break
        for e in (0, 1):
            nn = n * m * m * 9 ** e
            if nn <= NMAX:
                psi[nn] += an[n] * bn[n] * chi4(m) * m ** 3 * 27 ** e

cusps = []
for c in [dd for dd in range(1, 145) if 144 % dd == 0]:
    gg = gcd(c, 144 // c)
    seen = set()
    for a in range(1, 10 * c * gg + 2):
        if gcd(a, c) != 1 or a % gg in seen or (gg > 1 and gcd(a % gg, gg) != 1):
            continue
        seen.add(a % gg)
        _, x, y = egcd(a, c)
        cusps.append((a, -y, c, x))
print('4. the %d cusps of Gamma_0(144): a/c, width h, first m with G(-mc) != 0, exponent classes mod 1 of '
      'f1|tau^-1 and f2|tau^-1, common exponents up to N/m0^2' % len(cusps))
coef = {}
contrib = []
for (a, b, c, d) in cusps:
    h = 144 // gcd(c * c, 144)
    ms = [m for m in range(1, 145) if abs(GTAB[(-m * c) % 144]) > 1e-30]
    if not ms:
        print('    %d/%d  h=%d  G(-mc) = 0 for every m' % (a, c, h))
        continue
    m0 = ms[0]
    lam_max = Fr(NMAX, m0 * m0)
    al = comb_slash(F1COMB, (a, b, c, d), lam_max)
    be = slash_eta(r2, (a, b, c, d), lam_max)
    common = [k for k in al if k in be]
    cl1 = sorted({str(k - k.numerator // k.denominator) for k in al})
    cl2 = sorted({str(k - k.numerator // k.denominator) for k in be})
    print('    %d/%d  h=%d  m0=%d  f1: %s  f2: %s  common: %d' % (a, c, h, m0, cl1, cl2, len(common)))
    if common:
        contrib.append((a, b, c, d))
    for lam in common:
        for m in range(1, NMAX + 1):
            nn = lam * m * m
            if nn > NMAX:
                break
            gm = GTAB[(-m * c) % 144]
            if abs(gm) > 1e-30:
                coef[nn] = coef.get(nn, 0) + gm * m ** 3 * h * al[lam] * pari.conj(be[lam])
bad = max([abs(v) for k, v in coef.items() if k.denominator != 1] + [0])
dev = max(abs(coef.get(Fr(n), 0) + 144 * psi[n]) for n in range(1, NMAX + 1))
print('5. sum over cusps vs -144 psi_N, N <= %d: max deviation %.3e; non-integral exponents: max %.3e'
      % (NMAX, float(dev), float(bad)))
print('   N, psi_N for psi_N != 0:', [(n, int(pari.round(pari.real(psi[n])))) for n in range(1, NMAX + 1)
                                       if abs(psi[n]) > 1e-20])
print('   contributing cusps:', ['%d/%d' % (g[0], g[2]) for g in contrib])

print('6. at the contributing cusps, f2|gamma / f2 and f1|gamma = u g1 + v g5:')
tot = {12: 0, 36: 0}
for g in contrib:
    al = comb_slash(F1COMB, g, 40)
    be = slash_eta(r2, g, 40)
    rb = be[Fr(1)] / b_ser[Fr(1)]
    u = al[Fr(1)] / a_ser[Fr(1)]
    v = al[Fr(5)] / a_ser[Fr(5)]
    dev_u = max(abs(al[k] / a_ser[k] - (u if int(k) % 12 == 1 else v)) for k in al)
    dev_b = max(abs(be[k] / b_ser[k] - rb) for k in be)
    tot[g[2]] += rb * u
    print('    %d/%d: f2 ratio %s (chi_{-3}(d) = %d), u = %.12f%+.12fi, v = %.12f%+.12fi; deviations %.1e, %.1e'
          % (g[0], g[2], pari.round(pari.real(rb)), chi3(g[3]), float(pari.real(u)), float(pari.imag(u)),
             float(pari.real(v)), float(pari.imag(v)), float(dev_u), float(dev_b)))
print('   (for denominator 12: u = -1/(2 sqrt 3) + i(sqrt(2/3) - 1/2) or its partner with -1/2 -> +1/2)')
print('   sum of chi_{-3}(d) u over denominators 12 and 36:', [complex(pari.round(t * 10 ** 20) / 10 ** 20)
                                                             for t in (tot[12], tot[36])])

fw = {k * 144: 144 * v for k, v in comb_slash(F1COMB, (0, -1, 1, 0), Fr(60, 144)).items()}
lam_fr = pari('-(1 + I*sqrt(2))/sqrt(3)')
print('7. Fricke: max |(f1|W_144)_n - lambda conj(a_n)|, n <= 60, lambda = -(1 + i sqrt 2)/sqrt 3:',
      float(max(abs(fw.get(k, 0) - lam_fr * pari.conj(a_ser.get(k, 0))) for k in set(fw) | {Fr(n) for n in range(1, 61)}
                if k <= 60)))
