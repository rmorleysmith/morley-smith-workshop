"""Generate tau-track/TauTrack/RankLadder/Rung1/Twist11m{q}.lean (q = 19, 43) and assert its certificate.

Usage: python gen_twist11_rung1.py 19 <output.lean>.  All certificate inequalities are asserted in
exact rational arithmetic (fractions.Fraction); mpmath is used only to choose the rational enclosures.
"""
from fractions import Fraction as Fr
from mpmath import mp, sqrt, pi, exp, floor, ceil, mpf, e1
from math import factorial
import sys
mp.dps = 60
q = int(sys.argv[1]); out = sys.argv[2]
P = {19: dict(n=5, a4=-3730, a6=157593, r=-6, t=10, rW=-24, M=60, T2=0, T1=25, dd=5, k=8),
     43: dict(n=11, a4=-19106, a6=1834807, r=-14, t=22, rW=-56, M=200, T2=12, T1=57, dd=6, k=32)}[q]
N = 11 * q * q
# curve data
a1, a2, a3, a4, a6 = 0, 1, 1, P['a4'], P['a6']
b2 = a1*a1 + 4*a2; b4 = 2*a4 + a1*a3; b6 = a3*a3 + 4*a6
b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
Delta = -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6
c4 = b2*b2 - 24*b4
assert Delta == -(11**5 * q**6), Delta
assert c4 % (q*q) == 0 and c4 % 11 != 0
assert (11 + P['k']) % q == 0
# twist (1, n) of curve11a2 = [0,-1,1,-10,-20], then change (1, r, 0, t) to min model
d = 1 - 4*P['n']; assert d == -q
tw = [0, d*(-1) - P['n']*0, d*1*1, d*d*(-10), d**3*(-20) - d*d*P['n']*1]
def change(E, u, r, s, t):
    A1, A2, A3, A4, A6 = E
    B2 = A1*A1 + 4*A2; B4 = 2*A4 + A1*A3; B6 = A3*A3 + 4*A6
    na1 = Fr(A1 + 2*s, u)
    na2 = Fr(A2 - s*A1 + 3*r - s*s, u**2)
    na3 = Fr(A3 + r*A1 + 2*t, u**3)
    na4 = Fr(A4 - s*A3 + 2*r*A2 - (t + r*s)*A1 + 3*r*r - 2*s*t, u**4)
    na6 = Fr(A6 + r*A4 + r*r*A2 + r**3 - t*A3 - t*t - r*t*A1, u**6)
    return [na1, na2, na3, na4, na6]
assert change(tw, 1, P['r'], 0, P['t']) == [0, 1, 1, P['a4'], P['a6']], change(tw, 1, P['r'], 0, P['t'])
W = [0, -4*(-q), 0, -160*q*q, -1264*(-q)**3]
assert change(W, 2, P['rW'], 0, 4) == [0, 1, 1, P['a4'], P['a6']], change(W, 2, P['rW'], 0, 4)
# coefficients of 11a1 and the twist
M = P['M']
M0 = M + 1
c = [0]*(M0 + 1); c[0] = 1
for nn in range(1, M0 + 1):
    for kk in (nn, 11*nn):
        if kk <= M0:
            for _ in range(2):
                for i in range(M0, kk - 1, -1): c[i] -= c[i - kk]
a = [0] + c[:M0]
def eulerChi(qq, m):
    if m % qq == 0: return 0
    return 1 if pow(m % qq, qq // 2, qq) == 1 else -1
v = [eulerChi(q, m) * a[m] for m in range(M + 1)]
assert v[1] == 1
# enclosures
s = sqrt(N); S = 10**7
s_lo = Fr(int(floor(s*S)), S); s_hi = Fr(int(ceil(s*S)), S)
assert s_lo**2 < N < s_hi**2
pil = Fr(3141592, 10**6); pih = Fr(3141593, 10**6)
X = 10**9
xl = 2*pil/s_hi; xh = 2*pih/s_lo
x_lo = Fr(int(floor(mpf(xl.numerator)/xl.denominator*X)), X)
x_hi = Fr(int(ceil(mpf(xh.numerator)/xh.denominator*X)), X)
assert x_lo*s_hi <= 2*pil and 2*pih <= x_hi*s_lo and x_lo < x_hi
D = 10**P['dd']
u = Fr(int(floor(D/(mpf(x_hi.numerator)/x_hi.denominator))), D)
u2 = Fr(int(ceil(D/(mpf(x_lo.numerator)/x_lo.denominator))), D)
assert u*x_hi <= 1 and u2*x_lo >= 1 and u > 0
def taylor(y, n): return sum(Fr(y)**kk/factorial(kk) for kk in range(n))
def rem(y, n): return abs(Fr(y))**n*Fr(n + 1, factorial(n)*n)
lo = taylor(-x_hi, 8) - rem(x_hi, 8); hi = taylor(-x_lo, 8) + rem(x_lo, 8)
qq = Fr(int(floor(mpf(lo.numerator)/lo.denominator*D)), D)
qq2 = Fr(int(ceil(mpf(hi.numerator)/hi.denominator*D)), D)
assert qq <= lo and hi <= qq2 and qq2 < 1 and qq >= 0
l2 = Fr(693147, 10**6); l2h = Fr(693148, 10**6)
def chordLow(u, u2, q, q2, k):
    return q**(2**k)*(k*u + u**2/2**k) - q2**(2**(k + 1))*((k + 1)*u2 + u2**2/2**k)
cs = sum(chordLow(u, u2, qq, qq2, k) for k in range(5))
assert cs >= 0
ell = l2*cs
def kexp(m): return 2 if m <= P['T2'] else (1 if m <= P['T1'] else 0)
def Aj(j): return j*l2h - 1 + Fr(1, 2**j)
def Uf(m): return qq2**m*(Aj(kexp(m))*u2/m + u2**2/(Fr(2)**kexp(m)*m**2)) if m > 0 else Aj(kexp(0))*0
lhs = 1*u2**2*qq2**(M + 1)/(1 - qq2) - sum(min(Fr(v[m]), 0)*Uf(m) for m in range(2, M + 1))
assert lhs < ell, (float(lhs), float(ell))
print("q", q, "margin", float(ell - lhs), "ell", float(ell), "lhs", float(lhs), file=sys.stderr)
# true J(x) vs ell sanity, true series
x = 2*pi/sqrt(N)
assert mpf(ell.numerator)/ell.denominator < e1(x)/x
def L(fr): return f"{fr.numerator} / {fr.denominator}" if fr.denominator != 1 else f"{fr.numerator}"
vlist = ", ".join(str(t) for t in v)
Lprime = {19: '7.5139', 43: '11.8814'}[q]
qn = P['n']
txt = f'''/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung1.Level11
import TauTrack.RankLadder.Rule
import TauTrack.RankTwoTwist.P11m47.WeakBSD
import TauTrack.TwistFamily.JBounds
import TauTrack.S56.ShaTransfer

/-!
# Rung `1` at level `11`: weak BSD for `11a1 ⊗ χ₋{q}`

`E = 11a1 ⊗ χ₋{q} : y² + y = x³ + x² {"+" if a4 >= 0 else "−"} {abs(a4)}x + {a6}` (`curveE`, a minimal model), of discriminant
`−11⁵ · {q}⁶` and conductor `{N} = 11 · {q}²`, is TauCeti's integral twist of `curve11a2` by
`(t, n) = (1, {qn})` after the change of variables `(1, {P['r']}, 0, {P['t']})` (`varT_smul`), and the descent model
`E^{{(−{q})}} = S48.twistModel (−{q})` after `(2, {P['rW']}, 0, 4)` (`varW_smul`).

* `LFunction_EQ`: **`aₙ(E) = (n/{q}) aₙ(11a1)`** (`RankTwoTwist.Rule.LFunction_twist`).
* `finrank_point_EQ`, `sha_EQ_eq_bot`: **`rank E(ℚ) = 1`** and **`Ш(E/ℚ)[p] = 0` for every prime
  `p ≠ 2, 5, 11`**, from `Rung1.Level11.twistModel_neg{q}_rank_and_sha` (Kolyvagin's theorem over
  `ℚ(√−{q})` with the Heegner system `heegnerBase_Kneg{q}`).
* `series_pos`: **`Σ aₘ(E) J(m x) > 0`** for `x = 2π/√{N}`, by
  `TwistFamily.DerivSeries.series_pos_of_certificate`: `J(x) ≥ ℓ` from five chords of `log`
  (`TwistFamily.le_J_of_bounds`), `J(m x) ≤ Uₘ` at the `m ≤ {M}` with `aₘ < 0` from the tangent of
  `log` at `2^{{k(m)}}` (`TwistFamily.J_mul_le_of_bounds`), and the tail `m > {M}` from `|aₘ| ≤ m²`.
  The certificate inequality is checked in exact rational arithmetic by the kernel.
* `rungCert`, `ord_EQ`: **`ord_{{s=1}} L(f₁₁ ⊗ χ₋{q}, s) = 1`**, the rung-`1` certificate
  (`RankLadder.RungCertificate`, parity `1`, `j = 0`): `11` splits in `ℚ(√−{q})`, so
  `χ₋{q}(−11) = −1` and the root number is `−1`.
* `weakBSD_EQ`: **weak BSD for `E`**, `ord_{{s=1}} L(E, s) = rank E(ℚ) = 1`, with no hypothesis.

Numerically `L′(E, 1) = {Lprime}…`. Generator and exact check:
`scripts/numerics/rank_ladder/gen_twist11_rung1.py`.
-/

open WeierstrassCurve TauCeti TauCeti.Multiquadratic Real
open TauCeti.WorkedExamples (curve11a2 Δ_curve11a2)

namespace TauTrack.RankLadder.Rung1.Twist11m{q}

open TauTrack.RankTwoTwist TauTrack.RankTwoTwist.Rule
open TauTrack.TwistFamily (le_J_of_bounds J_mul_le_of_bounds chordLow)
open TauTrack.TwistFamily.DerivSeries (xN xN_pos series_pos_of_certificate)
open TauTrack.BSDLadder.Rank37 (J)

instance fact_prime_{q} : Fact (Nat.Prime {q}) := ⟨by norm_num⟩

/-! ### The curve -/

/-- The curve `11a1 ⊗ χ₋{q}` (minimal model). -/
abbrev curveE : WeierstrassCurve ℤ := ⟨0, 1, 1, {a4}, {a6}⟩

/-- The curve over `ℚ`. -/
abbrev EQ : WeierstrassCurve ℚ := curveE.baseChange ℚ

theorem Δ_curveE : curveE.Δ = {Delta} := by
  simp [Δ, b₂, b₄, b₆, b₈]

theorem Δ_curveE_eq : curveE.Δ = -(11 ^ 5 * {q} ^ 6) := by
  rw [Δ_curveE]
  norm_num

theorem c₄_curveE : curveE.c₄ = {c4} := by
  simp [c₄, b₂, b₄]

/-- `E` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveE {{R : Type*}} [CommRing R] [Algebra ℚ R] :
    (curveE.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveE, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 ({Delta} : ℚ) (by norm_num)).map _

/-- The change of variables `(u, r, s, t) = (1, {P['r']}, 0, {P['t']})`. -/
def varT : VariableChange ℤ := ⟨1, {P['r']}, 0, {P['t']}⟩

/-- **`E` is the twist of `curve11a2` by `χ₋{q}`.** -/
theorem varT_smul : varT • curve11a2.quadraticTwistOf 1 {qn} = curveE := by
  ext <;> simp [varT, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

/-- The change of variables `(u, r, s, t) = (2, {P['rW']}, 0, 4)` from the descent model. -/
def varW : VariableChange ℚ := ⟨Units.mk0 2 two_ne_zero, {P['rW']}, 0, 4⟩

/-- **`E` is `S48.twistModel (−{q})`** after `X = 4x {"−" if P['rW'] < 0 else "+"} {abs(P['rW'])}`, `Y = 8y + 4`. -/
theorem varW_smul : varW • ((S48.twistModel (-{q}))⁄ℚ) = EQ := by
  ext <;> simp [varW, S48.twistModel, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The traces modulo 2. -/
theorem frobeniusTrace_two :
    (curveE.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi {q} 2 *
        (curve11a2.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [Tables.trace11_two, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E) = (n/{q}) aₙ(curve11a2)`** for every `n`. -/
theorem LFunction_EQ (m : ℕ) :
    EQ.LFunction m = TauTrack.GrossPrime.eulerChi {q} m * (curve11a2.baseChange ℚ).LFunction m :=
  LFunction_twist (N := 11) (by norm_num) (by norm_num) (by norm_num) varT (t := 1) (n := {qn})
    (by norm_num) varT_smul
    (forall_not_dvd_of_eq_one (a := 5) (by norm_num) (Or.inr (by rw [Δ_curve11a2]; norm_num)))
    (forall_not_dvd_of_eq_two (a := 5) (b := 6) (by norm_num) (by norm_num)
      (Or.inr (by rw [Δ_curveE_eq]; norm_num)))
    (by rw [Δ_curve11a2]; norm_num) (by rw [Δ_curve11a2]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [c₄_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    frobeniusTrace_two m

/-- `aₙ(E)`, `n ≤ {M}`: the table of `curve11a2` twisted by `(·/{q})`. -/
def vE : List ℤ := (Table.twistList {q} 0 Tables.tbl11).take {M + 1}

/-- **`aₙ(E) = vE[n]` for `n ≤ {M}`.** -/
theorem LFunction_EQ_eq_vE {{m : ℕ}} (hm : m ≤ {M}) : EQ.LFunction m = vE.getD m 0 := by
  have hm' : m < {M + 1} := by omega
  rw [LFunction_EQ, Tables.LFunction_E11Q_eq (hm.trans (by norm_num)), vE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hm', ↓reduceIte]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, Table.getD_twistList, zero_add]

/-- The coefficients `aₘ(E)`, `m ≤ {M}`. -/
def vL : List ℤ := [{vlist}]

theorem vL_eq : vL = vE := by
  decide +kernel

/-! ### Rank and `Ш` -/

/-- **`rank E(ℚ) = 1`.** -/
theorem finrank_point_EQ : Module.finrank ℤ EQ.toAffine.Point = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [← (Rung1.Level11.twistModel_neg{q}_rank_and_sha (p := 7) (by norm_num) (by norm_num)
    (by norm_num)).1]
  unfold Module.finrank
  rw [← varW_smul, TauTrack.Zeta12.rts_rank_point_smul]

/-- **`Ш(E/ℚ)[p] = 0` for every prime `p ≠ 2, 5, 11`.** -/
theorem sha_EQ_eq_bot {{p : ℕ}} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp11 : p ≠ 11) :
    AddSubgroup.torsionBy EQ.sha p = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange varW⁻¹
    (by rw [← varW_smul, inv_smul_smul]) p
    (Rung1.Level11.twistModel_neg{q}_rank_and_sha hp2 hp5 hp11).2.1

/-! ### Enclosures of `x = 2π/√{N}`, `1/x`, `e^{{−x}}` -/

/-- `x = 2π/√{N}`, the argument of the series at level `{N} = 11 · {q}²`. -/
noncomputable abbrev xE : ℝ := xN (11 * (-{q} : ℤ).natAbs ^ 2)

theorem xE_eq : xE = 2 * π / Real.sqrt {N} := by
  rw [xE, xN]
  norm_num

theorem sqrt_gt : ({L(s_lo)} : ℝ) < Real.sqrt {N} := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_lt : Real.sqrt {N} < {L(s_hi)} := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem xE_pos : 0 < xE := xN_pos _

theorem xE_gt : ({L(x_lo)} : ℝ) < xE := by
  rw [xE_eq, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_gt_d6, sqrt_lt]

theorem xE_lt : xE < {L(x_hi)} := by
  rw [xE_eq, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_lt_d6, sqrt_gt]

/-- Lower end of `1/x`. -/
def uL : ℚ := {L(u)}
/-- Upper end of `1/x`. -/
def uH : ℚ := {L(u2)}
/-- Lower end of `e^{{−x}}`. -/
def qL : ℚ := {L(qq)}
/-- Upper end of `e^{{−x}}`. -/
def qH : ℚ := {L(qq2)}

theorem inv_xE_ge : (uL : ℝ) ≤ xE⁻¹ := by
  rw [le_inv_comm₀ (by norm_num [uL]) xE_pos]
  have := xE_lt
  norm_num [uL] at this ⊢
  linarith

theorem inv_xE_le : xE⁻¹ ≤ uH := by
  rw [inv_le_comm₀ xE_pos (by norm_num [uH])]
  have := xE_gt
  norm_num [uH] at this ⊢
  linarith

theorem exp_neg_xE_ge : (qL : ℝ) ≤ Real.exp (-xE) := by
  have h := Real.exp_bound (x := -({L(x_hi)} : ℝ)) (by rw [abs_neg]; norm_num) (n := 8)
    (by norm_num)
  have h2 := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-({L(x_hi)} : ℝ)) ≤ Real.exp (-xE) :=
    Real.exp_le_exp.2 (by have := xE_lt; linarith)
  have h4 : ((qL : ℚ) : ℝ) = {L(qq)} := by norm_num [qL]
  rw [h4]
  linarith

theorem exp_neg_xE_le : Real.exp (-xE) ≤ qH := by
  have h := Real.exp_bound (x := -({L(x_lo)} : ℝ)) (by rw [abs_neg]; norm_num) (n := 8)
    (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-xE) ≤ Real.exp (-({L(x_lo)} : ℝ)) :=
    Real.exp_le_exp.2 (by have := xE_gt; linarith)
  have h4 : ((qH : ℚ) : ℝ) = {L(qq2)} := by norm_num [qH]
  rw [h4]
  linarith

/-! ### Bounds for `J` and the certificate -/

/-- A lower bound for `log 2`. -/
def l2 : ℚ := 693147 / 1000000

theorem l2_le : (l2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num [l2] at this ⊢
  linarith

/-- The chord lower bound for `J(x)`, in exact arithmetic. -/
def ell : ℚ := l2 * ∑ k ∈ Finset.range 5, chordLow uL uH qL qH k

theorem chordLow_nonneg : 0 ≤ ∑ k ∈ Finset.range 5, chordLow uL uH qL qH k := by
  decide +kernel

/-- **`J(x) ≥ ℓ`** (`ℓ = {float(ell):.4f}…`, `J(x) = {float(e1(x)/x):.4f}…`). -/
theorem J_xE_ge : (ell : ℝ) ≤ J xE :=
  le_J_of_bounds xE_pos (by norm_num [uL]) inv_xE_ge inv_xE_le (by norm_num [qL])
    exp_neg_xE_ge exp_neg_xE_le l2_le chordLow_nonneg

/-- `Aⱼ ≥ log 2ʲ − 1 + 2⁻ʲ`. -/
def Aj (j : ℕ) : ℚ := j * (693148 / 1000000) - 1 + 1 / 2 ^ j

theorem Aj_ge (j : ℕ) :
    Real.log (((2 : ℚ) ^ j : ℚ) : ℝ) - 1 + (((2 : ℚ) ^ j : ℚ) : ℝ)⁻¹ ≤ ((Aj j : ℚ) : ℝ) := by
  have hl : Real.log (((2 : ℚ) ^ j : ℚ) : ℝ) = j * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hle : (j : ℝ) * Real.log 2 ≤ j * (693148 / 1000000) :=
    mul_le_mul_of_nonneg_left (by norm_num at h2 ⊢; linarith) hj
  rw [hl, Aj]
  push_cast
  rw [one_div]
  linarith

/-- The tangent point `2^{{k(m)}}` for `J(m x)`. -/
def kexp (m : ℕ) : ℕ := if m ≤ {P['T2']} then 2 else if m ≤ {P['T1']} then 1 else 0

/-- `Uₘ ≥ J(m x)`, the tangent bound at `2^{{k(m)}}`. -/
def Uf (m : ℕ) : ℚ := qH ^ m * (Aj (kexp m) * uH / (m : ℚ) + uH ^ 2 / ((2 : ℚ) ^ kexp m * (m : ℚ) ^ 2))

/-- The bounds `Uₘ`, `m ≤ {M}`. -/
def UL : List ℚ := (List.range {M + 1}).map Uf

theorem UL_getD {{m : ℕ}} (hm : m ≤ {M}) : UL.getD m 0 = Uf m := by
  rw [UL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem J_mul_xE_le (m : ℕ) (h2 : 2 ≤ m) (hm : m ≤ {M}) (_ : vL.getD m 0 < 0) :
    J (m * xE) ≤ UL.getD m 0 := by
  rw [UL_getD hm]
  exact J_mul_le_of_bounds xE_pos (by omega) inv_xE_le exp_neg_xE_le (by positivity) (Aj_ge _)

/-- **The certificate**: the tail `m > {M}` and the negative terms against `J(x) ≥ ℓ`. -/
theorem cert : 1 * uH ^ 2 * qH ^ ({M} + 1) / (1 - qH) -
    ∑ m ∈ Finset.Ico 2 ({M} + 1), (min (vL.getD m 0 : ℚ) 0) * UL.getD m 0 < ell := by
  decide +kernel

/-- **`Σ aₘ(E) J(m x) > 0`**, `x = 2π/√{N}`. -/
theorem series_pos : 0 < ∑' m : ℕ, (EQ.LFunction m : ℝ) * J (m * xE) :=
  series_pos_of_certificate xE_pos (TauTrack.TwistFamily.abs_LFunction_le_sq EQ) {M} (by norm_num)
    vL (fun m hm ↦ by rw [vL_eq]; exact_mod_cast LFunction_EQ_eq_vE hm) (by decide) ell J_xE_ge UL
    J_mul_xE_le uH qH 1 inv_xE_le exp_neg_xE_le (by norm_num [qH]) (by norm_num) cert

/-! ### The rung-`1` certificate and weak BSD -/

/-- `−{q}` is a fundamental discriminant. -/
theorem fund_m{q} : Int.IsFundamentalDiscr (-{q}) :=
  isFundamentalDiscr_neg (q := {q}) (by norm_num)

/-- **The rung-`1` certificate for `11a1 ⊗ χ₋{q}`**: parity `1`, `j = 0`. -/
noncomputable def rungCert : TauTrack.RankLadder.RungCertificate where
  N := 11
  f := TauTrack.eta11Form
  hf := TauTrack.RankLadder.hasRootNumber_one_iff.2 TauTrack.RankTwoTwist.P11m47.grossCert.hf
  D := -{q}
  hD := fund_m{q}
  hcop := by decide
  E := EQ
  hcoeff := hcoeff_of_twist (q := {q}) (by norm_num) (by norm_num) fund_m{q}
    TauTrack.RankTwoTwist.P11m47.modularity11 LFunction_EQ
  parity := 1
  hparity := le_rfl
  hχ := by
    rw [chi_neg_natCast (q := {q}) (by norm_num) (by norm_num) fund_m{q} 11 {P['k']} (by norm_num)]
    decide
  j := 0
  hvan := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  hseries := by
    rw [show 1 + 2 * 0 = 1 from rfl, TauTrack.RankLadder.Kk_one]
    exact series_pos
  hrank := finrank_point_EQ

/-- **`ord_{{s=1}} L(f₁₁ ⊗ χ₋{q}, s) = 1`.** -/
theorem ord_EQ : analyticOrderAt (ModularForm.L two_pos
    (TauTrack.GrossZagier.RankinSelbergOne.twistChiD 11 fund_m{q} TauTrack.eta11Form)) 1 = 1 :=
  rungCert.ord_eq

/-- **Weak BSD for `E = 11a1 ⊗ χ₋{q}`**: `ord_{{s=1}} L(E, s) = rank E(ℚ) = 1`, with no hypothesis. -/
theorem weakBSD_EQ : TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  TauTrack.RankLadder.weakBSD_of_rungCertificate rungCert

end TauTrack.RankLadder.Rung1.Twist11m{q}
'''
open(out, 'w').write(txt)
