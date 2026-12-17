import sys, pickle
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from certify_levels import *

SPEC = {
 89: dict(label='89b1', D0=-3, fund='TauTrack.GrossPrime.isFundamentalDiscr_neg_three', chi='eulerChi 3', prime=3,
          gross='TauTrack.GrossPrime.Q89.gross_formula_89_neg_three', gimport='TauTrack.GrossPrime.Q89GrossSmall',
          bimport=['TauTrack.Level89.Bridge89'], graw='((2 : ℚ) ^ 2 / 10 : ℚ)', c='2 / 5', q='1 / 2', deg=5, P=10, t=2,
          ret=1, kind='two'),
 113: dict(label='113a1', D0=-3, fund='TauTrack.GrossPrime.isFundamentalDiscr_neg_three', chi='eulerChi 3', prime=3,
          gross='TauTrack.GrossPrime.Q113.gross_formula_113_neg_three', gimport='TauTrack.GrossPrime.Q113GrossSmall',
          bimport=['TauTrack.Level113.Bridge113'], graw='((2 : ℚ) ^ 2 / 12 : ℚ)', c='1 / 3', q='1 / 2', deg=6, P=12, t=2,
          ret=1, kind='two'),
 67: dict(label='67a1', D0=-4, fund='TauTrack.CentralValue32.isFundamentalDiscr_neg_four', chi='chi4Int', prime=None,
          gross='TauTrack.GrossPrime.Q67.gross_formula_67_neg_four', gimport='TauTrack.GrossPrime.Q67GrossSmall',
          bimport=['TauTrack.Level67.Bridge67'], graw='((2 : ℚ) ^ 2 / 5 : ℚ)', c='4 / 5', q='1', deg=5, P=5, t=2,
          ret=1, kind='one'),
 73: dict(label='73a1', D0=-7, fund='TauTrack.GrossPrime.Q73.fund_m7', chi='eulerChi 7', prime=7,
          gross='TauTrack.GrossPrime.Q73.gross_formula_73_m7', gimport='TauTrack.GrossPrime.Q73GrossPrimeD',
          bimport=['TauTrack.Level73.Bridge73'], graw='((2 : ℚ) ^ 2 / 6 : ℚ)', c='2 / 3', q='1 / 2', deg=3, P=6, t=2,
          ret=4, kind='73'),
 109: dict(label='109a1', D0=-11, fund='TauTrack.GrossPrime.Q109.fund_m11', chi='eulerChi 11', prime=11,
          gross='TauTrack.GrossPrime.Q109.gross_formula_109_m11', gimport='TauTrack.GrossPrime.Q109GrossPrimeD',
          bimport=['TauTrack.Level109.Bridge109'], graw='((-2 : ℚ) ^ 2 / 4 : ℚ)', c='1', q='1', deg=4, P=4, t=-2,
          ret=1, kind='one'),
}
BOUND = {67: 328, 73: 222, 89: 225, 109: 348, 113: 361}

def lean_file(N, cert):
    S = SPEC[N]; D0 = S['D0']; aD = abs(D0); M = cert['M']
    E = f'E{N}Q'; cusp = f'cusp{N}'
    imports = "\n".join(["import TauTrack.Corners.ShaAmplitude.Certify", f"import {S['gimport']}"] + [f"import {b}" for b in S['bimport']])
    # Delta
    if N in (89, 113):
        dproof = f"by\n  change (curve{N}.map (algebraMap ℤ ℚ)).Δ < 0\n  rw [map_Δ, Δ_curve{N}]\n  norm_num"
    else:
        dproof = f"by\n  rw [Δ_{E}]\n  norm_num"
    # central value
    if S['kind'] == 'two':
        x0, y0 = {89: ('-5 / 4', '5 / 8'), 113: ('7 / 4', '-7 / 8')}[N]
        Lpart = f'''/-- `T₀` has order `2`. -/
theorem addOrderOf_T₀{N} : addOrderOf fricke{N}.T₀ = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine addOrderOf_eq_prime ?_ fricke{N}_T₀_ne_zero
  show 2 • (Affine.Point.some ({x0} : ℚ) ({y0}) nonsingular_T0_{N} : {E}.toAffine.Point) = 0
  rw [two_nsmul, Affine.Point.add_self_of_Y_eq]
  change ({y0} : ℚ) = -({y0}) - {E}.a₁ * ({x0}) - {E}.a₃
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
  norm_num

/-- **`L(f, 1) = Ω/2`.** -/
theorem L_cusp{N}_one : ModularForm.L two_pos {cusp} 1 = (({S['q']} * {E}.minimalRealPeriod : ℝ) : ℂ) := by
  have h := fricke{N}.L_one_eq_minimalRealPeriod_div_of_lt isGlobalMinimal_{E} Δ_{E}_neg L{N}_re_pos
    (m := 2) (r := 3) addOrderOf_T₀{N}
    (fun k hk hcop ↦ by
      have hne2 : k ≠ 2 := by rintro rfl; rw [Nat.coprime_self] at hcop; omega
      omega)
    (by
      have h1 : (ModularForm.L two_pos bridge{N}.f 1).re < {E}.minimalRealPeriod :=
        L{N}_re_lt_minimalRealPeriod
      push_cast
      linarith [{E}.minimalRealPeriod_pos])
  rw [show ModularForm.L two_pos {cusp} 1 = ModularForm.L two_pos bridge{N}.f 1 from rfl, h]
  congr 1
  push_cast
  ring'''
    elif S['kind'] == 'one':
        Lpart = f'''/-- **`L(f, 1) = Ω`.** -/
theorem L_cusp{N}_one : ModularForm.L two_pos {cusp} 1 = (({S['q']} * {E}.minimalRealPeriod : ℝ) : ℂ) := by
  have hord : addOrderOf fricke{N}.T₀ = 1 := by rw [fricke{N}_T₀, addOrderOf_zero]
  have h := fricke{N}.L_one_eq_minimalRealPeriod_div_of_lt isGlobalMinimal_{E} Δ_{E}_neg L{N}_re_pos
    hord (r := 2) (fun k hk _ ↦ by omega)
    (by
      have h1 : (ModularForm.L two_pos bridge{N}.f 1).re < 2 * {E}.minimalRealPeriod :=
        L{N}_re_lt_two_minimalRealPeriod
      push_cast
      linarith)
  rw [show ModularForm.L two_pos {cusp} 1 = ModularForm.L two_pos bridge{N}.f 1 from rfl, h]
  congr 1
  push_cast
  ring'''
    else:
        Lpart = f'''/-- **`L(f, 1) = Ω/2`** (`Level73.L_cusp73_one_eq_period_div_two`). -/
theorem L_cusp{N}_one : ModularForm.L two_pos {cusp} 1 = (({S['q']} * {E}.minimalRealPeriod : ℝ) : ℂ) := by
  rw [show ModularForm.L two_pos {cusp} 1 = L73 from rfl, L_cusp73_one_eq_period_div_two]
  congr 1
  ring'''
    # character
    if S['prime']:
        p = S['prime']
        chilemma = f'''/-- `χ_{{{D0}}}(n)` by Euler's criterion. -/
theorem chiZ_D0 (n : ℕ) : chiZ fundD0 n = eulerChi {p} n := by
  have h := chiD_natCast_of_neg_prime (q := {p}) (by norm_num) (by norm_num) (D := -({p} : ℤ))
    (by norm_num) fundD0 n
  rw [chiD, fundamentalDiscriminantCharCast_apply] at h
  exact_mod_cast h

theorem chiD_D0_natCast (n : ℕ) : chiD fundD0 ((n : ℕ) : ZMod ({D0} : ℤ).natAbs) = (eulerChi {p} n : ℂ) :=
  chiD_natCast_of_neg_prime (q := {p}) (by norm_num) (by norm_num) (D := -({p} : ℤ)) (by norm_num) fundD0 n'''
    else:
        chilemma = f'''/-- `χ₋₄(n)`. -/
theorem chiZ_D0 (n : ℕ) : chiZ fundD0 n = chi4Int n := by
  have h := chiD_neg_four_natCast n
  rw [chiD, fundamentalDiscriminantCharCast_apply] at h
  exact_mod_cast h

theorem chiD_D0_natCast (n : ℕ) : chiD fundD0 ((n : ℕ) : ZMod ({D0} : ℤ).natAbs) = (chi4Int n : ℂ) :=
  chiD_neg_four_natCast n'''
    ret = (-N) % aD
    pieces = ",\n  ".join(f"({qraw(b)}, {qraw(s)})" for (b, s) in cert['L'])
    betas = {89: (-5, 16, -20), 113: (7, 16, 28), 67: (-4, -48, 83), 73: (3, 16, 12), 109: (3, -32, 28)}[N]
    b_, g_, d_ = betas
    tval = S['t']
    txt = f'''/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
{imports}

/-!
# The Petersson identity at `{S['label']}`, unconditionally

The lattice argument of `Lattice17`, in the form `Certify.petersson_of_lt`, at `E = {S['label']}`
(`Δ < 0`) and `D₀ = {D0}`:

* Gross's formula at `D₀` (`{S['gross'].split('.')[-1]}`, a kernel check) reads
  `√{aD} · L(f, 1) · L(f ⊗ χ_{{{D0}}}, 1) = 2π² ⟨f, f⟩ · {tval}²/{S['P']}`;
* `L(f, 1) = {S['q']} · Ω(E)` (`L_cusp{N}_one`);
* `√{aD} · L(f ⊗ χ_{{{D0}}}, 1) < 2Ω⁻(E)` (`hlt{N}`): the series of `f ⊗ χ_{{{D0}}}` at
  `x = 2π/√{N * D0 * D0}`, {M} terms with signs, against `Ω⁻(E)` from below by {len(cert['L'])} pieces of
  `Ψ₂Sq = 4x³ {'+' if b_ >= 0 else '−'} {abs(b_)}x² {'+' if g_ >= 0 else '−'} {abs(g_)}x {'+' if d_ >= 0 else '−'} {abs(d_)}` (the twist by `−1`) and a cubic tail.

Hence `√{aD} · L(f ⊗ χ_{{{D0}}}, 1) = Ω⁻(E)` and (`petersson{N}`)

  **`8π² ⟨f, f⟩ = {S['deg']} · Ω(E) · Ω⁻(E)`**, `deg φ = {S['deg']}`.

The rational certificate was produced and checked in exact arithmetic by
`scripts/numerics/corners/sha_amplitude/certify_levels.py`; the Lean checks are `decide +kernel`
on rational numbers. The series is that of J. Cremona, *Algorithms for modular elliptic curves*,
§2.13; the formula is B. Gross, *Heights and the special values of L-series* (1987). No novelty is
claimed.
-/

open Complex WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD peterssonInnerCosetsMF
  qExpansion_twistChiD_coeff)
open TauTrack.RankLadder (HasRootNumber hasRootNumber_one_iff twistChiD_hasRootNumber)
open TauTrack.GrossPrime (eulerChi chiD_natCast_of_neg_prime ne_zero_of_heckeSeq)
open TauTrack.CentralValue32 (chi4Int chiD_neg_four_natCast)
open scoped Real

namespace TauTrack.Corners.ShaAmplitude.Level{N}

open TauTrack.Level{N}

theorem Δ_{E}_neg : {E}.Δ < 0 := {dproof}

{Lpart}

/-- `f` has root number `+1` (`FrickeEigen f (−1)`). -/
theorem hasRootNumber_f{N} : HasRootNumber {cusp} {N} 1 :=
  hasRootNumber_one_iff.2 fun z ↦ (frickeEigen_{cusp} z).trans (by push_cast; ring)

/-- The discriminant `D₀ = {D0}`. -/
theorem fundD0 : Int.IsFundamentalDiscr ({D0} : ℤ) := {S['fund']}

{chilemma}

/-- `f ⊗ χ_{{{D0}}}` has root number `χ_{{{D0}}}(−{N}) = +1`. -/
theorem hasRootNumber_twist{N} :
    HasRootNumber (twistChiD {N} fundD0 {cusp}) ({N} * ({D0} : ℤ).natAbs ^ 2) 1 := by
  have h := twistChiD_hasRootNumber fundD0 hasRootNumber_f{N}
    (by norm_num : Nat.Coprime {N} ({D0} : ℤ).natAbs)
  have hm : (-(({N} : ℕ) : ZMod ({D0} : ℤ).natAbs)) = (({ret} : ℕ) : ZMod ({D0} : ℤ).natAbs) := by
    decide
  have hc : chiD fundD0 ((({ret} : ℕ) : ZMod ({D0} : ℤ).natAbs)) = 1 := by
    rw [chiD_D0_natCast, show {S['chi']} {ret} = 1 by decide, Int.cast_one]
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hc
  rw [hm, hc] at h
  simpa using h

/-- The coefficients `χ_{{{D0}}}(m) aₘ(E)` of `f ⊗ χ_{{{D0}}}`. -/
noncomputable def c{N} (m : ℕ) : ℝ := ((chiZ fundD0 m * {E}.LFunction m : ℤ) : ℝ)

theorem coeff_twist{N} (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (twistChiD {N} fundD0 {cusp})).coeff m = (c{N} m : ℂ) := by
  rw [qExpansion_twistChiD_coeff, ← modularity_{E}, c{N}, chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  rfl

theorem abs_c{N}_le (m : ℕ) : |c{N} m| ≤ 1 * (m : ℝ) ^ 2 := by
  rw [c{N}, Int.cast_mul, abs_mul]
  have h1 := abs_chiZ_le fundD0 m
  have h2 := TauTrack.TwistFamily.abs_LFunction_le_sq {E} m
  calc _ ≤ 1 * (1 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The table `χ_{{{D0}}}(m) aₘ` from the corpus table of `f`. -/
def a{N} (m : ℕ) : ℤ := {S['chi']} m * an{N}.getD m 0

theorem c{N}_eq (m : ℕ) (hm : m ≤ {M}) : c{N} m = a{N} m := by
  have ha : {E}.LFunction m = an{N}.getD m 0 := by
    have h := (modularity_{E} m).trans (qExpansion_{cusp}_coeff_eq m (by omega))
    exact_mod_cast h
  rw [c{N}, chiZ_D0, ha]
  rfl

/-- The pieces `(bᵢ, sᵢ)` for `Ω⁻` from below. -/
def pieces{N} : List (ℚ × ℚ) := [
  {pieces}]

/-- **`Ω⁻({S['label']})` from below.** -/
theorem negOnePeriod_{E}_ge :
    ((2 * piecesSum {q(cert['a0'])} pieces{N} + 4 / {q(cert['t'])} : ℚ) : ℝ) ≤
      negOnePeriod ({E}.baseChange ℝ) :=
  negOnePeriod_ge_of_cert {E} (β := {b_}) (γ := {g_}) (δ := {d_})
    (by norm_num [WeierstrassCurve.b₂]) (by norm_num [WeierstrassCurve.b₄])
    (by norm_num [WeierstrassCurve.b₆]) _ _ {q(cert['s'])} {q(cert['C'])} _ (by decide +kernel) (by decide +kernel)

/-- **`√{aD} · L(f ⊗ χ_{{{D0}}}, 1) < 2Ω⁻({S['label']})`.** -/
theorem hlt{N} (ℓ : ℝ) (hℓ : ModularForm.L two_pos (twistChiD {N} fundD0 {cusp}) 1 = ℓ) :
    Real.sqrt (({D0} : ℤ).natAbs : ℝ) * ℓ < 2 * negOnePeriod ({E}.baseChange ℝ) := by
  obtain ⟨ℓ', hℓ', hle⟩ := L_le_of_cert hasRootNumber_twist{N}
    (one_mem_strictPeriods_Gamma1_map _) coeff_twist{N} abs_c{N}_le a{N} {M} c{N}_eq
    (xl := {q(cert['xl'])}) (xh := {q(cert['xh'])}) (ql := {q(cert['ql'])})
    (qh := {q(cert['qh'])}) (rh := {q(cert['rh'])}) (u := {q(cert['u'])})
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num [expLo, expTaylor, expErr]) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num) (by norm_num)
  have e : ℓ = ℓ' := by exact_mod_cast hℓ.symm.trans hℓ'
  subst e
  refine lt_two_mul_of_le (sq := {q(cert['sq'])}) (Real.sqrt_nonneg _) ?_ hle negOnePeriod_{E}_ge
    (by decide +kernel) (by decide +kernel)
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- Gross's formula at `D₀ = {D0}` with `c = {tval}²/{S['P']}` as a real number. -/
theorem gross{N}_D0 :
    (Real.sqrt (({D0} : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos {cusp} 1 *
        ModularForm.L two_pos (twistChiD {N} fundD0 {cusp}) 1 =
      2 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF {cusp} (CuspForm.toModularFormₗ {cusp}) *
        (({S['c']} : ℝ) : ℂ) := by
  rw [show (({S['c']} : ℝ) : ℂ) = ((({S['graw']}) : ℚ) : ℂ) by push_cast; norm_num]
  exact {S['gross']}

/-- **`√{aD} · L(f ⊗ χ_{{{D0}}}, 1) = Ω⁻` and `8π² ⟨f, f⟩ = (4q/c) Ω Ω⁻`.** -/
theorem petersson{N}_and :
    (Real.sqrt (({D0} : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD {N} fundD0 bridge{N}.f) 1 =
        (negOnePeriod ({E}.baseChange ℝ) : ℂ) ∧
      8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF bridge{N}.f (CuspForm.toModularFormₗ bridge{N}.f) =
        ((4 * ({S['q']}) / ({S['c']}) * {E}.minimalRealPeriod * negOnePeriod ({E}.baseChange ℝ) : ℝ) : ℂ) := by
  obtain ⟨-, hpre, hpim⟩ := TauTrack.GrossZagier.GrossProjections.peterssonInnerCosetsMF_self_pos
    (ne_zero_of_heckeSeq TauTrack.GrossPrime.Q{N}.isWeightTwoHeckeSeq{N})
  exact petersson_of_lt bridge{N} Δ_{E}_neg fundD0 (by norm_num) (by norm_num) (q := {S['q']})
    (c := {S['c']}) (by norm_num) (by norm_num) L_cusp{N}_one gross{N}_D0 hpre hpim hlt{N}

/-- **`√{aD} · L(f ⊗ χ_{{{D0}}}, 1) = Ω⁻({S['label']})`**, with no hypothesis. -/
theorem sqrt_mul_L_twist{N}_D0 :
    (Real.sqrt (({D0} : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD {N} fundD0 {cusp}) 1 =
      (negOnePeriod ({E}.baseChange ℝ) : ℂ) :=
  petersson{N}_and.1

/-- **The Petersson identity at `{S['label']}`**, with no hypothesis:
`8π² ⟨f, f⟩ = {S['deg']} · Ω({S['label']}) · Ω⁻({S['label']})`. -/
theorem petersson{N} :
    8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF {cusp} (CuspForm.toModularFormₗ {cusp}) =
      (({S['deg']} * {E}.minimalRealPeriod * negOnePeriod ({E}.baseChange ℝ) : ℝ) : ℂ) := by
  rw [show {cusp} = bridge{N}.f from rfl, petersson{N}_and.2]
  congr 1
  norm_num

end TauTrack.Corners.ShaAmplitude.Level{N}
'''
    return txt

if __name__ == '__main__':
    out = sys.argv[1]
    levels = [int(x) for x in sys.argv[2:]]
    for N in levels:
        ainv, D0, M, b, g, d, Bend = LEVELS[N]
        assert M <= BOUND[N]
        cert = level_cert(N, ainv, D0, M, b, g, d, Bend)
        open(f"{out}/Petersson{N}.lean", "w").write(lean_file(N, cert))
