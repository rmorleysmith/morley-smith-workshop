import sys
from fractions import Fraction as F

L = {
 67: dict(label='67a1', curve='curve67a1', dz='Δ_curve67a1', a=1, k=6, P=5, deg=5, tors=1, QE='1', small=True,
          Ds=[('m19',-19,2),('m23',-23,2),('m47',-47,-2),('m59',-59,-2),('m71',-71,4),('m103',-103,8),('m107',-107,2),('m127',-127,-2)],
          corners=[('m19',-19,1)]),
 73: dict(label='73a1', curve='curve73a1', dz='Δ_curve73a1', a=2, k=6, P=6, deg=3, tors=2, QE='1 / 2', small=False,
          Ds=[('m7',-7,2),('m11',-11,-2),('m31',-31,-6),('m43',-43,2),('m47',-47,-2),('m59',-59,6),('m83',-83,-2),('m103',-103,-2),('m107',-107,2),('m131',-131,2)],
          corners=[('m7',-7,0),('m11',-11,1),('m43',-43,0)]),
 89: dict(label='89b1', curve='curve89', dz='Δ_curve89', a=2, k=8, P=10, deg=5, tors=2, QE='1 / 2', small=True,
          Ds=[('neg_three',-3,2),('m7',-7,-2),('m19',-19,-2),('m23',-23,-6),('m31',-31,-2),('m43',-43,2),('m59',-59,-2),('m83',-83,-6),('m103',-103,2),('m127',-127,6)],
          corners=[('neg_three',-3,0),('m7',-7,7),('m19',-19,4),('m43',-43,5)]),
 109: dict(label='109a1', curve='curve109a1', dz='Δ_curve109a1', a=1, k=9, P=4, deg=4, tors=1, QE='1', small=False,
          Ds=[('m11',-11,-2),('m19',-19,-2),('m23',-23,-2),('m47',-47,2),('m79',-79,4),('m103',-103,2),('m107',-107,-2),('m127',-127,-2)],
          corners=[('m11',-11,4),('m19',-19,7)]),
 113: dict(label='113a1', curve='curve113', dz='Δ_curve113', a=2, k=10, P=12, deg=6, tors=2, QE='1 / 2', small=True,
          Ds=[('neg_three',-3,2),('m19',-19,2),('m23',-23,-2),('m43',-43,-2),('m47',-47,2),('m59',-59,-6),('m67',-67,2),('m71',-71,-6),('m79',-79,2),('m103',-103,-2),('m107',-107,6)],
          corners=[('neg_three',-3,0),('m19',-19,4),('m43',-43,1),('m67',-67,7)]),
}
PSI = {67:[1,1,0,0,-1,-1], 73:[1,-1,-1,-1,1,1], 89:[1,1,-1,-1,-1,1,1,-1], 109:[0,0,0,1,-1,1,0,-1,0], 113:[1,-1,-1,-1,1,1,1,1,-1,-1]}
W = {67:[2,1,1,1,1,1], 73:[1]*6, 89:[3]+[1]*7, 109:[1]*9, 113:[3]+[1]*9}

def fmtq(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator} / {x.denominator}"

def gen(N):
    S = L[N]; E = f'E{N}Q'; cusp = f'cusp{N}'; cz = S['curve']; k = S['k']
    GP = f'TauTrack.GrossPrime.Q{N}'
    imports = [f'TauTrack.Corners.ShaAmplitude.Petersson{N}', 'TauTrack.Corners.ShaAmplitude.Package1719',
               f'TauTrack.GrossPrime.Q{N}GrossPrimeD']
    if S['small']: imports.append(f'TauTrack.GrossPrime.Q{N}GrossSmall')
    imports = "\n".join("import " + i for i in imports)
    Dpow = N ** S['a']
    def fund(tag): return 'TauTrack.GrossPrime.isFundamentalDiscr_neg_three' if tag == 'neg_three' else f'{GP}.fund_{tag}'
    def chi(tag): return f'TauTrack.GrossPrime.chiD_neg_three_of_mod (M := {N}) (by norm_num)' if tag == 'neg_three' else f'{GP}.chi{N}_{tag}'
    rows = []
    for (tag, D, t) in S['Ds']:
        n = (1 - D) // 4
        assert 1 - 4 * n == D
        Q = F(t * t, 4)
        rows.append(f'''instance isElliptic_twist{N}_{tag} : ({E}.quadraticTwistOf 1 {n}).IsElliptic :=
  {E}.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp{N}_{tag} : amp{N} ({D}) = {t} := by
  rw [amp{N}, {GP}.emb{N}_{tag}]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`{S['label']} ⊗ χ_{{{D}}}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = {fmtq(Q)}` (`t_D = {t}`). -/
theorem birchSwinnertonDyer_{N}_{tag}_iff :
    ({E}.quadraticTwistOf 1 {n}).BirchSwinnertonDyer ∧ Finite ({E}.quadraticTwistOf 1 {n}).sha ↔
      Module.finrank ℤ ({E}.quadraticTwistOf 1 {n}).toAffine.Point = 0 ∧
        ∃ _ : Finite ({E}.quadraticTwistOf 1 {n}).sha,
          shaQuotient ({E}.quadraticTwistOf 1 {n}) = {fmtq(Q)} := by
  have := isElliptic_twist{N} (t := 1) (n := {n}) (by norm_num)
  have h := birchSwinnertonDyer_twist{N}_iff (D := {D}) (by norm_num) {fund(tag)} (by norm_num)
    (by simpa using {chi(tag)}) {GP}.prop64_{N}_{tag} (t := 1) (n := {n}) (by norm_num)
    (by rw [amp{N}_{tag}]; norm_num)
  rw [amp{N}_{tag}] at h
  norm_num at h
  simpa using h
''')
    crow = []
    for (tag, D, c) in S['corners']:
        n = (1 - D) // 4
        u = 3 if D == -3 else 1
        psi = PSI[N][c]; w = W[N][c]
        hval = 1
        val = F(psi * w * hval, u) ** 2
        cls = 'TauTrack.Corners.ShaAmplitude.Level11.classNo_m3' if D == -3 else f'(by decide +kernel : TauTrack.Corners.ShaAmplitude.Level11.classNo ({D}) = 1)'
        crow.append(f'''set_option linter.concreteInstances false in
/-- **The corner at `{S['label']}`, `D = {D}`**: `e({D})` sits on the class `{c}` (`ψ = {psi}`, `w = {w}`),
`h({D}) = 1`, `u = {u}`, so the quotient is `(ψ w h/u)² = {fmtq(val)}`. -/
theorem corner{N}_{tag} :
    TauTrack.Corners.ShaAmplitude.Level11.classNo ({D}) = 1 ∧
      (({E}.quadraticTwistOf 1 {n}).BirchSwinnertonDyer ∧ Finite ({E}.quadraticTwistOf 1 {n}).sha ↔
        Module.finrank ℤ ({E}.quadraticTwistOf 1 {n}).toAffine.Point = 0 ∧
          ∃ _ : Finite ({E}.quadraticTwistOf 1 {n}).sha,
            shaQuotient ({E}.quadraticTwistOf 1 {n}) =
              (((psi{N}_0 {c} * w{N} {c} * 1 : ℤ) : ℝ) / {u}) ^ 2) := by
  have := isElliptic_twist{N} (t := 1) (n := {n}) (by norm_num)
  refine ⟨{cls}, ?_⟩
  have h := birchSwinnertonDyer_corner{N}_iff (D := {D}) (by norm_num) {fund(tag)} (by norm_num)
    (by simpa using {chi(tag)}) {GP}.prop64_{N}_{tag} (t := 1) (n := {n}) (by norm_num)
    (u := {u}) (h := 1) (by norm_num) ({c} : Fin {k}) (by decide) (by norm_num)
    (fun i hi ↦ by rw [{GP}.emb{N}_{tag}]; fin_cases i <;> simp_all)
    (by rw [{GP}.emb{N}_{tag}]; norm_num [Fin.sum_univ_succ, w{N}])
  simpa using h
''')
    lab = S['label']
    txt = f'''/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
{imports}

/-!
# The squared-amplitude identity at `{lab}`

For `E = {lab}` (`deg φ = {S['deg']}`, `#E(ℚ)_tors = {S['tors']}`, `L(E, 1)/Ω = {S['QE']}`, `⟨ψ, ψ⟩ = {S['P']}`) and
every odd negative fundamental discriminant `D` with `χ_D({N}) = −1`, the five inputs of
`GrossTwistInputs` are proved, Gross's Proposition 6.4 for the Gross point `c_D`
(`GrossPrime.GrossProp64`) being the only hypothesis:

1. Gross's formula `GrossPrime.Q{N}.gross_formula_{N}`, amplitude `t_D = Σ ψ_i e_i(D)` (`amp{N}`);
2. the Petersson identity `8π² ⟨f, f⟩ = {S['deg']} · Ω Ω⁻` (`Petersson{N}`, no hypothesis);
3. `⟨ψ, ψ⟩ = deg φ · #tors`: `{S['P']} = {S['deg']} · {S['tors']}`;
4. `L(E, 1) = {S['QE']} · Ω` (`Petersson{N}.L_cusp{N}_one`);
5. the period relation for the twist model, which is globally minimal (`isGlobalMinimal_twist{N}`).

So `κ_E = λ(D) = 1/2` and (`birchSwinnertonDyer_twist{N}_iff`)

  **BSD for `E^D` with `Ш` finite ⟺ `rank E^D(ℚ) = 0`, `Ш` finite and
  `#Ш · ∏ c_p / #tors² = t_D² / 4`.**

At the listed discriminants Gross's Proposition 6.4 is a kernel check in the corpus
(`GrossPrime.Q{N}`), so the statements there have no hypothesis
(`birchSwinnertonDyer_{N}_<D>_iff`); the values agree with PARI's `#Ш_an` at every row of
`scripts/numerics/corners/sha_amplitude/sha_amplitude_table.tsv`.

**Corners** (`birchSwinnertonDyer_corner{N}_iff`): if the embeddings of `O_D` all land in one class
`c` and Eichler's relation `Σ e_i u/(2w_i) = h(D)` holds, then `t_D u = 2 ψ_c w_c h(D)`
(`corner_amplitude`) and the quotient is `(ψ_c w_c h(D)/u)²`. The instances `corner{N}_<D>` are
the listed discriminants at which `e(D)` sits on one class.

Classical links (recalled): B. Gross (1987), Prop. 6.4 and Prop. 11.2; D. Zagier (1985);
M. Eichler (1955); J.-F. Mestre (1986). No novelty is claimed.
-/

open Complex WeierstrassCurve TauCeti TauCeti.Multiquadratic TauCeti.WorkedExamples
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD peterssonInnerCosetsMF)
open TauTrack.GrossPrime (GrossProp64)
open TauTrack.Corners.Twists (AnalyticRankZeroTwist)
open TauTrack.RankTwoTwist.Rule (frobeniusTrace_map_eq_card)
open scoped Real

namespace TauTrack.Corners.ShaAmplitude.Level{N}

open TauTrack.Level{N}
open TauTrack.TernarySplit.Q{N} (psi{N}_0 w{N} latAll{N})
open {GP} (emb{N})

/-- **Gross's amplitude at level {N}**: `t_D = Σ_i ψ_i e_i(D)`. -/
noncomputable def amp{N} (D : ℤ) : ℤ := ∑ i, psi{N}_0 i * (emb{N} D i : ℤ)

theorem Δ_{cz}_eq : {cz}.Δ = -(({N} ^ {S['a']} : ℕ) : ℤ) := by
  rw [{S['dz']}]; norm_num

/-- `p⁶ ∤ Δ({lab}) = −{N}^{S['a']}`. -/
theorem not_pow_six_dvd_Δ_{cz} (p : ℤ) (hp : Prime p) : ¬ p ^ 6 ∣ {cz}.Δ :=
  not_pow_six_dvd_of_eq_pow (N := {N}) (by norm_num) (a := {S['a']}) (by norm_num)
    (Or.inr Δ_{cz}_eq) p hp

theorem baseChange_twist{N} (t n : ℤ) :
    ({cz}.quadraticTwistOf t n).baseChange ℚ = {E}.quadraticTwistOf (t : ℚ) (n : ℚ) := by
  rw [baseChange_quadraticTwistOf]
  rfl

/-- **Every odd squarefree twist model of `{lab}` is globally minimal.** -/
theorem isGlobalMinimal_twist{N} {{t n : ℤ}} [({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hD : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ t ^ 2 - 4 * n) :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • {E}.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have : (({cz}.quadraticTwistOf t n).baseChange ℚ).IsElliptic := by
    rw [baseChange_twist{N}]; infer_instance
  have h := isGlobalMinimal_quadraticTwistOf {cz} hD not_pow_six_dvd_Δ_{cz}
  convert h using 1
  rw [one_smul, baseChange_twist{N}]

private instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem frobeniusTrace_two_twist{N}_zero :
    (({cz}.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      ({cz}.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

theorem frobeniusTrace_two_twist{N}_one :
    (({cz}.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -({cz}.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- `{N} ∤ D` when `χ_D({N}) = −1`. -/
theorem not_dvd_of_chiD_{N} {{D : ℤ}} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hχ : chiD hD ({N} : ZMod D.natAbs) = -1) : ¬ (({N} : ℕ) : ℤ) ∣ D := by
  intro h
  have h0 := chiZ_eq_zero hD (p := {N}) (by norm_num) h
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hχ
  have e : (({N} : ℕ) : ZMod D.natAbs) = {N} := by norm_num
  simp only [chiZ, e] at h0
  rw [h0] at hχ
  norm_num at hχ

/-- **`aₙ(E^D) = χ_D(n) aₙ({lab})` for every odd fundamental `D` prime to `{N}`.** -/
theorem LFunction_twist{N} {{D : ℤ}} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hN : ¬ (({N} : ℕ) : ℤ) ∣ D) {{t n : ℤ}} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    (({cz}.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * ({cz}.baseChange ℚ).LFunction m :=
  LFunction_twist_odd {cz} hD (not_sq_dvd_of_isFundamentalDiscr hD hodd) (N := {N})
    (by norm_num) hN htn
    (fun p hp h ↦ by
      rw [{S['dz']}]
      exact TauTrack.S56.not_natCast_dvd_of_natAbs_eq_pow (n := {S['a']}) hp (by norm_num) h (by norm_num))
    (by rw [{S['dz']}]; norm_num) (by rw [{S['dz']}]; norm_num)
    (frobeniusTrace_two_twist {cz} hD htn (Level11.odd_t_of_mod_four htn hodd)
      frobeniusTrace_two_twist{N}_zero frobeniusTrace_two_twist{N}_one) m

/-- **`aₙ(E^D) = χ_D(n) aₙ(f)`**: the coefficients of `f ⊗ χ_D`. -/
theorem hcoeff_twist{N} {{D : ℤ}} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hN : ¬ (({N} : ℕ) : ℤ) ∣ D) {{t n : ℤ}} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    (({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).LFunction m : ℂ) =
      chiD hD m * (UpperHalfPlane.qExpansion 1 {cusp}).coeff m := by
  rw [← baseChange_twist{N}]
  exact hcoeff_twist_odd hD (fun k ↦ modularity_{E} k) (LFunction_twist{N} hD hodd hN htn) m

/-- **The package at `{lab}`**: Gross's formula (`gross_formula_{N}`, given Prop. 6.4 for `c_D`),
the Petersson identity (`petersson{N}`), `deg φ = {S['deg']}`, `#tors = {S['tors']}`,
`L(E, 1) = {S['QE']} · Ω`, and the period relation for any minimalising `C`. -/
noncomputable def inputs{N} {{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund ({N} : ZMod D.natAbs) = -1)
    (hP : GrossProp64 {N} latAll{N} hD_fund (TauTrack.GrossPrime.grossPoint w{N} (emb{N} D)))
    {{t n : ℚ}} (htn : t ^ 2 - 4 * n = D) [({E}.quadraticTwistOf t n).IsElliptic]
    {{C : VariableChange ℚ}} (hC : IsGlobalMinimal ℤ (C • {E}.quadraticTwistOf t n)) :
    GrossTwistInputs where
  r := Real.sqrt (D.natAbs : ℝ)
  Lf := ModularForm.L two_pos {cusp} 1
  LD := ModularForm.L two_pos (twistChiD {N} hD_fund {cusp}) 1
  pet := peterssonInnerCosetsMF {cusp} (CuspForm.toModularFormₗ {cusp})
  Ω := {E}.minimalRealPeriod
  Ωm := negOnePeriod ({E}.baseChange ℝ)
  ΩD := ({E}.quadraticTwistOf t n).minimalRealPeriod
  t := amp{N} D
  P := {S['P']}
  deg := {S['deg']}
  tors := {S['tors']}
  QE := {S['QE']}
  u := |((C.u : ℚ) : ℝ)|
  r_pos := Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD_neg.ne)
  Ω_ne := {E}.minimalRealPeriod_pos.ne'
  QE_ne := by norm_num
  deg_ne := by norm_num
  tors_ne := by norm_num
  u_pos := abs_pos.mpr (by exact_mod_cast C.u.ne_zero)
  gross := by
    rw [{GP}.gross_formula_{N} hD_neg hD_fund hχ hP, amp{N}]
    push_cast
    rfl
  petersson := by
    have h := petersson{N}
    push_cast at h ⊢
    exact h
  mestre := rfl
  bsd_E := by
    rw [L_cusp{N}_one]
    push_cast
    ring
  period := by
    have hDℚ : t ^ 2 - 4 * n < 0 := by rw [htn]; exact_mod_cast hD_neg
    have h2 := sqrt_mul_minimalRealPeriod_quadraticTwistOf {E} hDℚ hC
    have harg : -((t : ℝ) ^ 2 - 4 * n) = (D.natAbs : ℝ) := by
      have : ((t : ℝ) ^ 2 - 4 * n) = (D : ℝ) := by exact_mod_cast htn
      rw [this, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hD_neg)]
    rwa [harg] at h2

/-- With the minimal model `C = 1`: `κ_E t_D² λ(D) = t_D²/4`. -/
theorem kappa_t_sq_lambda_inputs{N} {{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund ({N} : ZMod D.natAbs) = -1)
    (hP : GrossProp64 {N} latAll{N} hD_fund (TauTrack.GrossPrime.grossPoint w{N} (emb{N} D)))
    {{t n : ℤ}} (htn : t ^ 2 - 4 * n = D) [({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hC : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • {E}.quadraticTwistOf (t : ℚ) (n : ℚ))) :
    let G := inputs{N} hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    G.kappa * G.t ^ 2 * G.lambda = (amp{N} D : ℝ) ^ 2 / 4 := by
  simp only [inputs{N}, GrossTwistInputs.kappa, GrossTwistInputs.lambda, VariableChange.one_def,
    Units.val_one, Rat.cast_one, abs_one]
  push_cast
  ring

/-- **The rank-zero twist datum of `{lab} ⊗ χ_D`** for odd `D` with `t_D ≠ 0`. -/
noncomputable def analytic{N} {{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund ({N} : ZMod D.natAbs) = -1)
    (hP : GrossProp64 {N} latAll{N} hD_fund (TauTrack.GrossPrime.grossPoint w{N} (emb{N} D)))
    {{t n : ℤ}} (htn : t ^ 2 - 4 * n = D) [({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp{N} D ≠ 0) : AnalyticRankZeroTwist where
  N := {N}
  f := {cusp}
  D := D
  hD := hD_fund
  hL := by
    have hC := isGlobalMinimal_twist{N} (t := t) (n := n)
      (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
    set G := inputs{N} hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    have hval : G.kappa * G.t ^ 2 * G.lambda = (amp{N} D : ℝ) ^ 2 / 4 :=
      kappa_t_sq_lambda_inputs{N} hD_neg hD_fund hχ hP htn hC
    have h := G.L_twist_eq
    have e : (G.kappa : ℂ) * (G.t : ℂ) ^ 2 * (G.lambda : ℂ) = (((amp{N} D : ℝ) ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← hval]
      push_cast
      ring
    rw [e] at h
    change ModularForm.L two_pos (twistChiD {N} hD_fund {cusp}) 1 = _ at h
    rw [h]
    have hΩ : ((G.ΩD : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod_pos.ne'
    have hm' : ((amp{N} D : ℝ) ^ 2 / 4 : ℝ) ≠ 0 := by
      have : (amp{N} D : ℝ) ≠ 0 := by exact_mod_cast hm
      positivity
    exact mul_ne_zero hΩ (by exact_mod_cast hm')
  E := {E}.quadraticTwistOf (t : ℚ) (n : ℚ)
  hcoeff := hcoeff_twist{N} hD_fund hodd (not_dvd_of_chiD_{N} hD_fund hχ) htn

/-- **Tate's side of `{lab} ⊗ χ_D`, for every odd `D`, given Gross's Proposition 6.4 for `c_D`.**
For every odd negative fundamental `D` with `χ_D({N}) = −1` and `t_D ≠ 0`, and every `t, n ∈ ℤ`
with `t² − 4n = D`: BSD for `E^D` with `Ш` finite holds exactly when `rank E^D(ℚ) = 0`, `Ш` is
finite and `#Ш · ∏ c_p / #tors² = t_D²/4`.

The hypothesis `hP` is Gross's Proposition 6.4 (B. Gross, *Heights and the special values of
L-series*, 1987) for the Gross point `c_D`: the height form of `c_D` is the trace of
`Θ_K · V_N Θ_K`. It is a kernel check at each listed `D` (`GrossPrime.Q{N}`). -/
theorem birchSwinnertonDyer_twist{N}_iff {{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund ({N} : ZMod D.natAbs) = -1)
    (hP : GrossProp64 {N} latAll{N} hD_fund (TauTrack.GrossPrime.grossPoint w{N} (emb{N} D)))
    {{t n : ℤ}} (htn : t ^ 2 - 4 * n = D) [({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp{N} D ≠ 0) :
    ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)) = (amp{N} D : ℝ) ^ 2 / 4 := by
  have hC := isGlobalMinimal_twist{N} (t := t) (n := n)
    (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
  set G := inputs{N} hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
  have hval : G.kappa * G.t ^ 2 * G.lambda = (amp{N} D : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs{N} hD_neg hD_fund hχ hP htn hC
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic{N} hD_neg hD_fund hodd hχ hP htn hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).sha := hfin
    refine ⟨h0, this, ?_⟩
    rw [← hval]
    exact (G.bsdQuotient_eq_iff ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mp hq
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0, hfin, ?_⟩
    rw [← hval] at hs
    exact (G.bsdQuotient_eq_iff ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mpr hs

theorem isElliptic_twist{N} {{t n : ℤ}} (h : t ^ 2 - 4 * n ≠ 0) :
    ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic :=
  {E}.isElliptic_quadraticTwistOf _ _ (by exact_mod_cast h)

/-! #### The corner theorem -/

/-- **The corner factor at level {N}.** If the embeddings of `O_D` all land in the class `c` and
Eichler's relation `Σ_i e_i u/(2w_i) = h` holds, then `t_D · u = 2 ψ_c w_c h`
(`corner_amplitude`). -/
theorem amp{N}_mul_of_corner {{D : ℤ}} {{u h : ℕ}} (c : Fin {k}) (hsupp : ∀ i, i ≠ c → emb{N} D i = 0)
    (heich : ∑ i, (emb{N} D i : ℚ) * u / (2 * w{N} i) = h) :
    (amp{N} D : ℚ) * u = 2 * psi{N}_0 c * w{N} c * h :=
  corner_amplitude psi{N}_0 w{N} (emb{N} D) u h c (by fin_cases c <;> decide) hsupp heich

/-- **The corner class enters the BSD quotient as `(ψ_c w_c h/u)²`** at level {N}: for odd `D`
with `χ_D({N}) = −1`, Prop. 6.4 for `c_D`, Gross's point on the class `c` with `ψ_c ≠ 0`, Eichler's
relation (M. Eichler, 1955; B. Gross, 1987, §1) and `h ≠ 0`, BSD for `{lab} ⊗ χ_D` with `Ш` finite
holds exactly when `rank = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = (ψ_c w_c h/u)²`. -/
theorem birchSwinnertonDyer_corner{N}_iff {{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund ({N} : ZMod D.natAbs) = -1)
    (hP : GrossProp64 {N} latAll{N} hD_fund (TauTrack.GrossPrime.grossPoint w{N} (emb{N} D)))
    {{t n : ℤ}} (htn : t ^ 2 - 4 * n = D) [({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    {{u h : ℕ}} (hu : u ≠ 0) (c : Fin {k}) (hψ : psi{N}_0 c ≠ 0) (hh : h ≠ 0)
    (hsupp : ∀ i, i ≠ c → emb{N} D i = 0)
    (heich : ∑ i, (emb{N} D i : ℚ) * u / (2 * w{N} i) = h) :
    ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient ({E}.quadraticTwistOf (t : ℚ) (n : ℚ)) =
            (((psi{N}_0 c * w{N} c * h : ℤ) : ℝ) / u) ^ 2 := by
  have hm := amp{N}_mul_of_corner c hsupp heich
  have hw : (w{N} c : ℚ) ≠ 0 := by exact_mod_cast (by fin_cases c <;> decide : w{N} c ≠ 0)
  have hm0 : amp{N} D ≠ 0 := by
    intro h0
    rw [h0] at hm
    have hψ' : (psi{N}_0 c : ℚ) ≠ 0 := by exact_mod_cast hψ
    have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh
    have : (2 : ℚ) * psi{N}_0 c * w{N} c * h ≠ 0 := by positivity
    push_cast at hm
    exact this (by linarith)
  have hval : (amp{N} D : ℝ) ^ 2 / 4 = (((psi{N}_0 c * w{N} c * h : ℤ) : ℝ) / u) ^ 2 := by
    have hmR : (amp{N} D : ℝ) * u = 2 * psi{N}_0 c * w{N} c * h := by exact_mod_cast hm
    have hmr : (amp{N} D : ℝ) = 2 * psi{N}_0 c * w{N} c * h / u := by
      rw [eq_div_iff (by exact_mod_cast hu)]; exact hmR
    rw [hmr]
    push_cast
    ring
  rw [← hval]
  exact birchSwinnertonDyer_twist{N}_iff hD_neg hD_fund hodd hχ hP htn hm0

/-! #### The listed discriminants -/

{chr(10).join(rows)}
/-! #### Corner instances -/

{chr(10).join(crow)}
end TauTrack.Corners.ShaAmplitude.Level{N}
'''
    return txt

if __name__ == '__main__':
    out = sys.argv[1]
    for N in [int(x) for x in sys.argv[2:]]:
        open(f"{out}/Package{N}.lean", "w").write(gen(N))
