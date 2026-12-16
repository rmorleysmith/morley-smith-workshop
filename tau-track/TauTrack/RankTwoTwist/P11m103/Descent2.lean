/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P11m103.DescentModel
import TauTrack.Index11.Descent.Obstruction

/-!
# The 2-descent for `E = 11a1 ⊗ χ₋₁₀₃`: the local condition at 2

In the algebra `A = ℚ[T]⧸(f)` of `W : Y² = f(X) = X³ + 412X² − 1697440X + 1381206928`, put
`β = (−2T² − 103T + 4073856)/2567378` (`betaA`): `β³ − 2β² + 2 = 0` and `T = 1442β − 824β²`
(`betaA_eq`, `T_eq_betaA`), and `β` maps to the generator `θ` of the field factor
(`projFactor_betaA`). Over any field `L ⊇ ℚ` the same holds in `A ⊗ L` (`betaL`), and `1, β, β²`
is a basis.

For `s = U + Vβ + Wβ²`, `(1 − β) s² = A₀ + A₁β + A₂β²` with the quadratic forms
`Index11.Descent.etaForm0/1/2`. So:

* "`x − T = (1 − β) s²`" says `A₁ = −1442`, `A₂ = 824`, and "`(1 − β) s² = 1`" says
  `A₁ = A₂ = 0`, `A₀ = 1`;
* over a field with a valuation ring reducing modulo 4 (in particular `ℚ₂`), scaling to integral
  coordinates with one of them a unit and reducing modulo 4 contradicts both systems
  (`no_local_eta_point`, and `Index11.Descent.no_local_eta_one`): `−1442 ≡ −98` and
  `824 ≡ 56 (mod 4)`, the residues of the twist by `−7` in `Index11.Descent`.

Hence `false_of_localCondition_two_of_projFactor_eq`: **the class of the unit `η = 1 − θ` does not
satisfy the local condition at 2.** The argument is that of `Index11.Descent.Obstruction` (S79,
lane A) for `11a1 ⊗ χ₋₇`, and of `S52.Selmer11` for `11a3`; the numbers are recomputed by
`scripts/numerics/rank_two_twist/level_numbers.py two:11m103`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open TauTrack.Index11.Descent (etaForm0 etaForm1 etaForm2 eta_point_mod_four no_local_eta_one
  no_local_of_mod_pow placeTwo reductionModFour)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P11m103.Descent

/-! ### 1. The point system of `η` modulo 4 -/

/-- **Local obstruction for `η`, point system**, over a field with a valuation ring reducing
modulo 4. -/
theorem no_local_eta_point {L : Type*} [Field L] (O : ValuationSubring L) (ρ : O →+* ZMod 4)
    {U V W D : L} (hD : D ≠ 0)
    (h1 : etaForm1 U V W = -1442 * D ^ 2) (h2 : etaForm2 U V W = 824 * D ^ 2) : False := by
  refine no_local_of_mod_pow O ρ 2 (by decide) hD
    (fun a b c d ↦ etaForm1 a b c = -1442 * d ^ 2 ∧ etaForm2 a b c = 824 * d ^ 2)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext (by
        simp only [etaForm1]; push_cast
        change -(U * t) ^ 2 + 2 * (U * t) * (V * t) + 4 * (V * t) * (W * t) + 2 * (W * t) ^ 2 =
          -1442 * (D * t) ^ 2
        simp only [etaForm1] at h1; linear_combination t ^ 2 * h1),
      Subtype.ext (by
        simp only [etaForm2]; push_cast
        change -2 * (U * t) * (V * t) - 2 * (U * t) * (W * t) - (V * t) ^ 2 -
          4 * (V * t) * (W * t) - 2 * (W * t) ^ 2 = 824 * (D * t) ^ 2
        simp only [etaForm2] at h2; linear_combination t ^ 2 * h2)⟩) ?_
  rintro a b c d ⟨e1, e2⟩
  have m1 := congrArg ρ e1
  have m2 := congrArg ρ e2
  simp only [etaForm1, etaForm2, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at m1 m2
  have h1442 : (1442 : ZMod 4) = 98 := by decide
  have h824 : (824 : ZMod 4) = 56 := by decide
  rw [h1442] at m1
  rw [h824] at m2
  exact eta_point_mod_four _ _ _ _ m1 m2

/-! ### 2. `β = q(T)` in the algebra `A` -/

section Global

local notation "𝐀" => modelW.toAffine.A
local notation "𝐓" => AdjoinRoot.root modelW.toAffine.f

theorem root_A_eq : 𝐓 ^ 3 + 412 * 𝐓 ^ 2 - 1697440 * 𝐓 + 1381206928 = 0 := by
  have h : aeval 𝐓 modelW.toAffine.f = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  rw [f_modelW] at h
  simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat] at h
  linear_combination h

/-- `1/2567378` in `A`. -/
noncomputable def cA : 𝐀 := algebraMap ℚ 𝐀 (1 / 2567378)

theorem cA_mul : cA * 2567378 = 1 := by
  rw [cA, ← map_ofNat (algebraMap ℚ 𝐀), ← map_mul]
  norm_num

/-- `β = q(T) = (−2T² − 103T + 4073856)/2567378` in `A`. -/
noncomputable def betaA : 𝐀 := cA * (-2 * 𝐓 ^ 2 - 103 * 𝐓 + 4073856)

/-- `β³ − 2β² + 2 = 0` in `A`. -/
theorem betaA_eq : betaA ^ 3 - 2 * betaA ^ 2 + 2 = 0 := by
  unfold betaA
  linear_combination cA ^ 3 * (-8 * 𝐓 ^ 3 + 2060 * 𝐓 ^ 2 + 13855354 * 𝐓 + 11756649793) *
      root_A_eq +
    (2 * cA ^ 2 * (-2 * 𝐓 ^ 2 - 103 * 𝐓 + 4073856) ^ 2 -
      2 * ((2567378 * cA) ^ 2 + 2567378 * cA + 1)) * cA_mul

/-- `T = 1442β − 824β²` in `A`. -/
theorem T_eq_betaA : 𝐓 = 1442 * betaA - 824 * betaA ^ 2 := by
  unfold betaA
  linear_combination (cA ^ 2 * (3296 * 𝐓 - 1018464)) * root_A_eq -
    (-1442 * cA * (-2 * 𝐓 ^ 2 - 103 * 𝐓 + 4073856) + 𝐓 * (2567378 * cA + 1)) * cA_mul

/-- `β` is the generator `θ` of the field factor. -/
theorem projFactor_betaA :
    AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f default betaA =
      (thetaW default : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) := by
  have hroot := AdjoinRoot.projFactor_mk modelW.toAffine.f_ne_zero
    modelW.toAffine.squarefree_f X (default : modelW.toAffine.f.Factors)
  simp only [AdjoinRoot.mk_X] at hroot
  have hc : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f default
      cA = (2567378 : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))⁻¹ := by
    rw [cA, AlgHom.commutes, one_div, map_inv₀, map_ofNat]
  rw [coe_thetaW, betaA, map_mul, hc, div_eq_inv_mul]
  congr 1

/-- `projFactor` is injective: `f` is irreducible, so `A` is its only field factor. -/
theorem projFactor_injective :
    Function.Injective (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f (default : modelW.toAffine.f.Factors)) := by
  intro a b hab
  apply (AdjoinRoot.equivPiFactors modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f).injective
  funext p
  obtain rfl : p = default := Subsingleton.elim _ _
  exact hab

end Global

/-! ### 3. Base change of `W` to an extension field `L/ℚ` -/

section BaseChange

variable (L : Type*) [Field L] [Algebra ℚ L]

set_option quotPrecheck false in
local notation "𝐀" => (modelW.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (modelW.baseChange L).toAffine.f

/-- `β = q(T)` in `(W⁄L).A`. -/
noncomputable def betaL : 𝐀 :=
  algebraMap L 𝐀 (algebraMap ℚ L (1 / 2567378)) * (-2 * 𝐓 ^ 2 - 103 * 𝐓 + 4073856)

theorem mapA_root_W : modelW.toAffine.mapA L (AdjoinRoot.root modelW.toAffine.f) = 𝐓 := by
  rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]

theorem mapA_algebraMap_W (q : ℚ) :
    modelW.toAffine.mapA L (algebraMap ℚ modelW.toAffine.A q) =
      algebraMap L 𝐀 (algebraMap ℚ L q) := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, mapA_mk, Polynomial.map_C, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

theorem mapA_betaA : modelW.toAffine.mapA L betaA = betaL L := by
  unfold betaA cA betaL
  simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat, mapA_algebraMap_W,
    mapA_root_W]

theorem betaL_eq : betaL L ^ 3 - 2 * betaL L ^ 2 + 2 = 0 := by
  have h := congrArg (modelW.toAffine.mapA L) betaA_eq
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, mapA_betaA] using h

theorem T_eq_betaL : 𝐓 = 1442 * betaL L - 824 * betaL L ^ 2 := by
  have h := congrArg (modelW.toAffine.mapA L) T_eq_betaA
  simpa only [map_sub, map_mul, map_pow, map_ofNat, mapA_root_W, mapA_betaA] using h

theorem T_sq_eq_betaL : 𝐓 ^ 2 = 2036928 - 1357952 * betaL L + 42436 * betaL L ^ 2 := by
  rw [T_eq_betaL]
  linear_combination (678976 * betaL L - 1018464) * betaL_eq L

/-- Every element of `(W⁄L).A` has coordinates `U + Vβ + Wβ²` over `L`. -/
theorem exists_coords_baseChange (s : 𝐀) : ∃ U V W : L,
    s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * betaL L + algebraMap L 𝐀 W * betaL L ^ 2 := by
  have hmonic := (modelW.baseChange L).toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk (modelW.baseChange L).toAffine.f
        (p %ₘ (modelW.baseChange L).toAffine.f) =
      AdjoinRoot.mk (modelW.baseChange L).toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic
      (AdjoinRoot.mk (modelW.baseChange L).toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ (modelW.baseChange L).toAffine.f).degree ≤ 2 := by
    have h1 : (modelW.baseChange L).toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f (modelW.baseChange L).toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ (modelW.baseChange L).toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L,
      p %ₘ (modelW.baseChange L).toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨c0 + 2036928 * c2, 1442 * c1 - 1357952 * c2, -824 * c1 + 42436 * c2, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  rw [T_sq_eq_betaL, T_eq_betaL]
  ring

private theorem T_coords_eq_zero_baseChange (a0 a1 a2 : L)
    (h : algebraMap L 𝐀 a0 + algebraMap L 𝐀 a1 * 𝐓 + algebraMap L 𝐀 a2 * 𝐓 ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  have hpoly : AdjoinRoot.mk (modelW.baseChange L).toAffine.f
      (C a2 * X ^ 2 + C a1 * X + C a0) = 0 := by
    rw [← h]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have h0 := congrArg (fun q : L[X] ↦ q.coeff 0) hz
  have h1 := congrArg (fun q : L[X] ↦ q.coeff 1) hz
  have h2 := congrArg (fun q : L[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- `1`, `β`, `β²` are linearly independent over `L` in `(W⁄L).A`. -/
theorem coords_eq_zero_baseChange (c0 c1 c2 : L)
    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * betaL L +
      algebraMap L 𝐀 c2 * betaL L ^ 2 = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  have hb1 : (5134756 : 𝐀) * betaL L = 8147712 - 206 * 𝐓 - 4 * 𝐓 ^ 2 := by
    linear_combination 206 * T_eq_betaL L + 4 * T_sq_eq_betaL L
  have hb2 : (5134756 : 𝐀) * betaL L ^ 2 = 14258496 - 6592 * 𝐓 - 7 * 𝐓 ^ 2 := by
    linear_combination 6592 * T_eq_betaL L + 7 * T_sq_eq_betaL L
  have hT : algebraMap L 𝐀 (5134756 * c0 + 8147712 * c1 + 14258496 * c2) +
      algebraMap L 𝐀 (-206 * c1 - 6592 * c2) * 𝐓 +
      algebraMap L 𝐀 (-4 * c1 - 7 * c2) * 𝐓 ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
    linear_combination 5134756 * h - algebraMap L 𝐀 c1 * hb1 - algebraMap L 𝐀 c2 * hb2
  obtain ⟨h0, h1, h2⟩ := T_coords_eq_zero_baseChange L _ _ _ hT
  have hc2 : c2 = 0 := by
    have hmul : (24926 : L) * c2 = 0 := by linear_combination 206 * h2 - 4 * h1
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hc1 : c1 = 0 := by
    rw [hc2] at h2
    have hmul : (4 : L) * c1 = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hc0 : c0 = 0 := by
    rw [hc1, hc2] at h0
    have hmul : (5134756 : L) * c0 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact ⟨hc0, hc1, hc2⟩

/-- `(1 − β) s²` in the basis `1, β, β²`. -/
theorem eta_mul_sq_coords_baseChange (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * betaL L + algebraMap L 𝐀 W * betaL L ^ 2) :
    (1 - betaL L) * s ^ 2 =
      algebraMap L 𝐀 (etaForm0 U V W) + algebraMap L 𝐀 (etaForm1 U V W) * betaL L +
      algebraMap L 𝐀 (etaForm2 U V W) * betaL L ^ 2 := by
  rw [hs]
  simp only [etaForm0, etaForm1, etaForm2, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  linear_combination ((-2 * u * w - v ^ 2 - 2 * v * w - 2 * w ^ 2) +
    (-2 * v * w - w ^ 2) * betaL L + (-w ^ 2) * betaL L ^ 2) * betaL_eq L

theorem eval_f_baseChange (x : L) :
    (modelW.baseChange L).toAffine.f.eval x =
      x ^ 3 + 412 * x ^ 2 - 1697440 * x + 1381206928 := by
  rw [eval_f]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
    map_neg, map_ofNat]
  ring

/-! ### 4. The exclusion modulo 4 -/

section ModFour

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 4)

include ρ

/-- Over a field with a valuation ring reducing modulo 4, `f` has no root: `q(x)` would be a root
of `X³ − 2X² + 2`. -/
theorem eval_f_baseChange_ne_zero (x : L) :
    (modelW.baseChange L).toAffine.f.eval x ≠ 0 := by
  have : CharZero L := algebraRat.charZero L
  rw [eval_f_baseChange]
  intro hx
  refine S52.cubic44_ne_zero_of_valuationSubring O ρ two_ne_zero
    ((-2 * x ^ 2 - 103 * x + 4073856) / 2567378) ?_
  linear_combination (-1 / 2115336480491211769 * x ^ 3 + 5 / 41074494766819646 * x ^ 2 +
    653 / 797563005180964 * x + 10759 / 15486660294776) * hx

theorem eta_mul_sq_ne_point_baseChange (s : 𝐀) (x : L) :
    (1 - betaL L) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := eta_mul_sq_coords_baseChange L U V W s hs
  rw [h, T_eq_betaL] at hk
  have hz : algebraMap L 𝐀 (etaForm0 U V W - x) +
      algebraMap L 𝐀 (etaForm1 U V W + 1442) * betaL L +
      algebraMap L 𝐀 (etaForm2 U V W - 824) * betaL L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_ofNat]
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  exact no_local_eta_point O ρ one_ne_zero (by linear_combination h1) (by linear_combination h2)

theorem eta_mul_sq_ne_one_baseChange (s : 𝐀) : (1 - betaL L) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := eta_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (etaForm0 U V W - 1) +
      algebraMap L 𝐀 (etaForm1 U V W) * betaL L +
      algebraMap L 𝐀 (etaForm2 U V W) * betaL L ^ 2 = 0 := by
    simp only [map_sub, map_one]
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  exact no_local_eta_one O ρ one_ne_zero h1 h2 (by linear_combination h0)

open scoped Classical in
/-- **`η z²` fails the local condition at `L`**, for every `z ∈ A`, whenever `L` has a valuation
ring reducing modulo 4: neither `1` nor a point `x − T` is `(1 − β) s²` over `L`. -/
theorem notMem_localCondition_of_eq_eta_mul_sq {u : modelW.toAffine.Aˣ} (z : modelW.toAffine.A)
    (hu : (u : modelW.toAffine.A) = (1 - betaA) * z ^ 2) :
    (u : modelW.toAffine.M) ∉ modelW.toAffine.localCondition L := by
  rw [mem_localCondition_iff, localRes_mk]
  set uL : 𝐀ˣ := Units.map (modelW.toAffine.mapA L).toMonoidHom u with huL
  have hval : (uL : 𝐀) = (1 - betaL L) * modelW.toAffine.mapA L z ^ 2 := by
    change modelW.toAffine.mapA L (u : modelW.toAffine.A) = _
    rw [hu, map_mul, map_sub, map_one, mapA_betaA, map_pow]
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (modelW.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (modelW.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt] at hP'
    have h1 : ((uL : 𝐀ˣ) : (modelW.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨w, hw⟩ := h1
    have key : (uL : 𝐀) * (w * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [mul_pow, hw]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    rw [hval] at key
    exact eta_mul_sq_ne_one_baseChange O ρ (modelW.toAffine.mapA L z * (w * ((uL⁻¹ : 𝐀ˣ) : 𝐀)))
      (by linear_combination key)
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f_baseChange_ne_zero O ρ x)] at hP'
    obtain ⟨w, hw⟩ := QuotientGroup.eq.mp hP'
    have hu' : uL =
        (isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_baseChange_ne_zero O ρ x)).unit * w ^ 2 := by
      have hw' : w ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_baseChange_ne_zero O ρ x)).unit)⁻¹ *
            uL := hw
      rw [hw', mul_inv_cancel_left]
    have hv := congrArg Units.val hu'
    rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
    refine eta_mul_sq_ne_point_baseChange O ρ
      (modelW.toAffine.mapA L z * ((w⁻¹ : 𝐀ˣ) : 𝐀)) x ?_
    rw [mul_pow, ← mul_assoc, hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one,
      AdjoinRoot.algebraMap_eq]

end ModFour

end BaseChange

/-! ### 5. The completion at 2 -/

section Local2

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

open scoped Classical in
/-- **The class of `η = 1 − θ` fails the local condition at 2**: a unit of `A` whose component
is `(1 − θ) z²` is `(1 − β) z'²` in `A` (`projFactor_injective`), and its image over `ℚ₂` is
neither `1` nor `x − T` modulo squares. -/
theorem false_of_localCondition_two_of_projFactor_eq {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeTwo.adicCompletion ℚ))
    {z : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])}
    (h : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f default
      (u : modelW.toAffine.A) =
        (1 - (thetaW default : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))) *
          z ^ 2) : False := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  have hz := AdjoinRoot.projFactor_mk modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f q
    (default : modelW.toAffine.f.Factors)
  have hu' : (u : modelW.toAffine.A) =
      (1 - betaA) * AdjoinRoot.mk modelW.toAffine.f q ^ 2 := projFactor_injective (by
    rw [h, map_mul, map_sub, map_one, map_pow, projFactor_betaA, hz])
  exact @notMem_localCondition_of_eq_eta_mul_sq (placeTwo.adicCompletion ℚ) _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo)
    (placeTwo.adicCompletionIntegers ℚ) reductionModFour u _ hu' hu

end Local2

end TauTrack.RankTwoTwist.P11m103.Descent
