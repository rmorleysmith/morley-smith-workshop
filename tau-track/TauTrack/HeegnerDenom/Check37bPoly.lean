/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.EtaUnitPoly
import TauTrack.HeegnerDenom.Instance37b

/-!
# Check of `FrickeBezout.ofEtaUnitPoly` and `etaUnit` on 37b1

Reproves `Instance37b.frickeBezout37b` via `DenomBridge.FrickeBezout.ofEtaUnitPoly` and the
uniform eta unit `etaUnit 37` (with `D(X) = X + 1`, `c₀ = 37`, `D*(X) = X + 37`), confirming
that T011's linear case `ofEtaUnit` is recovered as `deg D = 1`.
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Polynomial
open scoped MatrixGroups

noncomputable section

namespace TauTrack.HeegnerDenom

open TauTrack.Bridge37b TauTrack.S52 TauTrack.Heegner.Level37

theorem etaUnitDen_37 : etaUnitDen 37 = 1 :=
  etaUnitDen_eq_one_of_mod_twelve (by norm_num)

theorem etaUnit_37_eq_t37 (τ : ℍ) : etaUnit 37 τ = t37 τ := by
  rw [etaUnit_eq_sq_of_mod_twelve (by norm_num) (by norm_num), t37_eq_etaSq, div_pow]
  have h1 : etaSq τ = η (τ : ℂ) ^ 2 := rfl
  have h2 : etaSq (scaleGL 37 • τ) = η ((37 : ℂ) * (τ : ℂ)) ^ 2 := by
    change η ((scaleGL 37 • τ : ℍ) : ℂ) ^ 2 = _
    rw [coe_scaleGL_smul]; norm_num
  rw [h1, h2]
  norm_cast

/-- `D(X) = X + 1` for 37b1. -/
def polyD37b : Polynomial ℚ := X + C 1

theorem natDegree_polyD37b : polyD37b.natDegree = 1 := by
  rw [polyD37b, Polynomial.natDegree_X_add_C]

theorem reciprocalScaled_polyD37b : reciprocalScaled 37 polyD37b = X + C 37 := by
  rw [reciprocalScaled, natDegree_polyD37b]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : polyD37b.coeff 0 = 1 := by simp [polyD37b]
  have hc1 : polyD37b.coeff 1 = 1 := by simp [polyD37b, Polynomial.coeff_one]
  rw [hc0, hc1]
  ext n
  rcases n with _ | _ | n <;> simp [Polynomial.coeff_monomial, Polynomial.coeff_X]

theorem isCoprime_polyD37b : IsCoprime polyD37b (reciprocalScaled 37 polyD37b) := by
  rw [reciprocalScaled_polyD37b]
  refine ⟨C (-1 / 36 : ℚ), C (1 / 36 : ℚ), ?_⟩
  simp only [polyD37b]
  ext n
  rcases n with _ | _ | n <;> simp [Polynomial.coeff_X, Polynomial.coeff_one] <;> ring

/-- Reproof of T011's `frickeBezout37b` through `DenomBridge.FrickeBezout.ofEtaUnitPoly` and
the uniform eta unit `isGamma0Fn_etaUnit`. -/
def frickeBezout37b_via_ofEtaUnitPoly : denom37b.FrickeBezout fricke37b :=
  DenomBridge.FrickeBezout.ofEtaUnitPoly
    (Or.inr rfl)
    (etaUnit 37)
    (isGamma0Fn_etaUnit (by norm_num))
    37
    (by norm_num)
    (fun τ ↦ by simpa using etaUnit_mul_fricke_of_mod_twelve (N := 37) (by norm_num) (by norm_num) τ)
    polyD37b
    isCoprime_polyD37b
    (fun τ ↦ by
      change d37b τ = Polynomial.aeval (etaUnit 37 τ) (X + C 1)
      rw [d37b, ← etaUnit_37_eq_t37 τ]
      simp)

end TauTrack.HeegnerDenom
