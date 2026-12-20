module

public import TauTrack.ShimuraKohnen.AdjointPosAllD
public import TauTrack.ShimuraKohnen.PosPlusSpace
public import TauTrack.ShimuraKohnen.LiftUnfold

/-!
# Positive-discriminant lift: shared definitions (`twKerTermPos`, `termDensityPos`)

Positive twin of `KDatum.twKerTerm` / `KDatum.termDensity` (`LiftUnfoldD.lean`), for
`T : KDatumPos` and `H : PosPlusCuspForm lam`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate

namespace TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos

open TauTrack.ShimuraKohnen TauTrack.ShimuraKohnen.PosPlusSpace

variable (T : KDatumPos)

/-- `∂_s^λ` of the `(a, d)`-term at `s = 0`. -/
noncomputable def twKerTermPos (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) (p : ℤ × ℤ) : ℂ :=
  iteratedDeriv lam (fun s ↦ T.twTermDPos μ τ z s p) 0

variable {lam : ℕ} (H : PosPlusCuspForm lam)

/-- **The termwise positive lift density**
`F_z(τ; a, d) = Σ_μ h_μ(τ) \overline{∂^λ T^μ_{(a,d)}(τ)} v^{λ+½}`. -/
noncomputable def termDensityPos (z τ : ℍ) (p : ℤ × ℤ) : ℂ :=
  (H.hMu0 τ * conj (T.twKerTermPos lam 0 τ z p) + H.hMu1 τ * conj (T.twKerTermPos lam 1 τ z p)) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

end TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos
