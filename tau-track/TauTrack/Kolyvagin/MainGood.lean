module

public import TauTrack.Kolyvagin.Main
public import TauTrack.Kolyvagin.UnramifiedGood

/-!
# Kolyvagin's theorem without the hypothesis that `p` is inert

`kolyvagin_selmer_eq_span_of_local` (`Main.lean`) proves `Sel_p(E/K) = 𝔽_p · κ(y_K)` from the
local condition `DescentClassesVanishAt W p w` at the places `w` of `K` of residue
characteristic `p`. At a place of good reduction that condition holds in every residue
characteristic (`DescentDatum.pointRes_classQ_eq_zero_of_unramified_good`): ring class fields of
conductor prime to `w` are unramified at `w`, and unramified cocycles at good reduction are
coboundaries. So "`p` inert in `K`" can be replaced by "good reduction at the places above `p`".

## Main results

* `descentClassesVanishAt_of_good`: the local condition at a place of good reduction.
* `kolyvagin_selmer_eq_span_of_good`: `Sel_p(E/K) = 𝔽_p · κ(y_K)` when at every finite place `w`
  of `K` either `E` has good reduction, or `w ∤ p` and `E(K_w)[p] = 0`.
* `kolyvagin_rank_and_sha_over_K_of_good`, `kolyvagin_over_rat_of_sign_neg_one_of_good`,
  `kolyvagin_over_rat_of_sign_one_of_good`: the consequences over `K` and over `ℚ`.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  IsDedekindDomain NumberField ValuativeRel

open scoped AdicCompletionExtension NumberField

/-- **The local condition at a place of good reduction.** If `W⁄K` has good reduction at `w`,
then for every conductor `f` prime to `w` and every descent datum `D` over `K[f]`, the class of
`D.Q` restricts to zero in `H¹(K_w, E)`. No hypothesis is made on the residue characteristic. -/
theorem descentClassesVanishAt_of_good {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (W : WeierstrassCurve ℚ) (p : ℕ)
    (w : HeightOneSpectrum (𝓞 K))
    [IsIntegral 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))]
    [(integralModel 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))).IsElliptic] :
    DescentClassesVanishAt W p w := by
  intro f _ hf P D
  have h2 : (2 : w.adicCompletion K) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (w.adicCompletion K)) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  exact D.pointRes_classQ_eq_zero_of_unramified_good (localization w) h2
    fun g hg => inertia_le_fixingSubgroup_ringClassFieldOf hK f hf (localization w) hg

/-- Under (h3) at every finite place, the local condition holds at the places above `p`. -/
theorem descentClassesVanishAt_of_good_or_torsion {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (W : WeierstrassCurve ℚ) {p : ℕ}
    (h3 : ∀ w : HeightOneSpectrum (𝓞 K),
      (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))),
          (integralModel 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
      ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧
        ∀ [DecidableEq (w.adicCompletion K)] (Q : ((W⁄K)⁄(w.adicCompletion K)).toAffine.Point),
          p • Q = 0 → Q = 0))
    (w : HeightOneSpectrum (𝓞 K)) (hw : (p : 𝓀[w.adicCompletion K]) = 0) :
    DescentClassesVanishAt W p w := by
  rcases h3 w with ⟨_, _⟩ | ⟨hne, -⟩
  · exact descentClassesVanishAt_of_good hK W p w
  · exact absurd hw hne

/-- **Kolyvagin's Theorem K1 (Selmer bound over `K`) without inertness of `p`.**

Under:
* `K/ℚ` imaginary quadratic with `discr K ∉ {-4, -3}`,
* `p` an odd prime,
* `RhoBarSurjective W p` (h2),
* at every finite place `w` of `K`, either `W⁄K` has good reduction, or `w ∤ p` and
  `E(K_w)[p] = 0` (h3),
* genuine Heegner points `RingClassHeegnerPoints` with `ε² = 1` (H2),
* `y_K ∉ p E(K)` (h5),

we have **`Sel_p(E/K) = 𝔽_p · κ(y_K)`**. -/
theorem kolyvagin_selmer_eq_span_of_good {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h2 : RhoBarSurjective W p)
    (h3 : ∀ w : HeightOneSpectrum (𝓞 K),
      (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))),
          (integralModel 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
      ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧
        ∀ [DecidableEq (w.adicCompletion K)] (Q : ((W⁄K)⁄(w.adicCompletion K)).toAffine.Point),
          p • Q = 0 → Q = 0))
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    selmerSpace (W⁄K) p = Submodule.span (ZMod p)
      {(W⁄K).kummerMap p (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit yK} :=
  kolyvagin_selmer_eq_span_of_local hK hdiscr σ₀ W hp2
    (fun w hw => descentClassesVanishAt_of_good_or_torsion hK W h3 w hw) h2
    (fun w _ => (h3 w).imp id fun h => h.2) hB₁ hε pts h5

/-- **Kolyvagin's Theorem K1 over `K` (`rank = 1` and `Ш[p] = 0`) without inertness of `p`.** -/
theorem kolyvagin_rank_and_sha_over_K_of_good {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h2 : RhoBarSurjective W p)
    (h3 : ∀ w : HeightOneSpectrum (𝓞 K),
      (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))),
          (integralModel 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
      ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧
        ∀ [DecidableEq (w.adicCompletion K)] (Q : ((W⁄K)⁄(w.adicCompletion K)).toAffine.Point),
          p • Q = 0 → Q = 0))
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ (W⁄K).toAffine.Point = 1 ∧ AddSubgroup.torsionBy (W⁄K).sha p = ⊥ :=
  kolyvagin_rank_and_sha_over_K_of_local hK hdiscr σ₀ W hp2
    (fun w hw => descentClassesVanishAt_of_good_or_torsion hK W h3 w hw) h2
    (fun w _ => (h3 w).imp id fun h => h.2) hB₁ hε pts h5

/-- **Descent to `ℚ` for sign `ε = -1` without inertness of `p`**: `rank E(ℚ) = 0` and
`Ш(E/ℚ)[p] = 0`. -/
theorem kolyvagin_over_rat_of_sign_neg_one_of_good {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h2 : RhoBarSurjective W p)
    (h3 : ∀ w : HeightOneSpectrum (𝓞 K),
      (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))),
          (integralModel 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
      ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧
        ∀ [DecidableEq (w.adicCompletion K)] (Q : ((W⁄K)⁄(w.adicCompletion K)).toAffine.Point),
          p • Q = 0 → Q = 0))
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood (-1) yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 0 ∧ AddSubgroup.torsionBy W.sha p = ⊥ :=
  kolyvagin_over_rat_of_sign_neg_one_of_local hK hdiscr σ₀ W hp2
    (fun w hw => descentClassesVanishAt_of_good_or_torsion hK W h3 w hw) h2
    (fun w _ => (h3 w).imp id fun h => h.2) hB₁ pts h5

/-- **Descent to `ℚ` for sign `ε = +1` without inertness of `p`**: `rank E(ℚ) = 1` and
`Ш(E/ℚ)[p] = 0`. -/
theorem kolyvagin_over_rat_of_sign_one_of_good {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h2 : RhoBarSurjective W p)
    (h3 : ∀ w : HeightOneSpectrum (𝓞 K),
      (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))),
          (integralModel 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
      ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧
        ∀ [DecidableEq (w.adicCompletion K)] (Q : ((W⁄K)⁄(w.adicCompletion K)).toAffine.Point),
          p • Q = 0 → Q = 0))
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood 1 yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 1 ∧ AddSubgroup.torsionBy W.sha p = ⊥ :=
  kolyvagin_over_rat_of_sign_one_of_local hK hdiscr σ₀ W hp2
    (fun w hw => descentClassesVanishAt_of_good_or_torsion hK W h3 w hw) h2
    (fun w _ => (h3 w).imp id fun h => h.2) hB₁ pts h5

end TauTrack.Kolyvagin
