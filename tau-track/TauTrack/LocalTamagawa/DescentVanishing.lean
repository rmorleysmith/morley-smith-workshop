module

public import TauTrack.LocalTamagawa.SplitIndex
public import TauTrack.Kolyvagin.MainGood
public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# Kolyvagin's local condition at a place of split multiplicative reduction

Let `K` be a quadratic number field, `E/ℚ` an elliptic curve and `w` a finite place of `K` at
which `E` has split multiplicative reduction. Descent classes over ring class fields of conductor
prime to `w` come from cocycles that are unramified at `w`
(`inertia_le_fixingSubgroup_ringClassFieldOf`), and `p` times such a class is a coboundary. At a
split multiplicative place an unramified class killed by `p` is killed by the Tamagawa number
`c_w = v_w(Δ_min)` (`isCoboundary₁_of_unramified_of_splitMultiplicative`), so it vanishes when
`p ∤ c_w`. This is the local condition of Kolyvagin's theorem as Gross states it (*Kolyvagin's
work on modular elliptic curves*, 1991, recalled), at every place of split multiplicative reduction,
including the places above `p`.

The two other cases of the classical condition also give `DescentClassesVanishAt`: good reduction
(`Kolyvagin.descentClassesVanishAt_of_good`, in every residue characteristic) and `E(K_w)[p] = 0`
with `w ∤ p` (`descentClassesVanishAt_of_localTorsion`), because the image of the descent class in
`H¹(K_w, E)` is minus the local class of `D.Q`.

## Main results

* `TauTrack.Kolyvagin.DescentDatum.pointRes_classQ_eq_zero_of_unramified_splitMultiplicative`.
* `descentClassesVanishAt_of_splitMultiplicative`: `p ∤ v_w(Δ_min)` gives the local condition.
* `tamagawaNumberAt_eq_localMinimalDiscriminantValuation`: at split multiplicative reduction,
  `c_w = v_w(Δ_min)`.
* `descentClassesVanishAt_of_splitMultiplicative_of_tamagawa`: `p ∤ c_w` gives the local
  condition.
* `descentClassesVanishAt_of_localTorsion`: `w ∤ p` and `E(K_w)[p] = 0` give the local condition.
-/

@[expose] public section

namespace TauTrack.LocalTamagawa

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory ValuativeRel
  IsLocalRing IsDedekindDomain NumberField TauTrack.Kolyvagin

open scoped AdicCompletionExtension NumberField

section Local

variable {K : Type*} {L : Type} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]
  (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)
  {W : WeierstrassCurve K} [(W⁄L).IsElliptic] [(W⁄L).HasSplitMultiplicativeReduction 𝒪[L]]
  {N : Subgroup (AbsoluteGaloisGroup K)} {p : ℕ} {P : W.PointCoeff} (D : DescentDatum N p P)

/-- **Unramified places of split multiplicative reduction kill `classQ` when `p ∤ v(Δ_min)`.** If
`W⁄L` is minimal with split multiplicative reduction, `2 ≠ 0` in `L`, `p` is a prime not dividing
`v_L(Δ_min)`, and the inertia subgroup of `G_L` maps into `N`, then `pointRes ρ D.classQ = 0`. The
restricted cocycle vanishes on the preimage of `N` and `p` times it is the coboundary of `P`, so
`isCoboundary₁_of_unramified_of_splitMultiplicative` applies. -/
theorem _root_.TauTrack.Kolyvagin.DescentDatum.pointRes_classQ_eq_zero_of_unramified_splitMultiplicative
    (h2 : (2 : L) ≠ 0) (hp : p.Prime)
    (hpv : ¬ p ∣ (W⁄L).localMinimalDiscriminantValuation 𝒪[L])
    (hunr : ∀ g ∈ separableClosureInertiaSubgroup L, absoluteGaloisGroupMap ρ g ∈ N) :
    W.pointRes ρ D.classQ = 0 := by
  rw [DescentDatum.classQ, W.pointRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply,
    explicitMap1_mk]
  have key : ∀ z : Z1 (AbsoluteGaloisGroup L) (W⁄L).PointCoeff,
      (∀ g, (z : AbsoluteGaloisGroup L → (W⁄L).PointCoeff) g =
        W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ g))) →
      (z : H1 (AbsoluteGaloisGroup L) (W⁄L).PointCoeff) = 0 := by
    intro z hz
    refine H1pi_eq_zero_iff.2 (mem_B1_iff.2 ?_)
    obtain ⟨hcont, hcoc⟩ := mem_Z1_iff.1 z.property
    have hnormal : (N.comap (absoluteGaloisGroupMap ρ : AbsoluteGaloisGroup L →*
        AbsoluteGaloisGroup K)).Normal := D.normal.comap _
    refine isCoboundary₁_of_unramified_of_splitMultiplicative (W⁄L) h2 hp hpv hcoc hcont
      (N.comap (absoluteGaloisGroupMap ρ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K))
      (D.isOpen.preimage (absoluteGaloisGroupMap ρ).continuous) (fun g hg => hunr g hg)
      (fun g hg => ?_) ⟨W.pointCoeffBaseChange ρ P, fun g => ?_⟩
    · have hgN : absoluteGaloisGroupMap ρ g ∈ N := hg
      rw [hz, D.Q_eq_zero_of_mem hgN, map_zero]
    · change _ = p • (z : AbsoluteGaloisGroup L → (W⁄L).PointCoeff) g
      rw [hz, ← map_nsmul, D.nsmul_Q, map_sub, W.pointCoeffBaseChange_smul]
  exact key _ fun g => rfl

end Local

section Global

variable {K : Type} [Field K] [NumberField K]

/-- **Kolyvagin's local condition at a place of split multiplicative reduction.** Let `K` be a
quadratic number field, `W/ℚ` elliptic, and `w` a finite place of `K` at which `W⁄K` has split
multiplicative reduction, with `p` a prime not dividing `v_w(Δ_min)`. Then descent classes over
ring class fields of conductor prime to `w` restrict to zero in `H¹(K_w, E)`. There is no
hypothesis relating `p` to the residue characteristic of `w`. -/
theorem descentClassesVanishAt_of_splitMultiplicative (hK : Module.finrank ℚ K = 2)
    (W : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    [((W⁄K)⁄(w.adicCompletion K)).IsElliptic]
    [((W⁄K)⁄(w.adicCompletion K)).HasSplitMultiplicativeReduction 𝒪[w.adicCompletion K]]
    (hpv : ¬ p ∣ ((W⁄K)⁄(w.adicCompletion K)).localMinimalDiscriminantValuation
      𝒪[w.adicCompletion K]) :
    DescentClassesVanishAt W p w := by
  intro f _ hf P D
  have h2 : (2 : w.adicCompletion K) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (w.adicCompletion K)) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  exact D.pointRes_classQ_eq_zero_of_unramified_splitMultiplicative (localization w) h2 hp hpv
    fun g hg => inertia_le_fixingSubgroup_ringClassFieldOf hK f hf (localization w) hg

/-- **At split multiplicative reduction the Tamagawa number is `v_w(Δ_min)`** (Kodaira, Néron;
Silverman VII.6.1, recalled): `c_w = [E(K_w) : E₀(K_w)] = v_w(Δ_min)`. -/
theorem tamagawaNumberAt_eq_localMinimalDiscriminantValuation (E : WeierstrassCurve K)
    (w : HeightOneSpectrum (𝓞 K)) [(E⁄(w.adicCompletion K)).IsElliptic]
    [hs : (E⁄(w.adicCompletion K)).HasSplitMultiplicativeReduction 𝒪[w.adicCompletion K]] :
    E.tamagawaNumberAt w =
      (E⁄(w.adicCompletion K)).localMinimalDiscriminantValuation 𝒪[w.adicCompletion K] := by
  classical
  let Kw := w.adicCompletion K
  have : (E⁄Kw).HasSplitMultiplicativeReduction (valuation Kw).valuationSubring := hs
  have : IsDiscreteValuationRing (valuation Kw).valuationSubring :=
    inferInstanceAs (IsDiscreteValuationRing 𝒪[Kw])
  have : HenselianLocalRing (valuation Kw).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[Kw])
  have : PerfectField (ResidueField (valuation Kw).valuationSubring) :=
    inferInstanceAs (PerfectField 𝓀[Kw])
  rw [tamagawaNumberAt_def, tamagawaNumber_eq_index,
    Affine.index_nonsingularReduction_eq_localMinimalDiscriminantValuation (valuation Kw) (E⁄Kw)]
  rfl

/-- **Kolyvagin's local condition at a split multiplicative place through the Tamagawa number:**
`p ∤ c_w` gives `DescentClassesVanishAt W p w`. -/
theorem descentClassesVanishAt_of_splitMultiplicative_of_tamagawa (hK : Module.finrank ℚ K = 2)
    (W : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    [((W⁄K)⁄(w.adicCompletion K)).IsElliptic]
    [((W⁄K)⁄(w.adicCompletion K)).HasSplitMultiplicativeReduction 𝒪[w.adicCompletion K]]
    (hpc : ¬ p ∣ (W⁄K).tamagawaNumberAt w) :
    DescentClassesVanishAt W p w := by
  rw [tamagawaNumberAt_eq_localMinimalDiscriminantValuation] at hpc
  exact descentClassesVanishAt_of_splitMultiplicative hK W hp w hpc

/-- **The local condition at a place `w ∤ p` with `E(K_w)[p] = 0`.** There `H¹(K_w, E[p]) = 0`,
so the image of every descent class in `H¹(K_w, E)` vanishes; that image is minus the local class
of `D.Q`. -/
theorem descentClassesVanishAt_of_localTorsion (W : WeierstrassCurve ℚ) [W.IsElliptic] {p : ℕ}
    [Fact p.Prime] (w : HeightOneSpectrum (𝓞 K)) (hp : (p : 𝓀[w.adicCompletion K]) ≠ 0)
    (htors : ∀ [DecidableEq (w.adicCompletion K)]
      (Q : ((W⁄K)⁄(w.adicCompletion K)).toAffine.Point), p • Q = 0 → Q = 0) :
    DescentClassesVanishAt W p w := by
  classical
  intro f _ _ P D
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
  obtain ⟨R, hR⟩ := exists_nsmul_eq_of_isUnit hpK P
  have h := pointRes_toPointH1_eq_zero_of_localTorsion_eq_zero (W⁄K) w hp htors
    (D.descentClass hR)
  rw [toPointH1, D.explicitCoeff1_descentClass, map_neg, neg_eq_zero,
    (W⁄K).pointRes_eq_pointRes (placeEmb (Sum.inl w)) (localization w)] at h
  exact h

/-- **The refined local hypothesis gives the local condition at every place.** At each finite
place `w` of `K`: good reduction, or `w ∤ p` and `E(K_w)[p] = 0`, or the local condition itself
(for instance from `descentClassesVanishAt_of_splitMultiplicative`). -/
theorem descentClassesVanishAt_of_good_or_torsion_or_vanishing (hK : Module.finrank ℚ K = 2)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (𝓞 K))
    (h3 : (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))),
          (integralModel 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
      ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧
        ∀ [DecidableEq (w.adicCompletion K)] (Q : ((W⁄K)⁄(w.adicCompletion K)).toAffine.Point),
          p • Q = 0 → Q = 0) ∨
      DescentClassesVanishAt W p w) :
    DescentClassesVanishAt W p w := by
  rcases h3 with ⟨_, _⟩ | ⟨hne, htors⟩ | hv
  · exact descentClassesVanishAt_of_good hK W p w
  · exact descentClassesVanishAt_of_localTorsion W w hne htors
  · exact hv

end Global

end TauTrack.LocalTamagawa
