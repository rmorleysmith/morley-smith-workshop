module

public import TauTrack.Corners.ShaAmplitude.Package
public import TauTrack.GrossZagier.SiegelMetaplecticBSD

/-!
# The squared-amplitude formula as an instance of `MatchesTateBSD`

`GrossZagier.SiegelMetaplecticBSD` packages an elliptic curve `E/ℚ` with a weight-two form `f`,
the automorphic rank `r_aut = ord_{s=1} L(f, s)` and the leading value `Q_aut`
(`SiegelMetaplecticBSDDatum`), and states the matching with Tate's invariants
(`MatchesTateBSD`: `r_aut = rank E(ℚ)` and `Q_aut = bsdQuotient(E)` with `Ш` finite), which is
equivalent to the Birch–Swinnerton-Dyer statement for `E` with `Ш` finite
(`matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha`).

For a twist `E^D` with a datum `d` of rank `0` whose leading value is `L(f ⊗ χ_D, 1)` (the datum
attached to the newform of `E^D`, which is the twist of `f` by `χ_D`), `MatchesTateBSD d` is
exactly the statement

  `rank E^D(ℚ) = 0`, `Ш(E^D)` finite, and `#Ш(E^D) · ∏ c_p / #E^D(ℚ)_tors² = κ_E · t_D² · λ(D)`

(`matchesTateBSD_iff_shaQuotient`). So each identity of `sha_amplitude.py`, one pair `(E, D)` at a
time, is the leading-coefficient clause of `MatchesTateBSD` for `E^D`: the instance of the
conjecture `SiegelMetaplecticTateEquivalenceConjecture` at the curve `E^D`, read through Gross's
formula on the lattice side. At `11a1 ⊗ χ₋₆₇` the right-hand side is `9`
(`matchesTateBSD_m67_iff`).
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.SiegelMetaplecticBSD
open TauTrack.S48

namespace TauTrack.Corners.ShaAmplitude

/-- **`MatchesTateBSD` for a twist, through Gross's formula.** For a datum `d` of `E^D` of rank
`0` with leading value `L(f ⊗ χ_D, 1)` and real period `Ω(E^D)`, matching Tate's invariants is
`rank = 0`, `Ш` finite and `#Ш · ∏ c_p / #tors² = κ_E t_D² λ(D)`. -/
theorem GrossTwistInputs.matchesTateBSD_iff_shaQuotient (G : GrossTwistInputs)
    {ED : WeierstrassCurve ℚ} [ED.IsElliptic] (d : SiegelMetaplecticBSDDatum ED)
    (hr : d.r_aut = 0) (hQ : (d.Q_aut : ℂ) = G.LD) (hΩ : ED.minimalRealPeriod = G.ΩD) :
    d.MatchesTateBSD ↔ Module.finrank ℤ ED.toAffine.Point = 0 ∧
      ∃ _ : Finite ED.sha, shaQuotient ED = G.kappa * G.t ^ 2 * G.lambda := by
  unfold SiegelMetaplecticBSDDatum.MatchesTateBSD
  rw [hr]
  constructor
  · rintro ⟨h0, hfin, hq⟩
    refine ⟨h0.symm, hfin, (G.bsdQuotient_eq_iff ED h0.symm hΩ).mp ?_⟩
    rw [← hq]
    exact hQ
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0.symm, hfin, ?_⟩
    have h := (G.bsdQuotient_eq_iff ED h0 hΩ).mpr hs
    exact_mod_cast hQ.trans h.symm

namespace Level11

/-- **`11a1 ⊗ χ₋₆₇`.** For a datum `d` of `E^{−67} = E.quadraticTwistOf 1 17` of rank `0` with
leading value `L(f₁₁ ⊗ χ₋₆₇, 1)`, `MatchesTateBSD d` holds exactly when `E^{−67}(ℚ)` has rank `0`,
`Ш` is finite and `#Ш · ∏ c_p / #tors² = 9` (PARI: `#Ш = 9`, `∏ c_p = 1`, `#tors = 1`). -/
theorem matchesTateBSD_m67_iff (d : SiegelMetaplecticBSDDatum (E11Q.quadraticTwistOf 1 17))
    (hr : d.r_aut = 0)
    (hQ : (d.Q_aut : ℂ) =
      ModularForm.L two_pos (twistChiD 11 GrossPrime.Q11.fund_m67 TauTrack.eta11Form) 1) :
    d.MatchesTateBSD ↔ Module.finrank ℤ (E11Q.quadraticTwistOf 1 17).toAffine.Point = 0 ∧
      ∃ _ : Finite (E11Q.quadraticTwistOf 1 17).sha,
        shaQuotient (E11Q.quadraticTwistOf 1 17) = 9 := by
  rw [← kappa_t_sq_lambda_inputs11_m67]
  exact inputs11_m67.matchesTateBSD_iff_shaQuotient d hr hQ rfl

end Level11

end TauTrack.Corners.ShaAmplitude
