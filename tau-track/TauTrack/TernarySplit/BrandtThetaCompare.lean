/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TernarySplit.Brandt389PrimeLevel
import TauTrack.BSDLadder.KroneckerTheta
import TauTrack.BSDLadder.X0ThreeEightyNineShells

/-!
# Theta series of two quaternary lattices of prime level agree once they agree to Sturm's bound

For a prime `N` and two even quaternary lattices `c, d` of level `N` and determinant `N²`
(`EvenQuatGram N`), the half-difference `(θ_c − θ_d)/2` is a cusp form of weight 2 on `Γ₀(N)`
(`EvenQuatGram.halfDiffCusp`). If `r_c(2m) = r_d(2m)` for `m < 2(N + 1)/12 + 1`, Sturm's bound
(`PrimeLevel.cuspFormN_eq_zero_of_coeff`) makes it zero, so `r_c(2m) = r_d(2m)` for every `m`
(`representationNumber_eq_of_sturm`). With two certified theta tables (`AgreeTo`) the hypothesis
is a comparison of two lists (`representationNumber_eq_of_tables`).

This is how the generated quaternion lattices `I_i⁻¹I_j` of `Q{p}Brandt.lean` are matched with the
lattices of the corpus at the same level (`Q{p}Corpus.lean`): equal theta series, and so equal
Brandt matrix entries (Brandt, Eichler; the theta series of the ideal classes as in Gross 1987).
Sturm (1987) for the bound. Two lattices with one theta series need not be isometric; the
isometries are checked by PARI's `qfisom` in `gen_quat_corpus.py` and are not used here.
-/

open PowerSeries ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauTrack.TernarySplit.ThetaCompare

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
  TauTrack.BSDLadder.X0ThreeEightyNine

/-- **Sturm's bound for theta series of prime level**: two even quaternary lattices of prime
level `N` and determinant `N²` whose representation numbers agree below
`2(N + 1)/12 + 1` have the same theta series. -/
theorem representationNumber_eq_of_sturm {N : ℕ} (hN : N.Prime) (c d : EvenQuatGram N)
    (h : ∀ m < 2 * (N + 1) / 12 + 1,
      c.lattice.representationNumber (2 * m) = d.lattice.representationNumber (2 * m))
    (m : ℕ) : c.lattice.representationNumber (2 * m) = d.lattice.representationNumber (2 * m) := by
  have : NeZero N := ⟨hN.ne_zero⟩
  have h0 : c.halfDiffCusp d hN = 0 :=
    TernarySplit.PrimeLevel.cuspFormN_eq_zero_of_coeff hN _ fun i hi ↦ by
      rw [EvenQuatGram.qExpansion_halfDiffCusp_coeff, h i hi, sub_self, zero_div]
  have hm := c.qExpansion_halfDiffCusp_coeff d hN m
  have hz : (qExpansion 1 (c.halfDiffCusp d hN)).coeff m = 0 := by
    rw [h0]
    have : ⇑(0 : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) = (0 : ℍ → ℂ) := rfl
    simp [qExpansion, cuspFunction, this]
  rw [hz, eq_comm, div_eq_zero_iff, sub_eq_zero] at hm
  exact_mod_cast hm.resolve_right two_ne_zero

/-- **Two certified theta tables that agree to Sturm's bound give equal theta series.** -/
theorem representationNumber_eq_of_tables {N : ℕ} (hN : N.Prime) (c d : EvenQuatGram N)
    {Bc Bd : ℕ} {sc sd : List ℕ} (hc : AgreeTo Bc (thetaZ c) (zN sc))
    (hd : AgreeTo Bd (thetaZ d) (zN sd)) (hBc : 2 * (N + 1) / 12 + 1 ≤ Bc + 1)
    (hBd : 2 * (N + 1) / 12 + 1 ≤ Bd + 1)
    (hs : ∀ m < 2 * (N + 1) / 12 + 1, sc.getD m 0 = sd.getD m 0) (m : ℕ) :
    c.lattice.representationNumber (2 * m) = d.lattice.representationNumber (2 * m) :=
  representationNumber_eq_of_sturm hN c d (fun m hm ↦ by
    have h1 := hc m (by omega)
    have h2 := hd m (by omega)
    rw [coeff_thetaZ, zN] at h1 h2
    have : (c.lattice.representationNumber (2 * m) : ℤ) = d.lattice.representationNumber (2 * m) := by
      rw [h1, h2, hs m hm]
    exact_mod_cast this) m

end TauTrack.TernarySplit.ThetaCompare
