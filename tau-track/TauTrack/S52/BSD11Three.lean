import TauTrack.S48.BSD11
import TauTrack.S52.Isogeny11

/-!
# BSD for 11a1 from three named inputs

S48's `birchSwinnertonDyer_11a1` takes `BSDInputs11`: modularity, the Manin constant, rank 0, and `Ш` trivial.
Rank 0 is now a theorem (`finrank_point_curve11a2`: the parity descent on 11a3 and the 5-isogeny
`X₁(11) → X₀(11)`), so three inputs remain.

* `card_point_curve11a2`: `#E(ℚ) = 5` for 11a1.
* `BSDInputs11Three`: modularity, Manin constant 1, `Ш` trivial.
* `BSDInputs11Three.toBSDInputs11`: the four inputs of S48, with the rank filled in.
* `birchSwinnertonDyer_11a1_of_three`: **BSD for 11a1, in TauCeti's form, from the three inputs.**

None of the three inputs is proved here. Modularity is a theorem (Wiles; Taylor–Wiles; for this curve classical),
the Manin constant of 11a1 is 1, and `Ш(11a1)` is trivial (Miller, building on Kolyvagin and Mazur): sources in
`docs/S51-INPUTS.md`, rows 6–9. S52 step 1(b) (`docs/S52-PROGRESS.md`).
-/

open TauCeti TauCeti.WorkedExamples

namespace TauTrack.S52

open TauTrack.S48

/-- **`E(ℚ)` of 11a1 has exactly five elements**: rank 0 makes every point torsion, and S48's
`card_torsion_curve11a2` counts the torsion. -/
theorem card_point_curve11a2 : Nat.card (curve11a2.baseChange ℚ).toAffine.Point = 5 := by
  have hfg : AddGroup.FG (curve11a2.baseChange ℚ).toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := (curve11a2.baseChange ℚ).toAffine)
  have : Module.Finite ℤ (curve11a2.baseChange ℚ).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr hfg
  have htors : Module.IsTorsion ℤ (curve11a2.baseChange ℚ).toAffine.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp finrank_point_curve11a2
  have htop : AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point = ⊤ := by
    rw [eq_top_iff]
    intro P _
    exact (isAddTorsion_iff_isTorsion_int.mpr htors) P
  rw [← card_torsion_curve11a2, htop, AddSubgroup.card_top]

/-- **The three inputs** that remain for BSD at 11a1 once the rank is proved. -/
structure BSDInputs11Three : Prop where
  /-- **Modularity**: the Dirichlet coefficients of `L(E, s)` are the coefficients of `f = η(z)²η(11z)²`. -/
  modularity : ∀ n : ℕ, E11Q.LFunction n = newform11 n
  /-- **Manin constant 1**: the real period of the minimal model is `5·L(f, 1)`. -/
  maninConstant : (E11Q.minimalRealPeriod : ℂ) = 5 * Lf 1
  /-- **The Shafarevich–Tate group is trivial.** -/
  sha : Nat.card E11Q.sha = 1

/-- The four inputs of S48, with the rank supplied by `finrank_point_curve11a2`. -/
theorem BSDInputs11Three.toBSDInputs11 (h : BSDInputs11Three) : BSDInputs11 where
  modularity := h.modularity
  maninConstant := h.maninConstant
  rank := finrank_point_curve11a2
  sha := h.sha

/-- **The Birch and Swinnerton-Dyer conjecture for 11a1, from three inputs**, in TauCeti's form. -/
theorem birchSwinnertonDyer_11a1_of_three (h : BSDInputs11Three) : E11Q.BirchSwinnertonDyer :=
  birchSwinnertonDyer_11a1 h.toBSDInputs11

end TauTrack.S52
