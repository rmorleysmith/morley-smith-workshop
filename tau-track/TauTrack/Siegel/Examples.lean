module

public import TauTrack.Siegel.DegreeOne
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.LevelOne

/-!
# First examples of Siegel modular forms (degree one)

Through the degree-one comparison (`DegreeOne.exists_siegelModularForm`), every level-one modular
form is a Siegel modular form of degree one. In particular the theta series of an even
unimodular lattice of rank `2k` is a Siegel modular form of degree one and weight `k`.
-/

@[expose] public section

open Module UpperHalfPlane
open scoped MatrixGroups

namespace TauTrack.Siegel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}

/-- The theta series of an even unimodular lattice of rank `2k` is a Siegel modular form of
degree one and weight `k`. -/
theorem exists_theta_degreeOne (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hk : finrank ℝ E = 2 * k) :
    ∃ F : SiegelModularForm (Fin 1) k,
      ∀ z : ℍ, F (DegreeOne.toSiegel z) = ZLattice.thetaSeries L z := by
  obtain ⟨F, hF⟩ := DegreeOne.exists_siegelModularForm (ZLattice.thetaForm hL hU hk)
  exact ⟨F, fun z => by rw [hF z, ZLattice.coe_thetaForm]⟩

end TauTrack.Siegel
