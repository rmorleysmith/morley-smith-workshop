module

public import TauTrack.S52.Shells37

/-!
# Quaternary lattices of prime level `p` and their theta series on `Γ₀(p)`

S52's `Gram37` at an arbitrary prime `p`: the norm forms of maximal orders and ideals of the
quaternion algebra ramified at `p` and infinity are even positive definite quaternary forms of
determinant `p²` and level `p`.

* `GramPrime p`: a symmetric even integer matrix `G` of size 4 with `G·A = p` for an integral `A`
  with even diagonal, `det G = p²`, and `G` positive definite.
* `GramPrime.level_lattice`: the level is exactly `p`; `GramPrime.thetaForm : M₂(Γ₀(p))`, from
  TauCeti's `ZLattice.thetaFormGamma0` (trivial nebentypus, as `p²` is a square), with
  `qExpansion_thetaForm_coeff`: the `m`-th coefficient is `r(2m)`.
* `GramPrime.coord_sq_le`: `p·xᵢ² ≤ Q(x)·Aᵢᵢ` (Cauchy–Schwarz against a column of `G⁻¹`), and
  `GramPrime.representationNumber_eq_shellCount`: the representation number is S52's
  `shellCount` over a box with `n·Aᵢᵢ < p·(bᵢ + 1)²`.

The proofs are those of `S52/Theta37` and `S52/Shells37` with 37 replaced by `p`. Used at
`p = 11` (`GrossZagier/Brandt11`). No novelty is claimed.

S79 stage G0 (`GrossZagier/Sheet`).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace TauTrack.GrossZagier

open TauCeti.IntegralLattice TauTrack.S52 TauTrack.Siegel

/-- An even positive definite quaternary form of determinant `p²` and level dividing `p`. -/
abbrev GramPrime (p : ℕ) := TauTrack.Siegel.EvenQuatGram p

namespace GramPrime

/-- The lattice `ℤ⁴ ⊂ ℚ⁴` with Gram matrix `c.G`. -/
noncomputable abbrev lattice {p : ℕ} (c : GramPrime p) : IntegralLattice (Fin 4 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 4)) c.G c.symm

theorem isEven_lattice {p : ℕ} (c : GramPrime p) : c.lattice.IsEven :=
  EvenQuatGram.isEven_lattice c

theorem isPosDef_lattice {p : ℕ} (c : GramPrime p) : c.lattice.IsPosDef :=
  EvenQuatGram.isPosDef_lattice c

theorem determinant_lattice {p : ℕ} (c : GramPrime p) : c.lattice.determinant = (p : ℤ) ^ 2 :=
  EvenQuatGram.determinant_lattice c

theorem level_lattice {p : ℕ} [Fact p.Prime] (c : GramPrime p) : c.lattice.level = p :=
  EvenQuatGram.level_lattice c

theorem representationNumber_lattice_zero {p : ℕ} (c : GramPrime p) :
    c.lattice.representationNumber 0 = 1 :=
  EvenQuatGram.representationNumber_lattice_zero c

theorem qExpansion_thetaForm_coeff {p : ℕ} [NeZero p] (c : GramPrime p) (m : ℕ) :
    (qExpansion 1 c.thetaForm).coeff m = (c.lattice.representationNumber (2 * m) : ℂ) :=
  EvenQuatGram.qExpansion_thetaForm_coeff c m

theorem form_lattice {p : ℕ} (c : GramPrime p) (x y : Fin 4 → ℚ) :
    c.lattice.form x y = ∑ i, x i * ∑ j, ((c.G i j : ℤ) : ℚ) * y j :=
  EvenQuatGram.form_lattice c x y

theorem coord_sq_le {p : ℕ} [NeZero p] (c : GramPrime p) (x : Fin 4 → ℚ) (i : Fin 4) :
    (p : ℚ) * x i ^ 2 ≤ c.lattice.form x x * ((c.A i i : ℤ) : ℚ) :=
  EvenQuatGram.coord_sq_le c x i

noncomputable abbrev coordEquiv {p : ℕ} (c : GramPrime p) : (Fin 4 → ℤ) ≃ₗ[ℤ] c.lattice :=
  EvenQuatGram.coordEquiv c

theorem coe_coordEquiv {p : ℕ} (c : GramPrime p) (v : Fin 4 → ℤ) :
    (c.coordEquiv v : Fin 4 → ℚ) = fun j ↦ (v j : ℚ) :=
  EvenQuatGram.coe_coordEquiv c v

theorem representationNumber_eq_shellCount {p : ℕ} [NeZero p] (c : GramPrime p)
    (n b0 b1 b2 b3 : ℕ)
    (h0 : (n : ℤ) * c.A 0 0 < p * ((b0 : ℤ) + 1) ^ 2)
    (h1 : (n : ℤ) * c.A 1 1 < p * ((b1 : ℤ) + 1) ^ 2)
    (h2 : (n : ℤ) * c.A 2 2 < p * ((b2 : ℤ) + 1) ^ 2)
    (h3 : (n : ℤ) * c.A 3 3 < p * ((b3 : ℤ) + 1) ^ 2) :
    c.lattice.representationNumber (n : ℚ) = shellCount c.G b0 b1 b2 b3 n :=
  EvenQuatGram.representationNumber_eq_shellCount c n b0 b1 b2 b3 h0 h1 h2 h3

end GramPrime

end TauTrack.GrossZagier
