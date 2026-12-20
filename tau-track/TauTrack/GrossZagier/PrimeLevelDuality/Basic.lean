module

public import TauTrack.GrossZagier.KleinDuality

/-!
# Duality of orbital sums along a family of quaternary lattices

For a positive definite even quaternary Gram matrix `G` and `D < 0` put

`S_G(D) = ∑_{T ∈ reducedEvenForms D} r_G⁽²⁾(T) / #Aut⁺(T)` (`orbitalSum`).

`KleinDuality.orbitalRepSum_eq_dual` gives `S_G(D) = S_{N·G⁻¹}(D)` when `det G = N²`.

A `DualFamily N ι` is a family `c i j` of such matrices (`EvenQuatGram N`) indexed by pairs, with
a permutation `w` of the index set such that the rescaled dual of `c i j` is `c i (w j)` in
another basis. The example: `ι` the left ideal classes `I₁, …, I_h` of a maximal order of the
quaternion algebra ramified at a prime `p` and `∞`, `c i j` the lattice `I_i⁻¹ I_j` with the
norm form scaled by its norm, and `w` the permutation `I_j ↦ I_j 𝔓` by the two-sided prime `𝔓`
above `p`; then `p · (I_i⁻¹ I_j)^∨ = I_i⁻¹ I_j 𝔓` up to scaling, because `𝔓² = (p)` and the dual
of an ideal of a maximal order under the trace form is its conjugate inverse times `𝔓⁻¹`.

* `DualFamily.orbitalSum_eq`: `S_{c i j}(D) = S_{c i (w j)}(D)` for every `D < 0`.
* `DualFamily.sum_eq_zero`: for weights `u` invariant under `w` and a vector `e` with
  `e ∘ w = −e`, every row sum `∑_j e_j u_j S_{c i j}(D)` vanishes.
* `DualFamily.sum_sum_eq_zero`: so does `∑_{i,j} a_i e_j u_j S_{c i j}(D)` for every `a`.

On the space of functions on the classes, `w` commutes with the Brandt operators and acts on an
eigenvector by a sign; at prime level `p` this sign is the eigenvalue of `T_p`, which is the
sign of the functional equation of the newform of weight 2. The vanishing of
`OrbitalBocherer37.orbitalRepSum_gramC_eq_gramD` at level 37 is the case `e = (0, 1, −1)`.
The families at levels 37, 43, 53 and 61 are in `PrimeLevelDuality/Level*.lean`.
-/

@[expose] public section

open Matrix

namespace TauTrack.GrossZagier.PrimeLevelDuality

open TauTrack.Siegel TauTrack.GrossZagier.BochererBridge
  TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.GrossZagier.KleinDuality

/-- The class-weighted sum of the genus-2 representation numbers of `G` over the reduced even
binary forms of discriminant `D`. -/
noncomputable def orbitalSum (G : Matrix (Fin 4) (Fin 4) ℤ) (D : ℤ) : ℚ :=
  ∑ T ∈ reducedEvenForms D, (quatRep2 G T : ℚ) / (autSL2Card T : ℚ)

/-- A family of even quaternary Gram matrices of determinant `N²` indexed by pairs, in which the
rescaled dual of `c i j` is `c i (w j)` after a change of basis. -/
structure DualFamily (N : ℕ) (ι : Type*) where
  /-- The Gram matrices. -/
  c : ι → ι → EvenQuatGram N
  /-- The permutation induced by the rescaled dual. -/
  w : Equiv.Perm ι
  /-- The change of basis from the rescaled dual of `c i j` to `c i (w j)`. -/
  h : ι → ι → Matrix (Fin 4) (Fin 4) ℤ
  /-- Its inverse. -/
  h' : ι → ι → Matrix (Fin 4) (Fin 4) ℤ
  mul : ∀ i j, h i j * h' i j = 1
  mul' : ∀ i j, h' i j * h i j = 1
  dual : ∀ i j, (c i (w j)).G = (h i j)ᵀ * (c i j).A * h i j

namespace DualFamily

variable {N : ℕ} {ι : Type*} (F : DualFamily N ι)

/-- **Duality along the family**: `S_{c i j}(D) = S_{c i (w j)}(D)` for every `D < 0`. -/
theorem orbitalSum_eq (hN : 0 < N) (i j : ι) {D : ℤ} (hD : D < 0) :
    orbitalSum (F.c i j).G D = orbitalSum (F.c i (F.w j)).G D :=
  orbitalRepSum_eq_of_dual_basisChange hN (F.c i j) (F.mul i j) (F.mul' i j) (F.dual i j) hD

/-- **The row sums against an anti-invariant vector vanish.** If `u ∘ w = u` and `e ∘ w = −e`,
then `∑_j e_j u_j S_{c i j}(D) = 0` for every `i` and every `D < 0`. -/
theorem sum_eq_zero [Fintype ι] (hN : 0 < N) (e u : ι → ℚ) (he : ∀ j, e (F.w j) = -e j)
    (hu : ∀ j, u (F.w j) = u j) (i : ι) {D : ℤ} (hD : D < 0) :
    ∑ j, e j * u j * orbitalSum (F.c i j).G D = 0 := by
  have h := Equiv.sum_comp F.w fun j ↦ e j * u j * orbitalSum (F.c i j).G D
  have h2 : ∑ j, e (F.w j) * u (F.w j) * orbitalSum (F.c i (F.w j)).G D =
      -∑ j, e j * u j * orbitalSum (F.c i j).G D := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [he, hu, ← F.orbitalSum_eq hN i j hD]
    ring
  linarith

/-- **The bilinear form `(a, e) ↦ ∑ a_i e_j u_j S_{c i j}(D)` vanishes on anti-invariant `e`.** -/
theorem sum_sum_eq_zero [Fintype ι] (hN : 0 < N) (a e u : ι → ℚ)
    (he : ∀ j, e (F.w j) = -e j) (hu : ∀ j, u (F.w j) = u j) {D : ℤ} (hD : D < 0) :
    ∑ i, ∑ j, a i * (e j * u j * orbitalSum (F.c i j).G D) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.mul_sum, F.sum_eq_zero hN e u he hu i hD, mul_zero]

end DualFamily

end TauTrack.GrossZagier.PrimeLevelDuality
