module

public import TauTrack.Kolyvagin.LagrangianEigen
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Unramified
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Local linear algebra at a Kolyvagin prime

Let `F` be a finite extension of `ℚ_ℓ`, `E/F` an elliptic curve and `p ≠ ℓ` a prime. Then
`V = H¹(F, E[p])` is an `𝔽_p`-space with the local Tate pairing, and `U = H¹_ur(F, E[p])` is the
subspace of unramified classes. This file records what Kolyvagin's argument needs of `(V, U)`:

* `V` is an `𝔽_p`-space (`h1ZModModule`), and the local Tate pairing is `𝔽_p`-bilinear
  (`localPairing`, taken in the order `(u, z) ↦ ⟨z, u⟩`);
* `U` contains its own orthogonal (`mem_unramified_of_forall_localPairing_eq_zero`), from Tate's
  unramified duality in TauCeti, and is isotropic (`localPairing_eq_zero_of_mem_unramified`);
* `U` has dimension at most two (`finrank_unramified_le_two`), since `#U = #E(F)[p] ≤ p²`.

**Theorem** (`lagrangianInvolution_unramified`). An `𝔽_p`-linear involution of `V` that preserves
the local Tate pairing and `U`, and is neither `1` nor `−1` on `U`, makes `(V, U)` a
`LagrangianInvolution`. At a Kolyvagin prime `λ = ℓO_K` of an imaginary quadratic field `K`,
with `F = K_λ`, the involution is the action of `Gal(K_λ/ℚ_ℓ)`, which acts on `U ≅ E[p]` as
`Frob_ℓ`, with eigenvalues `1` and `−1`.

TauCeti's unramified duality
(`mem_unramifiedTorsionCohomology_iff_forall_localTateWeilPairing_eq_zero`) tests a class in the
first slot of the pairing; `localPairing` is flipped so that the test is in the second slot, as in
`LagrangianInvolution`.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology

section Bilinear

variable {M : Type*} [AddCommGroup M] (p : ℕ) [Module (ZMod p) M]

/-- An additive pairing with values in `ℤ/p` on a `ℤ/p`-module, as a bilinear map. -/
def toZModBilin (B : M →+ M →+ ZMod p) : M →ₗ[ZMod p] M →ₗ[ZMod p] ZMod p :=
  ((AddMonoidHom.toZModLinearMapEquiv p).toAddMonoidHom.comp B).toZModLinearMap p

@[simp]
theorem toZModBilin_apply (B : M →+ M →+ ZMod p) (x y : M) : toZModBilin p B x y = B x y :=
  rfl

end Bilinear

section Module

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (p : ℕ)

/-- `H¹(K, E[p])` is an `𝔽_p`-space: `p` kills the coefficients, hence every class. -/
noncomputable instance h1ZModModule :
    Module (ZMod p) (H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p)) :=
  AddCommGroup.zmodModule (nsmul_H1_eq_zero fun P => AddSubgroup.torsionBy.nsmul P)

end Module

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ)

/-- The local Tate pairing on `H¹(F, E[p])` as an `𝔽_p`-bilinear form, `(u, z) ↦ ⟨z, u⟩`. -/
noncomputable def localPairing (hp : IsUnit (p : F)) :
    H1 (AbsoluteGaloisGroup F) (W.TorsionCoeff p) →ₗ[ZMod p]
      H1 (AbsoluteGaloisGroup F) (W.TorsionCoeff p) →ₗ[ZMod p] ZMod p :=
  toZModBilin p (W.localTateWeilPairing p hp).flip

@[simp]
theorem localPairing_apply (hp : IsUnit (p : F))
    (u z : H1 (AbsoluteGaloisGroup F) (W.TorsionCoeff p)) :
    localPairing W p hp u z = W.localTateWeilPairing p hp z u :=
  rfl

omit [W.IsElliptic] in
/-- The unramified classes `H¹_ur(F, E[p])` as an `𝔽_p`-subspace. -/
noncomputable def unramified : Submodule (ZMod p) (H1 (AbsoluteGaloisGroup F) (W.TorsionCoeff p)) :=
  AddSubgroup.toZModSubmodule p (W.unramifiedTorsionCohomology p)

omit [W.IsElliptic] in
@[simp]
theorem mem_unramified {c : H1 (AbsoluteGaloisGroup F) (W.TorsionCoeff p)} :
    c ∈ unramified W p ↔ c ∈ W.unramifiedTorsionCohomology p :=
  Iff.rfl

section Padic

variable (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension F ℓ] {p}

/-- **`U` contains its own orthogonal** (Tate's unramified duality, for `ℓ ∤ p`). -/
theorem mem_unramified_of_forall_localPairing_eq_zero (hℓp : ¬ ℓ ∣ p) (hp : IsUnit (p : F))
    (z : H1 (AbsoluteGaloisGroup F) (W.TorsionCoeff p))
    (hz : ∀ u ∈ unramified W p, localPairing W p hp u z = 0) : z ∈ unramified W p :=
  (W.mem_unramifiedTorsionCohomology_iff_forall_localTateWeilPairing_eq_zero ℓ hℓp z).2 hz

/-- **`U` is isotropic.** -/
theorem localPairing_eq_zero_of_mem_unramified (hℓp : ¬ ℓ ∣ p) (hp : IsUnit (p : F))
    {u z : H1 (AbsoluteGaloisGroup F) (W.TorsionCoeff p)} (hu : u ∈ unramified W p)
    (hz : z ∈ unramified W p) : localPairing W p hp u z = 0 :=
  (W.mem_unramifiedTorsionCohomology_iff_forall_localTateWeilPairing_eq_zero ℓ hℓp z).1 hz u hu

end Padic

section Dimension

variable {p} [Fact p.Prime]

instance finite_unramified : Finite (unramified W p) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  inferInstanceAs (Finite (W.unramifiedTorsionCohomology p))

instance finiteDimensional_unramified : FiniteDimensional (ZMod p) (unramified W p) :=
  Module.Finite.of_finite

/-- **`U` has dimension at most two**: `#U = #E(F)[p] ≤ #E[p] = p²`. -/
theorem finrank_unramified_le_two (hp : IsUnit (p : F)) :
    Module.finrank (ZMod p) (unramified W p) ≤ 2 := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hcard : Nat.card (unramified W p) ≤ p ^ 2 := by
    change Nat.card (W.unramifiedTorsionCohomology p) ≤ p ^ 2
    rw [W.natCard_unramifiedTorsionCohomology p, ← W.natCard_torsionCoeff hp]
    exact Nat.card_le_card_of_injective _ (W.baseTorsionCoeff_injective p)
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hcard
  exact (Nat.pow_le_pow_iff_right hp1).1 hcard

end Dimension

section Lagrangian

variable (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension F ℓ] {p} [Fact p.Prime]

/-- **The local structure at a Kolyvagin prime.** An involution of `H¹(F, E[p])` preserving the
local Tate pairing and the unramified classes, and neither `1` nor `−1` on them, makes the
unramified classes a `LagrangianInvolution`. -/
theorem lagrangianInvolution_unramified (hℓp : ¬ ℓ ∣ p) (hp : IsUnit (p : F))
    (τ : H1 (AbsoluteGaloisGroup F) (W.TorsionCoeff p) →ₗ[ZMod p]
      H1 (AbsoluteGaloisGroup F) (W.TorsionCoeff p))
    (hτ : ∀ c, τ (τ c) = c)
    (hB : ∀ a b, W.localTateWeilPairing p hp (τ a) (τ b) = W.localTateWeilPairing p hp a b)
    (hU : ∀ u ∈ unramified W p, τ u ∈ unramified W p)
    (hne : ∀ δ : ZMod p, δ * δ = 1 → ∃ u ∈ unramified W p, τ u ≠ δ • u) :
    LagrangianInvolution (localPairing W p hp) τ (unramified W p) :=
  LagrangianInvolution.of_finrank hτ (fun a b => hB b a) hU
    (mem_unramified_of_forall_localPairing_eq_zero W ℓ hℓp hp)
    (finrank_unramified_le_two W hp) hne

end Lagrangian

end TauTrack.Kolyvagin
