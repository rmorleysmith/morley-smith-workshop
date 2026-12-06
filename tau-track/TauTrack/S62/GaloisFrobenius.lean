import TauTrack.S62.GaloisTate
import TauCeti.NumberTheory.NumberField.Frobenius
import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# `frobClass` from a genuine arithmetic Frobenius

`GaloisTate.lean` defines Frobenius on `NS(E_i × E_i)` by a rule, `frobClass p`: conjugation of
classes when `χ₋₄(p) = −1`, the identity otherwise. This file derives that rule from a genuine
Frobenius element. Let `K` be a number field containing `ι` with `ι² = −1`, and let
`σ ∈ Gal(K/ℚ)` be an arithmetic Frobenius at a prime `Q` of `𝓞 K` above an odd prime `p`
(TauCeti's `IsArithFrobAt`). Then:

* `isArithFrobAt_apply_sqrt_neg_one`: **`σ(ι) = χ₋₄(p)·ι`**, by TauCeti's
  `NumberField.isArithFrobAt_apply_sqrt` and Mathlib's `legendreSym.at_neg_one`
  (the first supplement to quadratic reciprocity).
* `isArithFrobAt_cmMap`: **`σ ∘ [ι] = [χ₋₄(p)·ι] ∘ σ` on `K`-points**: `σ` sends the graph of the
  automorphism `[ι] : (x, y) ↦ (−x, ιy)` of `y² = x³ − x` to the graph of `[σ(ι)]`.
* `autClass σ ι`: the action on classes read off from `σ(ι)`: the identity if `σ` fixes `ι`,
  S51's conjugation `conjClass` if not.
* `frobClass_eq_autClass`: **`frobClass p = autClass σ ι`**.
* `galoisInvFrob K ι`: the classes in `NS` fixed by `autClass σ ι` for every arithmetic Frobenius
  `σ` at every prime of `𝓞 K` above an odd prime. `galoisInvFrob_eq`: for `K/ℚ` Galois it is
  `galoisInv oddPrimes` (Frobenius elements exist at every prime: TauCeti's
  `exists_isArithFrobAt_int_of_liesOver`).
* `tate_EiEi_rat_frob`: **the pole order of `L(H²(E_i × E_i), s)` at `s = 2` is the rank of
  the classes fixed by the genuine Frobenius elements of `Gal(K/ℚ)`**, both `3`;
  `tate_EiEi_rat_cyclotomic` is the instance `K = ℚ(ζ₄)`.

## What is still modelled

The step from the curve to the classes. `isArithFrobAt_cmMap` is a statement about points: `σ`
maps the graph of `[ι]` to the graph of `[σ(ι)]`. That the class of the transported cycle is
`autClass σ ι` applied to the class of the cycle (`frobClass_graphClass`, `conjClass_graphClass`)
is the compatibility of the cycle class map with the Galois action, which needs étale cohomology
(wall W6). What is no longer a rule is the sign: it is the action of a Frobenius element of
`Gal(K/ℚ)` on `√−1`, not `χ₋₄(p)` by definition.

The probe of TauCeti's `T_ℓ` API (S75, `docs/ZETA-TATE-CONSOLIDATION.md` §T4) found the Galois
action on the Tate module (`tateModuleGaloisRepresentation`) and the Galois action on isogenies
(`Isogeny.galoisConj`), but no map `End(E) → End(T_ℓ E)` and no CM structure on TauCeti's
`y² = x³ − x`; so the class-level action cannot yet be derived from `T_ℓ`.

Credits: Deuring (the reduction of CM curves), Tate (1965); TauCeti for `IsArithFrobAt` and the
Frobenius action on square roots. S75 T4.
-/

open NumberField Ideal

namespace TauTrack.S62

open TauTrack.S41 TauTrack.S51 TauCeti.Hodge TauCeti.Hodge.StandardWeightOne

variable {K : Type*} [Field K] [NumberField K]

/-- **A genuine Frobenius acts on `√−1` by `χ₋₄(p)`**: if `σ ∈ Gal(K/ℚ)` is an arithmetic
Frobenius at a prime above the odd prime `p` and `ι² = −1`, then `σ(ι) = χ₋₄(p)·ι`. -/
theorem isArithFrobAt_apply_sqrt_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ι : K}
    (hι : ι ^ 2 = -1) (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(p : ℤ)})] {σ : K ≃ₐ[ℚ] K}
    (hσ : IsArithFrobAt ℤ σ Q) : σ ι = (ZMod.χ₄ (p : ZMod 4) : K) * ι := by
  have hd : ¬ (p : ℤ) ∣ -1 := fun h ↦ (Fact.out : p.Prime).ne_one
    (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) (dvd_neg.mp h))
  have hx : ι ^ 2 = algebraMap ℤ K (-1) := by rw [hι, map_neg, map_one]
  rw [NumberField.isArithFrobAt_apply_sqrt hp2 hd hx Q hσ, legendreSym.at_neg_one hp2,
    zsmul_eq_mul]

/-- **A genuine Frobenius conjugates `[ι]` to `[χ₋₄(p)·ι]`** on `K`-points:
`σ([ι]P) = [χ₋₄(p)·ι](σP)`. So `σ` sends the graph of `[ι]` to the graph of `[σ(ι)]`. -/
theorem isArithFrobAt_cmMap {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ι : K} (hι : ι ^ 2 = -1)
    (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(p : ℤ)})] {σ : K ≃ₐ[ℚ] K}
    (hσ : IsArithFrobAt ℤ σ Q) (P : K × K) :
    Prod.map σ σ (cmMap ι P) =
      cmMap ((ZMod.χ₄ (p : ZMod 4) : K) * ι) (Prod.map σ σ P) := by
  rw [← isArithFrobAt_apply_sqrt_neg_one hp2 hι Q hσ]
  simp [cmMap]

open Classical in
/-- The action of a field automorphism `τ` on the classes, read off from `τ(ι)`: the identity if
`τ` fixes `ι`, conjugation of classes (`Γ_ι ↦ Γ_{−ι}`) if not. -/
noncomputable def autClass (τ : K ≃ₐ[ℚ] K) (ι : K) :
    StandardWeightOne.Lattice (Fin 3) →ₗ[ℤ] StandardWeightOne.Lattice (Fin 3) :=
  if τ ι = ι then LinearMap.id else conjClass

/-- **The modelled Frobenius is the genuine one**: `frobClass p = autClass σ ι` for every
arithmetic Frobenius `σ` at a prime of `𝓞 K` above the odd prime `p`. -/
theorem frobClass_eq_autClass {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ι : K} (hι : ι ^ 2 = -1)
    (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(p : ℤ)})] {σ : K ≃ₐ[ℚ] K}
    (hσ : IsArithFrobAt ℤ σ Q) : frobClass p = autClass σ ι := by
  have hσι := isArithFrobAt_apply_sqrt_neg_one hp2 hι Q hσ
  have hι0 : ι ≠ 0 := by rintro rfl; simp at hι
  rcases chi4_odd ((Fact.out : p.Prime).odd_of_ne_two hp2) with h | h
  · rw [h, Int.cast_one, one_mul] at hσι
    rw [frobClass, ite_eq_right (by rw [h]; decide), autClass, ite_eq_left hσι]
  · rw [h, Int.cast_neg, Int.cast_one, neg_one_mul] at hσι
    have hne : ¬ σ ι = ι := by
      rw [hσι]
      intro h'
      have h2 : (2 : K) * ι = 0 := by linear_combination -h'
      exact hι0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
    rw [frobClass, ite_eq_left h, autClass, ite_eq_right hne]

variable (K) in
/-- The arithmetic Frobenius elements of `Gal(K/ℚ)` at the primes of `𝓞 K` above odd primes. -/
def frobAuts : Set (K ≃ₐ[ℚ] K) :=
  {σ | ∃ p ∈ oddPrimes, ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver (span {(p : ℤ)}) ∧
    IsArithFrobAt ℤ σ Q}

variable (K) in
/-- **The classes fixed by the genuine Frobenius elements**: those in `NS` fixed by
`autClass σ ι` for every `σ ∈ frobAuts K`. -/
noncomputable def galoisInvFrob (ι : K) : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  NS ⊓ ⨅ σ ∈ frobAuts K, LinearMap.ker (autClass σ ι - LinearMap.id)

theorem mem_galoisInvFrob (ι : K) (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ galoisInvFrob K ι ↔ x ∈ NS ∧ ∀ σ ∈ frobAuts K, autClass σ ι x = x := by
  simp [galoisInvFrob, Submodule.mem_iInf, sub_eq_zero]

/-- **For `K/ℚ` Galois, the genuine invariants are the modelled ones**: every odd prime has a prime
of `𝓞 K` above it and a Frobenius element there, and every Frobenius element acts as
`frobClass p`. -/
theorem galoisInvFrob_eq [IsGalois ℚ K] {ι : K} (hι : ι ^ 2 = -1) :
    galoisInvFrob K ι = galoisInv oddPrimes := by
  ext x
  rw [mem_galoisInvFrob, mem_galoisInv]
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h σ hσ ↦ ?_⟩
  · have : Fact p.Prime := ⟨hp.1⟩
    have : (span {(p : ℤ)}).IsPrime :=
      (span_singleton_prime (by exact_mod_cast hp.1.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp.1)
    obtain ⟨⟨Q, _, _⟩⟩ := (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
    obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (K := K) (p := p) Q
    rw [frobClass_eq_autClass hp.2 hι Q hσ]
    exact h σ ⟨p, hp, Q, inferInstance, inferInstance, hσ⟩
  · obtain ⟨p, hp, Q, _, _, hσQ⟩ := hσ
    have : Fact p.Prime := ⟨hp.1⟩
    rw [← frobClass_eq_autClass hp.2 hι Q hσQ]
    exact h p hp

theorem finrank_galoisInvFrob [IsGalois ℚ K] {ι : K} (hι : ι ^ 2 = -1) :
    Module.finrank ℤ (galoisInvFrob K ι) = 3 := by
  rw [galoisInvFrob_eq hι, finrank_galoisInv_oddPrimes]

/-- **The shape of Tate's conjecture for `E_i × E_i` over `ℚ`, with genuine Frobenius
elements**: for any number field `K` Galois over `ℚ` containing `√−1`, the order of the pole of
`L(H², s)` at `s = 2` is the rank of the classes in `NS` fixed by the arithmetic Frobenius
elements of `Gal(K/ℚ)` at the odd primes, acting through their action on `√−1`. The step from the
points (`isArithFrobAt_cmMap`) to the classes is still the modelled one (no cycle class map). -/
theorem tate_EiEi_rat_frob [IsGalois ℚ K] {ι : K} (hι : ι ^ 2 = -1) :
    HasPoleOfOrder LH2 2 (Module.finrank ℤ (galoisInvFrob K ι)) := by
  rw [finrank_galoisInvFrob hι]
  exact hasPoleOfOrder_LH2

/-- `ℚ(ζ₄)/ℚ` is the fourth cyclotomic extension (Mathlib's instance asks for
`NeZero ((4 : ℕ) : ℚ)`, which inference does not find in this form). -/
theorem isCyclotomicExtension_four_rat : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
  CyclotomicField.isCyclotomicExtension 4 ℚ

attribute [local instance] isCyclotomicExtension_four_rat

/-- **The instance `K = ℚ(ζ₄) = ℚ(i)`**, with `ι = ζ₄`. -/
theorem tate_EiEi_rat_cyclotomic :
    HasPoleOfOrder LH2 2 (Module.finrank ℤ (galoisInvFrob (CyclotomicField 4 ℚ)
      (IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)))) := by
  have : IsGalois ℚ (CyclotomicField 4 ℚ) := IsCyclotomicExtension.isGalois {4} ℚ _
  refine tate_EiEi_rat_frob ?_
  have h := (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).pow_of_dvd two_ne_zero
    (by norm_num : 2 ∣ 4)
  simp only [Nat.reduceDiv] at h
  exact h.eq_neg_one_of_two_right

end TauTrack.S62
