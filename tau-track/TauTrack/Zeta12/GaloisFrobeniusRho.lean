import TauTrack.Zeta12.TatePoleRho
import TauTrack.S62.GaloisFrobenius

/-!
# `frobClassRho` from a genuine arithmetic Frobenius

`S62/GaloisFrobenius.lean` for `E_ρ × E_ρ`. `GaloisRho.lean` defines Frobenius on
`NS(E_ρ × E_ρ)` by a rule: `frobClassRho p` is the conjugation `conjRho` when `p ≡ 2 (mod 3)` and
the identity otherwise. Here the rule is derived from a genuine Frobenius element. Let `K` be a
number field containing `ρ` with `ρ² + ρ + 1 = 0`, and `σ ∈ Gal(K/ℚ)` an arithmetic Frobenius at a
prime `Q` of `𝓞 K` above a prime `p ≠ 3` (`p = 2` included).

* `isArithFrobAt_apply_cubeRoot`: **`σ(ρ) = ρ^p`**, by Mathlib's
  `AlgHom.IsArithFrobAt.apply_of_pow_eq_one` on `𝓞 K` (a Frobenius raises roots of unity of order
  prime to `p` to the `p`-th power) and `Int.card_ideal_quot`.
* `isArithFrobAt_cmRho`: `σ([ρ]P) = [ρ^p](σP)` on `K`-points of `y² + y = x³`, where
  `[ρ](x, y) = (ρx, y)` (`cmRho`): `σ` sends the graph of `[ρ]` to the graph of `[σ(ρ)]`.
* `autClassRho σ ρ`, **`frobClassRho_eq_autClassRho`: `frobClassRho p = autClassRho σ ρ`**.
* `galoisInvFrobRho_eq`: for `K/ℚ` Galois, the classes fixed by the genuine Frobenius elements at
  the primes `p ≠ 3` are `galoisInvRho primesNotThree`, of rank `3`.
* `tate_ErEr_rat_frob`: **the pole order of `L(H²(E_ρ × E_ρ), s)` at `s = 2` is the rank of the
  classes fixed by the arithmetic Frobenius elements of `Gal(K/ℚ)`**; `tate_ErEr_rat_cyclotomic` is
  `K = ℚ(ζ₃)`.

As in S62, what stays modelled is the passage from the transported cycle to its class (the Galois
equivariance of the cycle class map). S75 T4 (`docs/ZETA-TATE-CONSOLIDATION.md` §6.3).
-/

open NumberField Ideal

namespace TauTrack.Zeta12

open TauTrack.S41 TauTrack.S51 TauTrack.S62 TauCeti.Hodge TauCeti.Hodge.StandardWeightOne

variable {K : Type*} [Field K] [NumberField K]

/-- **A genuine Frobenius raises a cube root of unity to the `p`-th power**: if `σ ∈ Gal(K/ℚ)` is
an arithmetic Frobenius at a prime above `p ≠ 3` and `ρ³ = 1`, then `σ(ρ) = ρ^p`. -/
theorem isArithFrobAt_apply_cubeRoot {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {ρ : K}
    (hρ : ρ ^ 3 = 1) (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    {σ : K ≃ₐ[ℚ] K} (hσ : IsArithFrobAt ℤ σ Q) : σ ρ = ρ ^ p := by
  have hint : IsIntegral ℤ ρ := IsIntegral.of_pow three_pos (by rw [hρ]; exact isIntegral_one)
  set z : 𝓞 K := ⟨ρ, hint⟩ with hzdef
  have hzρ : algebraMap (𝓞 K) K z = ρ := rfl
  have hz : z ^ 3 = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_pow, map_one, hzρ, hρ]
  have hover : span {(p : ℤ)} = Q.under ℤ := Ideal.LiesOver.over
  have h3 : ((3 : ℕ) : 𝓞 K) ∉ Q := by
    intro h
    have hmem : ((3 : ℕ) : ℤ) ∈ Q.under ℤ := by
      rw [Ideal.under, Ideal.mem_comap]
      simpa using h
    rw [← hover, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hmem
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp hmem)
  have h := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hσ hz h3
  rw [← hover, Int.card_ideal_quot] at h
  have h' := congrArg (algebraMap (𝓞 K) K) h
  rwa [MulSemiringAction.toAlgHom_apply, algebraMap_smul_eq_apply, map_pow, hzρ] at h'

/-- **A genuine Frobenius conjugates `[ρ]` to `[ρ^p]`** on `K`-points. -/
theorem isArithFrobAt_cmRho {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {ρ : K} (hρ : ρ ^ 3 = 1)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] {σ : K ≃ₐ[ℚ] K}
    (hσ : IsArithFrobAt ℤ σ Q) (P : K × K) :
    Prod.map σ σ (cmRho ρ P) = cmRho (ρ ^ p) (Prod.map σ σ P) := by
  rw [← isArithFrobAt_apply_cubeRoot hp3 hρ Q hσ]
  simp [cmRho]

open Classical in
/-- The action of a field automorphism `τ` on the classes of `E_ρ × E_ρ`, read off from `τ(ρ)`:
the identity if `τ` fixes `ρ`, the conjugation `conjRho` if not. -/
noncomputable def autClassRho (τ : K ≃ₐ[ℚ] K) (ρ : K) :
    StandardWeightOne.Lattice (Fin 3) →ₗ[ℤ] StandardWeightOne.Lattice (Fin 3) :=
  if τ ρ = ρ then LinearMap.id else conjRho

/-- **The modelled Frobenius is the genuine one**: `frobClassRho p = autClassRho σ ρ` for every
arithmetic Frobenius `σ` at a prime of `𝓞 K` above `p ≠ 3`. -/
theorem frobClassRho_eq_autClassRho {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {ρ : K}
    (hρ : ρ ^ 2 + ρ + 1 = 0) (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    {σ : K ≃ₐ[ℚ] K} (hσ : IsArithFrobAt ℤ σ Q) : frobClassRho p = autClassRho σ ρ := by
  have hρ3 : ρ ^ 3 = 1 := by linear_combination (ρ - 1) * hρ
  have hσρ := isArithFrobAt_apply_cubeRoot hp3 hρ3 Q hσ
  rw [← Nat.div_add_mod p 3, pow_add, pow_mul, hρ3, one_pow, one_mul] at hσρ
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
    omega
  rcases hmod with h | h
  · rw [h, pow_one] at hσρ
    rw [frobClassRho, ite_eq_right (by omega), autClassRho, ite_eq_left hσρ]
  · rw [h] at hσρ
    have hne : ¬ σ ρ = ρ := by
      rw [hσρ]
      intro h'
      have h1 : (2 : K) * ρ + 1 = 0 := by linear_combination hρ - h'
      have h3 : (3 : K) = 0 := by linear_combination 4 * hρ - (2 * ρ + 1) * h1
      exact three_ne_zero h3
    rw [frobClassRho, ite_eq_left h, autClassRho, ite_eq_right hne]

variable (K) in
/-- The arithmetic Frobenius elements of `Gal(K/ℚ)` at the primes of `𝓞 K` above `p ≠ 3`. -/
def frobAutsRho : Set (K ≃ₐ[ℚ] K) :=
  {σ | ∃ p ∈ primesNotThree, ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver (span {(p : ℤ)}) ∧
    IsArithFrobAt ℤ σ Q}

variable (K) in
/-- **The classes of `E_ρ × E_ρ` fixed by the genuine Frobenius elements.** -/
noncomputable def galoisInvFrobRho (ρ : K) : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  NSRho ⊓ ⨅ σ ∈ frobAutsRho K, LinearMap.ker (autClassRho σ ρ - LinearMap.id)

theorem mem_galoisInvFrobRho (ρ : K) (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ galoisInvFrobRho K ρ ↔ x ∈ NSRho ∧ ∀ σ ∈ frobAutsRho K, autClassRho σ ρ x = x := by
  simp [galoisInvFrobRho, Submodule.mem_iInf, sub_eq_zero]

/-- **For `K/ℚ` Galois, the genuine invariants are the modelled ones.** -/
theorem galoisInvFrobRho_eq [IsGalois ℚ K] {ρ : K} (hρ : ρ ^ 2 + ρ + 1 = 0) :
    galoisInvFrobRho K ρ = galoisInvRho primesNotThree := by
  ext x
  rw [mem_galoisInvFrobRho, mem_galoisInvRho]
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h σ hσ ↦ ?_⟩
  · have : Fact p.Prime := ⟨hp.1⟩
    have : (span {(p : ℤ)}).IsPrime :=
      (span_singleton_prime (by exact_mod_cast hp.1.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp.1)
    obtain ⟨⟨Q, _, _⟩⟩ := (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
    obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (K := K) (p := p) Q
    rw [frobClassRho_eq_autClassRho hp.2 hρ Q hσ]
    exact h σ ⟨p, hp, Q, inferInstance, inferInstance, hσ⟩
  · obtain ⟨p, hp, Q, _, _, hσQ⟩ := hσ
    have : Fact p.Prime := ⟨hp.1⟩
    rw [← frobClassRho_eq_autClassRho hp.2 hρ Q hσQ]
    exact h p hp

theorem finrank_galoisInvFrobRho [IsGalois ℚ K] {ρ : K} (hρ : ρ ^ 2 + ρ + 1 = 0) :
    Module.finrank ℤ (galoisInvFrobRho K ρ) = 3 := by
  rw [galoisInvFrobRho_eq hρ, finrank_galoisInvRho_primesNotThree]

/-- **The shape of Tate's conjecture for `E_ρ × E_ρ` over `ℚ`, with genuine Frobenius
elements**: for any number field `K` Galois over `ℚ` containing a primitive cube root of unity
`ρ`, the order of the pole of `L(H², s)` at `s = 2` is the rank of the classes fixed by the
arithmetic Frobenius elements of `Gal(K/ℚ)` at the primes `p ≠ 3`. -/
theorem tate_ErEr_rat_frob [IsGalois ℚ K] {ρ : K} (hρ : ρ ^ 2 + ρ + 1 = 0) :
    HasPoleOfOrder LH2Rho 2 (Module.finrank ℤ (galoisInvFrobRho K ρ)) := by
  rw [finrank_galoisInvFrobRho hρ]
  exact hasPoleOfOrder_LH2Rho.1

/-- `ℚ(ζ₃)/ℚ` is the third cyclotomic extension. -/
theorem isCyclotomicExtension_three_rat : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

attribute [local instance] isCyclotomicExtension_three_rat

/-- **The instance `K = ℚ(ζ₃) = ℚ(√−3)`**, with `ρ = ζ₃`. -/
theorem tate_ErEr_rat_cyclotomic :
    HasPoleOfOrder LH2Rho 2 (Module.finrank ℤ (galoisInvFrobRho (CyclotomicField 3 ℚ)
      (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)))) := by
  have : IsGalois ℚ (CyclotomicField 3 ℚ) := IsCyclotomicExtension.isGalois {3} ℚ _
  refine tate_ErEr_rat_frob ?_
  have h := (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).geom_sum_eq_zero
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  linear_combination h

end TauTrack.Zeta12
