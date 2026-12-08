import TauTrack.HodgeRho.TateRho
import TauTrack.Zeta12.GaloisFrobeniusRho

/-!
# Genuine Frobenius elements on `T_ℓ(E_ρ)` and the classes of `E_ρ × E_ρ`

`Zeta12/GaloisFrobeniusRho.lean` derives the modelled Frobenius `frobClassRho p` from an arithmetic
Frobenius `τ ∈ Gal(K/ℚ)`, `K` a number field containing a root `ρ` of `X² + X + 1`, and leaves
modelled the passage from the transported cycle to its class. `EtaleRho.lean` realises the action
`galClassRho σ ζ` of every `σ ∈ Gal(L/ℚ)` on the Tate module of `E_ρ`. Here the two meet. A
*Frobenius lift at `p`* is a `σ ∈ Gal(L/ℚ)`, `L ⊇ K`, whose restriction `σ|_K` is an arithmetic
Frobenius at a prime of `𝓞 K` above `p`. Such a `σ` acts on the classes by `frobClassRho p` and on
their `ℓ`-adic realisations by the `ℓ`-adic representation, so the modelled step is now proved.

* `galClassRho_eq_frobClassRho_of_apply_eq_pow`: if `σζ = ζ^p` for a prime `p ≠ 3`, then
  `galClassRho σ ζ = frobClassRho p` (any field with `3 ≠ 0`).
* `galClassRho_algebraMap`: **`galClassRho σ ρ = autClassRho (σ|_K) ρ`**: EtaleRho's action on
  classes is Zeta12's `autClassRho` of the restriction.
* `apply_algebraMap_eq_pow_of_isArithFrobAt`: a Frobenius lift at `p ≠ 3` sends `ρ` to `ρ^p`.
* `galClassRho_eq_frobClassRho`: **`galClassRho σ ρ = frobClassRho p` for every Frobenius lift
  `σ` at `p ≠ 3`**.
* `cycleClassRho_frobClassRho`: **`cl(Frob_p x) = σ · cl(x)`**: `frobClassRho p` is the action of a
  genuine Frobenius on `ℤ_ℓ² × End(T_ℓ E_ρ)`, for every Frobenius lift `σ` at `p`.
* `exists_frobLiftRho`: Frobenius lifts exist at every prime (`K/ℚ` Galois, `L/ℚ` normal).
* `etaleInvFrobRho_eq`: **the classes fixed by the Frobenius lifts at the primes of `S` are
  Zeta12's `galoisInvRho S`**, for every `S ⊆ primesNotThree`.
* `mem_etaleInvFrobRho_iff`: a class is fixed by the Frobenius lifts exactly when its realisation
  is.
* `tate_ErhoErho_rat_frobLift`: **`hasPoleOfOrder_LH2Rho` with the genuine Frobenius action**: the
  pole order of `L(H²(E_ρ × E_ρ), s)` at `s = 2` is the rank of the classes whose realisation is
  fixed by the Frobenius lifts at `p ≠ 3`, both `3`.
* `tate_ErhoErho_ideals_frobLift`: **`tate_shape_eisenstein` and `tate_ErhoErho_ideals` with the
  genuine Frobenius action**: for `K = ℚ(ζ₃)`, `LH2Eis` is the product of ideal series, its pole at
  `s = 2` has order the rank of the classes fixed by the Frobenius lifts at the split primes, `4`,
  and those lifts fix every realisation.
* `tate_ErhoErho_rat_frobLift_cyclotomic`: the instance `K = ℚ(ζ₃)`, `L = K̄`.

Classical: `[α]^σ = [σα]` for CM endomorphisms (Silverman, *Advanced Topics*, II.2.2), Deuring's
reduction theory (1941): `Frob_p` commutes with `ℤ[ρ]` when `p ≡ 1 (mod 3)` and conjugates it when
`p ≡ 2`; Tate's conjecture for `E_ρ × E_ρ` with its Frobenius classes (Tate 1965).
-/

open TauCeti WeierstrassCurve NumberField Ideal
open scoped WeierstrassCurve
open TauTrack TauTrack.S41 TauTrack.S43 TauTrack.S51 TauTrack.S52 TauTrack.S54 TauTrack.S56
  TauTrack.S62 TauTrack.Zeta12 TauCeti.Hodge TauCeti.Hodge.StandardWeightOne

namespace TauTrack.HodgeRho

/-! ### A Galois element that acts as `ζ ↦ ζ^p` -/

section Generic

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **An automorphism that raises `ζ` to a prime power `p ≠ 3` acts on the classes as the modelled
Frobenius**: `σζ = ζ^p` gives `galClassRho σ ζ = frobClassRho p`. -/
theorem galClassRho_eq_frobClassRho_of_apply_eq_pow {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (h3 : (3 : L) ≠ 0) {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) {σ : L ≃ₐ[F] L} (hσ : σ ζ = ζ ^ p) :
    galClassRho σ ζ = frobClassRho p := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  rw [← Nat.div_add_mod p 3, pow_add, pow_mul, hζ3, one_pow, one_mul] at hσ
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
    omega
  rcases hmod with h | h
  · rw [h, pow_one] at hσ
    rw [frobClassRho, ite_eq_right (by omega), galClassRho, ite_eq_left hσ]
  · rw [h] at hσ
    have hne : ¬ σ ζ = ζ := by
      rw [hσ]
      intro h'
      have h1 : (2 : L) * ζ + 1 = 0 := by linear_combination hζ - h'
      exact h3 (by linear_combination 4 * hζ - (2 * ζ + 1) * h1)
    rw [frobClassRho, ite_eq_left h, galClassRho, ite_eq_right hne]

end Generic

/-! ### Frobenius lifts -/

section Lift

variable {K L : Type*} [Field K] [NumberField K] [Normal ℚ K] [Field L] [Algebra ℚ L]
  [Algebra K L] [IsScalarTower ℚ K L]

/-- **EtaleRho's action on classes is Zeta12's action of the restriction to `K`**:
`galClassRho σ ρ = autClassRho (σ|_K) ρ` for `ρ ∈ K`. -/
theorem galClassRho_algebraMap (σ : L ≃ₐ[ℚ] L) (ρ : K) :
    galClassRho σ (algebraMap K L ρ) = autClassRho (σ.restrictNormal K) ρ := by
  have h : σ (algebraMap K L ρ) = algebraMap K L ρ ↔ σ.restrictNormal K ρ = ρ := by
    rw [← AlgEquiv.restrictNormal_commutes, (algebraMap K L).injective.eq_iff]
  unfold galClassRho autClassRho
  by_cases h' : σ.restrictNormal K ρ = ρ
  · rw [ite_eq_left (h.mpr h'), ite_eq_left h']
  · rw [ite_eq_right (mt h.mp h'), ite_eq_right h']

/-- **A Frobenius lift at `p ≠ 3` raises a cube root of unity of `K` to the `p`-th power.** -/
theorem apply_algebraMap_eq_pow_of_isArithFrobAt {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {ρ : K}
    (hρ : ρ ^ 3 = 1) (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    {σ : L ≃ₐ[ℚ] L} (hσ : IsArithFrobAt ℤ (σ.restrictNormal K) Q) :
    σ (algebraMap K L ρ) = algebraMap K L ρ ^ p := by
  rw [← AlgEquiv.restrictNormal_commutes, isArithFrobAt_apply_cubeRoot hp3 hρ Q hσ, map_pow]

/-- **A Frobenius lift at `p ≠ 3` acts on the classes as `frobClassRho p`.** -/
theorem galClassRho_eq_frobClassRho {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {ρ : K}
    (hρ : ρ ^ 2 + ρ + 1 = 0) (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    {σ : L ≃ₐ[ℚ] L} (hσ : IsArithFrobAt ℤ (σ.restrictNormal K) Q) :
    galClassRho σ (algebraMap K L ρ) = frobClassRho p := by
  rw [galClassRho_algebraMap, frobClassRho_eq_autClassRho hp3 hρ Q hσ]

variable (K L) in
/-- **The Frobenius lifts at the primes of `S`**: the `σ ∈ Gal(L/ℚ)` whose restriction to `K` is an
arithmetic Frobenius at a prime of `𝓞 K` above some `p ∈ S`. -/
def frobLiftsRho (S : Set ℕ) : Set (L ≃ₐ[ℚ] L) :=
  {σ | ∃ p ∈ S, ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver (span {(p : ℤ)}) ∧
    IsArithFrobAt ℤ (σ.restrictNormal K) Q}

variable (K) in
/-- **The classes fixed by the Frobenius lifts at the primes of `S`.** -/
noncomputable def etaleInvFrobRho (S : Set ℕ) (ζ : L) :
    Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  NSRho ⊓ ⨅ σ ∈ frobLiftsRho K L S, LinearMap.ker (galClassRho σ ζ - LinearMap.id)

theorem mem_etaleInvFrobRho (S : Set ℕ) (ζ : L) (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ etaleInvFrobRho K S ζ ↔
      x ∈ NSRho ∧ ∀ σ ∈ frobLiftsRho K L S, galClassRho σ ζ x = x := by
  simp [etaleInvFrobRho, Submodule.mem_iInf, sub_eq_zero]

/-- **Frobenius lifts exist**: for `K/ℚ` Galois and `L/ℚ` normal, every prime `p` has a prime `Q`
of `𝓞 K` above it and a `σ ∈ Gal(L/ℚ)` restricting to an arithmetic Frobenius at `Q`. -/
theorem exists_frobLiftRho [IsGalois ℚ K] [Normal ℚ L] {p : ℕ} (hp : p.Prime) :
    ∃ σ : L ≃ₐ[ℚ] L, ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver (span {(p : ℤ)}) ∧
      IsArithFrobAt ℤ (σ.restrictNormal K) Q := by
  have : Fact p.Prime := ⟨hp⟩
  have : (span {(p : ℤ)}).IsPrime :=
    (span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨⟨Q, _, _⟩⟩ := (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (K := K) (p := p) Q
  refine ⟨τ.liftNormal L, Q, inferInstance, inferInstance, ?_⟩
  rw [AlgEquiv.restrict_liftNormal]
  exact hτ

/-- **The classes fixed by the genuine Frobenius lifts are Zeta12's modelled invariants**:
`etaleInvFrobRho K S ρ = galoisInvRho S` for every set `S` of primes `≠ 3`. -/
theorem etaleInvFrobRho_eq [IsGalois ℚ K] [Normal ℚ L] {S : Set ℕ} (hS : S ⊆ primesNotThree)
    {ρ : K} (hρ : ρ ^ 2 + ρ + 1 = 0) :
    etaleInvFrobRho K S (algebraMap K L ρ) = galoisInvRho S := by
  ext x
  rw [mem_etaleInvFrobRho, mem_galoisInvRho]
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h σ hσ ↦ ?_⟩
  · have : Fact p.Prime := ⟨(hS hp).1⟩
    obtain ⟨σ, Q, _, _, hσ⟩ := exists_frobLiftRho (K := K) (L := L) (hS hp).1
    rw [← galClassRho_eq_frobClassRho (hS hp).2 hρ Q hσ]
    exact h σ ⟨p, hp, Q, inferInstance, inferInstance, hσ⟩
  · obtain ⟨p, hp, Q, _, _, hσQ⟩ := hσ
    have : Fact p.Prime := ⟨(hS hp).1⟩
    rw [galClassRho_eq_frobClassRho (hS hp).2 hρ Q hσQ]
    exact h p hp

theorem splitRho_subset_primesNotThree : splitRho ⊆ primesNotThree := fun p hp ↦
  ⟨hp.1, fun h ↦ by have := hp.2; rw [h] at this; exact absurd this (by decide)⟩

end Lift

/-! ### The realisation of a Frobenius lift -/

/-- A preimage in `K` of a root of `X² + X + 1` is a root. -/
theorem cubeRoot_of_algebraMap_eq {K L : Type*} [Field K] [Field L] [Algebra K L] {ζ : L}
    (hζ : ζ ^ 2 + ζ + 1 = 0) {ρ : K} (hρζ : algebraMap K L ρ = ζ) : ρ ^ 2 + ρ + 1 = 0 :=
  (algebraMap K L).injective (by simp [hρζ, hζ])

section Realisation

variable {K L : Type*} [Field K] [NumberField K] [Normal ℚ K] [Field L] [Algebra ℚ L]
  [Algebra K L] [IsScalarTower ℚ K L] [DecidableEq L]
  (W : WeierstrassCurve ℚ) [IsJZeroNF W] [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
  {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- **`frobClassRho p` is the action of a genuine Frobenius on the realisation**:
`cl(Frob_p x) = σ · cl(x)` for every Frobenius lift `σ` at `p ≠ 3`, where `σ` acts on
`End(T_ℓ E_ρ)` by conjugation by the `ℓ`-adic representation. -/
theorem cycleClassRho_frobClassRho {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {ρ : K}
    (hρζ : algebraMap K L ρ = ζ) (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    {σ : L ≃ₐ[ℚ] L} (hσ : IsArithFrobAt ℤ (σ.restrictNormal K) Q)
    (x : StandardWeightOne.Lattice (Fin 3)) :
    cycleClassRho W ℓ hζ (frobClassRho p x) = galoisActRho W ℓ σ (cycleClassRho W ℓ hζ x) := by
  have hρ := cubeRoot_of_algebraMap_eq hζ hρζ
  subst hρζ
  rw [← galClassRho_eq_frobClassRho hp3 hρ Q hσ, cycleClassRho_galClassRho]

/-- **A class is fixed by the Frobenius lifts exactly when its realisation is.** -/
theorem mem_etaleInvFrobRho_iff [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0) (S : Set ℕ)
    {x : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NSRho) :
    x ∈ etaleInvFrobRho K S ζ ↔ ∀ σ ∈ frobLiftsRho K L S,
      galoisActRho W ℓ σ (cycleClassRho W ℓ hζ x) = cycleClassRho W ℓ hζ x := by
  rw [mem_etaleInvFrobRho]
  simp only [hx, true_and]
  refine forall₂_congr fun σ _ ↦ ?_
  rw [← cycleClassRho_galClassRho]
  exact ⟨fun h ↦ by rw [h], cycleClassRho_injOn W ℓ hζ hℓ (galClassRho_mem σ ζ hx) hx⟩

/-- **Tate's conjecture for `E_ρ × E_ρ` over `ℚ` with the genuine Frobenius action**
(`hasPoleOfOrder_LH2Rho` restated): the order of the pole of `L(H², s)` at `s = 2` is the rank of
the classes fixed by the Frobenius lifts at the primes `p ≠ 3`, and a class is fixed exactly when
its `ℓ`-adic realisation is fixed by every Frobenius lift. -/
theorem tate_ErhoErho_rat_frobLift [IsGalois ℚ K] [Normal ℚ L] [IsSepClosed L] [CharZero L]
    {ρ : K} (hρζ : algebraMap K L ρ = ζ) :
    HasPoleOfOrder LH2Rho 2 (Module.finrank ℤ (etaleInvFrobRho K primesNotThree ζ)) ∧
      Module.finrank ℤ (etaleInvFrobRho K primesNotThree ζ) = 3 ∧
      ∀ x ∈ NSRho, (x ∈ etaleInvFrobRho K primesNotThree ζ ↔
        ∀ σ ∈ frobLiftsRho K L primesNotThree,
          galoisActRho (curve27 ℚ) ℓ σ (cycleClassRho (curve27 ℚ) ℓ hζ x) =
            cycleClassRho (curve27 ℚ) ℓ hζ x) := by
  have hρ := cubeRoot_of_algebraMap_eq hζ hρζ
  have hℓ : (ℓ : L) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hrank : Module.finrank ℤ (etaleInvFrobRho K primesNotThree ζ) = 3 := by
    rw [← hρζ, etaleInvFrobRho_eq subset_rfl hρ, finrank_galoisInvRho_primesNotThree]
  refine ⟨?_, hrank, fun x hx ↦ mem_etaleInvFrobRho_iff _ ℓ hζ hℓ _ hx⟩
  rw [hrank]
  exact hasPoleOfOrder_LH2Rho.1

end Realisation

/-! ### `K = ℚ(ζ₃)`: the ideal sums with the Frobenius lifts at the split primes -/

section Cyclotomic

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem isGalois_cyclotomicThree : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K

attribute [local instance] isGalois_cyclotomicThree

variable {K} {L : Type*} [Field L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
  [DecidableEq L] (ℓ : ℕ) [Fact ℓ.Prime] {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- **The ideal-sum form of Tate's conjecture over `ℚ(√−3)` with the genuine Frobenius action**
(`tate_shape_eisenstein`, `tate_ErhoErho_ideals` restated): `LH2Eis`, the product of series over
the ideals of `𝓞_K = ℤ[ρ]`, is `(ζ(s − 1)L(χ₋₃, s − 1))⁴ L(f, s)²`, whose pole at `s = 2` has
order the rank of the classes fixed by the Frobenius lifts at the split primes `p ≡ 1 (mod 3)`;
that rank is `4`, and those lifts fix the realisation of every class. -/
theorem tate_ErhoErho_ideals_frobLift [Normal ℚ L] [CharZero L] {ρ : K}
    (hρζ : algebraMap K L ρ = ζ) :
    (∀ s : ℂ, 5 / 2 < s.re → LH2Eis K s =
      (riemannZeta (s - 1) * chiThree.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s ^ 2) ∧
    HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiThree.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s ^ 2) 2
      (Module.finrank ℤ (etaleInvFrobRho K splitRho ζ)) ∧
    Module.finrank ℤ (etaleInvFrobRho K splitRho ζ) = 4 ∧
    ∀ x ∈ NSRho, ∀ σ ∈ frobLiftsRho K L splitRho,
      galoisActRho (curve27 ℚ) ℓ σ (cycleClassRho (curve27 ℚ) ℓ hζ x) =
        cycleClassRho (curve27 ℚ) ℓ hζ x := by
  have hρ := cubeRoot_of_algebraMap_eq hζ hρζ
  have hrank : Module.finrank ℤ (etaleInvFrobRho K splitRho ζ) = 4 := by
    rw [← hρζ, etaleInvFrobRho_eq splitRho_subset_primesNotThree hρ,
      finrank_galoisInvRho_splitRho]
  refine ⟨(tate_ErhoErho_ideals K).1, ?_, hrank, fun x _ σ hσ ↦ ?_⟩
  · rw [hrank]
    exact tate_shape_eisenstein.1
  · obtain ⟨p, hp, Q, _, _, hσQ⟩ := hσ
    have : Fact p.Prime := ⟨hp.1⟩
    rw [← cycleClassRho_frobClassRho (curve27 ℚ) ℓ hζ
      (splitRho_subset_primesNotThree hp).2 hρζ Q hσQ, frobClassRho,
      ite_eq_right (by rw [hp.2]; decide), LinearMap.id_apply]

/-- `Ē/ℚ` is normal for a number field `E`, with the `ℚ`-algebra structure that instance search
finds on `Ē` (`DivisionRing.toRatAlgebra`); Mathlib's instance `IsAlgClosure k (AlgebraicClosure E)`
is stated for `AlgebraicClosure`'s own algebra structure and is not found here. -/
theorem normal_rat_algebraicClosure (E : Type*) [Field E] [NumberField E] :
    Normal ℚ (AlgebraicClosure E) :=
  have : IsAlgClosure ℚ (AlgebraicClosure E) :=
    { isAlgClosed := inferInstance
      isAlgebraic := .trans ℚ E _ }
  IsAlgClosure.normal ℚ _

attribute [local instance] isCyclotomicExtension_three_rat

/-- **The instance `K = ℚ(ζ₃)`, `L = K̄`, `ρ = ζ₃`**: the pole order of `L(H²(E_ρ × E_ρ), s)` at
`s = 2` is the rank of the classes fixed by the Frobenius lifts to `Gal(K̄/ℚ)` at `p ≠ 3`. -/
theorem tate_ErhoErho_rat_frobLift_cyclotomic :
    HasPoleOfOrder LH2Rho 2 (Module.finrank ℤ (etaleInvFrobRho (CyclotomicField 3 ℚ)
      primesNotThree (algebraMap (CyclotomicField 3 ℚ) (AlgebraicClosure (CyclotomicField 3 ℚ))
        (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ))))) := by
  have hζ := (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).geom_sum_eq_zero
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hζ
  have := normal_rat_algebraicClosure (CyclotomicField 3 ℚ)
  rw [etaleInvFrobRho_eq subset_rfl (by linear_combination hζ),
    finrank_galoisInvRho_primesNotThree]
  exact hasPoleOfOrder_LH2Rho.1

end Cyclotomic

end TauTrack.HodgeRho
