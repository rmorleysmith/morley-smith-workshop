module

public import TauTrack.HodgeRho.EtaleRho
public import TauTrack.Zeta12.H2FunRho

/-!
# Hodge = Tate for `E_ρ × E_ρ`, étale form, over `ℚ` and over `ℚ(√−3)`

The twin of S75's `tate_EiEi_rat_etale` and `tate_EiEi_gauss_etale` for `E_ρ : y² + y = x³`
(Cremona 27a3, S54's `curve27`), which has complex multiplication by `ℤ[ρ]`. The pieces:

* the classes: Zeta12's `NSRho` (`GaloisRho.lean`), rank `4`;
* the realisation: `cycleClassRho`, `x ↦ (x₁₃, x₂₄, T_ℓ[α(x)])`, with the genuine Galois action on
  the Tate module (`EtaleRho.lean`, `EisensteinCM.lean`);
* the `L`-function: over `ℚ`, Zeta12's `LH2Rho = ζ(s − 1)³ L(χ₋₃, s − 1) L(f, s)`, where
  `f = η(3z)²η(9z)²Θ_{A₂}(3z)` is the weight-3 form of `ψ²`, `ψ` the Hecke character of `E_ρ`
  (`IdealSumRho.lean`: `L(f, s) = L(ψ², s)` as a sum over the ideals of `ℤ[ρ]`). It is the
  Dirichlet series whose Euler factor at every `p ≠ 3` is `det(1 − p^{−s}Frob_p | H²)⁻¹`
  (`H2FunRho.lean`). Over `ℚ(√−3)`: `(ζ(s − 1)L(χ₋₃, s − 1))⁴ L(f, s)²`, Zeta12's `LH2Eis`.

## The curve and `Gal(ℚ̄/ℚ)`

* `isElliptic_curve27`: `Δ = −27`, so `y² + y = x³` is elliptic in characteristic `0`.
* `exists_cubeRoot`, `exists_algEquiv_moves_cubeRoot`: `ℚ̄` contains a root `ζ` of `X² + X + 1`,
  and some `σ ∈ Gal(ℚ̄/ℚ)` sends it to the other root `−1 − ζ` (`X² + X + 1` is irreducible over
  `ℚ`, `ℚ̄/ℚ` is normal).

## The theorems

* `tate_ErhoErho_rat_etale`: **for `E_ρ` over `ℚ`, a root `ζ ∈ ℚ̄` of `X² + X + 1` and any prime
  `ℓ`: the order of the pole of `L(H²(E_ρ × E_ρ), s)` at `s = 2` is the rank of the classes of
  `NS(E_ρ × E_ρ)` whose `ℓ`-adic realisation is fixed by `Gal(ℚ̄/ℚ)`**, both `3`.
* `tate_ErhoErho_eis_etale`: **over `ℚ(√−3)`, as the stabiliser of `ζ` in `Gal(ℚ̄/ℚ)`**: every class
  has a fixed realisation, and the pole of `L(H²/ℚ(√−3), s)` at `s = 2` has order the rank of
  `NS`, `4`, the rank of the Hodge classes.
* `tate_ErhoErho_cyclotomic_etale`: **the same over a field `K = ℚ(ζ₃)` itself**, with `Gal(K̄/K)`
  and `L(H²/K, s)` written as Zeta12's sum over the ideals of `𝓞_K = ℤ[ρ]` (`LH2Eis`).
* `galoisInvRho_primesNotThree_eq_etaleInvRho`, `galoisInvRho_splitRho_eq_etaleInvRho`:
  **Zeta12's modelled Frobenius action has the same invariants as the genuine `ℓ`-adic action**,
  over `ℚ` and over `ℚ(ζ₃)`. So `hasPoleOfOrder_LH2Rho`, `tate_shape_eisenstein` and
  `tate_ErhoErho_ideals`, stated with the model, hold for the genuine action.
* `ladderRho_rat_etale`: **`End_ℚ(E_ρ) = ℤ`, `ρ_ℚ = 2 + 1`, the pole order; `T_ℓ[α]` is
  `Gal(ℚ̄/ℚ)`-equivariant exactly for `α ∈ ℤ`**: the middle rung of S51's ladder.
* `fourCurvesRho_rat_etale`: `E × 0`, `0 × E`, `Δ` have `Gal(ℚ̄/ℚ)`-fixed realisations, `Γ_ρ` does
  not.
* `tate_ErhoErho_rat_package`: the Euler factors, the Dirichlet series, the two non-vanishings
  `L(χ₋₃, 1) ≠ 0` and `L(f, 2) ≠ 0` that make the pole order `3`, and the étale rank.

Classical: Tate's conjecture for products of elliptic curves (Tate 1966 over finite fields; over
number fields for CM products by Deuring's theory and Hecke's `L`-functions); Silverman, *AEC*
III.7, III.10.1.
-/

@[expose] public section

open TauCeti WeierstrassCurve Polynomial NumberField
open scoped WeierstrassCurve
open TauTrack TauTrack.S41 TauTrack.S43 TauTrack.S51 TauTrack.S52 TauTrack.S54 TauTrack.S56
  TauTrack.S62 TauTrack.Zeta12 TauCeti.Hodge TauCeti.Hodge.StandardWeightOne

namespace TauTrack.HodgeRho

/-! ### `E_ρ : y² + y = x³` -/

instance isJZeroNF_curve27 (K : Type*) [Field K] : IsJZeroNF (curve27 K) :=
  ⟨rfl, rfl, rfl⟩

theorem Δ_curve27 (K : Type*) [Field K] : (curve27 K).Δ = -27 := by
  simp only [curve27, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- **`y² + y = x³` is elliptic in characteristic `0`**: `Δ = −27`. -/
instance isElliptic_curve27 (K : Type*) [Field K] [CharZero K] : (curve27 K).IsElliptic := by
  rw [isElliptic_iff, Δ_curve27]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-! ### The cube roots of unity in `ℚ̄` -/

/-- `ℚ̄` contains a root of `X² + X + 1`: `ζ = (−1 + √−3)/2`. -/
theorem exists_cubeRoot : ∃ ζ : AlgebraicClosure ℚ, ζ ^ 2 + ζ + 1 = 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (-3 : AlgebraicClosure ℚ)
  refine ⟨(-1 + s) / 2, ?_⟩
  field_simp
  linear_combination (-1) * hs

/-- `X² + X + 1` is irreducible over `ℚ`: it has no rational root. -/
theorem irreducible_cubeCyclotomic : Irreducible (X ^ 2 + X + 1 : ℚ[X]) := by
  have hdeg : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun q hq ↦ ?_
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hq
  nlinarith [sq_nonneg (2 * q + 1)]

/-- In characteristic `0` the two roots of `X² + X + 1` are different. -/
theorem other_root_ne {K : Type*} [Field K] [CharZero K] {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    -1 - ζ ≠ ζ := by
  intro h
  have h3 : (3 : K) = 0 := by linear_combination 4 * hζ + (2 * ζ + 1) * h
  norm_num at h3

/-- `−1 − ζ` is again a root. -/
theorem other_root_sq {K : Type*} [Field K] {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (-1 - ζ) ^ 2 + (-1 - ζ) + 1 = 0 := by
  linear_combination hζ

/-- **Some element of `Gal(ℚ̄/ℚ)` sends `ζ` to `−1 − ζ`**: both are roots of the irreducible
`X² + X + 1`, and `ℚ̄/ℚ` is normal. -/
theorem exists_algEquiv_moves_cubeRoot {ζ : AlgebraicClosure ℚ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ ζ = -1 - ζ := by
  have hmon : (X ^ 2 + X + 1 : ℚ[X]).Monic := by monicity!
  have h1 := minpoly.eq_of_irreducible_of_monic (x := ζ) irreducible_cubeCyclotomic
    (by simp [hζ]) hmon
  have h2 := minpoly.eq_of_irreducible_of_monic (x := -1 - ζ) irreducible_cubeCyclotomic
    (by simpa using other_root_sq hζ) hmon
  obtain ⟨σ, hσ⟩ :=
    (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (AlgebraicClosure ℚ)).mp (h1.symm.trans h2)
  refine ⟨σ, ?_⟩
  have hσ' : σ (-1 - ζ) = ζ := hσ
  rw [map_sub, map_neg, map_one] at hσ'
  linear_combination -hσ'

theorem exists_algEquiv_ne_cubeRoot {ζ : AlgebraicClosure ℚ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ ζ ≠ ζ := by
  obtain ⟨σ, h⟩ := exists_algEquiv_moves_cubeRoot hζ
  exact ⟨σ, h ▸ other_root_ne hζ⟩

/-! ### Over `ℚ` -/

/-- **The shape of Tate's conjecture for `E_ρ × E_ρ` over `ℚ`, étale form.** For
`E_ρ : y² + y = x³`, a root `ζ ∈ ℚ̄` of `X² + X + 1` and any prime `ℓ`: the classes of
`NS(E_ρ × E_ρ)` whose `ℓ`-adic realisation `(x₁₃, x₂₄, T_ℓ[α(x)])` is fixed by `Gal(ℚ̄/ℚ)` form a
subgroup of rank equal to the order of the pole of `L(H²(E_ρ × E_ρ), s)` at `s = 2`, namely `3`.
The Galois group acts on `T_ℓ E` through TauCeti's `tateModuleGaloisRepresentation`, and `[ρ]` is
`(x, y) ↦ (ζx, y)` (`cubeAut`). -/
theorem tate_ErhoErho_rat_etale [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ) [Fact ℓ.Prime]
    {ζ : AlgebraicClosure ℚ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    HasPoleOfOrder LH2Rho 2 (Module.finrank ℤ (etaleInvRho ℚ ζ)) ∧
      ∀ x ∈ NSRho, (x ∈ etaleInvRho ℚ ζ ↔ ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        galoisActRho (curve27 ℚ) ℓ σ (cycleClassRho (curve27 ℚ) ℓ hζ x) =
          cycleClassRho (curve27 ℚ) ℓ hζ x) := by
  obtain ⟨σ₀, h₀⟩ := exists_algEquiv_ne_cubeRoot hζ
  have hℓ : (ℓ : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  refine ⟨?_, fun x hx ↦ mem_etaleInvRho_iff _ ℓ hζ hℓ hx⟩
  rw [finrank_etaleInvRho_of_moves σ₀ h₀]
  exact hasPoleOfOrder_LH2Rho.1

/-- **Zeta12's modelled invariants over `ℚ` are the genuine `ℓ`-adic ones**: the classes fixed by
`frobClassRho p` at every prime `p ≠ 3` are those fixed by every `g_σ`, `σ ∈ Gal(ℚ̄/ℚ)`. -/
theorem galoisInvRho_primesNotThree_eq_etaleInvRho {ζ : AlgebraicClosure ℚ}
    (hζ : ζ ^ 2 + ζ + 1 = 0) : galoisInvRho primesNotThree = etaleInvRho ℚ ζ := by
  obtain ⟨σ₀, h₀⟩ := exists_algEquiv_ne_cubeRoot hζ
  rw [galoisInvRho_primesNotThree, etaleInvRho_eq_fixedRho σ₀ h₀]

/-- **The four curves over `ℚ`, `ℓ`-adically.** Every `σ ∈ Gal(ℚ̄/ℚ)` fixes the `ℓ`-adic
realisations of `E × 0`, `0 × E` and `Δ`, and some `σ` moves that of `Γ_ρ`: three curves are
defined over `ℚ` and give the pole of order `3`; the fourth is defined over `ℚ(√−3)`. -/
theorem fourCurvesRho_rat_etale [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ) [Fact ℓ.Prime]
    {ζ : AlgebraicClosure ℚ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ x ∈ ({classEx0, class0xE,
        classDiag} : Set (StandardWeightOne.Lattice (Fin 3))),
        galoisActRho (curve27 ℚ) ℓ σ (cycleClassRho (curve27 ℚ) ℓ hζ x) =
          cycleClassRho (curve27 ℚ) ℓ hζ x) ∧
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        galoisActRho (curve27 ℚ) ℓ σ (cycleClassRho (curve27 ℚ) ℓ hζ classGraphRho) ≠
          cycleClassRho (curve27 ℚ) ℓ hζ classGraphRho := by
  have hℓ : (ℓ : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  refine ⟨fun σ x hx ↦ ?_, ?_⟩
  · by_cases hσ : σ ζ = ζ
    · exact cycleClassRho_fixed_of_apply_eq _ ℓ hζ σ hσ x
    · have h := fourCurvesRho_galoisAct (curve27 ℚ) ℓ hζ hℓ σ hσ
      rcases hx with rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
  · obtain ⟨σ₀, h₀⟩ := exists_algEquiv_ne_cubeRoot hζ
    exact ⟨σ₀, (fourCurvesRho_galoisAct (curve27 ℚ) ℓ hζ hℓ σ₀ h₀).2.2.2.2⟩

/-- **The ladder over `ℚ`: `End_ℚ(E_ρ) = ℤ` and `ρ_ℚ = 2 + 1`, the order of the pole of
`L(H², s)` at `s = 2`; `T_ℓ[α]` is `Gal(ℚ̄/ℚ)`-equivariant exactly for `α ∈ ℤ`.** -/
theorem ladderRho_rat_etale [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ) [Fact ℓ.Prime]
    {ζ : AlgebraicClosure ℚ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Module.finrank ℤ (endOverRho ℚ ζ) = 1 ∧
      Module.finrank ℤ (etaleInvRho ℚ ζ) = 2 + Module.finrank ℤ (endOverRho ℚ ζ) ∧
      HasPoleOfOrder LH2Rho 2 (2 + Module.finrank ℤ (endOverRho ℚ ζ)) ∧
      ∀ α : EisInt,
        (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (curve27 ℚ).tateModuleGaloisRepresentation ℓ σ * tateEis (curve27 ℚ) ℓ hζ α *
              (curve27 ℚ).tateModuleGaloisRepresentation ℓ σ⁻¹ =
            tateEis (curve27 ℚ) ℓ hζ α) ↔ α.im = 0 := by
  obtain ⟨σ₀, h₀⟩ := exists_algEquiv_ne_cubeRoot hζ
  have hℓ : (ℓ : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  refine ⟨finrank_endOverRho_of_moves ℚ σ₀ h₀, finrank_etaleInvRho ℚ ζ, ?_, fun α ↦ ?_⟩
  · rw [← finrank_etaleInvRho]
    exact (tate_ErhoErho_rat_etale ℓ hζ).1
  · rw [tateEis_galois_iff _ ℓ hζ hℓ, mem_endOverRho_of_moves ℚ σ₀ h₀]

/-- **The package over `ℚ`.** For `E_ρ : y² + y = x³`, a root `ζ ∈ ℚ̄` of `X² + X + 1` and any
prime `ℓ`:
- at every prime `p ≠ 3` the Bell series of `h2FunRho` inverts the Künneth polynomial
  `det(1 − X·Frob_p | H²(E_ρ × E_ρ))` (`bell_h2FunRho_mul_h2CharPoly`);
- its Dirichlet series is `LH2Rho = ζ(s − 1)³ L(χ₋₃, s − 1) L(f, s)` on `Re s > 2`;
- the two other factors are finite and nonzero at `s = 2`: `L(χ₋₃, 1) ≠ 0`, `L(f, 2) ≠ 0`;
- the pole of `LH2Rho` at `s = 2` has order the rank of the classes whose `ℓ`-adic realisation is
  fixed by `Gal(ℚ̄/ℚ)`, which is `3`. -/
theorem tate_ErhoErho_rat_package [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ) [Fact ℓ.Prime]
    {ζ : AlgebraicClosure ℚ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 3 → TauTrack.bell p h2FunRho *
      ((h2CharPoly ((curve27 (ZMod p)).frobeniusTrace) (p : ℤ) : ℤ[X]) : PowerSeries ℤ) = 1) ∧
      (∀ s : ℂ, 2 < s.re → LSeries (fun n ↦ (h2FunRho n : ℂ)) s = LH2Rho s) ∧
      chiThree.LFunction 1 ≠ 0 ∧
      ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm 2 ≠ 0 ∧
      HasPoleOfOrder LH2Rho 2 (Module.finrank ℤ (etaleInvRho ℚ ζ)) ∧
      Module.finrank ℤ (etaleInvRho ℚ ζ) = 3 := by
  obtain ⟨σ₀, h₀⟩ := exists_algEquiv_ne_cubeRoot hζ
  exact ⟨fun p _ hp3 ↦ bell_h2FunRho_mul_h2CharPoly p hp3,
    fun s hs ↦ LSeries_h2FunRho_eq_LH2Rho hs,
    DirichletCharacter.LFunction_apply_one_ne_zero chiThree_ne_one,
    L_eta27HexForm_two_ne_zero, (tate_ErhoErho_rat_etale ℓ hζ).1,
    finrank_etaleInvRho_of_moves σ₀ h₀⟩

/-! ### Over `ℚ(√−3)` -/

/-- **Hodge = Tate for `E_ρ × E_ρ` over `ℚ(√−3)`, étale form, with `Gal(ℚ̄/ℚ(√−3))` the
stabiliser of `ζ` in `Gal(ℚ̄/ℚ)`.** For `E_ρ : y² + y = x³`, a root `ζ ∈ ℚ̄` of `X² + X + 1` and
any prime `ℓ`:
- every class of `NS(E_ρ × E_ρ)` has an `ℓ`-adic realisation fixed by every `σ` with `σζ = ζ`;
- the order of the pole of `L(H²/ℚ(√−3), s) = (ζ(s − 1)L(χ₋₃, s − 1))⁴ L(f, s)²` at `s = 2` is
  the rank of `NS`;
- that rank is `4`, the rank of the Hodge classes of `E_ρ × E_ρ`. -/
theorem tate_ErhoErho_eis_etale [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ) [Fact ℓ.Prime]
    {ζ : AlgebraicClosure ℚ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (∀ x ∈ NSRho, ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ ζ = ζ →
        galoisActRho (curve27 ℚ) ℓ σ (cycleClassRho (curve27 ℚ) ℓ hζ x) =
          cycleClassRho (curve27 ℚ) ℓ hζ x) ∧
      HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiThree.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s ^ 2) 2
          (Module.finrank ℤ NSRho) ∧
      Module.finrank ℤ NSRho = 4 := by
  refine ⟨fun x _ σ hσ ↦ cycleClassRho_fixed_of_apply_eq _ ℓ hζ σ hσ x, ?_, finrank_NSRho⟩
  rw [finrank_NSRho]
  exact tate_shape_eisenstein.1

section Cyclotomic

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- `ℚ(ζ₃)` contains a root of `X² + X + 1`. -/
theorem exists_cubeRoot_cyclotomic : ∃ z : K, z ^ 2 + z + 1 = 0 := by
  have hz := IsCyclotomicExtension.zeta_spec 3 ℚ K
  refine ⟨IsCyclotomicExtension.zeta 3 ℚ K, ?_⟩
  have h1 : IsCyclotomicExtension.zeta 3 ℚ K ≠ 1 := hz.ne_one (by norm_num)
  have h3 : IsCyclotomicExtension.zeta 3 ℚ K ^ 3 = 1 := hz.pow_eq_one
  have h : (IsCyclotomicExtension.zeta 3 ℚ K - 1) *
      (IsCyclotomicExtension.zeta 3 ℚ K ^ 2 + IsCyclotomicExtension.zeta 3 ℚ K + 1) = 0 := by
    linear_combination h3
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h1)

/-- **Over `ℚ(ζ₃)` every `σ ∈ Gal(K̄/K)` fixes every root of `X² + X + 1`**: the two roots are the
images of `z` and `−1 − z ∈ K`. -/
theorem algEquiv_apply_cubeRoot {L : Type*} [Field L] [Algebra K L] {ζ : L}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (σ : L ≃ₐ[K] L) : σ ζ = ζ := by
  obtain ⟨z, hz⟩ := exists_cubeRoot_cyclotomic K
  have h : (ζ - algebraMap K L z) * (ζ - algebraMap K L (-1 - z)) = 0 := by
    have hz' : (algebraMap K L z) ^ 2 + algebraMap K L z + 1 = 0 := by
      rw [← map_pow, ← map_add, ← map_one (algebraMap K L), ← map_add, hz, map_zero]
    rw [map_sub, map_neg, map_one]
    linear_combination hζ - hz'
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, AlgEquiv.commutes]
  · rw [sub_eq_zero.mp h, AlgEquiv.commutes]

/-- **Hodge = Tate for `E_ρ × E_ρ` over `K = ℚ(ζ₃)`, étale form.** For `E_ρ : y² + y = x³` over
`K`, a root `ζ ∈ K̄` of `X² + X + 1` and any prime `ℓ`:
- the classes of `NS(E_ρ × E_ρ)` whose `ℓ`-adic realisation is fixed by `Gal(K̄/K)` are all of
  `NS`, and every realisation is fixed;
- `L(H²/K, s)`, as Zeta12's sum over the ideals of `𝓞_K = ℤ[ρ]` (`LH2Eis`), is
  `(ζ(s − 1)L(χ₋₃, s − 1))⁴ L(f, s)²` on `Re s > 5/2`;
- the order of its pole at `s = 2` is the rank of the `Gal(K̄/K)`-invariant classes, `4`. -/
theorem tate_ErhoErho_cyclotomic_etale [DecidableEq (AlgebraicClosure K)] (ℓ : ℕ) [Fact ℓ.Prime]
    {ζ : AlgebraicClosure K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    etaleInvRho K ζ = NSRho ∧
      (∀ x ∈ NSRho, ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
        galoisActRho (curve27 K) ℓ σ (cycleClassRho (curve27 K) ℓ hζ x) =
          cycleClassRho (curve27 K) ℓ hζ x) ∧
      (∀ s : ℂ, 5 / 2 < s.re → LH2Eis K s =
        (riemannZeta (s - 1) * chiThree.LFunction (s - 1)) ^ 4 *
          ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s ^ 2) ∧
      HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiThree.LFunction (s - 1)) ^ 4 *
        ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s ^ 2) 2
          (Module.finrank ℤ (etaleInvRho K ζ)) ∧
      Module.finrank ℤ (etaleInvRho K ζ) = 4 := by
  have hfix := algEquiv_apply_cubeRoot K hζ
  refine ⟨etaleInvRho_eq_NSRho hfix,
    fun x _ σ ↦ cycleClassRho_fixed_of_apply_eq _ ℓ hζ σ (hfix σ) x,
    fun s hs ↦ LH2Eis_eq K hs, ?_, finrank_etaleInvRho_of_fixes hfix⟩
  rw [finrank_etaleInvRho_of_fixes hfix]
  exact tate_shape_eisenstein.1

/-- **Zeta12's modelled invariants over `ℚ(ζ₃)` are the genuine ones**: the classes fixed by
`frobClassRho p` at every prime `p ≡ 1 (mod 3)` are those whose realisation is fixed by
`Gal(K̄/K)`. -/
theorem galoisInvRho_splitRho_eq_etaleInvRho {ζ : AlgebraicClosure K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    galoisInvRho splitRho = etaleInvRho K ζ := by
  rw [galoisInvRho_splitRho, etaleInvRho_eq_NSRho (algEquiv_apply_cubeRoot K hζ)]

end Cyclotomic

end TauTrack.HodgeRho
