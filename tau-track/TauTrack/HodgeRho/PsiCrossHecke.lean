module

public import TauTrack.HodgeRho.PsiCrossCone
public import TauTrack.HodgeRho.IdealConeSum

/-!
# Hecke's dictionary for `Ψ` and `Ψ²`, and the unconditional double pole of `L(H²(E_i × E_ρ), s)`

`PsiCrossDictionary.lean` reduced the double pole of `L(H²(E_i × E_ρ), s)` at `s = 2` to two
`CrossDictionary` inputs: identities between the ideal sums of `Ψ`, `Ψ²` and weighted counts of
lattice points of `ℤ[ζ₁₂]` in the fundamental cone. Here both are proved, and the pole holds
with no named input.

* **Residues mod 12** (`twelve_dvd_coord_sub_iff`, `mixedEmbedding_coord_mem_vadd_iff`): the
  point `α = coord c` lies in the coset `ξ_β + 12𝒪` (`ξ_β = coord (lift β)`; the lattice
  `12𝒪` is Mathlib's `idealLattice` of `(12)`, `IdealConeSum.scaledLattice`) exactly when
  `c ≡ β mod 12`.
* **The dictionary** (`summatory_psi_pow`): for `e ≥ 0`, any weight with
  `w((α)) = Ψ(α)^e` has
  `Σ_{N𝔞 ≤ x} w(𝔞) = Σ_{β mod 12} (χ(β)^e / 12) Σ_{v ∈ x^{1/4} normLeOne ∩ (ξ_β + 12𝒪)} P_e(v)`,
  `P_e = z₁^{2e} |z₂|^{2e}` at the places of `τ₁ : ζ ↦ e^{2πi/12}` and `τ₅ : ζ ↦ e^{10πi/12}`.
  The ingredients: every ideal of `ℤ[ζ₁₂]` is principal and there are twelve roots of unity
  (`IdealConeSum.torsionOrder_mul_idealSummatory_eq_finsum`, `torsionOrder_Kz`);
  `Ψ(α) = χ(α mod 12) τ₁(α)² τ₅(α) τ̄₅(α)` (`psiC_coord`, `PsiCrossCone.lean`); the mixed
  embedding at the two places (`crossWeight_mixedEmbedding_coord`).
* `crossDictionary_psi`, `crossDictionary_psi_sq`: the two `CrossDictionary` instances.
* **`hasCancellation_psiZero_unconditional`, `hasCancellation_psiZero_sq_unconditional`**:
  `Σ_{N𝔞 ≤ x} Ψ₀(𝔞) = O(x^{3/4})` and the same for `Ψ₀²`.
* **`crossHeckeInput_unconditional`** and **`hasPoleOfOrder_LH2Mixed_unconditional`**:
  `L(H²(E_i × E_ρ), s)` has a pole of order exactly `2` at `s = 2`, the order predicted by
  Tate's conjecture for `E_i × E_ρ` (two algebraic classes `E × 0`, `0 × E`, no others since the
  curves are not isogenous); with it the companion pole of the twelve-fold product
  (`hasPoleOfOrder_LH2Mixed_cross`).

Exact check of `Ψ(α) = χ(α mod 12) α² σ₅(α) σ₇(α)` on 33 700 elements of small height:
`scripts/numerics/hrho_psi_cone.py`.

Classical sources: Hecke, *Eine neue Art von Zetafunktionen …* I, II (1918, 1920); Deuring
(1953); Tate, *Algebraic cycles and poles of zeta functions* (1965).
-/

@[expose] public section

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Module
open scoped Pointwise nonZeroDivisors

namespace TauTrack.HodgeRho.PsiCross

open TauTrack TauTrack.S69 TauTrack.S69.CycloTwelve TauTrack.S69.PsiIdeal TauCeti

open scoped Classical

/-- The lattice `12 𝒪` in the mixed space of `ℚ(ζ₁₂)`. -/
noncomputable abbrev L12 : Submodule ℤ (mixedSpace Kz) := IdealConeSum.scaledLattice Kz 12

/-- The coset representative of the residue class `β mod 12`. -/
noncomputable def xiC (β : Fin 4 → ZMod 12) : mixedSpace Kz :=
  mixedEmbedding Kz (coord (liftC β) : Kz)

theorem coord_sub (c c' : Fin 4 → ℤ) : coord c - coord c' = coord (c - c') := by
  simp only [coord, Pi.sub_apply, Int.cast_sub]
  ring

theorem coord_smul_twelve (e : Fin 4 → ℤ) :
    (12 : 𝓞 Kz) * coord e = coord (fun k ↦ 12 * e k) := by
  simp only [coord, Int.cast_mul, Int.cast_ofNat]
  ring

theorem twelve_dvd_coord_iff (d : Fin 4 → ℤ) : (12 : 𝓞 Kz) ∣ coord d ↔ ∀ k, (12 : ℤ) ∣ d k := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨e, rfl⟩ := coord_surjective y
    rw [coord_smul_twelve] at hy
    have h := congrArg coords hy
    rw [coords_coord, coords_coord] at h
    intro k
    exact ⟨e k, by rw [h]⟩
  · intro h
    choose e he using h
    refine ⟨coord e, ?_⟩
    rw [coord_smul_twelve]
    congr 1
    funext k
    simp [he k]

theorem twelve_dvd_coord_sub_iff (c c' : Fin 4 → ℤ) :
    (12 : 𝓞 Kz) ∣ coord c - coord c' ↔ ∀ k, (c k : ZMod 12) = (c' k : ZMod 12) := by
  rw [coord_sub, twelve_dvd_coord_iff]
  refine forall_congr' fun k ↦ ?_
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Pi.sub_apply, ← dvd_neg, neg_sub]
  simp

theorem intCast_liftC (β : Fin 4 → ZMod 12) (k : Fin 4) : ((liftC β k : ℤ) : ZMod 12) = β k := by
  simp [liftC]

theorem mixedEmbedding_coord_mem_vadd_iff (c : Fin 4 → ℤ) (β : Fin 4 → ZMod 12) :
    mixedEmbedding Kz (coord c : Kz) ∈ xiC β +ᵥ (L12 : Set (mixedSpace Kz)) ↔
      (fun k ↦ (c k : ZMod 12)) = β := by
  rw [xiC, IdealConeSum.mem_vadd_scaledLattice_iff, Nat.cast_ofNat, twelve_dvd_coord_sub_iff]
  simp only [intCast_liftC, funext_iff]

theorem xiC_vadd_subset (β : Fin 4 → ZMod 12) :
    xiC β +ᵥ (L12 : Set (mixedSpace Kz)) ⊆ (mixedEmbedding.integerLattice Kz : Set _) := by
  rintro _ ⟨l, hl, rfl⟩
  refine (mixedEmbedding.integerLattice Kz).add_mem ?_ (IdealConeSum.scaledLattice_le 12 hl)
  exact ⟨coord (liftC β), rfl⟩

/-- The weight of the dictionary on the mixed space: `χ(β)^e P_e(v)` on the coset of `β`. -/
noncomputable def dictWeight (e : ℕ) (v : mixedSpace Kz) : ℂ :=
  ∑ β : Fin 4 → ZMod 12, chiC β ^ e *
    (if v ∈ xiC β +ᵥ (L12 : Set (mixedSpace Kz)) then crossWeight place1 place5 s₀ (2 * e) e v
      else 0)

theorem dictWeight_coord (e : ℕ) (c : Fin 4 → ℤ) :
    dictWeight e (mixedEmbedding Kz (coord c : Kz)) = psiC (coord c) ^ e := by
  simp only [dictWeight, mixedEmbedding_coord_mem_vadd_iff, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, crossWeight_mixedEmbedding_coord,
    psiC_coord]
  ring

/-- **The dictionary for `Ψ^e`.** -/
theorem summatory_psi_pow (e : ℕ) (w : (Ideal (𝓞 Kz))⁰ → ℂ)
    (hw : ∀ a : (𝓞 Kz)⁰,
      w ⟨Ideal.span {(a : 𝓞 Kz)}, Ideal.span_singleton_nonZeroDivisors.mpr a.2⟩ = psiC a ^ e)
    (x : ℝ) (hx : 1 ≤ x) :
    idealSummatory Kz w x = ∑ β : Fin 4 → ZMod 12, chiC β ^ e / 12 *
      ∑ᶠ v ∈ (x ^ (1 / (finrank ℚ Kz : ℝ))) • normLeOne Kz ∩
        (xiC β +ᵥ (L12 : Set (mixedSpace Kz))), crossWeight place1 place5 s₀ (2 * e) e v := by
  set S : Set (mixedSpace Kz) := (x ^ (1 / (finrank ℚ Kz : ℝ))) • normLeOne Kz
  have key := IdealConeSum.torsionOrder_mul_idealSummatory_eq_finsum Kz w (dictWeight e)
    (fun a ↦ by
      rw [hw a]
      obtain ⟨c, hc⟩ := coord_surjective (a : 𝓞 Kz)
      rw [← hc, dictWeight_coord]) (zero_lt_one.trans_le hx)
  rw [IdealConeSum.torsionOrder_Kz, Nat.cast_ofNat] at key
  -- the points: a finite set `T` of the integer lattice
  have hSb : Bornology.IsBounded S := (isBounded_normLeOne Kz).smul₀ _
  have hT : (S ∩ (mixedEmbedding.integerLattice Kz : Set (mixedSpace Kz))).Finite := by
    have := WeightedCount.finite_inter_vadd (L := mixedEmbedding.integerLattice Kz) 0 hSb
    simpa using this
  have hTβ : ∀ β, S ∩ (xiC β +ᵥ (L12 : Set (mixedSpace Kz))) =
      {v ∈ S ∩ (mixedEmbedding.integerLattice Kz : Set (mixedSpace Kz)) |
        v ∈ xiC β +ᵥ (L12 : Set (mixedSpace Kz))} := fun β ↦ by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨h.1, xiC_vadd_subset β h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  have hinner : ∀ β, ∑ᶠ v ∈ S ∩ (xiC β +ᵥ (L12 : Set (mixedSpace Kz))),
      crossWeight place1 place5 s₀ (2 * e) e v =
      ∑ v ∈ hT.toFinset, (if v ∈ xiC β +ᵥ (L12 : Set (mixedSpace Kz)) then
        crossWeight place1 place5 s₀ (2 * e) e v else 0) := fun β ↦ by
    rw [hTβ β, finsum_mem_eq_finite_toFinset_sum _ (hT.subset (Set.sep_subset _ _)),
      ← Finset.sum_filter]
    congr 1
    ext v
    simp
  rw [finsum_mem_eq_finite_toFinset_sum _ hT] at key
  simp only [dictWeight] at key
  rw [Finset.sum_comm] at key
  simp_rw [hinner, div_mul_eq_mul_div, ← Finset.sum_div, Finset.mul_sum]
  rw [← key]
  ring

theorem psiRaw_span (a : (𝓞 Kz)⁰) :
    psiRaw.toIdealArithmeticFunction
      ⟨Ideal.span {(a : 𝓞 Kz)}, Ideal.span_singleton_nonZeroDivisors.mpr a.2⟩ = psiC a := by
  rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, psiRaw_apply, psiCHom_span]

/-- **Hecke's dictionary for `Ψ`** (weight `z₁² |z₂|²`). -/
noncomputable def crossDictionary_psi : CrossDictionary psiRaw.toIdealArithmeticFunction 2 1 where
  w₁ := place1
  w₂ := place5
  ne := place5_ne_place1
  s := s₀
  ι := Fin 4 → ZMod 12
  ξ := xiC
  a := fun β ↦ chiC β ^ 1 / 12
  L := L12
  summatory := summatory_psi_pow 1 _ fun a ↦ by rw [psiRaw_span, pow_one]

/-- **Hecke's dictionary for `Ψ²`** (weight `z₁⁴ |z₂|⁴`). -/
noncomputable def crossDictionary_psi_sq :
    CrossDictionary (psiRaw ^ 2).toIdealArithmeticFunction 4 2 where
  w₁ := place1
  w₂ := place5
  ne := place5_ne_place1
  s := s₀
  ι := Fin 4 → ZMod 12
  ξ := xiC
  a := fun β ↦ chiC β ^ 2 / 12
  L := L12
  summatory := summatory_psi_pow 2 _ fun a ↦ by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      MultiplicativeIdealWeight.pow_apply _ two_ne_zero, psiRaw_apply, psiCHom_span]

/-- **`Σ_{N𝔞 ≤ x} Ψ₀(𝔞) = O(x^{3/4})`**, unconditionally. -/
theorem hasCancellation_psiZero_unconditional : HasCancellation psiZero :=
  hasCancellation_psiZero (crossDictionary_psi.toLatticeModel two_ne_zero)

/-- **`Σ_{N𝔞 ≤ x} Ψ₀²(𝔞) = O(x^{3/4})`**, unconditionally. -/
theorem hasCancellation_psiZero_sq_unconditional : HasCancellation (psiZero ^ 2) :=
  hasCancellation_psiZero_sq (crossDictionary_psi_sq.toLatticeModel four_ne_zero)

/-- **The cross term's Hecke input, with no named input.** -/
noncomputable def crossHeckeInput_unconditional : CrossHeckeInput :=
  crossHeckeInput hasCancellation_psiZero_unconditional hasCancellation_psiZero_sq_unconditional

/-- **`L(H²(E_i × E_ρ), s)` has a pole of order exactly two at `s = 2`**, unconditionally (Tate's
conjecture for `E_i × E_ρ` in its `L`-function form), together with the companion double pole of
the twelve-fold product. -/
theorem hasPoleOfOrder_LH2Mixed_unconditional :
    S41.HasPoleOfOrder (LH2Mixed crossHeckeInput_unconditional.continuesToTwo) 2 2 ∧
      S41.HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiFour.LFunction (s - 1) *
        chiThree.LFunction (s - 1) * chiTwelve.LFunction (s - 1)) ^ 2 *
          crossHeckeInput_unconditional.continuesToTwo.L s ^ 4) 2 2 :=
  hasPoleOfOrder_LH2Mixed_cross crossHeckeInput_unconditional

end TauTrack.HodgeRho.PsiCross
