import TauTrack.HodgeRho.FourfoldGalois
import TauTrack.S75.TateGaussEtale
import TauTrack.HodgeRho.EtaleRho

/-!
# `D₄` and `D₃` from graphs of endomorphisms, `ℓ`-adically

S43's base case: `E × 0`, `0 × E`, `Δ` and `Γ_i` span the Hodge classes of `E_i × E_i`, and
`E × 0`, `0 × E`, `Δ`, `Γ_ρ` those of `E_ρ × E_ρ`. The divisors

* `classD4 = Γ_i − [E × 0] − [0 × E]`, with `ℓ`-adic class `(0, 0, T_ℓ[i])` (`cycleClass_classD4`),
* `classD3 = Γ_ρ − Γ_ρ̄ = 2Γ_ρ + Δ − 3[E × 0] − 3[0 × E]`, with class `(0, 0, 1 + 2T_ℓ[ρ])`, the
  class of `√−3` (`cycleClassRho_classD3`),

change sign under complex conjugation (`conjClass_classD4`, `conjRho_classD3`), so their
realisations (S75's `cycleClass`, EtaleRho's `cycleClassRho`) are **eigenvectors of the Galois
action with characters `χ₋₄` and `χ₋₃`** (`galoisAct_classD4`, `galoisActRho_classD3`).
`graph_divisors_chi12`: over `ℚ̄`, **`χ₋₄ χ₋₃ = 1` exactly on `Gal(ℚ̄/ℚ(√3))`**; with
FourfoldGalois' `D43v_field` this makes `D₄ · D₃` the `χ₁₂`-class of `H⁴(E_i² × E_ρ²)`.

Classical sources: Weil and Lang for the classes of graphs on `E × E` (`NS(E × E) = ℤ² ⊕ End E`);
Deuring for the action of Galois on `End(E) ⊗ ℚ` of a CM curve.
-/

open TauCeti WeierstrassCurve Sum
open scoped WeierstrassCurve

namespace TauTrack.HodgeRho.GraphDivisors

open TauTrack.S43 TauTrack.S51 TauTrack.Zeta12 TauTrack.S75 TauCeti.Hodge

/-! ### The divisors from graphs -/

/-- **`D₄ = Γ_i − [E × 0] − [0 × E]`** on `E_i × E_i` (S43's four curves). -/
def classD4 : StandardWeightOne.Lattice (Fin 3) := classGraphI - classEx0 - class0xE

/-- **`D₃ = Γ_ρ − Γ_ρ̄ = 2Γ_ρ + Δ − 3[E × 0] − 3[0 × E]`** on `E_ρ × E_ρ`. -/
def classD3 : StandardWeightOne.Lattice (Fin 3) :=
  (2 : ℤ) • classGraphRho + classDiag - (3 : ℤ) • classEx0 - (3 : ℤ) • class0xE

theorem classD4_apply : classD4 (inl 1) = 0 ∧ classD4 (inr 1) = 0 ∧
    classGauss classD4 = Zsqrtd.sqrtd := by
  decide

theorem classD3_apply : classD3 (inl 1) = 0 ∧ classD3 (inr 1) = 0 ∧
    classEis classD3 = ⟨1, 2⟩ := by
  decide

/-- **Conjugation negates `D₄`**: `Γ_{−i} − [E × 0] − [0 × E] = −D₄`. -/
theorem conjClass_classD4 : conjClass classD4 = -classD4 := by
  rw [classD4, map_sub, map_sub, S75.conjClass_classGraphI, S75.conjClass_classEx0,
    S75.conjClass_class0xE]
  abel

/-- **Conjugation negates `D₃`**: `D₃ = Γ_ρ − Γ_ρ̄` changes sign under `ρ ↦ ρ̄`. -/
theorem conjRho_classD3 : conjRho classD3 = -classD3 := by
  rw [classD3, map_sub, map_sub, map_add, map_zsmul, map_zsmul, map_zsmul, conjRho_graphRho,
    conjRho_classDiag, conjRho_classEx0, conjRho_class0xE]
  abel

section Realisation

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L] (ℓ : ℕ) [Fact ℓ.Prime]

theorem classGauss_neg (x : StandardWeightOne.Lattice (Fin 3)) :
    classGauss (-x) = -classGauss x := by
  ext <;> simp [classGauss]

theorem classEis_neg (x : StandardWeightOne.Lattice (Fin 3)) : classEis (-x) = -classEis x := by
  ext <;> simp [classEis]

variable (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (ha₆ : W.a₆ = 0) {ι : L}
  (hι : ι ^ 2 = -1)

/-- **The `ℓ`-adic class of `D₄` is `(0, 0, T_ℓ[i])`.** -/
theorem cycleClass_classD4 :
    cycleClass W ha₆ ℓ hι classD4 = (0, 0, tateGauss W ha₆ ℓ ι hι Zsqrtd.sqrtd) := by
  obtain ⟨h1, h2, h3⟩ := classD4_apply
  simp [cycleClass, h1, h2, h3]

/-- **`D₄` is a `χ₋₄`-eigenvector**: `σ · cl(D₄) = ±cl(D₄)` as `σ` fixes or moves `ι`. -/
theorem galoisAct_classD4 (σ : L ≃ₐ[F] L) :
    galoisAct W ℓ σ (cycleClass W ha₆ ℓ hι classD4) =
      (if σ ι = ι then (1 : ℤ) else -1) • cycleClass W ha₆ ℓ hι classD4 := by
  rw [← cycleClass_galClass]
  unfold galClass
  split_ifs with h
  · simp
  · rw [conjClass_classD4]
    simp [cycleClass, classGauss_neg]

end Realisation

section RealisationRho

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L] (ℓ : ℕ) [Fact ℓ.Prime]
  (W : WeierstrassCurve F) [IsJZeroNF W] [W.IsElliptic] {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- **The `ℓ`-adic class of `D₃` is `(0, 0, 1 + 2T_ℓ[ρ])`**, the class of `√−3`. -/
theorem cycleClassRho_classD3 :
    cycleClassRho W ℓ hζ classD3 = (0, 0, 1 + (2 : ℤ) • tateCube W ℓ hζ) := by
  obtain ⟨h1, h2, h3⟩ := classD3_apply
  simp [cycleClassRho, h1, h2, h3, tateEis_apply]

/-- **`D₃` is a `χ₋₃`-eigenvector**: `σ · cl(D₃) = ±cl(D₃)` as `σ` fixes or moves `ζ`. -/
theorem galoisActRho_classD3 (σ : L ≃ₐ[F] L) :
    galoisActRho W ℓ σ (cycleClassRho W ℓ hζ classD3) =
      (if σ ζ = ζ then (1 : ℤ) else -1) • cycleClassRho W ℓ hζ classD3 := by
  rw [← cycleClassRho_galClassRho]
  unfold galClassRho
  split_ifs with h
  · simp
  · rw [conjRho_classD3]
    simp [cycleClassRho, classEis_neg]

end RealisationRho

/-! ### Over `ℚ̄`: the characters `χ₋₄`, `χ₋₃` and `χ₁₂` -/

open FourfoldGalois TauTrack.S54 FourfoldClasses in
open scoped Classical in
/-- **`D₄` and `D₃` from graphs, `ℓ`-adically, and their `χ₁₂`.** For `E_i : y² = x³ − x`,
`E_ρ : y² + y = x³` over `ℚ̄` and `ι = ξ³`, `ζ = ξ⁴` for a primitive `12`-th root `ξ`:
`cl(D₄) = (0, 0, T_ℓ[i])` and `cl(D₃) = (0, 0, 1 + 2T_ℓ[ρ])` are eigenvectors of `Gal(ℚ̄/ℚ)` with
characters `χ₋₄` and `χ₋₃`, and `χ₋₄ χ₋₃ = 1` exactly on `Gal(ℚ̄/ℚ(√3))`. -/
theorem graph_divisors_chi12 (ℓ : ℕ) [Fact ℓ.Prime] {ξ : AlgebraicClosure ℚ}
    (hξ : IsPrimitiveRoot ξ 12) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    galoisAct (CurveX3SubX.curve ℚ) ℓ σ
        (cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ (sq_iota hξ) classD4) =
      (if σ (ξ ^ 3) = ξ ^ 3 then (1 : ℤ) else -1) •
        cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ (sq_iota hξ) classD4 ∧
    galoisActRho (curve27 ℚ) ℓ σ (cycleClassRho (curve27 ℚ) ℓ (sq_zeta hξ) classD3) =
      (if σ (ξ ^ 4) = ξ ^ 4 then (1 : ℤ) else -1) •
        cycleClassRho (curve27 ℚ) ℓ (sq_zeta hξ) classD3 ∧
    ((if σ (ξ ^ 3) = ξ ^ 3 then (1 : ℤ) else -1) * (if σ (ξ ^ 4) = ξ ^ 4 then 1 else -1) = 1 ↔
      σ ∈ ΓS ξ) := by
  refine ⟨galoisAct_classD4 ℓ _ _ _ σ, galoisActRho_classD3 ℓ _ _ σ, ?_⟩
  change _ ↔ σ (ξ ^ 3 * (1 + 2 * ξ ^ 4)) = ξ ^ 3 * (1 + 2 * ξ ^ 4)
  rw [fixes_iota_iff hξ, fixes_zeta_iff hξ, fixes_sqrtThree_iff hξ]
  cases (move (expo hξ σ)).1 <;> cases (move (expo hξ σ)).2 <;> norm_num

end TauTrack.HodgeRho.GraphDivisors
