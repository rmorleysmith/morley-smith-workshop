module

public import TauTrack.HodgeRho.PsiCrossHecke
public import TauTrack.HodgeRho.AlphaBeta
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import all TauCeti.FieldTheory.FunctionField.Divisor.Principal
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Data
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.Order.Northcott.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.HodgeRho.AlphaBeta
import all TauTrack.HodgeRho.CrossEdge
import all TauTrack.HodgeRho.PairWeight
import all TauTrack.HodgeRho.PsiCross
import all TauTrack.HodgeRho.PsiCrossCancel
import all TauTrack.HodgeRho.PsiCrossCone
import all TauTrack.HodgeRho.PsiCrossDictionary
import all TauTrack.S54.Gauss32
import all TauTrack.Siegel.Hodge

/-!
# The edge for `α²`, `β²` and `Ψ²`: Hecke cancellation for the fourfold's characters

`H⁴(E_i² × E_ρ²)` needs, besides `Ψ = αβ` (`PsiCrossHecke.lean`), three more Hecke characters of
`K = ℚ(ζ₁₂)` at the edge of absolute convergence: `α²` and `β²` (infinity types `σ₁²σ₅²`,
`σ₁²σ₇²`, `AlphaBeta.lean`) and `Ψ²` (infinity type `σ₁⁴σ₅²σ₇²`). Here all three get
`HeckeCancelling` (`CrossEdge.lean`) with no named input: a continuation across the edge and no
zero on it.

* **Residue-class dictionaries** (`resWeight`, `summatory_of_coord`): for any weight with
  `w((π)) = χ(π mod 12) · P(π)` on the principal ideals of `ℤ[ζ₁₂]`,
  `Σ_{N𝔞 ≤ x} w(𝔞) = Σ_{β mod 12} (χ(β)/12) Σ_{v ∈ x^{1/4} normLeOne ∩ (ξ_β + 12𝒪)} P(v)`; the
  generalisation of `summatory_psi_pow` to any residue character and any weight `P`.
* **Cancellation from a lattice model of a power** (`hasCancellation_pow_of_latticeModel`): if
  `w = W · N^{−1}` is unitary and `W^e` has a lattice model of degree `4e`, then
  `Σ_{N𝔞 ≤ x} w^e(𝔞) = O(x^{3/4})` (`toIdealArithmeticFunction_pow_normTwist`: `w^e = W^e N^{−e}`).
* **The dictionaries** (`pairDictionary_alpha`, `pairDictionary_beta`, `crossDictionary_psi_four`):
  `α^{2e}` with weight `z₁^{2e} z₂^{2e}`, `β^{2e}` with `z₁^{2e} z̄₂^{2e}` (`PairWeight.lean`) and
  `Ψ⁴` with `z₁⁸ |z₂|⁸`, by `alphaSqC_coord`, `betaSqC_coord`, `psiC_coord`.
* **`hasCancellation_alphaZero_pow`, `hasCancellation_betaZero_pow`,
  `hasCancellation_psiZero_four`**: `Σ_{N𝔞 ≤ x} α²₀(𝔞)^e = O(x^{3/4})` for every `e ≥ 1`,
  likewise for `β²₀`, and for `Ψ₀⁴`.
* **`heckeAlpha`, `heckeBeta`, `heckePsiSq`**: the three `HeckeCancelling` inputs, so
  `L_K(α², s)`, `L_K(β², s)` and `L_K(Ψ², s + 1)` (`heckePsiSq.L s = L(Ψ₀², s − 1)`) continue to
  `Re s > 7/4` and do not vanish on `Re s ≥ 2`; `heckePsiSq_L_sub_one`: on `Re s > 3`,
  `heckePsiSq.L (s − 1) = Σ_𝔞 Ψ²(𝔞) N𝔞^{−s}`.

By Artin formalism `L_K(α², s) = L(η(4z)⁶, s) L(η(4z)⁶ ⊗ χ₋₃, s)` and
`L_K(β², s) = L(f₂₇, s) L(f₂₇ ⊗ χ₋₄, s)` (checked as Euler factors in
`scripts/numerics/hrho_fourfold.py`). S62's positivity argument needs a form positive on the
imaginary axis, such as an eta quotient; it is not used for the twists by `χ₋₃`, `χ₋₄`, which
are reached here through `K` instead.

Classical sources: Hecke, *Eine neue Art von Zetafunktionen …* I, II (1918, 1920); Landau (1918)
for the partial-sum bound; Lang, *Algebraic Number Theory*, Ch. VI §3.
-/

@[expose] public section

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Module
open scoped Pointwise nonZeroDivisors

namespace TauTrack.HodgeRho.PsiCross

open TauTrack TauTrack.S69 TauTrack.S69.CycloTwelve TauTrack.S69.PsiIdeal TauCeti

open scoped Classical

/-! ### Residue-class dictionaries -/

/-- The weight `χ(β) P(v)` on the coset of `β`. -/
noncomputable def resWeight (χ : (Fin 4 → ZMod 12) → ℂ) (P : mixedSpace Kz → ℂ)
    (v : mixedSpace Kz) : ℂ :=
  ∑ β : Fin 4 → ZMod 12, χ β *
    (if v ∈ xiC β +ᵥ (L12 : Set (mixedSpace Kz)) then P v else 0)

theorem resWeight_coord (χ : (Fin 4 → ZMod 12) → ℂ) (P : mixedSpace Kz → ℂ) (c : Fin 4 → ℤ) :
    resWeight χ P (mixedEmbedding Kz (coord c : Kz)) =
      χ (fun k ↦ (c k : ZMod 12)) * P (mixedEmbedding Kz (coord c : Kz)) := by
  simp only [resWeight, mixedEmbedding_coord_mem_vadd_iff, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The residue-class dictionary**: a weight `χ(π mod 12) P(π)` on principal ideals. -/
theorem summatory_of_coord (χ : (Fin 4 → ZMod 12) → ℂ) (P : mixedSpace Kz → ℂ)
    (f : 𝓞 Kz → ℂ)
    (hf : ∀ c : Fin 4 → ℤ,
      f (coord c) = χ (fun k ↦ (c k : ZMod 12)) * P (mixedEmbedding Kz (coord c : Kz)))
    (w : (Ideal (𝓞 Kz))⁰ → ℂ)
    (hw : ∀ a : (𝓞 Kz)⁰,
      w ⟨Ideal.span {(a : 𝓞 Kz)}, Ideal.span_singleton_nonZeroDivisors.mpr a.2⟩ = f a)
    (x : ℝ) (hx : 1 ≤ x) :
    idealSummatory Kz w x = ∑ β : Fin 4 → ZMod 12, χ β / 12 *
      ∑ᶠ v ∈ (x ^ (1 / (finrank ℚ Kz : ℝ))) • normLeOne Kz ∩
        (xiC β +ᵥ (L12 : Set (mixedSpace Kz))), P v := by
  set S : Set (mixedSpace Kz) := (x ^ (1 / (finrank ℚ Kz : ℝ))) • normLeOne Kz
  have key := IdealConeSum.torsionOrder_mul_idealSummatory_eq_finsum Kz w (resWeight χ P)
    (fun a ↦ by
      rw [hw a]
      obtain ⟨c, hc⟩ := coord_surjective (a : 𝓞 Kz)
      rw [← hc, resWeight_coord, hf]) (zero_lt_one.trans_le hx)
  rw [IdealConeSum.torsionOrder_Kz, Nat.cast_ofNat] at key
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
  have hinner : ∀ β, ∑ᶠ v ∈ S ∩ (xiC β +ᵥ (L12 : Set (mixedSpace Kz))), P v =
      ∑ v ∈ hT.toFinset, (if v ∈ xiC β +ᵥ (L12 : Set (mixedSpace Kz)) then P v else 0) :=
    fun β ↦ by
      rw [hTβ β, finsum_mem_eq_finite_toFinset_sum _ (hT.subset (Set.sep_subset _ _)),
        ← Finset.sum_filter]
      congr 1
      ext v
      simp
  rw [finsum_mem_eq_finite_toFinset_sum _ hT] at key
  simp only [resWeight] at key
  rw [Finset.sum_comm] at key
  simp_rw [hinner, div_mul_eq_mul_div, ← Finset.sum_div, Finset.mul_sum]
  rw [← key]
  ring

/-! ### Cancellation from a lattice model of a power -/

/-- `w^e = W^e · N^{−e}` for `w = W · N^{−1}`, with a real power. -/
theorem toIdealArithmeticFunction_pow_normTwist (w : UnitaryIdealWeight Kz)
    (W : MultiplicativeIdealWeight Kz) (hw : w.val = MultiplicativeIdealWeight.normTwist 1 W)
    (e : ℕ) :
    (w ^ e).toIdealArithmeticFunction = fun I ↦ (W ^ e).toIdealArithmeticFunction I *
      (((Ideal.absNorm (I : Ideal (𝓞 Kz)) : ℝ) ^ (-(e : ℝ)) : ℝ) : ℂ) := by
  funext I
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply, UnitaryIdealWeight.val_pow, hw,
    MultiplicativeIdealWeight.normTwist_pow, MultiplicativeIdealWeight.normTwist_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, mul_one,
    Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rfl

/-- **Cancellation for `w^e` from a lattice model of `W^e` of degree `4e`**, `w = W · N^{−1}`. -/
theorem hasCancellation_pow_of_latticeModel (w : UnitaryIdealWeight Kz)
    (W : MultiplicativeIdealWeight Kz) (hw : w.val = MultiplicativeIdealWeight.normTwist 1 W)
    {e d : ℕ} (hd : d = 4 * e) (M : LatticeModel (W ^ e).toIdealArithmeticFunction d) :
    HasCancellation (w ^ e) := by
  subst hd
  obtain ⟨C, hC0, hC⟩ := M.exists_norm_idealSummatory_le
  have hC' : ∀ t : ℝ, 1 ≤ t →
      ‖idealSummatory Kz (W ^ e).toIdealArithmeticFunction t‖ ≤ C * t ^ ((e : ℝ) + 3 / 4) := by
    intro t ht
    have h := hC t ht
    rw [S69.CycloTwelve.finrank_Kz] at h
    convert h using 3
    push_cast
    ring
  refine ⟨C * (1 + e / (3 / 4)), fun x hx ↦ ?_⟩
  rw [toIdealArithmeticFunction_pow_normTwist w W hw e, exponent_Kz]
  have h := norm_idealSummatory_mul_rpow_neg_le Kz (W ^ e).toIdealArithmeticFunction hx
    (Nat.cast_nonneg e) (by linarith : (e : ℝ) < e + 3 / 4) hC0 fun t ht ↦ hC' t ht.1
  rwa [add_sub_cancel_left] at h

/-! ### The dictionaries -/

/-- **Hecke's dictionary for `α^{2e}`** (weight `z₁^{2e} z₂^{2e}`). -/
noncomputable def pairDictionary_alpha (e : ℕ) (he : e ≠ 0) :
    PairDictionary (alphaRaw ^ e).toIdealArithmeticFunction (2 * e) (2 * e) where
  w₁ := place1
  w₂ := place5
  ne := place5_ne_place1
  s := s₀
  t := s₅
  ι := Fin 4 → ZMod 12
  ξ := xiC
  a := fun β ↦ chiA β ^ e / 12
  L := L12
  summatory := summatory_of_coord (fun β ↦ chiA β ^ e) _ (fun x ↦ alphaSqC x ^ e)
    (fun c ↦ by rw [alphaSqC_coord, pairWeight_alpha_coord]; ring) _
    (fun a ↦ by rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      MultiplicativeIdealWeight.pow_apply _ he, alphaRaw_apply, alphaSqHom_span])

/-- **Hecke's dictionary for `β^{2e}`** (weight `z₁^{2e} z̄₂^{2e}`). -/
noncomputable def pairDictionary_beta (e : ℕ) (he : e ≠ 0) :
    PairDictionary (betaRaw ^ e).toIdealArithmeticFunction (2 * e) (2 * e) where
  w₁ := place1
  w₂ := place5
  ne := place5_ne_place1
  s := s₀
  t := !s₅
  ι := Fin 4 → ZMod 12
  ξ := xiC
  a := fun β ↦ chiB β ^ e / 12
  L := L12
  summatory := summatory_of_coord (fun β ↦ chiB β ^ e) _ (fun x ↦ betaSqC x ^ e)
    (fun c ↦ by rw [betaSqC_coord, pairWeight_beta_coord]; ring) _
    (fun a ↦ by rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      MultiplicativeIdealWeight.pow_apply _ he, betaRaw_apply, betaSqHom_span])

/-- **Hecke's dictionary for `Ψ⁴`** (weight `z₁⁸ |z₂|⁸`). -/
noncomputable def crossDictionary_psi_four :
    CrossDictionary (psiRaw ^ 4).toIdealArithmeticFunction 8 4 where
  w₁ := place1
  w₂ := place5
  ne := place5_ne_place1
  s := s₀
  ι := Fin 4 → ZMod 12
  ξ := xiC
  a := fun β ↦ chiC β ^ 4 / 12
  L := L12
  summatory := summatory_psi_pow 4 _ fun a ↦ by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      MultiplicativeIdealWeight.pow_apply _ four_ne_zero, psiRaw_apply, psiCHom_span]

/-! ### Cancellation -/

/-- **`Σ_{N𝔞 ≤ x} α²₀(𝔞)^e = O(x^{3/4})`** for every `e ≥ 1`. -/
theorem hasCancellation_alphaZero_pow {e : ℕ} (he : e ≠ 0) : HasCancellation (alphaZero ^ e) :=
  hasCancellation_pow_of_latticeModel alphaZero alphaRaw rfl (by ring)
    ((pairDictionary_alpha e he).toLatticeModel (by omega))

/-- **`Σ_{N𝔞 ≤ x} β²₀(𝔞)^e = O(x^{3/4})`** for every `e ≥ 1`. -/
theorem hasCancellation_betaZero_pow {e : ℕ} (he : e ≠ 0) : HasCancellation (betaZero ^ e) :=
  hasCancellation_pow_of_latticeModel betaZero betaRaw rfl (by ring)
    ((pairDictionary_beta e he).toLatticeModel (by omega))

/-- **`Σ_{N𝔞 ≤ x} Ψ₀⁴(𝔞) = O(x^{3/4})`.** -/
theorem hasCancellation_psiZero_four : HasCancellation (psiZero ^ 4) :=
  hasCancellation_pow_of_latticeModel psiZero psiRaw rfl (by norm_num)
    (crossDictionary_psi_four.toLatticeModel (by norm_num))

/-! ### The three edge inputs -/

/-- **`L_K(α², s)` at the edge**: `Hecke cancellation` for `α²₀`, with the Dirichlet series
`Σ_n (Σ_{N𝔞 = n} α²(𝔞)) n^{−s}`. -/
noncomputable def heckeAlpha :
    HeckeCancelling Kz (fun n ↦ normCoeff Kz alphaRaw.toIdealArithmeticFunction n) where
  w := alphaZero
  coeff := natCast_mul_normCoeff_alphaZero
  cancellation := by simpa using hasCancellation_alphaZero_pow one_ne_zero
  cancellation_sq := hasCancellation_alphaZero_pow two_ne_zero

/-- **`L_K(β², s)` at the edge.** -/
noncomputable def heckeBeta :
    HeckeCancelling Kz (fun n ↦ normCoeff Kz betaRaw.toIdealArithmeticFunction n) where
  w := betaZero
  coeff := natCast_mul_normCoeff_betaZero
  cancellation := by simpa using hasCancellation_betaZero_pow one_ne_zero
  cancellation_sq := hasCancellation_betaZero_pow two_ne_zero

/-- **`L_K(Ψ², s + 1)` at the edge**: Hecke cancellation for `Ψ₀²`. -/
noncomputable def heckePsiSq :
    HeckeCancelling Kz (fun n ↦ n * normCoeff Kz (psiZero ^ 2).toIdealArithmeticFunction n) where
  w := psiZero ^ 2
  coeff _ := rfl
  cancellation := hasCancellation_psiZero_sq_unconditional
  cancellation_sq := by
    rw [← pow_mul]
    exact hasCancellation_psiZero_four

/-- `n² Σ_{N𝔞 = n} Ψ₀²(𝔞) = Σ_{N𝔞 = n} Ψ²(𝔞)`. -/
theorem natCast_sq_mul_normCoeff_psiZero_sq (n : ℕ) :
    (n : ℂ) ^ 2 * normCoeff Kz (psiZero ^ 2).toIdealArithmeticFunction n =
      normCoeff Kz (psiRaw ^ 2).toIdealArithmeticFunction n := by
  have hv : (psiZero ^ 2).val = MultiplicativeIdealWeight.normTwist 2 (psiRaw ^ 2) := by
    rw [UnitaryIdealWeight.val_pow]
    show MultiplicativeIdealWeight.normTwist 1 psiRaw ^ 2 = _
    rw [MultiplicativeIdealWeight.normTwist_pow]
    norm_num
  have h := MultiplicativeIdealWeight.normCoeff_normTwist 2 (psiRaw ^ 2) n
  have e : (psiZero ^ 2).toIdealArithmeticFunction =
      (MultiplicativeIdealWeight.normTwist 2 (psiRaw ^ 2)).toIdealArithmeticFunction := by
    funext I
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply, hv,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
  rw [e, h]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    field_simp

/-- **`heckePsiSq.L (s − 1)` is `L_K(Ψ², s) = Σ_𝔞 Ψ²(𝔞) N𝔞^{−s}`** on `Re s > 3`. -/
theorem heckePsiSq_L_sub_one {s : ℂ} (hs : 3 < s.re) :
    heckePsiSq.L (s - 1) = LSeries (fun n ↦ normCoeff Kz (psiRaw ^ 2).toIdealArithmeticFunction n) s
    := by
  rw [heckePsiSq.eq_LSeries (by rw [Complex.sub_re, Complex.one_re]; linarith),
    ← LSeries_natCast_mul]
  congr 1
  funext n
  rw [← natCast_sq_mul_normCoeff_psiZero_sq]
  ring

end TauTrack.HodgeRho.PsiCross
