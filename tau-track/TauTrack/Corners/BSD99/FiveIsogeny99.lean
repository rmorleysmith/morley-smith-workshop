import TauTrack.Corners.BSD99.Assembly99
import TauTrack.Corners.Twists.Descent99
import TauTrack.IsogenyBSD.Transfer
import TauTrack.Szpiro.ShaFive11
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc

/-!
# The rational 5-isogeny of `E₉₉`, and `Ш(E₉₉)[5]` through its two Selmer groups

`E₉₉ : y² − 3y = x³ + 3x² − 9` (`Twist99.curve99`) has no rational 5-torsion, but its
5-division polynomial has the rational factor `x(x + 3)`. The points `P = (0, (3 + 3√−3)/2)` and
`2P = (−3, (3 + 3√−3)/2)` have order 5, and complex conjugation sends `P` to `−P`. So
`Φ = {O, ±P, ±2P}` is a Galois-stable subgroup whose Galois module is `ℤ/5` twisted by `χ₋₃`. The
quotient `E′ = E₉₉/Φ` and the isogeny are defined over `ℚ`. Vélu's formulas give
`E′ : y² − 3y = x³ + 3x² − 90x + 531` (`curve99'`), the twist of 11a1 by `χ₋₃`, and the maps
* `X′ = (x⁵ + 6x⁴ + 27x³ − 162x − 243) / (x² + 3x)²`,
* `Y′ = (y·A(x) + B(x)) / (x² + 3x)³`, where
  `A = x⁶ + 9x⁵ + 9x⁴ + 81x³ + 486x² + 1458x + 1458` and
  `B = 27x⁴ − 81x³ − 729x² − 2187x − 2187`.

The construction sheet is `scripts/numerics/bsd99_five_isogeny_check.py`, which makes exact PARI
assertions.

* `twist_curve11a2`: `curve11a2.quadraticTwistOf 1 1 = curve99'`. `E′` is 11a1 twisted by `χ₋₃`,
  just as `E₉₉` is 11a3 twisted by `χ₋₃` (`Twist99.twist_curve99`).
* `equation_veluX99_veluY99`: `(X′, Y′)` satisfies the equation of `E′` in the function field
  of `E₉₉`. Cleared of denominators, this is a polynomial identity modulo the equation of `E₉₉`,
  with cofactor `A(x)²`.
* `isogeny99 : Isogeny E₉₉ E′`: the pullback `(x, y) ↦ (X′, Y′)`, over `ℚ`.
* `degree_isogeny99`: **`deg φ = 5`**. TauCeti's `degree_eq_natDegree_num_xRatFunc` says the
  degree is that of the numerator of `x ∘ φ` in lowest terms. Here the numerator has degree 5,
  and it is coprime to `x² + 3x` because it is `≡ −243` modulo `x(x + 3)`.
* `card_selmerGroup_five_E99`: `#Sel₅(E₉₉) = #Ш(E₉₉)[5]`, since `E₉₉(ℚ) = 0`.
* `card_selmerGroup_five_E99_le`: **`#Sel₅(E₉₉) ≤ #Sel^φ(E₉₉) · #Sel^φ̂(E′)`**.
* `torsionBy_sha_five_E99_of_card_selmerGroup`: **`Ш(E₉₉)[5] = 0` as soon as
  `#Sel^φ(E₉₉) · #Sel^φ̂(E′) ≤ 1`**.
* `strongBSD_E99_of_heegnerPoints_of_selmer`: strong BSD for `E₉₉` from the Heegner systems at
  the primes `p ∉ {2, 5}` and the same Selmer bound.

The Selmer bound is a statement about two finite groups of Galois cohomology classes with
explicit local conditions. It does not mention `Ш`. The descent that proves it is recorded in
`docs/CORNERS-BSD99-4.md` §3, and it is not formalised here.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny Module
open TauCeti.WorkedExamples (curve11a2)
open TauTrack.Corners.Twists.Twist99 (curve99 E99)
open TauTrack.Kolyvagin (Kneg2 finrank_Kneg2 discr_Kneg2 RingClassHeegnerPoints HasGoodReductionAt)

namespace TauTrack.Corners.BSD99

/-! ### The quotient curve `E′` -/

/-- **The quotient `E′ = E₉₉/Φ`**: `y² − 3y = x³ + 3x² − 90x + 531`, the twist of 11a1 by
`χ₋₃`. -/
abbrev curve99' : WeierstrassCurve ℤ := ⟨0, 3, -3, -90, 531⟩

/-- `E′` over `ℚ`. -/
abbrev E99' : WeierstrassCurve ℚ := curve99'.baseChange ℚ

/-- **`E′` is 11a1 twisted by `χ₋₃`**, in TauCeti's integral twist with `(t, n) = (1, 1)`. -/
theorem twist_curve11a2 : curve11a2.quadraticTwistOf 1 1 = curve99' := by
  ext <;> simp [quadraticTwistOf]

theorem Δ_curve99' : curve99'.Δ = -117406179 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- `Δ(E′) = −3⁶ · 11⁵`. -/
theorem Δ_curve99'_eq : curve99'.Δ = -((3 : ℤ) ^ 6 * 11 ^ 5) := by
  rw [Δ_curve99']
  norm_num

/-- `E′` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurve99' {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curve99'.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve99', map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-117406179 : ℚ) (by norm_num)).map _

/-- `E₉₉` over `ℚ`, as an affine curve. -/
noncomputable abbrev W99 : Affine ℚ := E99.toAffine

/-- `E′` over `ℚ`, as an affine curve. -/
noncomputable abbrev W99' : Affine ℚ := E99'.toAffine

local notation "𝐱" => W99.genericX
local notation "𝐲" => W99.genericY

/-! ### Vélu's coordinates -/

/-- The equation of `E₉₉` at its generic point. -/
theorem generic_eq_W99 : 𝐲 ^ 2 - 3 * 𝐲 = 𝐱 ^ 3 + 3 * 𝐱 ^ 2 - 9 := by
  have h := W99.equation_genericX_genericY
  rw [Affine.equation_iff] at h
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h
  linear_combination h

/-- The kernel polynomial `D = x² + 3x = x(x + 3)`. -/
noncomputable def velD99 : W99.FunctionField := 𝐱 ^ 2 + 3 * 𝐱

/-- The numerator of `X′`: `x⁵ + 6x⁴ + 27x³ − 162x − 243`. -/
noncomputable def velNX99 : W99.FunctionField := 𝐱 ^ 5 + 6 * 𝐱 ^ 4 + 27 * 𝐱 ^ 3 - 162 * 𝐱 - 243

/-- The coefficient of `y` in the numerator of `Y′`. -/
noncomputable def velA99 : W99.FunctionField :=
  𝐱 ^ 6 + 9 * 𝐱 ^ 5 + 9 * 𝐱 ^ 4 + 81 * 𝐱 ^ 3 + 486 * 𝐱 ^ 2 + 1458 * 𝐱 + 1458

/-- The numerator of `Y′`. -/
noncomputable def velNY99 : W99.FunctionField :=
  𝐲 * velA99 + (27 * 𝐱 ^ 4 - 81 * 𝐱 ^ 3 - 729 * 𝐱 ^ 2 - 2187 * 𝐱 - 2187)

/-- Vélu's `X′ = (x⁵ + 6x⁴ + 27x³ − 162x − 243)/(x² + 3x)²`. -/
noncomputable def veluX99 : W99.FunctionField := velNX99 / velD99 ^ 2

/-- Vélu's `Y′`. -/
noncomputable def veluY99 : W99.FunctionField := velNY99 / velD99 ^ 3

/-- The polynomial numerator of `X′`. -/
noncomputable def polyN99 : ℚ[X] := X ^ 5 + 6 * X ^ 4 + 27 * X ^ 3 - 162 * X - 243

/-- The polynomial kernel polynomial `x² + 3x`. -/
noncomputable def polyD99 : ℚ[X] := X ^ 2 + 3 * X

theorem natDegree_polyN99 : polyN99.natDegree = 5 := by
  rw [polyN99]
  compute_degree!

theorem natDegree_polyD99_sq : (polyD99 ^ 2).natDegree = 4 := by
  rw [polyD99]
  compute_degree!

theorem polyN99_ne_zero : polyN99 ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_polyN99]; norm_num)

theorem polyD99_sq_ne_zero : polyD99 ^ 2 ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_polyD99_sq]; norm_num)

theorem velNX99_eq : velNX99 = algebraMap ℚ[X] W99.FunctionField polyN99 := by
  rw [velNX99, polyN99, genericX_eq_algebraMap]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem velD99_sq_eq : velD99 ^ 2 = algebraMap ℚ[X] W99.FunctionField (polyD99 ^ 2) := by
  rw [velD99, polyD99, genericX_eq_algebraMap]
  simp only [map_add, map_mul, map_pow, map_ofNat]

theorem velD99_ne_zero : velD99 ≠ 0 := by
  intro h
  have hv := W99.infinityPlace_algebraMap_polynomial polyD99_sq_ne_zero
  rw [← velD99_sq_eq, h, zero_pow two_ne_zero, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

/-- **Vélu's identity, cleared of denominators**: modulo the equation of `E₉₉`, with cofactor
`A(x)²`. -/
theorem velu99_cleared :
    velNY99 ^ 2 - 3 * velNY99 * velD99 ^ 3 =
      velNX99 ^ 3 + 3 * velNX99 ^ 2 * velD99 ^ 2 - 90 * velNX99 * velD99 ^ 4 +
        531 * velD99 ^ 6 := by
  rw [velNX99, velNY99, velA99, velD99]
  linear_combination (𝐱 ^ 6 + 9 * 𝐱 ^ 5 + 9 * 𝐱 ^ 4 + 81 * 𝐱 ^ 3 + 486 * 𝐱 ^ 2 + 1458 * 𝐱 +
    1458) ^ 2 * generic_eq_W99

/-- **Vélu's coordinates satisfy the equation of `E′`.** -/
theorem equation_veluX99_veluY99 :
    (W99'⁄W99.FunctionField).toAffine.Equation veluX99 veluY99 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hD := velD99_ne_zero
  have key := velu99_cleared
  have e : veluY99 ^ 2 - 3 * veluY99 - (veluX99 ^ 3 + 3 * veluX99 ^ 2 - 90 * veluX99 + 531) =
      (velNY99 ^ 2 - 3 * velNY99 * velD99 ^ 3 - (velNX99 ^ 3 + 3 * velNX99 ^ 2 * velD99 ^ 2 -
        90 * velNX99 * velD99 ^ 4 + 531 * velD99 ^ 6)) / velD99 ^ 6 := by
    rw [veluX99, veluY99]
    field_simp
  rw [key, sub_self, zero_div] at e
  simp
  linear_combination e

/-- `X′` has a double pole at infinity. -/
theorem infinityPlace_veluX99 : W99.infinityPlace veluX99 = WithZero.exp 2 := by
  rw [veluX99, map_div₀, velNX99_eq, velD99_sq_eq,
    W99.infinityPlace_algebraMap_polynomial polyN99_ne_zero,
    W99.infinityPlace_algebraMap_polynomial polyD99_sq_ne_zero,
    natDegree_polyN99, natDegree_polyD99_sq, ← WithZero.exp_sub]
  norm_num

theorem veluX99_ne_zero : veluX99 ≠ 0 := by
  intro h
  have hv := infinityPlace_veluX99
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

/-- `X′` is transcendental over `ℚ`. -/
theorem transcendental_veluX99 : Transcendental ℚ veluX99 := by
  refine (Place.infinity W99).transcendental_of_ord_ne_zero ?_
  have hord : (Place.infinity W99).ord veluX99 = -2 := by
    rw [(Place.infinity W99).ord_eq_iff_valuation_eq_exp_neg veluX99_ne_zero,
      Place.valuation_infinity, infinityPlace_veluX99]
    norm_num
  rw [hord]
  norm_num

/-! ### The isogeny and its degree -/

/-- **The 5-isogeny `φ : E₉₉ → E′` over `ℚ`**, as the pullback of function fields
`(x, y) ↦ (X′, Y′)`. Its kernel over `ℚ(√−3)` is `{O, ±P, ±2P}`, the points with `x(x + 3) = 0`
(`scripts/numerics/bsd99_five_isogeny_check.py`, assertion 2). -/
noncomputable def isogeny99 : Isogeny W99 W99' where
  pullback := (functionFieldLift (W := W99') equation_veluX99_veluY99 transcendental_veluX99).comp
    (IsScalarTower.toAlgHom ℚ _ _)
  mapsInfinity := by
    refine CoordinatePullback.mapsInfinity_of_one_lt_infinityPlace _
      (algebraMap ℚ[X] W99'.CoordinateRing Polynomial.X) ?_
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply,
      ← genericX_eq_algebraMap, functionFieldLift_genericX, infinityPlace_veluX99,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num

/-- `φ` pulls the `x`-coordinate of `E′` back to `X′`. -/
theorem fieldPullback_isogeny99_genericX : isogeny99.fieldPullback W99'.genericX = veluX99 := by
  rw [genericX_eq_algebraMap,
    IsScalarTower.algebraMap_apply ℚ[X] W99'.CoordinateRing W99'.FunctionField,
    Isogeny.fieldPullback_algebraMap]
  change (functionFieldLift (W := W99') equation_veluX99_veluY99 transcendental_veluX99)
    (IsScalarTower.toAlgHom ℚ W99'.CoordinateRing W99'.FunctionField
      (algebraMap ℚ[X] W99'.CoordinateRing X)) = _
  rw [IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply, ← genericX_eq_algebraMap,
    functionFieldLift_genericX]

/-- **`x ∘ φ = N(x)/D(x)²`** as a rational function of `x`. -/
theorem xRatFunc_isogeny99 :
    isogeny99.xRatFunc =
      algebraMap ℚ[X] (RatFunc ℚ) polyN99 / algebraMap ℚ[X] (RatFunc ℚ) (polyD99 ^ 2) := by
  symm
  rw [Isogeny.eq_xRatFunc_iff, map_div₀, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, fieldPullback_isogeny99_genericX, veluX99, velNX99_eq,
    velD99_sq_eq]

/-- **The numerator of `p/q` in lowest terms has the degree of `p` when `p` and `q` are
coprime.** -/
theorem natDegree_num_div_of_isCoprime {K : Type*} [Field K] {p q : K[X]} (hp : p ≠ 0)
    (hq : q ≠ 0) (h : IsCoprime p q) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).num.natDegree =
      p.natDegree := by
  set r := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  have hnum : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).2 rfl
  have hn0 : r.num ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hnum
    exact mul_ne_zero hp (RatFunc.denom_ne_zero r) hnum.symm
  have h1 : r.num ∣ p := RatFunc.num_div_dvd p hq
  have h2 : p ∣ r.num := h.dvd_of_dvd_mul_right ⟨r.denom, hnum⟩
  exact le_antisymm (natDegree_le_of_dvd h1 hp) (natDegree_le_of_dvd h2 hn0)

/-- **`N` is prime to `x² + 3x`**: `(x³ + 3x² + 18x − 54)(x² + 3x) − N = 243`. -/
theorem isCoprime_polyN99_polyD99 : IsCoprime polyN99 polyD99 := by
  refine ⟨-C (1 / 243 : ℚ), C (1 / 243 : ℚ) * (X ^ 3 + 3 * X ^ 2 + 18 * X - 54), ?_⟩
  have h : (X ^ 3 + 3 * X ^ 2 + 18 * X - 54 : ℚ[X]) * polyD99 - polyN99 = C 243 := by
    rw [polyD99, polyN99, show (C 243 : ℚ[X]) = 243 from map_ofNat C 243]
    ring
  calc -C (1 / 243 : ℚ) * polyN99 + C (1 / 243 : ℚ) * (X ^ 3 + 3 * X ^ 2 + 18 * X - 54) * polyD99
      = C (1 / 243 : ℚ) * ((X ^ 3 + 3 * X ^ 2 + 18 * X - 54 : ℚ[X]) * polyD99 - polyN99) := by
        ring
    _ = 1 := by rw [h, ← C_mul]; norm_num

/-- **`deg φ = 5`.** -/
theorem degree_isogeny99 : isogeny99.degree = 5 := by
  rw [Isogeny.degree_eq_natDegree_num_xRatFunc, xRatFunc_isogeny99,
    natDegree_num_div_of_isCoprime polyN99_ne_zero polyD99_sq_ne_zero
      isCoprime_polyN99_polyD99.pow_right, natDegree_polyN99]

theorem degree_isogeny99_dual : isogeny99.dual.degree = 5 := by
  rw [Isogeny.degree_dual, degree_isogeny99]

instance : Algebra.IsSeparable isogeny99.fieldPullback.fieldRange W99.FunctionField :=
  ((isogeny99.isSeparable_dual_and_self_iff).2 (by rw [degree_isogeny99]; norm_num)).2

/-! ### `Ш(E₉₉)[5]` through the two isogeny Selmer groups -/

open TauTrack.Szpiro.ShaFive (τ₀ card_selmerGroup_degree_le
  card_selmerGroup_eq_card_mul_card_torsionBy)

instance : Finite (isogeny99.selmerGroup τ₀) := isogeny99.finite_selmerGroup_place τ₀

instance : Finite (isogeny99.dual.selmerGroup τ₀) := isogeny99.dual.finite_selmerGroup_place τ₀

/-- **`E₉₉(ℚ) = 0`**: rank 0 (`Descent99.finrank_point_E99`) and trivial torsion
(`card_torsion_E99`). -/
theorem card_point_E99 : Nat.card E99.toAffine.Point = 1 := by
  rw [IsogenyBSD.card_point_eq_card_torsion_of_finrank_eq_zero E99
    Twists.Descent99.finrank_point_E99, card_torsion_E99]

/-- **`#Sel₅(E₉₉) = #Ш(E₉₉)[5]`**, from the 5-descent sequence and `E₉₉(ℚ) = 0`. -/
theorem card_selmerGroup_five_E99 :
    Nat.card (E99.selmerGroup τ₀ 5) = Nat.card (AddSubgroup.torsionBy E99.sha 5) := by
  classical
  have hm : IsUnit ((5 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  rw [card_selmerGroup_eq_card_mul_card_torsionBy E99 τ₀ hm]
  have : Subsingleton E99.toAffine.Point := (Nat.card_eq_one_iff_unique.mp card_point_E99).1
  have htop : (nsmulAddMonoidHom (α := E99.toAffine.Point) 5).range = ⊤ := by
    rw [eq_top_iff]
    intro P _
    rw [Subsingleton.elim P 0]
    exact zero_mem _
  rw [← AddSubgroup.index, htop, AddSubgroup.index_top, one_mul]
  rfl

/-- **`#Sel₅(E₉₉) ≤ #Sel^φ(E₉₉) · #Sel^φ̂(E′)`** for the 5-isogeny `φ : E₉₉ → E′`. -/
theorem card_selmerGroup_five_E99_le :
    Nat.card (E99.selmerGroup τ₀ 5) ≤
      Nat.card (isogeny99.selmerGroup τ₀) * Nat.card (isogeny99.dual.selmerGroup τ₀) := by
  have h := card_selmerGroup_degree_le isogeny99 τ₀
  rw [degree_isogeny99] at h
  exact h

/-- **`Ш(E₉₉)[5] = 0` from the isogeny Selmer bound** `#Sel^φ(E₉₉) · #Sel^φ̂(E′) ≤ 1`. -/
theorem torsionBy_sha_five_E99_of_card_selmerGroup
    (h : Nat.card (isogeny99.selmerGroup τ₀) * Nat.card (isogeny99.dual.selmerGroup τ₀) ≤ 1) :
    AddSubgroup.torsionBy E99.sha 5 = ⊥ := by
  have h5 := card_selmerGroup_five_E99
  have hle := card_selmerGroup_five_E99_le
  have : Finite (AddSubgroup.torsionBy E99.sha 5) := E99.finite_torsionBy_sha 5
  have hpos : 0 < Nat.card (AddSubgroup.torsionBy E99.sha 5) := Nat.card_pos
  rw [← AddSubgroup.card_eq_one]
  omega

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2
  TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-- **Strong BSD for `E₉₉` from the Heegner systems at `p ∉ {2, 5}` and the 5-isogeny Selmer
bound.** The Selmer bound `#Sel^φ(E₉₉) · #Sel^φ̂(E′) ≤ 1` replaces the hypothesis
`Ш(E₉₉)[5] = 0` of `strongBSD_E99_of_heegnerPoints`.

The bound is true, and the classical argument is the descent by a `p`-isogeny (Cassels,
*J. reine angew. Math.* 217 (1965); Schaefer–Stoll, *Trans. AMS* 356 (2004); Silverman X.4).
`E′[φ̂] ≅ μ₅ ⊗ χ₋₃`, so `Sel^φ̂(E′)` lies in the `χ₋₃`-part of `F^×/F^×⁵` for `F = ℚ(√−3)`,
among the classes unramified outside `{3, 5, 11}`. `F` has class number one, and the
`S`-units `√−3`, `5`, `11` are Galois-stable up to the units `μ₆`. So that part is zero.
For `Sel^φ(E₉₉)`, the kernel is `ℤ/5 ⊗ χ₋₃`, and `H¹(ℚ₃, ℤ/5(χ₋₃)) = 0`. The local images at 11
and 5 are the unramified classes, since `E₉₉(ℚ₁₁)[φ] = 0` and `φ` is étale at 5. Restricting to
`F`, the classes become everywhere-unramified cyclic quintic extensions of `F`, of which there
are none.

The Cassels ratio is `#Sel^φ / #Sel^φ̂ = 1`: `Ω(E′) = Ω(E₉₉)`, all Tamagawa numbers are 1, and
both rational kernels are trivial (`scripts/numerics/bsd99_five_isogeny_check.py`). This is
consistent with the argument above. -/
theorem strongBSD_E99_of_heegnerPoints_of_selmer [DecidableEq Kneg2]
    (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ)
    {B₁ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))}
    (hB₁ : B₁.Finite)
    {hgood : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), v ∉ B₁ →
      HasGoodReductionAt E99 v}
    {k : ℤ} (hk : k ∣ 5)
    (pts : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 →
      RingClassHeegnerPoints finrank_Kneg2 discr_Kneg2_ne σ₀ E99 p B₁ hgood (-1)
        (k • heegnerPoint99 omega_sq_Kneg2))
    (hsel : Nat.card (isogeny99.selmerGroup τ₀) * Nat.card (isogeny99.dual.selmerGroup τ₀) ≤ 1) :
    TauTrack.BSDBridge.FormalConjectures.StrongBSD E99.toAffine :=
  strongBSD_E99_of_heegnerPoints σ₀ hB₁ hk pts (torsionBy_sha_five_E99_of_card_selmerGroup hsel)

end TauTrack.Corners.BSD99
