import TauTrack.HodgeRho.PsiSqResidue

/-!
# The different ideal of `ℚ(ζ₁₂)` and the Gauss sum of `Ψ²`

Second step of the exact root number of `Ψ²` (M4). We identify the different ideal
`𝔡 = (4ζ³ − 2ζ)` of `ℤ[ζ₁₂]`, build the explicit inversion parameter `y₀ = (1 − 2ζ²)/36` with
`y₀ 𝔣 𝔡 = 1` and `Tr_{K/ℚ}(y₀ · coord c) = c₂ / 6`, and evaluate TauCeti's primitive Gauss sum
`τ(Ψ², y₀) = 36`.

* `minpoly_zeta_int`: `minpoly ℤ ζ = X⁴ − X² + 1`.
* `differentIdeal_Kz`: `differentIdeal ℤ (𝓞 Kz) = (4ζ³ − 2ζ)` from `conductor_mul_differentIdeal`.
* `y0Val`, `y0Sub`, `spanSingleton_y0Val_mul`, `hy0Sub`: `y₀ = (1 − 2ζ²)/36` satisfies
  `y₀ · 6 · (4ζ³ − 2ζ) = ζ`, hence `y₀ 𝔣 𝔡 = 1` and `y₀ ∈ 𝔣^∨`.
* `trace_y0Val_mul_coord`: `Tr_{K/ℚ}(y₀ · coord c) = c₂ / 6`.
* `quotEquiv`: bijection `(Fin 6)⁴ ≃ 𝓞 Kz ⧸ (6)` via coordinates mod `6`.
* `gaussSum_psiSq_y0Sub`: **`τ(Ψ², y₀) = 36`**, evaluated in `ℤ[ω₆]` in six `216`-term blocks
  indexed by `c₀ ∈ Fin 6` using kernel `decide`.

Sources: J. Neukirch, *Algebraic Number Theory*, Chapter III, §2 (different of a monogenic ring
of integers) and Chapter VII, §6 (Gauss sums of Grössencharaktere).
-/

noncomputable section

namespace TauTrack.HodgeRho.PsiSqRoot

open Complex IsDedekindDomain NumberField Polynomial TauCeti TauCeti.LFunctions
  TauCeti.GlobalNumberFields
open TauTrack TauTrack.S69.CycloTwelve TauTrack.S69.HeckeSplit TauTrack.S69.PsiIdeal
  TauTrack.HodgeRho.PsiSqIdelic TauTrack.HodgeRho.RankinPsiSqFE
open scoped NumberField nonZeroDivisors

/-! ### The different ideal `𝔡 = (4ζ³ − 2ζ)` -/

/-- The minimal polynomial of `ζ₁₂` over `ℤ` is `X⁴ − X² + 1`. -/
theorem minpoly_zeta_int : minpoly ℤ ζ = X ^ 4 - X ^ 2 + 1 := by
  set P : ℤ[X] := X ^ 4 - X ^ 2 + 1
  have hP_monic : P.Monic := by
    have h1 : (X ^ 4 : ℤ[X]).Monic := monic_X_pow 4
    have h2 : (-X ^ 2 + 1 : ℤ[X]).degree < (X ^ 4 : ℤ[X]).degree := by
      compute_degree!
    simpa [P, sub_eq_add_neg, add_assoc] using h1.add_of_left h2
  have hP_deg : P.natDegree = 4 := by
    change (X ^ 4 - X ^ 2 + 1 : ℤ[X]).natDegree = 4
    compute_degree!
  have hP_root : aeval ζ P = 0 := by
    simp only [P, map_add, map_sub, map_pow, aeval_X, map_one]
    exact zeta_rel
  have hInt : IsIntegral ℤ ζ := IsIntegralClosure.isIntegral ℤ Kz ζ
  have hdvd : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hInt hP_root
  have hdeg : (minpoly ℤ ζ).natDegree = 4 := by
    have hgen : hζ.integralPowerBasis.gen = ζ := hζ.integralPowerBasis_gen
    rw [← hgen, hζ.integralPowerBasis.natDegree_minpoly, pb_dim]
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hInt) hP_monic hdvd
    (by rw [hP_deg, hdeg])).symm

/-- **The different ideal of `ℤ[ζ₁₂]` is `(4ζ³ − 2ζ)`.** -/
theorem differentIdeal_Kz : differentIdeal ℤ (𝓞 Kz) = Ideal.span {4 * ζ ^ 3 - 2 * ζ} := by
  have hcond : conductor ℤ ζ = ⊤ := by
    have hgen : hζ.integralPowerBasis.gen = ζ := hζ.integralPowerBasis_gen
    rw [← hgen]
    exact conductor_eq_top_of_powerBasis hζ.integralPowerBasis
  have hadj : Algebra.adjoin ℚ {algebraMap (𝓞 Kz) Kz ζ} = ⊤ := by
    change Algebra.adjoin ℚ {IsCyclotomicExtension.zeta 12 ℚ Kz} = ⊤
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) (B := Kz) hζ
  have h := conductor_mul_differentIdeal ℤ ℚ Kz ζ hadj
  rw [hcond, Ideal.top_mul, minpoly_zeta_int] at h
  have hderiv : derivative (X ^ 4 - X ^ 2 + 1 : ℤ[X]) = 4 * X ^ 3 - 2 * X := by
    simp [derivative_add, derivative_sub, derivative_pow]
  rw [hderiv] at h
  simpa [map_sub, map_mul, map_pow, map_ofNat, aeval_X] using h

/-! ### The inversion parameter `y₀ = (1 − 2ζ²)/36` -/

/-- The explicit inversion parameter `y₀ = (1 − 2ζ²)/36 ∈ K`. -/
def y0Val : Kz := ((1 - 2 * ζ ^ 2 : 𝓞 Kz) : Kz) / 36

theorem one_sub_two_zeta_sq_mul_diff :
    (1 - 2 * ζ ^ 2 : 𝓞 Kz) * (4 * ζ ^ 3 - 2 * ζ) = 6 * ζ := by
  linear_combination (-8 * ζ) * zeta_rel

theorem y0Val_mul_six_mul_diff :
    y0Val * (6 : Kz) * ((4 * ζ ^ 3 - 2 * ζ : 𝓞 Kz) : Kz) = (ζ : Kz) := by
  have h := congrArg (algebraMap (𝓞 Kz) Kz) one_sub_two_zeta_sq_mul_diff
  simp only [map_mul, map_sub, map_one, map_ofNat, map_pow] at h
  rw [y0Val]
  change (((1 : Kz) - 2 * (ζ : Kz) ^ 2) / 36) * 6 * (4 * (ζ : Kz) ^ 3 - 2 * (ζ : Kz)) = (ζ : Kz)
  linear_combination (1 / 6 : Kz) * h

theorem y0Val_ne_zero : y0Val ≠ 0 := by
  intro h0
  have h := y0Val_mul_six_mul_diff
  rw [h0, zero_mul, zero_mul] at h
  have hζ0 : (ζ : 𝓞 Kz) = 0 := RingOfIntegers.coe_eq_zero_iff.mp h.symm
  exact isUnit_zeta.ne_zero hζ0

/-- **`y₀ 𝔣 𝔡 = 1`** as fractional ideals of `ℤ[ζ₁₂]`, because `y₀ · 6 · (4ζ³ − 2ζ) = ζ` is a
unit. -/
theorem spanSingleton_y0Val_mul :
    FractionalIdeal.spanSingleton (𝓞 Kz)⁰ y0Val *
        (psiSqGross.conductor.finitePart : FractionalIdeal (𝓞 Kz)⁰ Kz) *
        (differentIdeal ℤ (𝓞 Kz) : FractionalIdeal (𝓞 Kz)⁰ Kz) = 1 := by
  rw [finitePart_conductor_psiSqGross, differentIdeal_Kz, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.coeIdeal_span_singleton, ← map_mul, ← map_mul]
  change FractionalIdeal.spanSingleton (𝓞 Kz)⁰
      (y0Val * (6 : Kz) * ((4 * ζ ^ 3 - 2 * ζ : 𝓞 Kz) : Kz)) = 1
  rw [y0Val_mul_six_mul_diff, ← FractionalIdeal.coeIdeal_span_singleton,
    Ideal.span_singleton_eq_top.mpr isUnit_zeta, FractionalIdeal.coeIdeal_top]

/-- Trace dual submodule of `χ.conductor.finitePart`, parameterized generically in `K` so the
`Algebra ℤ K` instance matches `HeckeXiData` and `Grossencharacter.gaussSum` definitionally. -/
abbrev DualOf (K : Type*) [Field K] [NumberField K] {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪) :
    Submodule (𝓞 K) K :=
  (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
    Submodule (𝓞 K) K)

/-- `y₀ ∈ 𝔣^∨ = (𝔣 𝔡)⁻¹`. -/
theorem y0Val_mem_dual : y0Val ∈ DualOf Kz psiSqGross := by
  have hDinv : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 Kz)⁰ Kz) =
      (differentIdeal ℤ (𝓞 Kz) : FractionalIdeal (𝓞 Kz)⁰ Kz)⁻¹ := by
    rw [coeIdeal_differentIdeal ℤ ℚ Kz (𝓞 Kz), inv_inv]
  have hdual : FractionalIdeal.dual ℤ ℚ
      (psiSqGross.conductor.finitePart : FractionalIdeal (𝓞 Kz)⁰ Kz) =
      FractionalIdeal.spanSingleton (𝓞 Kz)⁰ y0Val := by
    rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ, hDinv]
    have hmul : FractionalIdeal.spanSingleton (𝓞 Kz)⁰ y0Val *
        ((psiSqGross.conductor.finitePart : FractionalIdeal (𝓞 Kz)⁰ Kz) *
          (differentIdeal ℤ (𝓞 Kz) : FractionalIdeal (𝓞 Kz)⁰ Kz)) = 1 := by
      rw [← mul_assoc]
      exact spanSingleton_y0Val_mul
    have hinv := eq_inv_of_mul_eq_one_left hmul
    rw [hinv, mul_inv, mul_comm]
  have hmem : y0Val ∈ (FractionalIdeal.dual ℤ ℚ
      (psiSqGross.conductor.finitePart : FractionalIdeal (𝓞 Kz)⁰ Kz) : Submodule (𝓞 Kz) Kz) := by
    show y0Val ∈ FractionalIdeal.dual ℤ ℚ
      (psiSqGross.conductor.finitePart : FractionalIdeal (𝓞 Kz)⁰ Kz)
    rw [hdual]
    exact FractionalIdeal.mem_spanSingleton_self (𝓞 Kz)⁰ y0Val
  exact hmem

/-- `y₀ = (1 − 2ζ²)/36` as an element of the trace dual `𝔣^∨`. -/
def y0Sub : DualOf Kz psiSqGross := ⟨y0Val, y0Val_mem_dual⟩

theorem coe_y0Sub : (y0Sub : Kz) = y0Val := rfl

/-- `y₀ 𝔣 𝔡 + 𝔣 = 1`, the inversion condition of Hecke's data. -/
theorem hy0Sub :
    FractionalIdeal.spanSingleton (𝓞 Kz)⁰ (y0Sub : Kz) * psiSqGross.conductor.finitePart *
      (differentIdeal ℤ (𝓞 Kz) : FractionalIdeal (𝓞 Kz)⁰ Kz) +
      psiSqGross.conductor.finitePart = 1 := by
  rw [coe_y0Sub, spanSingleton_y0Val_mul, ← FractionalIdeal.sup_eq_add, sup_eq_left]
  exact FractionalIdeal.coeIdeal_le_one

/-! ### The trace `Tr_{K/ℚ}(y₀ · coord c) = c₂ / 6` -/

theorem trace_coord_int (d : Fin 4 → ℤ) :
    Algebra.trace ℤ (𝓞 Kz) (coord d) = 4 * d 0 + 2 * d 2 := by
  rw [Algebra.trace_eq_matrix_trace basis4, leftMulMatrix_coord, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem coord_y0Num : coord ![1, 0, -2, 0] = 1 - 2 * ζ ^ 2 := by
  simp only [coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
  ring

theorem trace_y0Num_mul_coord_int (c : Fin 4 → ℤ) :
    Algebra.trace ℤ (𝓞 Kz) ((1 - 2 * ζ ^ 2 : 𝓞 Kz) * coord c) = 6 * c 2 := by
  rw [← coord_y0Num, coord_mul, trace_coord_int]
  simp only [mulC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **`Tr_{K/ℚ}(y₀ · coord c) = c₂ / 6`.** -/
theorem trace_y0Val_mul_coord (c : Fin 4 → ℤ) :
    Algebra.trace ℚ Kz (y0Val * (coord c : Kz)) = (c 2 : ℚ) / 6 := by
  have heq : (((1 - 2 * ζ ^ 2 : 𝓞 Kz) * coord c : 𝓞 Kz) : Kz) =
      (36 : ℕ) • (y0Val * (coord c : Kz)) := by
    rw [nsmul_eq_mul, y0Val]
    push_cast
    ring
  have htr := congrArg (Algebra.trace ℚ Kz) heq
  rw [← Algebra.coe_trace_int (K := Kz), trace_y0Num_mul_coord_int, map_nsmul,
    nsmul_eq_mul] at htr
  push_cast at htr
  linarith

/-- `𝐞(k/6) = ω₆^k` for `k : ℕ`. -/
theorem fourierChar_div_six (k : ℕ) :
    (Real.fourierChar ((k : ℝ) / 6) : ℂ) = omega6 ^ k := by
  rw [Real.fourierChar_apply, omega6, TauTrack.S69.F1Form.w24, ← pow_mul,
    ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem traceAddChar_y0Sub_coord (a b c d : Fin 6) :
    (Ideal.traceAddChar psiSqGross.conductor.finitePart y0Sub
        (Ideal.Quotient.mk psiSqGross.conductor.finitePart
          (coord ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)])) : ℂ) =
      omega6 ^ (c : ℕ) := by
  rw [Ideal.traceAddChar_mk, numberFieldTraceChar_apply, coe_y0Sub,
    ← RingOfIntegers.coe_eq_algebraMap, trace_y0Val_mul_coord]
  simp only [Matrix.cons_val, Rat.cast_div, Rat.cast_ofNat, Int.cast_natCast]
  exact fourierChar_div_six (c : ℕ)

/-! ### Coordinates modulo `(6)` as a bijection `(Fin 6)⁴ ≃ 𝓞 Kz ⧸ (6)` -/

/-- Coordinate vector in `Fin 4 → ℤ` from four residues in `Fin 6`. -/
def vec4 (p : Fin 6 × Fin 6 × Fin 6 × Fin 6) : Fin 4 → ℤ :=
  ![(p.1 : ℤ), (p.2.1 : ℤ), (p.2.2.1 : ℤ), (p.2.2.2 : ℤ)]

theorem coord_sub_coord (u v : Fin 4 → ℤ) : coord u - coord v = coord (u - v) := by
  rw [coord_eq, coord_eq, coord_eq, ← map_sub]

theorem six_mul_coord (u : Fin 4 → ℤ) : (6 : 𝓞 Kz) * coord u = coord ((6 : ℤ) • u) := by
  rw [coord_eq, coord_eq, map_zsmul, zsmul_eq_mul, Int.cast_ofNat]

/-- **Bijection `(Fin 6)⁴ ≃ 𝓞 Kz ⧸ (6)`** sending `(a, b, c, d)` to `a + bζ + cζ² + dζ³ mod (6)`. -/
def quotEquiv :
    Fin 6 × Fin 6 × Fin 6 × Fin 6 ≃ (𝓞 Kz ⧸ psiSqGross.conductor.finitePart) :=
  Equiv.ofBijective
    (fun p ↦ Ideal.Quotient.mk psiSqGross.conductor.finitePart (coord (vec4 p)))
    ⟨by
      intro p q hpq
      rw [Ideal.Quotient.eq, finitePart_conductor_psiSqGross, Ideal.mem_span_singleton] at hpq
      obtain ⟨y, hy⟩ := hpq
      rw [coord_sub_coord, ← coord_coords y, six_mul_coord] at hy
      have hvec : vec4 p - vec4 q = (6 : ℤ) • coords y := coordEquiv.injective hy
      have hEntry : ∀ i : Fin 4, (6 : ℤ) ∣ vec4 p i - vec4 q i := fun i ↦
        ⟨coords y i, by simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hvec i⟩
      rcases p with ⟨a1, b1, c1, d1⟩
      rcases q with ⟨a2, b2, c2, d2⟩
      have h0 := hEntry 0
      have h1 := hEntry 1
      have h2 := hEntry 2
      have h3 := hEntry 3
      simp only [vec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have ha : a1 = a2 := Fin.ext (by omega)
      have hb : b1 = b2 := Fin.ext (by omega)
      have hc : c1 = c2 := Fin.ext (by omega)
      have hd : d1 = d2 := Fin.ext (by omega)
      simp [ha, hb, hc, hd], by
      intro x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨v, rfl⟩ := coord_surjective r
      have hmod : ∀ i : Fin 4, 0 ≤ v i % 6 ∧ v i % 6 < 6 := fun i ↦
        ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
      refine ⟨(⟨(v 0 % 6).toNat, by have := hmod 0; omega⟩,
               ⟨(v 1 % 6).toNat, by have := hmod 1; omega⟩,
               ⟨(v 2 % 6).toNat, by have := hmod 2; omega⟩,
               ⟨(v 3 % 6).toNat, by have := hmod 3; omega⟩), ?_⟩
      rw [Ideal.Quotient.eq, finitePart_conductor_psiSqGross, Ideal.mem_span_singleton]
      refine ⟨coord (fun i ↦ -(v i / 6)), ?_⟩
      rw [coord_sub_coord, six_mul_coord]
      congr 1
      ext i
      have hi := hmod i
      have hdiv := Int.emod_add_mul_ediv (v i) 6
      fin_cases i <;>
        simp [vec4] <;>
        omega⟩

/-! ### Exact evaluation of `τ(Ψ², y₀) = 36` in `ℤ[ω₆]` -/

/-- Embedding `ℤ × ℤ →+ ℂ` representing `u + v · ω₆` in the basis `{1, ω₆}` of `ℤ[ω₆]`. -/
def z6ToC : ℤ × ℤ →+ ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * omega6
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

/-- The power `ω₆^n` in the basis `{1, ω₆}` of `ℤ[ω₆]`. -/
def z6Pow (n : ℕ) : ℤ × ℤ :=
  match n % 6 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

theorem z6ToC_z6Pow (n : ℕ) : z6ToC (z6Pow n) = omega6 ^ n := by
  have hdiv : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
  have hpow : omega6 ^ n = omega6 ^ (n % 6) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, omega6_six, one_pow, one_mul]
  rw [hpow, z6Pow]
  have hlt : n % 6 < 6 := Nat.mod_lt n (by norm_num)
  interval_cases (n % 6) <;> simp only [z6ToC, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  · simp
  · simp
  · push_cast; linear_combination -omega6_sq
  · push_cast; linear_combination -omega6_cube
  · push_cast; linear_combination -omega6 * omega6_cube
  · push_cast; linear_combination -omega6 ^ 2 * omega6_cube + omega6_sq

/-- Explicit `ℤ[ω₆]`-summand of the Gauss sum at `(a, b, c, d) ∈ (Fin 6)⁴`. -/
def gaussTermZ (a b c d : Fin 6) : ℤ × ℤ :=
  let a' : ℤ := a
  let b' : ℤ := b
  let c' : ℤ := c
  let d' : ℤ := d
  let ni1 := a' ^ 2 + a' * c' - b' ^ 2 - b' * d' + c' ^ 2 - d' ^ 2
  let ni2 := a' * b' + 2 * a' * d' - b' * c' + c' * d'
  let nc := ni1 ^ 2 + ni2 ^ 2
  let nr2 := 2 * a' * c' - b' ^ 2 - 2 * b' * d' + c' ^ 2
  let nr1 := a' ^ 2 + 2 * b' * d' - c' ^ 2 + d' ^ 2 + nr2
  if nc % 2 ≠ 0 ∧ nc % 3 ≠ 0 then
    z6Pow (sgnExp ni2 + rhoExp nr1 nr2 + (c : ℕ))
  else (0, 0)

theorem z6ToC_gaussTermZ (p : Fin 6 × Fin 6 × Fin 6 × Fin 6) :
    z6ToC (gaussTermZ p.1 p.2.1 p.2.2.1 p.2.2.2) =
      psiSqGross.primitive.residueCharacter (quotEquiv p) *
        Ideal.traceAddChar psiSqGross.conductor.finitePart y0Sub (quotEquiv p) := by
  rcases p with ⟨a, b, c, d⟩
  change z6ToC (gaussTermZ a b c d) =
    psiSqGross.primitive.residueCharacter
        (Ideal.Quotient.mk psiSqGross.conductor.finitePart
          (coord ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)])) *
      Ideal.traceAddChar psiSqGross.conductor.finitePart y0Sub
        (Ideal.Quotient.mk psiSqGross.conductor.finitePart
          (coord ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)]))
  rw [residueCharacter_psiSq_coord_omega6, traceAddChar_y0Sub_coord]
  unfold gaussTermZ
  dsimp only
  have hnorm : normC ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)] =
      ((a : ℤ) ^ 2 + a * c - b ^ 2 - b * d + c ^ 2 - d ^ 2) ^ 2 +
        (a * b + 2 * a * d - b * c + c * d) ^ 2 := rfl
  have hni2 : (normI ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)]).2 =
      (a : ℤ) * b + 2 * a * d - b * c + c * d := rfl
  have hnr1 : (normRho ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)]).1 =
      (a : ℤ) ^ 2 + 2 * b * d - c ^ 2 + d ^ 2 +
        (2 * a * c - b ^ 2 - 2 * b * d + c ^ 2) := rfl
  have hnr2 : (normRho ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)]).2 =
      2 * (a : ℤ) * c - b ^ 2 - 2 * b * d + c ^ 2 := rfl
  rw [hnorm, hni2, hnr1, hnr2]
  split_ifs with h
  · rw [z6ToC_z6Pow, pow_add]
  · simp [z6ToC]

/-- Explicit six-term sum on `Fin 6` for kernel `decide`. -/
def sum6 (f : Fin 6 → ℤ × ℤ) : ℤ × ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem sum_fin6 (f : Fin 6 → ℤ × ℤ) : ∑ i : Fin 6, f i = sum6 f := by
  rw [Fin.sum_univ_six, sum6]

/-- The `216`-term slice of the Gauss sum at fixed `c₀ = a`. -/
def blockSum (a : Fin 6) : ℤ × ℤ :=
  sum6 fun b ↦ sum6 fun c ↦ sum6 fun d ↦ gaussTermZ a b c d

theorem blockSum_0 : blockSum 0 = (12, -12) := by decide
theorem blockSum_1 : blockSum 1 = (0, 0) := by decide
theorem blockSum_2 : blockSum 2 = (0, 12) := by decide
theorem blockSum_3 : blockSum 3 = (0, 0) := by decide
theorem blockSum_4 : blockSum 4 = (24, 0) := by decide
theorem blockSum_5 : blockSum 5 = (0, 0) := by decide

theorem sum6_blockSum : sum6 blockSum = (36, 0) := by
  simp [sum6, blockSum_0, blockSum_1, blockSum_2, blockSum_3, blockSum_4, blockSum_5]

/-- **The primitive Gauss sum of `Ψ²` at `y₀ = (1 − 2ζ²)/36` is `36`.** -/
theorem gaussSum_psiSq_y0Sub : psiSqGross.primitive.gaussSum y0Sub = 36 := by
  have : Finite (𝓞 Kz ⧸ psiSqGross.conductor.finitePart) :=
    Ring.HasFiniteQuotients.finiteQuotient psiSqGross.conductor.finitePart_ne_bot
  let : Fintype (𝓞 Kz ⧸ psiSqGross.conductor.finitePart) := Fintype.ofFinite _
  rw [Grossencharacter.gaussSum_def, _root_.gaussSum]
  refine (Fintype.sum_equiv quotEquiv _ _ (fun _ ↦ rfl)).symm.trans ?_
  simp_rw [← z6ToC_gaussTermZ, ← map_sum z6ToC]
  have hsum : (∑ p : Fin 6 × Fin 6 × Fin 6 × Fin 6, gaussTermZ p.1 p.2.1 p.2.2.1 p.2.2.2) =
      sum6 blockSum := by
    simp only [Fintype.sum_prod_type, sum_fin6]
    rfl
  rw [hsum, sum6_blockSum]
  simp [z6ToC]

end TauTrack.HodgeRho.PsiSqRoot
