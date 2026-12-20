module

public import TauTrack.Braiding.Milgram
public import TauTrack.Braiding.Cyclic

/-!
# The rank-one lattice `⟨2N⟩`: its form, its braiding, its central charge (S76)

TauCeti's `rankOne (2N)` is the even lattice `ℤ` with `x ↦ 2Nx²`. Its discriminant form
(`rankOneModule`) is `ℤ/2N` with `q(μ) = μ²/4N`.

* **Gauss sum.** `∑_{μ mod 2N} e(μ²/4N)` (`rankOneModule_gaussSum_eq_sum`) is
  `√(2N) · e(1/8)` (`rankOneModule_gaussSum_eq_signature`, TauCeti's Milgram for rank one). It
  is `√N` times the semion's (`rankOneModule_gaussSum_eq_sqrt_mul_semion`), so `(1 + i)√N`
  (`rankOneModule_gaussSum_eq`).
* **No braiding over the standard associator** has this form (`not_exists_braiding_rankOneModule`):
  bilinearity forces `(R^{gg})^{2N} = 1`, but `e(1/4N)^{2N} = −1`.
* **The braiding over the carry cocycle.** `rankOneBraiding` is `cyclicBraiding` at
  `ζ = e(1/4N)`: `c(a, b) = e(ab/4N)` with associator `ω(a, b, c) = (−1)^{a · carry(b, c)}`. Its
  self-braiding is `e(μ²/4N)` (`rankOneBraiding_self`), and its Gauss sum is that of `⟨2N⟩`
  (`rankOneBraiding_gaussSum`), with central charge `1`
  (`rankOneBraiding_gaussSum_eq_signature`).

`Braiding/RankOneSiegel.lean` identifies the same Gauss sum with `gauss4N N 1` of the plus-space
files.
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti TauCeti.IntegralLattice

variable (N : ℕ) [NeZero N]

/-- The discriminant form of the rank-one lattice `⟨2N⟩`: TauCeti's `rankOne (2N)`. -/
noncomputable abbrev rankOneModule : FiniteQuadraticModule :=
  (rankOne (2 * (N : ℤ))).discriminantQuadraticModule (isEven_rankOne_two_mul N)

/-- **`⟨2N⟩` has central charge `1`.** The Gauss sum of its discriminant form is
`√(2N) · e(1/8)` (Milgram for rank one, in TauCeti). -/
theorem rankOneModule_gaussSum_eq_signature :
    (rankOneModule N).gaussSum = √(2 * N : ℝ) * expCircle (ZMod.toRatAddCircle 8 1) := by
  rw [(isNondegenerate_discriminantQuadraticModule _ _).gaussSum_eq,
    gaussSign_discriminantQuadraticModule_rankOne]
  have hN : (N : ℤ).sign = 1 :=
    Int.sign_eq_one_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hc : Nat.card (rankOneModule N).carrier = 2 * N := by
    change Nat.card (rankOne (2 * (N : ℤ))).DiscriminantGroup = _
    rw [natCard_rankOne_discriminantGroup]
    omega
  rw [hN, hc]
  push_cast
  rfl

/-- **The Gauss sum of `⟨2N⟩` is `√N` times the semion's.** Both forms have Gauss-sum invariant
`1`; the order of the group grows from `2` to `2N`. -/
theorem rankOneModule_gaussSum_eq_sqrt_mul_semion :
    (rankOneModule N).gaussSum = √(N : ℝ) * (twoBraiding unitI unitI_pow_four).gaussSum := by
  rw [rankOneModule_gaussSum_eq_signature, semion_gaussSum_eq_signature,
    Real.sqrt_mul zero_le_two]
  push_cast
  ring

/-- The Gauss sum of `⟨2N⟩` is `(1 + i)√N` (TauCeti proves this inside `Milgram.lean`, as the
private base case of its induction). -/
theorem rankOneModule_gaussSum_eq :
    (rankOneModule N).gaussSum = (1 + Complex.I) * √(N : ℝ) := by
  rw [rankOneModule_gaussSum_eq_sqrt_mul_semion, semion_gaussSum_eq, mul_comm]

/-- **The Gauss sum of `⟨2N⟩`, written out:** `∑_{μ mod 2N} e(μ²/4N)`. The class `μ • g` of the
dual generator `g = 1/2N` runs over the discriminant group, and `q(μ • g) = μ²/4N`. -/
theorem rankOneModule_gaussSum_eq_sum :
    (rankOneModule N).gaussSum = ∑ μ : ZMod (2 * N),
      Complex.exp (2 * Real.pi * Complex.I * ((μ.val : ℂ) ^ 2 / (4 * N))) := by
  have hn : (2 * (N : ℤ)).natAbs = 2 * N := by omega
  let φ : ZMod (2 * N) → (rankOne (2 * (N : ℤ))).DiscriminantGroup :=
    fun μ ↦ ((μ.val : ℕ) : ℤ) • rankOneClass (2 * (N : ℤ))
  let inst : Fintype (rankOne (2 * (N : ℤ))).DiscriminantGroup := Fintype.ofFinite _
  have hφ : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨fun μ ν hμν ↦ ?_, ?_⟩
    · have h := congrArg (rankOneDiscriminantEquiv (2 * (N : ℤ))) hμν
      simp only [φ, rankOneDiscriminantEquiv_zsmul_rankOneClass, Int.cast_natCast] at h
      have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
      rw [hn, Nat.mod_eq_of_lt (ZMod.val_lt μ), Nat.mod_eq_of_lt (ZMod.val_lt ν)] at h'
      exact ZMod.val_injective _ h'
    · rw [ZMod.card, ← Nat.card_eq_fintype_card, natCard_rankOne_discriminantGroup, hn]
  rw [@FiniteQuadraticModule.gaussSum_eq_sum _ inst]
  refine (Fintype.sum_bijective φ hφ _ _ fun μ ↦ ?_).symm
  rw [discriminantQuadraticModule_quadratic,
    discriminantQuadraticMap_zsmul_rankOneClass _ (even_two_mul _), expCircle_coe]
  push_cast
  ring_nf

/-- **No braiding over the standard associator has the form of `⟨2N⟩`.** For the generator `g`,
`R^{gg} = e(1/4N)`; bilinearity gives `(R^{gg})^{2N} = R^{g^{2N} g} = R^{1 g} = 1`, while
`e(1/4N)^{2N} = e(1/2) = −1`. The case `N = 1` is the semion (`R_ne_of_sq_eq_neg_one`). -/
theorem not_exists_braiding_rankOneModule [Fintype (rankOneModule N)]
    [DecidableEq (rankOneModule N)] :
    ¬ ∃ Q : RSymbols (FSymbols.ofMul ℂ (Multiplicative (rankOneModule N))),
      quadForm Q = QuadForm.ofQuadraticMap (rankOneModule N).quadratic expChar := by
  rintro ⟨Q, hQ⟩
  set g : Multiplicative (rankOneModule N) := Multiplicative.ofAdd (rankOneClass (2 * (N : ℤ)))
  have hpow : ∀ n : ℕ, entry Q (g ^ n) g = entry Q g g ^ n := by
    intro n
    induction n with
    | zero => simp [entry_one_left]
    | succ n ih => rw [pow_succ, entry_mul_left, ih, pow_succ]
  have h0 : (2 * N) • rankOneClass (2 * (N : ℤ)) = 0 := by
    apply (rankOneDiscriminantEquiv (2 * (N : ℤ))).injective
    rw [map_zero, map_nsmul, rankOneDiscriminantEquiv_rankOneClass, nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (Dvd.intro 1 (by omega))
  have hg : g ^ (2 * N) = 1 := Multiplicative.toAdd.injective h0
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hq : ((entry Q g g : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (1 / (4 * N))) := by
    rw [← quadForm_apply, hQ, QuadForm.ofQuadraticMap_apply, expChar_val,
      show Multiplicative.toAdd g = rankOneClass (2 * (N : ℤ)) from rfl,
      discriminantQuadraticModule_quadratic,
      discriminantQuadraticMap_rankOneClass _ (even_two_mul _), expCircle_coe]
    push_cast
    ring_nf
  have h := hpow (2 * N)
  rw [hg, entry_one_left] at h
  have h' := congrArg (fun u : ℂˣ ↦ (u : ℂ)) h
  simp only [Units.val_one, Units.val_pow_eq_pow_val, hq, ← Complex.exp_natCast_mul] at h'
  have hπ : ((2 * N : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / (4 * N))) =
      Real.pi * Complex.I := by
    push_cast
    field_simp
    ring
  rw [hπ, Complex.exp_pi_mul_I] at h'
  norm_num at h'

/-- `ζ = e(1/4N) = exp(2πi/4N)`, the twist of the generator of `⟨2N⟩`. -/
noncomputable def rankOneZeta : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (4 * N))) (Complex.exp_ne_zero _)

omit [NeZero N] in
theorem rankOneZeta_pow (k : ℕ) :
    ((rankOneZeta N ^ k : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (k / (4 * N))) := by
  rw [Units.val_pow_eq_pow_val, rankOneZeta, Units.val_mk0, ← Complex.exp_natCast_mul]
  ring_nf

theorem rankOneZeta_pow_four_mul : rankOneZeta N ^ (2 * (2 * N)) = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext
  rw [rankOneZeta_pow, Units.val_one]
  push_cast
  rw [show 2 * Real.pi * Complex.I * (2 * (2 * (N : ℂ)) / (4 * N)) = 2 * Real.pi * Complex.I by
    field_simp; ring, Complex.exp_two_pi_mul_I]

/-- **The braiding of `⟨2N⟩`** (level-`2N` `U(1)`, in the physicists' name): `c(a, b) = e(ab/4N)`
on `ℤ/2N`, over the carry cocycle with `ε = e(1/2) = −1`. -/
noncomputable def rankOneBraiding :
    AbelianCocycle (carryCocycle (K := ℂ) (2 * N) (rankOneZeta N ^ (2 * N))
      (pow_pow_self_eq_one (2 * N) (even_two_mul N) (rankOneZeta_pow_four_mul N))) :=
  cyclicBraiding (2 * N) (even_two_mul N) (rankOneZeta N) (rankOneZeta_pow_four_mul N)

/-- The self-braiding of `⟨2N⟩` is `e(μ²/4N)`, the discriminant form. -/
theorem rankOneBraiding_self (a : Multiplicative (ZMod (2 * N))) :
    (((rankOneBraiding N).c a a : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.toAdd.val : ℂ) ^ 2 / (4 * N))) := by
  rw [rankOneBraiding, cyclicBraiding_c, rankOneZeta_pow]
  push_cast
  ring_nf

/-- **The braiding of `⟨2N⟩` has the Gauss sum of `⟨2N⟩`.** -/
theorem rankOneBraiding_gaussSum : (rankOneBraiding N).gaussSum = (rankOneModule N).gaussSum := by
  rw [rankOneModule_gaussSum_eq_sum, AbelianCocycle.gaussSum]
  exact Fintype.sum_equiv Multiplicative.toAdd _ _ (rankOneBraiding_self N)

/-- **The braiding of `⟨2N⟩` has central charge `1`:** its Gauss sum is `√(2N) · e(1/8)`. -/
theorem rankOneBraiding_gaussSum_eq_signature :
    (rankOneBraiding N).gaussSum = √(2 * N : ℝ) * expCircle (ZMod.toRatAddCircle 8 1) :=
  (rankOneBraiding_gaussSum N).trans (rankOneModule_gaussSum_eq_signature N)

end TauTrack.Braiding
