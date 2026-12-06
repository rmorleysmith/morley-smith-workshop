import TauTrack.Braiding.WorkedGluing
import TauCeti.InformationTheory.Coding.Discriminant

/-!
# Codes and MacWilliams: the Weil representation of `n` semions (S76)

A binary code `C ≤ (ℤ/2)^ι` is a subgroup of the discriminant module of `A(0) = 2ℤ^ι` (form
`x·y/2`): `n` semions, `(ℤ/2)^ι` with `q(a) = wt(a)/4` (Tau Ceti's `coordinatePower` and
`coordinatePower_zmodStandard_two_quadratic`). Its Weil operators act on the weight functions
`g_{X,Y}(a) = X^{n − wt a} Y^{wt a}` (`wordWeight`) by the substitutions of coding theory:

* `weilS_wordWeight`: `S g_{X,Y} = 2^{−n/2} g_{X+Y, X−Y}`;
* `weilT_wordWeight`: `T g_{X,Y} = g_{X, iY}`.

Poisson summation over a subgroup, `Σ_{h ∈ H} (S g)(h) = |A|^{−1/2} |H| Σ_{y ∈ H^⊥} g(y)`
(`sum_weilS_subgroup`; for isotropic `H` this is the `0`-row of condensation, `R S_A = S_B R`,
`isotropicRes_comp_weilS`, but no isotropy is needed), then gives

* **MacWilliams** for every binary code (`sum_wordWeight_add_sub`):
  `Σ_{c ∈ C} g_{X+Y, X−Y}(c) = |C| Σ_{y ∈ C^⊥} g_{X,Y}(y)`, and at `X = Y = 1`, `|C| |C^⊥| = 2^n`
  (`card_mul_card_orthogonalComplement_semions`);
* **Gleason's two invariances**: the weight enumerator of a self-dual code is invariant under
  `(X, Y) ↦ ((X + Y)/√2, (X − Y)/√2)` (`sum_wordWeight_gleasonS`), that of a doubly even code under
  `Y ↦ iY` (`sum_wordWeight_gleasonT`);
* **the length of a Type II code is a central charge**: the Gauss-sum invariant of `n` semions is
  `n mod 8` (`gaussSign_semions`), and a doubly even self-dual code is a Lagrangian, so `8 ∣ n`
  (`eight_dvd_card_of_lagrangian`).

On the theta side, the coset values of `A(0)` are `θ_{c̃ + A(0)} = Π_i θ_{c_i} =
θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}` (`thetaCoset_codeZero`, `thetaCoset_codeZero_eq_wordWeight`): the
theta vector of `A(0)` on the glue classes is the weight function `g_{θ₃(2τ), θ₂(2τ)}`, and
condensing it along a doubly even code (the glue route of `WorkedGluing`) is the weight enumerator
(`thetaSeries_codeLattice_eq_wordWeight`).

Classical: MacWilliams (1963), Gleason (1970), and the theta series of Construction A as the weight
enumerator at `(θ₃(2τ), θ₂(2τ))` (Broué–Enguehard 1972; Conway–Sloane, *SPLAG* Ch. 7 `[memory]`).
Tau Ceti proves MacWilliams over finite fields and rings by character sums
(`natCard_mul_weightEnumerator_euclideanDual`), both invariances as polynomial identities
(`aeval_weightEnumerator_add_sub_of_isSelfDual`, `IsDoublyEven.aeval_weightEnumerator_mul_I`) and
`8 ∣ n` from them (`IsTypeII.eight_dvd_card`); here they are the Weil `S`, `T` and the central
charge of the braiding of `n` semions. Not done here: the identification of the discriminant module
of `A(0)` in `LatticeTheta` (`latticeModule`) with `semions ι`, through which the `S`-law of the
theta vector of `A(0)` would read as the inversion law of `θ₂(2τ)`, `θ₃(2τ)` via
`weilS_wordWeight`.
-/

namespace TauTrack.Braiding

open TauCeti FiniteQuadraticModule Complex
open scoped UpperHalfPlane

/-! ## Poisson summation over a subgroup -/

section Poisson

variable {A : FiniteQuadraticModule} [Fintype A] {H : AddSubgroup A} [Fintype H]

/-- **Poisson summation over a subgroup**: `Σ_{h ∈ H} (S g)(h) = |A|^{−1/2} |H| Σ_{y ∈ H^⊥} g(y)`.
No isotropy is needed. -/
theorem sum_weilS_subgroup [Fintype (A.toFiniteBilinearModule.orthogonalComplement H)]
    (g : A → ℂ) :
    ∑ h : H, A.weilS g h = (√(Nat.card A) : ℂ)⁻¹ * Fintype.card H *
      ∑ y : A.toFiniteBilinearModule.orthogonalComplement H, g y := by
  classical
  simp only [weilS_apply, finsum_eq_sum_of_fintype]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  congr 1
  have hterm (y : A) : ∑ h : H, expCircle (-A.toFiniteBilinearModule.pairing h y) * g y =
      if y ∈ A.toFiniteBilinearModule.orthogonalComplement H then Fintype.card H * g y
      else 0 := by
    rw [← Finset.sum_mul]
    split_ifs with hy
    · rw [sum_expCircle_pairing_of_mem hy]
    · rw [sum_expCircle_pairing_of_not_mem hy, zero_mul]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_subtype _ (fun y ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    fun y ↦ (Fintype.card H : ℂ) * g y

end Poisson

/-! ## `n` semions and weight functions -/

section Semions

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **`n` semions**: TauCeti's coordinate module `(ℤ/2)^ι` with `q(a) = wt(a)/4`, the discriminant
module of `A(0) = √2 ℤ^ι` (`ConstructionA.discriminantQuadraticIsometry`). -/
noncomputable abbrev semions : FiniteQuadraticModule :=
  (FiniteQuadraticModule.zmodStandard 2 even_two).coordinatePower ι

variable {ι}

/-- The weight function `a ↦ X^{n − wt a} Y^{wt a}`, as a product over the coordinates. -/
def wordWeight (X Y : ℂ) (a : ι → ZMod 2) : ℂ := ∏ i, if a i = 0 then X else Y

omit [DecidableEq ι] in
theorem wordWeight_eq (X Y : ℂ) (a : ι → ZMod 2) :
    wordWeight X Y a = X ^ (Fintype.card ι - hammingNorm a) * Y ^ hammingNorm a := by
  rw [wordWeight, TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm]

/-- The pairing character of one semion: `e(−ab/2) = (−1)^{ab}`. -/
theorem expCircle_neg_toRatAddCircle_two (t : ZMod 2) :
    expCircle (-(ZMod.toRatAddCircle 2 t)) = if t = 0 then 1 else -1 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, neg_zero, AddChar.map_zero_eq_one]
    simp
  · have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have h10 : (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1 := by simp
    rw [key t ht, h10, ZMod.toRatAddCircle_one, AddChar.map_neg_eq_inv, expCircle_coe]
    have : 2 * ↑Real.pi * I * (((1 / (2 : ℕ) : ℚ)) : ℂ) = ↑Real.pi * I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
    norm_num

theorem natCard_semions : Nat.card (semions ι) = 2 ^ Fintype.card ι := by
  simp [Nat.card_eq_fintype_card]

/-- **The Weil `S` of `n` semions acts on weight functions by the MacWilliams substitution**:
`S (X^{n−wt} Y^{wt}) = 2^{−n/2} (X + Y)^{n−wt} (X − Y)^{wt}`. -/
theorem weilS_wordWeight (X Y : ℂ) :
    (semions ι).weilS (wordWeight X Y) =
      (√(2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ • wordWeight (X + Y) (X - Y) := by
  funext a
  rw [weilS_apply, finsum_eq_sum_of_fintype, natCard_semions, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hchar (b : ι → ZMod 2) :
      expCircle (-(semions ι).toFiniteBilinearModule.pairing a b) =
        ∏ i, if a i * b i = 0 then (1 : ℂ) else -1 := by
    rw [FiniteQuadraticModule.coordinatePower_pairing, ← Finset.sum_neg_distrib,
      AddChar.map_sum_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change expCircle (-(ZMod.toRatAddCircle 2 (a i * b i))) = _
    rw [expCircle_neg_toRatAddCircle_two]
  simp_rw [hchar, wordWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (t : ZMod 2) ↦
    (if a i * t = 0 then (1 : ℂ) else -1) * if t = 0 then X else Y)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  generalize a i = u
  by_cases hu : u = 0
  · subst hu
    simp
  · have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    rw [key u hu]
    simp [sub_eq_add_neg]

/-- **MacWilliams from Poisson**: for any binary code `C ≤ (ℤ/2)^ι`,
`Σ_{c ∈ C} (X + Y)^{n − wt c} (X − Y)^{wt c} = |C| Σ_{y ∈ C^⊥} X^{n − wt y} Y^{wt y}`. -/
theorem sum_wordWeight_add_sub (C : AddSubgroup (semions ι)) [Fintype C]
    [Fintype ((semions ι).toFiniteBilinearModule.orthogonalComplement C)] (X Y : ℂ) :
    ∑ c : C, wordWeight (ι := ι) (X + Y) (X - Y) (c : semions ι) = Fintype.card C *
      ∑ y : (semions ι).toFiniteBilinearModule.orthogonalComplement C,
        wordWeight (ι := ι) X Y (y : semions ι) := by
  have h := sum_weilS_subgroup (A := semions ι) (H := C) (wordWeight X Y)
  rw [weilS_wordWeight, natCard_semions] at h
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
  have h0 : (√(2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ ≠ 0 := by
    simp
  rw [mul_assoc] at h
  exact mul_left_cancel₀ h0 h

omit [DecidableEq ι] in
/-- **The Weil `T` of `n` semions multiplies `Y` by `i`**:
`T (X^{n−wt} Y^{wt}) = X^{n−wt} (iY)^{wt}`,
since `e(q(a)) = e(wt a / 4) = i^{wt a}`. -/
theorem weilT_wordWeight (X Y : ℂ) :
    (semions ι).weilT (wordWeight X Y) = wordWeight X (I * Y) := by
  funext a
  rw [weilT_apply, coordinatePower_zmodStandard_two_quadratic, expCircle_coe, wordWeight_eq,
    wordWeight_eq, mul_pow, mul_left_comm]
  congr 1
  have : 2 * ↑Real.pi * I * ((((hammingNorm a : ℚ) / 4 : ℚ)) : ℂ) =
      (hammingNorm a : ℕ) * (↑Real.pi / 2 * I) := by push_cast; ring
  rw [this, Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]

omit [DecidableEq ι] in
/-- Weight functions are homogeneous of degree `n`. -/
theorem wordWeight_mul (t X Y : ℂ) (a : ι → ZMod 2) :
    wordWeight (t * X) (t * Y) a = t ^ Fintype.card ι * wordWeight X Y a := by
  simp only [wordWeight, ← mul_ite]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

omit [DecidableEq ι] in
theorem wordWeight_one_one (a : ι → ZMod 2) : wordWeight 1 1 a = 1 := by
  simp [wordWeight]

omit [DecidableEq ι] in
theorem wordWeight_zero_right (X : ℂ) (a : ι → ZMod 2) :
    wordWeight X 0 a = if a = 0 then X ^ Fintype.card ι else 0 := by
  rw [wordWeight_eq]
  split_ifs with ha
  · rw [ha, hammingNorm_zero]
    simp
  · rw [zero_pow fun h ↦ ha (hammingNorm_eq_zero.mp h), mul_zero]

/-- `|C| |C^⊥| = 2^n`, read off MacWilliams at `X = Y = 1`. -/
theorem card_mul_card_orthogonalComplement_semions (C : AddSubgroup (semions ι)) [Fintype C]
    [Fintype ((semions ι).toFiniteBilinearModule.orthogonalComplement C)] :
    (Fintype.card C : ℂ) *
        Fintype.card ((semions ι).toFiniteBilinearModule.orthogonalComplement C) =
      2 ^ Fintype.card ι := by
  classical
  have h := sum_wordWeight_add_sub C 1 1
  simp only [wordWeight_one_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [← h, show (1 : ℂ) + 1 = 2 by norm_num, sub_self]
  simp only [wordWeight_zero_right]
  have hc (c : C) : ((c : semions ι) = 0) ↔ c = 0 := ZeroMemClass.coe_eq_zero
  simp_rw [hc]
  simp

/-- **Gleason's first invariance**: the weight enumerator of a self-dual binary code is invariant
under `(X, Y) ↦ ((X + Y)/√2, (X − Y)/√2)`, the Weil `S` of `n` semions. -/
theorem sum_wordWeight_gleasonS (C : AddSubgroup (semions ι)) [Fintype C]
    (hC : ∀ y, y ∈ (semions ι).toFiniteBilinearModule.orthogonalComplement C ↔ y ∈ C)
    (X Y : ℂ) :
    ∑ c : C, wordWeight (ι := ι) ((√2 : ℂ)⁻¹ * (X + Y)) ((√2 : ℂ)⁻¹ * (X - Y)) (c : semions ι) =
      ∑ c : C, wordWeight (ι := ι) X Y (c : semions ι) := by
  classical
  have : Fintype ((semions ι).toFiniteBilinearModule.orthogonalComplement C) :=
    Fintype.ofFinite _
  let e : (semions ι).toFiniteBilinearModule.orthogonalComplement C ≃ C :=
    Equiv.subtypeEquivRight hC
  have hsum : ∑ y : (semions ι).toFiniteBilinearModule.orthogonalComplement C,
      wordWeight (ι := ι) X Y (y : semions ι) = ∑ c : C, wordWeight (ι := ι) X Y (c : semions ι) :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hcard := card_mul_card_orthogonalComplement_semions C
  rw [Fintype.card_congr e] at hcard
  simp_rw [wordWeight_mul]
  rw [← Finset.mul_sum, sum_wordWeight_add_sub, hsum, ← mul_assoc]
  convert one_mul _
  rw [inv_pow, inv_mul_eq_one₀ (by simp), ← Complex.ofReal_pow, ← Complex.ofReal_natCast]
  have hR : (Fintype.card C : ℝ) ^ 2 = 2 ^ Fintype.card ι := by
    rw [← sq] at hcard
    exact_mod_cast hcard
  have h2 : (√2 ^ Fintype.card ι) ^ 2 = (2 : ℝ) ^ Fintype.card ι := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [(sq_eq_sq₀ (by positivity) (by positivity)).mp (h2.trans hR.symm)]

omit [DecidableEq ι] in
/-- **Gleason's second invariance**: the weight enumerator of a doubly even binary code is
invariant under `Y ↦ iY`, the Weil `T` of `n` semions. -/
theorem sum_wordWeight_gleasonT (C : AddSubgroup (ι → ZMod 2)) [Fintype C]
    (hC : ∀ c ∈ C, 4 ∣ hammingNorm c) (X Y : ℂ) :
    ∑ c : C, wordWeight X (I * Y) (c : ι → ZMod 2) = ∑ c : C, wordWeight X Y (c : ι → ZMod 2) := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨k, hk⟩ := hC c c.2
  rw [wordWeight_eq, wordWeight_eq, mul_pow, hk, pow_mul, Complex.I_pow_four, one_pow, one_mul]

omit [DecidableEq ι] in
/-- **The central charge of `n` semions is `n`**: the Gauss-sum invariant of `(ℤ/2)^ι` with
`q = wt/4` is `n mod 8` (Tau Ceti's `gaussSign_pi` and `gaussSign_zmodStandard_two`). -/
theorem gaussSign_semions : (semions ι).gaussSign = Fintype.card ι := by
  have h : (semions ι).gaussSign =
      (FiniteQuadraticModule.pi fun _ : ι ↦ zmodStandard 2 even_two).gaussSign := rfl
  rw [h, gaussSign_pi _ fun _ ↦ isNondegenerate_zmodStandard 2 even_two]
  simp

omit [DecidableEq ι] in
/-- **A Type II code has length divisible by `8`, as a central charge**: a doubly even self-dual
code is a Lagrangian of `n` semions, a metabolic module has Gauss-sum invariant `0` (Tau Ceti's
`gaussSign_eq_zero_of_isMetabolic`), and the invariant of `n` semions is `n mod 8`. -/
theorem eight_dvd_card_of_lagrangian (C : AddSubgroup (semions ι))
    (hE : ∀ c ∈ C, 4 ∣ hammingNorm (ι := ι) (β := fun _ ↦ ZMod 2) c)
    (hD : ∀ y, y ∈ (semions ι).toFiniteBilinearModule.orthogonalComplement C ↔ y ∈ C) :
    8 ∣ Fintype.card ι := by
  have hL : (semions ι).IsLagrangian C :=
    ⟨(isIsotropic_coordinatePower_zmodStandard_two_iff C).mpr hE,
      AddSubgroup.ext fun y ↦ (hD y).symm⟩
  have h := gaussSign_eq_zero_of_isMetabolic ⟨C, hL⟩
  rw [gaussSign_semions] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

end Semions

/-! ## The theta side: coset values of `A(0) = 2ℤ^ι` -/

section CosetValues

open TauCeti.IntegralLattice ZLattice TauTrack.Hub.CodeTheta Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : AddSubgroup (ι → ZMod 2))
  (hC : AddSubgroup.toZModSubmodule 2 C ≤ (AddSubgroup.toZModSubmodule 2 C).euclideanDual)

omit [Fintype ι] [DecidableEq ι] in
theorem intCast_sub_codeLift_mem {c : ι → ZMod 2} (x : ι → ℤ)
    (hx : (fun i ↦ (x i : ZMod 2)) = c) :
    (fun i ↦ (x i : ℚ)) - codeLift 2 c ∈
      ConstructionA.lattice 2 (⊥ : AddSubgroup (ι → ZMod 2)) := by
  have : (fun i ↦ (x i : ℚ)) - codeLift 2 c = fun i ↦ ((x i - (c i).val : ℤ) : ℚ) := by
    ext i
    simp [codeLift]
  rw [this, ConstructionA.intCast_mem_lattice, AddSubgroup.mem_bot]
  ext i
  subst hx
  simp

/-- The coset `c̃ + A(0)`, parametrised by the integer vectors reducing to `c` mod `2`. -/
noncomputable def cosetEquiv (c : ι → ZMod 2) :
    {x : ι → ℤ // (fun i ↦ (x i : ZMod 2)) = c} ≃ codeZero 2 C hC :=
  Equiv.ofBijective
    (fun x ↦ ⟨_, realModelMap_mem_realModelSub (intCast_sub_codeLift_mem x.1 x.2)⟩) <| by
    constructor
    · intro x y h
      have := (ConstructionA.integralLattice 2 C hC).realModelMap_injective
        (ConstructionA.isPosDef_integralLattice 2 C hC) (congrArg Subtype.val h)
      rw [sub_left_inj] at this
      exact Subtype.ext (funext fun i ↦ by exact_mod_cast congrFun this i)
    · rintro ⟨v, hv⟩
      obtain ⟨y, hy, rfl⟩ := mem_realModelSub_iff.mp hv
      obtain ⟨w, hw, rfl⟩ := (ConstructionA.mem_lattice 2).mp hy
      refine ⟨⟨fun i ↦ w i + (c i).val, ?_⟩, Subtype.ext ?_⟩
      · rw [AddSubgroup.mem_bot] at hw
        ext i
        have := congrFun hw i
        simp only [Pi.zero_apply] at this
        simp [this]
      · show (ConstructionA.integralLattice 2 C hC).realModelMap _ _ =
          (ConstructionA.integralLattice 2 C hC).realModelMap _ _
        congr 1
        ext i
        simp [codeLift]

omit [DecidableEq ι] in
theorem codeVec_add_cosetEquiv (c : ι → ZMod 2)
    (x : {x : ι → ℤ // (fun i ↦ (x i : ZMod 2)) = c}) :
    codeVec 2 C hC c + (cosetEquiv C hC c x : CodeSpace 2 C hC) =
      (ConstructionA.integralLattice 2 C hC).realModelMap
        (ConstructionA.isPosDef_integralLattice 2 C hC) (fun i ↦ (x.1 i : ℚ)) := by
  show _ + (ConstructionA.integralLattice 2 C hC).realModelMap _ _ = _
  rw [← map_add, add_sub_cancel]

/-- **The coset values of `A(0) = 2ℤ^ι`**: `θ_{c̃ + A(0)} = Π_i θ_{c_i}`, with `θ_0 = θ₃(2τ)`,
`θ_1 = θ₂(2τ)` (`Hub.cosetTheta`), from `Hub.tsum_code_factor` on the one-word code `{c}`. -/
theorem thetaCoset_codeZero (c : ι → ZMod 2) (τ : ℍ) :
    thetaCoset (codeZero 2 C hC) (codeVec 2 C hC c) τ = ∏ i, cosetTheta (c i) τ := by
  rw [thetaCoset, ← (cosetEquiv C hC c).tsum_eq]
  have hterm (x : {x : ι → ℤ // (fun i ↦ (x i : ZMod 2)) = c}) :
      cexp (π * I * ((‖codeVec 2 C hC c + (cosetEquiv C hC c x : CodeSpace 2 C hC)‖ ^ 2 : ℝ) : ℂ)
        * τ) = ∏ i, cexp (π * I * (((x.1 i : ℤ) : ℂ) ^ 2 / 2) * τ) := by
    rw [codeVec_add_cosetEquiv, ← Complex.exp_sum]
    congr 1
    rw [← real_inner_self_eq_norm_sq, inner_realModelMap]
    have h1 : (ConstructionA.integralLattice 2 C hC).form (fun i ↦ (x.1 i : ℚ))
        (fun i ↦ (x.1 i : ℚ)) = ((∑ i, x.1 i ^ 2 : ℤ) : ℚ) / 2 := by
      rw [← IntegralLattice.norm_apply]
      exact_mod_cast ConstructionA.integralLattice_norm_intCast 2 C hC x.1
    rw [h1]
    push_cast
    simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm]
  refine (tsum_subtype {x : ι → ℤ | (fun i ↦ (x i : ZMod 2)) = c}
    (fun x : ι → ℤ ↦ ∏ i, cexp (π * I * (((x i : ℤ) : ℂ) ^ 2 / 2) * τ))).trans ?_
  have hind (x : ι → ℤ) : Set.indicator {x : ι → ℤ | (fun i ↦ (x i : ZMod 2)) = c}
      (fun x ↦ ∏ i, cexp (π * I * (((x i : ℤ) : ℂ) ^ 2 / 2) * τ)) x =
      if (fun i ↦ ((x i : ℤ) : ZMod 2)) ∈ ({c} : Finset (ι → ZMod 2)) then
        ∏ i, cexp (π * I * (((x i : ℤ) : ℂ) ^ 2 / 2) * τ) else 0 := by
    rw [Set.indicator_apply]
    exact if_congr (by rw [Finset.mem_singleton]; rfl) rfl rfl
  simp_rw [hind]
  rw [tsum_code_factor (fun p : ℤ ↦ (p : ZMod 2)) {c}
    (fun _ p ↦ cexp (π * I * ((p : ℂ) ^ 2 / 2) * τ)) fun _ ↦ summable_norm_halfTerm τ,
    Finset.sum_singleton]
  rfl

/-- The coset values are the semion weight function at `(θ₃(2τ), θ₂(2τ))`:
`θ_{c̃ + A(0)} = θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}`. -/
theorem thetaCoset_codeZero_eq_wordWeight (c : ι → ZMod 2) (τ : ℍ) :
    thetaCoset (codeZero 2 C hC) (codeVec 2 C hC c) τ =
      wordWeight (cosetTheta 0 τ) (cosetTheta 1 τ) c := by
  rw [thetaCoset_codeZero, wordWeight]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [h]
  · have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    rw [key _ h]

/-- **Condensing the theta vector of `A(0)` along a doubly even code gives its weight
enumerator**: `Θ_{A(C)} = Σ_{c ∈ C} θ_{c̃ + A(0)} = Σ_{c ∈ C} θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}`, by
the glue route (`thetaSeries_codeLattice`) and the coset values. -/
theorem thetaSeries_codeLattice_eq_wordWeight
    (hE : (ConstructionA.integralLattice 2 C hC).IsEven) (S : Finset (ι → ZMod 2))
    (hS : ∀ c, c ∈ S ↔ c ∈ C) (τ : ℍ) :
    thetaSeries (codeLattice 2 C hC) τ =
      ∑ c ∈ S, wordWeight (cosetTheta 0 τ) (cosetTheta 1 τ) c := by
  rw [thetaSeries_codeLattice 2 C hC hE S hS]
  exact Finset.sum_congr rfl fun c _ ↦ thetaCoset_codeZero_eq_wordWeight C hC c τ

end CosetValues

end TauTrack.Braiding
