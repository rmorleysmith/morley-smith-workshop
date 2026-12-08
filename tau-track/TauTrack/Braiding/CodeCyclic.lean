import TauTrack.Braiding.CodeMacWilliams
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Even
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement

/-!
# Codes over `ℤ/m`: complete weight functions and the Weil representation of `(ℤ/m)ⁿ` (S76)

Owner's choice after the binary join ("Codes over ℤ/m", 6 Dec 2026). For even `m`, TauCeti's
standard alphabet `zmodStandard m` is `ℤ/m` with `q(x) = x²/2m` and `b(x, y) = xy/m`, the
discriminant module of the rank-one lattice `√m ℤ`. Its coordinate power `cyclicPower m ι` is the
module of `A(0) = √m ℤ^ι`, and `n` semions are the case `m = 2` (`cyclicPower_two`, by `rfl`).

**Coding side.**
* The *complete weight function* `cwe_X(a) = Π_i X(a_i)` of `X : ℤ/m → ℂ` (`completeWeight`). The
  binary weight function is the case `X = (A, B, B, …)` (`wordWeight_eq_completeWeight`, `rfl`).
* `weilS_completeWeight`: the Weil `S` of `(ℤ/m)^ι` acts by the Fourier transform of the letter
  function, `X̂(s) = Σ_t e(−st/m) X(t)`: `S cwe_X = m^{−n/2} cwe_{X̂}`.
* `weilT_completeWeight`: `T cwe_X = cwe_{e(q)X}`, with `e(q(t)) = e(t²/2m)`.
* `sum_completeWeight_fourier`: **MacWilliams for complete weight enumerators**,
  `Σ_{c ∈ C} cwe_{X̂}(c) = |C| Σ_{y ∈ C^⊥} cwe_X(y)`, from Poisson over a subgroup.
* `sum_completeWeight_gleasonS`, `sum_completeWeight_gleasonT`: Gleason's two invariances for a
  self-dual code with `q = 0` on it.
* `gaussSign_cyclicPower`: the central charge of `(ℤ/m)^ι` is `n` for every even `m` (Milgram for
  `A(0)` through TauCeti's reduction isometry), so `8 ∣ n` for a Type II code
  (`eight_dvd_card_of_lagrangian_cyclic`).

**Theta side.**
* `cyclicTheta m a τ = Σ_{p ≡ a (m)} e^{πiτp²/m}`, the coset theta sums of `√m ℤ`; at `m = 2` these
  are `θ₃(2τ)`, `θ₂(2τ)` (`cyclicTheta_two`).
* `thetaVec_cyclicIsometry`: the theta vector of `A(0) = √m ℤ^ι` is the complete weight function
  at `θ_{m,•}(τ)` on every class.
* `completeWeight_cyclicTheta_S_smul`, `completeWeight_cyclicTheta_one_vadd`: its `S`-law is the
  `ℤ/m` Fourier transform of the theta functions, and its `T`-law multiplies `θ_{m,a}` by
  `e(a²/2m)`. At `n = 2`: `θ_a(−1/τ)θ_b(−1/τ) = (−iτ/m) θ̂_a(τ) θ̂_b(τ)` (`cyclicTheta_S_smul_mul`).
* `thetaSeries_codeLattice_S_smul_cyclic`, `thetaSeries_codeLattice_one_vadd_cyclic`: for a
  self-dual code over `ℤ/m` with `A(C)` even and `n = 2k`, `Θ_{A(C)}(−1/τ) = (−i)^k τ^k Θ_{A(C)}(τ)`
  and `Θ_{A(C)}(τ + 1) = Θ_{A(C)}(τ)`, from MacWilliams and Gleason.

**Witness.** Klemm's codes `K_ι ⊂ (ℤ/4)^ι` (words with all coordinates of one parity and sum `0`):
self-dual for `4 ∣ n` (`mem_orthogonalComplement_klemm`), so `A₄(K_ι)` is unimodular
(`isUnimodular_klemm`), and even for `8 ∣ n` (`isEven_klemm`); hence
`Θ_{A₄(K_ι)}(−1/τ) = τ^{n/2} Θ_{A₄(K_ι)}(τ)` (`thetaSeries_klemm_S_smul`). Classically
`A₄(K_n) = D_n⁺`, so `E₈` at `n = 8` and `D₁₆⁺` at `n = 16` (not formalised here).

Classical: MacWilliams' identity for complete weight enumerators (MacWilliams–Sloane, Ch. 5,
`[memory]`); Type II codes over `ℤ/4` and the codes `K_n` (Klemm 1989; Conway–Sloane 1993,
`[memory]`); the theta series of `A_m(C)` as the complete weight enumerator at the coset theta
functions, modular when the code is Type II (Bannai–Dougherty–Harada–Oura 1999, `[memory]`).
TauCeti has the Hamming MacWilliams identity over `ℤ/m` and the evenness/unimodularity criteria for
Construction A; the complete weight enumerator and the Weil-representation route are ours.
-/

namespace TauTrack.Braiding

open TauTrack.Braiding.WeilOwn
open TauCeti FiniteQuadraticModule Complex
open scoped UpperHalfPlane

/-! ## The alphabet `ℤ/m` and complete weight functions -/

section Alphabet

variable (m : ℕ) [NeZero m] (hm : Even m) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **`(ℤ/m)^ι` with `q(a) = Σ a_i²/2m`**, for even `m`: TauCeti's coordinate power of
`zmodStandard m`, the discriminant module of `A(0) = √m ℤ^ι`. -/
noncomputable abbrev cyclicPower : FiniteQuadraticModule :=
  (FiniteQuadraticModule.zmodStandard m hm).coordinatePower ι

omit [DecidableEq ι] in
/-- `n` semions are `(ℤ/2)^ι`. -/
theorem cyclicPower_two : cyclicPower 2 even_two ι = semions ι := rfl

variable {m ι}

/-- **The complete weight function** `a ↦ Π_i X(a_i)` of a letter function `X : ℤ/m → ℂ`. -/
def completeWeight (X : ZMod m → ℂ) (a : ι → ZMod m) : ℂ := ∏ i, X (a i)

omit [DecidableEq ι] in
/-- The binary weight function is the complete weight function of `(A, B)`. -/
theorem wordWeight_eq_completeWeight (X Y : ℂ) :
    wordWeight (ι := ι) X Y = completeWeight (fun t : ZMod 2 ↦ if t = 0 then X else Y) := rfl

/-- **The Fourier transform on `ℤ/m`**: `X̂(s) = Σ_t e(−st/m) X(t)`. -/
noncomputable def zmodFourier (X : ZMod m → ℂ) (s : ZMod m) : ℂ :=
  ∑ t, expCircle (-(ZMod.toRatAddCircle m (s * t))) * X t

theorem natCard_cyclicPower : Nat.card (cyclicPower m hm ι) = m ^ Fintype.card ι := by
  simp [Nat.card_eq_fintype_card]

/-- **The Weil `S` of `(ℤ/m)^ι` is the Fourier transform letter by letter**:
`S cwe_X = m^{−n/2} cwe_{X̂}`. -/
theorem weilS_completeWeight (X : ZMod m → ℂ) :
    weilS (cyclicPower m hm ι) (completeWeight X) =
      (√(m ^ Fintype.card ι : ℕ) : ℂ)⁻¹ • completeWeight (zmodFourier X) := by
  funext a
  rw [weilS_apply, finsum_eq_sum_of_fintype, natCard_cyclicPower, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hchar (b : ι → ZMod m) :
      expCircle (-(cyclicPower m hm ι).toFiniteBilinearModule.pairing a b) =
        ∏ i, expCircle (-(ZMod.toRatAddCircle m (a i * b i))) := by
    rw [FiniteQuadraticModule.coordinatePower_pairing, ← Finset.sum_neg_distrib,
      AddChar.map_sum_eq_prod]
    rfl
  simp_rw [hchar, completeWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (t : ZMod m) ↦
    expCircle (-(ZMod.toRatAddCircle m (a i * t))) * X t)]
  rfl

omit [DecidableEq ι] in
/-- **The Weil `T` of `(ℤ/m)^ι` multiplies each letter by its twist**: `T cwe_X = cwe_{e(q)X}`. -/
theorem weilT_completeWeight (X : ZMod m → ℂ) :
    weilT (cyclicPower m hm ι) (completeWeight X) =
      completeWeight (fun t ↦ expCircle (zmodStandardMap m hm t) * X t) := by
  funext a
  rw [weilT_apply, FiniteQuadraticModule.coordinatePower_quadratic, AddChar.map_sum_eq_prod,
    completeWeight, completeWeight, ← Finset.prod_mul_distrib]

/-- **MacWilliams for complete weight enumerators, from Poisson**: for any code `C ≤ (ℤ/m)^ι`,
`Σ_{c ∈ C} cwe_{X̂}(c) = |C| Σ_{y ∈ C^⊥} cwe_X(y)`. -/
theorem sum_completeWeight_fourier (C : AddSubgroup (cyclicPower m hm ι)) [Fintype C]
    [Fintype ((cyclicPower m hm ι).toFiniteBilinearModule.orthogonalComplement C)]
    (X : ZMod m → ℂ) :
    ∑ c : C, completeWeight (ι := ι) (zmodFourier X) (c : cyclicPower m hm ι) = Fintype.card C *
      ∑ y : (cyclicPower m hm ι).toFiniteBilinearModule.orthogonalComplement C,
        completeWeight (ι := ι) X (y : cyclicPower m hm ι) := by
  have h := sum_weilS_subgroup (A := cyclicPower m hm ι) (H := C) (completeWeight X)
  rw [weilS_completeWeight, natCard_cyclicPower] at h
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
  have h0 : (√(m ^ Fintype.card ι : ℕ) : ℂ)⁻¹ ≠ 0 := by
    simp [NeZero.ne m]
  rw [mul_assoc] at h
  exact mul_left_cancel₀ h0 h

omit [NeZero m] [DecidableEq ι] in
/-- Complete weight functions are homogeneous of degree `n`. -/
theorem completeWeight_smul (t : ℂ) (X : ZMod m → ℂ) (a : ι → ZMod m) :
    completeWeight (fun s ↦ t * X s) a = t ^ Fintype.card ι * completeWeight X a := by
  rw [completeWeight, completeWeight, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

/-- `|C| |C^⊥| = mⁿ` (TauCeti's `IsNondegenerate.card_mul_card_orthogonalComplement`). -/
theorem card_mul_card_orthogonalComplement_cyclic (C : AddSubgroup (cyclicPower m hm ι)) :
    Nat.card C * Nat.card ((cyclicPower m hm ι).toFiniteBilinearModule.orthogonalComplement C) =
      m ^ Fintype.card ι := by
  rw [FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement _
    (FiniteBilinearModule.IsNondegenerate.coordinatePower
      (FiniteBilinearModule.isNondegenerate_zmodStandard m) ι) C]
  exact natCard_cyclicPower hm

/-- **Gleason's first invariance over `ℤ/m`**: the complete weight enumerator of a self-dual
code is invariant under `X ↦ m^{−1/2} X̂`, the Weil `S`. -/
theorem sum_completeWeight_gleasonS (C : AddSubgroup (cyclicPower m hm ι)) [Fintype C]
    (hC : ∀ y, y ∈ (cyclicPower m hm ι).toFiniteBilinearModule.orthogonalComplement C ↔ y ∈ C)
    (X : ZMod m → ℂ) :
    ∑ c : C, completeWeight (ι := ι) (fun s ↦ (√m : ℂ)⁻¹ * zmodFourier X s)
        (c : cyclicPower m hm ι) =
      ∑ c : C, completeWeight (ι := ι) X (c : cyclicPower m hm ι) := by
  classical
  have : Fintype ((cyclicPower m hm ι).toFiniteBilinearModule.orthogonalComplement C) :=
    Fintype.ofFinite _
  let e : (cyclicPower m hm ι).toFiniteBilinearModule.orthogonalComplement C ≃ C :=
    Equiv.subtypeEquivRight hC
  have hsum : ∑ y : (cyclicPower m hm ι).toFiniteBilinearModule.orthogonalComplement C,
      completeWeight (ι := ι) X (y : cyclicPower m hm ι) =
        ∑ c : C, completeWeight (ι := ι) X (c : cyclicPower m hm ι) :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hcard := card_mul_card_orthogonalComplement_cyclic hm C
  rw [Nat.card_congr e, Nat.card_eq_fintype_card] at hcard
  simp_rw [completeWeight_smul]
  rw [← Finset.mul_sum, sum_completeWeight_fourier, hsum, ← mul_assoc]
  convert one_mul _
  rw [inv_pow, inv_mul_eq_one₀ (by simp [NeZero.ne m]), ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast]
  have hR : (Fintype.card C : ℝ) ^ 2 = (m : ℝ) ^ Fintype.card ι := by
    rw [← sq] at hcard
    exact_mod_cast hcard
  have h2 : (√(m : ℝ) ^ Fintype.card ι) ^ 2 = (m : ℝ) ^ Fintype.card ι := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  rw [(sq_eq_sq₀ (by positivity) (by positivity)).mp (h2.trans hR.symm)]

omit [DecidableEq ι] in
/-- **Gleason's second invariance over `ℤ/m`**: if `q = 0` on `C`, the complete weight
enumerator is invariant under `X(t) ↦ e(t²/2m) X(t)`, the Weil `T`. -/
theorem sum_completeWeight_gleasonT (C : AddSubgroup (cyclicPower m hm ι)) [Fintype C]
    (hq : ∀ c ∈ C, (cyclicPower m hm ι).quadratic c = 0) (X : ZMod m → ℂ) :
    ∑ c : C, completeWeight (ι := ι) (fun t ↦ expCircle (zmodStandardMap m hm t) * X t)
        (c : cyclicPower m hm ι) =
      ∑ c : C, completeWeight (ι := ι) X (c : cyclicPower m hm ι) := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h := congrFun (weilT_completeWeight hm (ι := ι) X) c
  rw [weilT_apply, hq c c.2, AddChar.map_zero_eq_one, one_mul] at h
  exact h.symm

omit [NeZero m] [DecidableEq ι] in
theorem bot_le_euclideanDual_zmod :
    AddSubgroup.toZModSubmodule m (⊥ : AddSubgroup (ι → ZMod m)) ≤
      (AddSubgroup.toZModSubmodule m (⊥ : AddSubgroup (ι → ZMod m))).euclideanDual := by
  simp

omit [DecidableEq ι] in
theorem isPosDef_zeroLattice_zmod : (ConstructionA.zeroLattice m ι).IsPosDef :=
  ConstructionA.isPosDef_integralLattice m ⊥ bot_le_euclideanDual_zmod

omit [DecidableEq ι] in
/-- **The central charge of `(ℤ/m)^ι` is `n` for every even `m`**: TauCeti's reduction isometry
identifies it with the discriminant module of `A(0) = √m ℤ^ι`, positive definite of rank `n`,
and Milgram's theorem gives the signature. -/
theorem gaussSign_cyclicPower : (cyclicPower m hm ι).gaussSign = Fintype.card ι := by
  have hP := isPosDef_zeroLattice_zmod (m := m) (ι := ι)
  have : (ConstructionA.zeroLattice m ι).IsNondegenerate :=
    ⟨((ConstructionA.zeroLattice m ι).isPosDef_iff_isPosSemidef_and_nondegenerate.mp hP).2⟩
  rw [← (ConstructionA.discriminantQuadraticIsometry m ι hm).gaussSign_eq,
    IntegralLattice.gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg]
  have hs := hP.signature_eq
  simp only [IntegralLattice.signature, Prod.mk.injEq] at hs
  rw [hs.1, hs.2.2, IntegralLattice.finrank_carrier, Module.finrank_fintype_fun_eq_card]
  simp

omit [DecidableEq ι] in
/-- **A Type II code over `ℤ/m` has length divisible by `8`, as a central charge**: a self-dual
code with `q = 0` on it is a Lagrangian of `(ℤ/m)^ι`, whose Gauss-sum invariant is then `0`
(TauCeti's `gaussSign_eq_zero_of_isMetabolic`) and also `n mod 8`. -/
theorem eight_dvd_card_of_lagrangian_cyclic (C : AddSubgroup (cyclicPower m hm ι))
    (hq : ∀ c ∈ C, (cyclicPower m hm ι).quadratic c = 0)
    (hD : ∀ y, y ∈ (cyclicPower m hm ι).toFiniteBilinearModule.orthogonalComplement C ↔ y ∈ C) :
    8 ∣ Fintype.card ι := by
  have hL : (cyclicPower m hm ι).IsLagrangian C :=
    ⟨hq, AddSubgroup.ext fun y ↦ (hD y).symm⟩
  have h := gaussSign_eq_zero_of_isMetabolic ⟨C, hL⟩
  rw [gaussSign_cyclicPower] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

end Alphabet

/-! ## The theta side: coset values of `A(0) = √m ℤ^ι` -/

section CosetValues

open TauCeti.IntegralLattice ZLattice TauTrack.Hub.CodeTheta Real

/-- **The coset theta sums of `√m ℤ`**: `θ_{m,a}(τ) = Σ_{p ≡ a (m)} e^{πiτp²/m}`. -/
noncomputable def cyclicTheta (m : ℕ) (a : ZMod m) (τ : ℂ) : ℂ :=
  ∑' p : ℤ, if (p : ZMod m) = a then cexp (π * I * ((p : ℂ) ^ 2 / m) * τ) else 0

/-- At `m = 2` these are the binary coset sums `θ₃(2τ)`, `θ₂(2τ)` (`Hub.cosetTheta`). -/
theorem cyclicTheta_two (a : ZMod 2) (τ : ℂ) : cyclicTheta 2 a τ = cosetTheta a τ := by
  simp [cyclicTheta, cosetTheta]

variable {m : ℕ} [NeZero m]

theorem summable_norm_cyclicTerm (τ : ℍ) :
    Summable fun p : ℤ ↦ ‖cexp (π * I * ((p : ℂ) ^ 2 / m) * τ)‖ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h := (summable_jacobiTheta₂_term_iff 0 ((τ : ℂ) / m)).2 (by
    rw [Complex.div_natCast_im]; exact div_pos τ.2 hm0)
  refine (summable_norm_iff.2 h).congr fun p ↦ ?_
  rw [jacobiTheta₂_term]
  congr 2
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : AddSubgroup (ι → ZMod m))
  (hC : AddSubgroup.toZModSubmodule m C ≤ (AddSubgroup.toZModSubmodule m C).euclideanDual)

omit [Fintype ι] [DecidableEq ι] in
theorem intCast_sub_codeLift_mem_zmod {c : ι → ZMod m} (x : ι → ℤ)
    (hx : (fun i ↦ (x i : ZMod m)) = c) :
    (fun i ↦ (x i : ℚ)) - codeLift m c ∈
      ConstructionA.lattice m (⊥ : AddSubgroup (ι → ZMod m)) := by
  have : (fun i ↦ (x i : ℚ)) - codeLift m c = fun i ↦ ((x i - (c i).val : ℤ) : ℚ) := by
    ext i
    simp [codeLift]
  rw [this, ConstructionA.intCast_mem_lattice, AddSubgroup.mem_bot]
  ext i
  subst hx
  simp

/-- The coset `c̃ + A(0)`, parametrised by the integer vectors reducing to `c` mod `m`. -/
noncomputable def cosetEquivZMod (c : ι → ZMod m) :
    {x : ι → ℤ // (fun i ↦ (x i : ZMod m)) = c} ≃ codeZero m C hC :=
  Equiv.ofBijective
    (fun x ↦ ⟨_, realModelMap_mem_realModelSub (intCast_sub_codeLift_mem_zmod x.1 x.2)⟩) <| by
    constructor
    · intro x y h
      have := (ConstructionA.integralLattice m C hC).realModelMap_injective
        (ConstructionA.isPosDef_integralLattice m C hC) (congrArg Subtype.val h)
      rw [sub_left_inj] at this
      exact Subtype.ext (funext fun i ↦ by exact_mod_cast congrFun this i)
    · rintro ⟨v, hv⟩
      obtain ⟨y, hy, rfl⟩ := mem_realModelSub_iff.mp hv
      obtain ⟨w, hw, rfl⟩ := (ConstructionA.mem_lattice m).mp hy
      refine ⟨⟨fun i ↦ w i + (c i).val, ?_⟩, Subtype.ext ?_⟩
      · rw [AddSubgroup.mem_bot] at hw
        ext i
        have := congrFun hw i
        simp only [Pi.zero_apply] at this
        simp [this]
      · show (ConstructionA.integralLattice m C hC).realModelMap _ _ =
          (ConstructionA.integralLattice m C hC).realModelMap _ _
        congr 1
        ext i
        simp [codeLift]

omit [DecidableEq ι] in
theorem codeVec_add_cosetEquivZMod (c : ι → ZMod m)
    (x : {x : ι → ℤ // (fun i ↦ (x i : ZMod m)) = c}) :
    codeVec m C hC c + (cosetEquivZMod C hC c x : CodeSpace m C hC) =
      (ConstructionA.integralLattice m C hC).realModelMap
        (ConstructionA.isPosDef_integralLattice m C hC) (fun i ↦ (x.1 i : ℚ)) := by
  show _ + (ConstructionA.integralLattice m C hC).realModelMap _ _ = _
  rw [← map_add, add_sub_cancel]

/-- **The coset values of `A(0) = √m ℤ^ι`**: `θ_{c̃ + A(0)} = Π_i θ_{m, c_i}`, from
`Hub.tsum_code_factor` on the one-word code `{c}`. -/
theorem thetaCoset_codeZero_zmod (c : ι → ZMod m) (τ : ℍ) :
    thetaCoset (codeZero m C hC) (codeVec m C hC c) τ =
      completeWeight (fun a ↦ cyclicTheta m a τ) c := by
  rw [thetaCoset, ← (cosetEquivZMod C hC c).tsum_eq]
  have hterm (x : {x : ι → ℤ // (fun i ↦ (x i : ZMod m)) = c}) :
      cexp (π * I * ((‖codeVec m C hC c + (cosetEquivZMod C hC c x : CodeSpace m C hC)‖ ^ 2 : ℝ) :
        ℂ) * τ) = ∏ i, cexp (π * I * (((x.1 i : ℤ) : ℂ) ^ 2 / m) * τ) := by
    rw [codeVec_add_cosetEquivZMod, ← Complex.exp_sum]
    congr 1
    rw [← real_inner_self_eq_norm_sq, inner_realModelMap]
    have h1 : (ConstructionA.integralLattice m C hC).form (fun i ↦ (x.1 i : ℚ))
        (fun i ↦ (x.1 i : ℚ)) = ((∑ i, x.1 i ^ 2 : ℤ) : ℚ) / m := by
      rw [← IntegralLattice.norm_apply]
      exact_mod_cast ConstructionA.integralLattice_norm_intCast m C hC x.1
    rw [h1]
    push_cast
    simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm]
  refine (tsum_subtype {x : ι → ℤ | (fun i ↦ (x i : ZMod m)) = c}
    (fun x : ι → ℤ ↦ ∏ i, cexp (π * I * (((x i : ℤ) : ℂ) ^ 2 / m) * τ))).trans ?_
  have hind (x : ι → ℤ) : Set.indicator {x : ι → ℤ | (fun i ↦ (x i : ZMod m)) = c}
      (fun x ↦ ∏ i, cexp (π * I * (((x i : ℤ) : ℂ) ^ 2 / m) * τ)) x =
      if (fun i ↦ ((x i : ℤ) : ZMod m)) ∈ ({c} : Finset (ι → ZMod m)) then
        ∏ i, cexp (π * I * (((x i : ℤ) : ℂ) ^ 2 / m) * τ) else 0 := by
    rw [Set.indicator_apply]
    exact if_congr (by rw [Finset.mem_singleton]; rfl) rfl rfl
  simp_rw [hind]
  rw [tsum_code_factor (fun p : ℤ ↦ (p : ZMod m)) {c}
    (fun _ p ↦ cexp (π * I * ((p : ℂ) ^ 2 / m) * τ)) fun _ ↦ summable_norm_cyclicTerm τ,
    Finset.sum_singleton]
  rfl

/-- **The theta series of `A_m(C)` is the complete weight enumerator at the coset theta sums**:
`Θ_{A(C)} = Σ_{c ∈ C} Π_i θ_{m, c_i}`, by the glue route (`thetaSeries_codeLattice`). -/
theorem thetaSeries_codeLattice_eq_completeWeight
    (hE : (ConstructionA.integralLattice m C hC).IsEven) (S : Finset (ι → ZMod m))
    (hS : ∀ c, c ∈ S ↔ c ∈ C) (τ : ℍ) :
    thetaSeries (codeLattice m C hC) τ =
      ∑ c ∈ S, completeWeight (fun a ↦ cyclicTheta m a τ) c := by
  rw [thetaSeries_codeLattice m C hC hE S hS]
  exact Finset.sum_congr rfl fun c _ ↦ thetaCoset_codeZero_zmod C hC c τ

end CosetValues

/-! ## The theta vector of `A(0) = √m ℤ^ι` is the complete weight function -/

section ThetaVector

open TauCeti.IntegralLattice ZLattice TauTrack.Hub.CodeTheta Real Module

variable (m : ℕ) [NeZero m] (hm : Even m) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- `A(0) = √m ℤ^ι` (TauCeti's `zeroLattice m ι`) in its real model space. -/
noncomputable abbrev cyclicZero :
    Submodule ℤ ((ConstructionA.zeroLattice m ι).RealModelSpace
      (isPosDef_zeroLattice_zmod (m := m) (ι := ι))) :=
  (ConstructionA.zeroLattice m ι).realModel isPosDef_zeroLattice_zmod

include hm in
omit [DecidableEq ι] in
theorem isEven_cyclicZero : IsEven (cyclicZero m ι) :=
  (isEven_realModel_iff _ _).mpr (ConstructionA.isEven_zeroLattice m ι hm)

omit [DecidableEq ι] in
theorem codeZero_bot_eq_zmod :
    codeZero m ⊥ (bot_le_euclideanDual_zmod (m := m) (ι := ι)) =
      codeLattice m ⊥ bot_le_euclideanDual_zmod := by
  show realModelSub _ _ _ = IntegralLattice.realModel _ _
  rw [realModelSub, IntegralLattice.realModel, ConstructionA.integralLattice_carrier]

/-- The coset values of `A(0)` in TauCeti's `zeroLattice` form. -/
theorem thetaCoset_cyclicZero (c : ι → ZMod m) (τ : ℍ) :
    thetaCoset (cyclicZero m ι) ((ConstructionA.zeroLattice m ι).realModelMap
      isPosDef_zeroLattice_zmod (codeLift m c)) τ =
        completeWeight (fun a ↦ cyclicTheta m a τ) c := by
  have h := thetaCoset_codeZero_zmod ⊥ (bot_le_euclideanDual_zmod (m := m) (ι := ι)) c τ
  rw [codeZero_bot_eq_zmod] at h
  exact h

/-- **`(ℤ/m)^ι` is the discriminant module of `A(0) = √m ℤ^ι`**, as the module of its theta
vector: TauCeti's reduction mod `m` followed by the real-model isometry. -/
noncomputable def cyclicIsometry :
    FiniteQuadraticModule.Isometry (cyclicPower m hm ι)
      (latticeModule (isEven_cyclicZero m hm ι)) :=
  (ConstructionA.discriminantQuadraticIsometry m ι hm).symm.trans
    (((ConstructionA.zeroLattice m ι).ratModelRealModelIsometry
      isPosDef_zeroLattice_zmod).discriminantQuadraticIsometry
        (ConstructionA.isEven_zeroLattice m ι hm))

omit [DecidableEq ι] in
theorem latticeEquiv_symm_cyclicIsometry (c : ι → ZMod m) :
    (latticeEquiv (isEven_cyclicZero m hm ι)).symm (cyclicIsometry m hm ι c) =
      (ConstructionA.zeroLattice m ι).realModelDiscriminantGroupEquiv isPosDef_zeroLattice_zmod
        ((ConstructionA.discriminantEquiv m ι).symm c) := by
  apply (latticeEquiv (isEven_cyclicZero m hm ι)).injective
  rw [AddEquiv.apply_symm_apply]
  exact (ratModelDiscriminantGroupEquiv_realModelDiscriminantGroupEquiv _ _ _).symm

/-- **The theta vector of `A(0) = √m ℤ^ι` is the complete weight function at `θ_{m,•}(τ)`**, on
every class: `Θ_{A(0)}(τ)(c) = Π_i θ_{m, c_i}(τ)`. -/
theorem thetaVec_cyclicIsometry (τ : ℍ) (c : ι → ZMod m) :
    thetaVec (isEven_cyclicZero m hm ι) τ (cyclicIsometry m hm ι c) =
      completeWeight (fun a ↦ cyclicTheta m a τ) c := by
  have hc : c = fun i ↦ (((c i).val : ℤ) : ZMod m) := by
    funext i
    simp
  rw [thetaVec, latticeEquiv_symm_cyclicIsometry]
  conv_lhs => rw [hc, ConstructionA.discriminantEquiv_symm_intCast,
    realModelDiscriminantGroupEquiv_mk, thetaCosetClass_mk, coe_realModelDualEquiv,
    ConstructionA.coe_dualCarrierIntEquiv_apply]
  rw [← codeLift_eq_intCast]
  exact thetaCoset_cyclicZero m ι c τ

omit [DecidableEq ι] in
theorem finrank_cyclicZeroSpace :
    finrank ℝ ((ConstructionA.zeroLattice m ι).RealModelSpace
      (isPosDef_zeroLattice_zmod (m := m) (ι := ι))) = Fintype.card ι := by
  show finrank ℝ (TensorProduct ℚ ℝ (ι → ℚ)) = _
  rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card]

/-- **The `T`-law of `A(0)` letter by letter**: `θ_{m,a}(τ + 1) = e(a²/2m) θ_{m,a}(τ)` on complete
weight functions, from `thetaVec_one_vadd` and `weilT_completeWeight`. -/
theorem completeWeight_cyclicTheta_one_vadd (τ : ℍ) (c : ι → ZMod m) :
    completeWeight (fun a ↦ cyclicTheta m a ((1 : ℝ) +ᵥ τ)) c =
      completeWeight (fun a ↦ expCircle (zmodStandardMap m hm a) * cyclicTheta m a τ) c := by
  have h := congrFun (thetaVec_one_vadd (isEven_cyclicZero m hm ι) τ) (cyclicIsometry m hm ι c)
  rw [thetaVec_cyclicIsometry, weilT_isometry_apply] at h
  have hg : thetaVec (isEven_cyclicZero m hm ι) τ ∘ cyclicIsometry m hm ι =
      completeWeight (fun a ↦ cyclicTheta m a τ) :=
    funext (thetaVec_cyclicIsometry m hm ι τ)
  rw [hg, weilT_completeWeight] at h
  exact h

include hm in
/-- **The `S`-law of `A(0)` is the Fourier transform on `ℤ/m`**: for `n = 2k`,
`cwe_{θ(−1/τ)} = (−i)^k τ^k m^{−n/2} cwe_{θ̂(τ)}`, `θ̂(s) = Σ_t e(−st/m) θ_{m,t}(τ)`. -/
theorem completeWeight_cyclicTheta_S_smul {k : ℕ} (hk : Fintype.card ι = 2 * k) (τ : ℍ)
    (c : ι → ZMod m) :
    completeWeight (fun a ↦ cyclicTheta m a (ModularGroup.S • τ : ℍ)) c =
      (-I) ^ k * (τ : ℂ) ^ k * ((√(m ^ Fintype.card ι : ℕ) : ℂ)⁻¹ *
        completeWeight (zmodFourier (fun a ↦ cyclicTheta m a τ)) c) := by
  let _ : MeasurableSpace ((ConstructionA.zeroLattice m ι).RealModelSpace
    (isPosDef_zeroLattice_zmod (m := m) (ι := ι))) := borel _
  have : BorelSpace ((ConstructionA.zeroLattice m ι).RealModelSpace
    (isPosDef_zeroLattice_zmod (m := m) (ι := ι))) := ⟨rfl⟩
  have : Fintype (latticeModule (isEven_cyclicZero m hm ι)) :=
    Fintype.ofEquiv (cyclicPower m hm ι) (cyclicIsometry m hm ι).toLinearEquiv.toEquiv
  have : Fintype (DiscriminantGroup (cyclicZero m ι)) :=
    Fintype.ofEquiv _ (latticeEquiv (isEven_cyclicZero m hm ι)).symm.toEquiv
  have h := congrFun (thetaVec_S_smul (isEven_cyclicZero m hm ι)
    ((finrank_cyclicZeroSpace m ι).trans hk) τ) (cyclicIsometry m hm ι c)
  rw [thetaVec_cyclicIsometry, Pi.smul_apply, smul_eq_mul, weilS_isometry_apply] at h
  have hg : thetaVec (isEven_cyclicZero m hm ι) τ ∘ cyclicIsometry m hm ι =
      completeWeight (fun a ↦ cyclicTheta m a τ) :=
    funext (thetaVec_cyclicIsometry m hm ι τ)
  rw [hg, weilS_completeWeight, Pi.smul_apply, smul_eq_mul] at h
  convert h using 2

theorem sqrt_natCast_pow (a n : ℕ) : √((a ^ n : ℕ) : ℝ) = √(a : ℝ) ^ n := by
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)).mp ?_
  rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  push_cast
  rfl

include hm in
/-- **Two letters at a time**: `θ_a(−1/τ) θ_b(−1/τ) = (−iτ/m) θ̂_a(τ) θ̂_b(τ)`, the `S`-law of
`A(0) = √m ℤ²` read through the Fourier transform on `ℤ/m`. At `m = 2` this is Jacobi's inversion
of `θ₃(2τ)`, `θ₂(2τ)` (`cosetTheta_S_smul_two`). -/
theorem cyclicTheta_S_smul_mul (τ : ℍ) (a b : ZMod m) :
    cyclicTheta m a (ModularGroup.S • τ : ℍ) * cyclicTheta m b (ModularGroup.S • τ : ℍ) =
      -I * τ / m * (zmodFourier (fun t ↦ cyclicTheta m t τ) a *
        zmodFourier (fun t ↦ cyclicTheta m t τ) b) := by
  have hm2 : (√((m ^ Fintype.card (Fin 2) : ℕ) : ℝ) : ℂ) = m := by
    rw [Fintype.card_fin, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have h := completeWeight_cyclicTheta_S_smul m hm (Fin 2) (k := 1) rfl τ ![a, b]
  rw [hm2] at h
  simp only [completeWeight, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    pow_one] at h
  linear_combination h

include hm in
/-- **Gleason's `S`-invariance gives the `S`-law of the condensed theta vector** for a self-dual
code over `ℤ/m`, `n = 2k`. -/
theorem sum_completeWeight_cyclicTheta_S_smul (C : AddSubgroup (cyclicPower m hm ι)) [Fintype C]
    (hC : ∀ y, y ∈ (cyclicPower m hm ι).toFiniteBilinearModule.orthogonalComplement C ↔ y ∈ C)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) (τ : ℍ) :
    ∑ c : C, completeWeight (ι := ι) (fun a ↦ cyclicTheta m a (ModularGroup.S • τ : ℍ))
        (c : cyclicPower m hm ι) =
      (-I) ^ k * (τ : ℂ) ^ k *
        ∑ c : C, completeWeight (ι := ι) (fun a ↦ cyclicTheta m a τ) (c : cyclicPower m hm ι) := by
  simp_rw [completeWeight_cyclicTheta_S_smul m hm ι hk τ]
  rw [← Finset.mul_sum, ← sum_completeWeight_gleasonS hm C hC]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [completeWeight_smul, inv_pow, sqrt_natCast_pow, Complex.ofReal_pow]

/-- **Gleason's `T`-invariance gives the `T`-law of the condensed theta vector** when `q = 0` on
the code. -/
theorem sum_completeWeight_cyclicTheta_one_vadd (C : AddSubgroup (cyclicPower m hm ι)) [Fintype C]
    (hq : ∀ c ∈ C, (cyclicPower m hm ι).quadratic c = 0) (τ : ℍ) :
    ∑ c : C, completeWeight (ι := ι) (fun a ↦ cyclicTheta m a ((1 : ℝ) +ᵥ τ))
        (c : cyclicPower m hm ι) =
      ∑ c : C, completeWeight (ι := ι) (fun a ↦ cyclicTheta m a τ) (c : cyclicPower m hm ι) := by
  simp_rw [completeWeight_cyclicTheta_one_vadd m hm ι τ]
  exact sum_completeWeight_gleasonT hm C hq _

include hm in
/-- **Modularity of `Θ_{A(C)}` from the coding side, over `ℤ/m`**: for a self-dual code `C` with
`A_m(C)` even and `n = 2k`, `Θ_{A(C)}(−1/τ) = (−i)^k τ^k Θ_{A(C)}(τ)`. `Θ_{A(C)}` is the complete
weight enumerator at the coset theta sums, the `S`-law of `A(0)` is the Fourier transform on
`ℤ/m`, and Gleason's `S`-invariance closes it. -/
theorem thetaSeries_codeLattice_S_smul_cyclic (C : AddSubgroup (ι → ZMod m))
    (hC : AddSubgroup.toZModSubmodule m C ≤ (AddSubgroup.toZModSubmodule m C).euclideanDual)
    (hE : (ConstructionA.integralLattice m C hC).IsEven)
    (hD : ∀ y, y ∈ (cyclicPower m hm ι).toFiniteBilinearModule.orthogonalComplement C ↔ y ∈ C)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) (τ : ℍ) :
    thetaSeries (codeLattice m C hC) (ModularGroup.S • τ) =
      (-I) ^ k * (τ : ℂ) ^ k * thetaSeries (codeLattice m C hC) τ := by
  classical
  have hS : ∀ c, c ∈ Finset.univ.filter (· ∈ C) ↔ c ∈ C := by simp
  rw [thetaSeries_codeLattice_eq_completeWeight C hC hE _ hS,
    thetaSeries_codeLattice_eq_completeWeight C hC hE _ hS, Finset.sum_subtype _ hS,
    Finset.sum_subtype _ hS]
  exact sum_completeWeight_cyclicTheta_S_smul m hm ι C hD hk τ

include hm in
/-- The `T`-law of `Θ_{A(C)}` from the coding side: `Θ_{A(C)}(τ + 1) = Θ_{A(C)}(τ)` when `A_m(C)`
is even, which is `q = 0` on `C` (TauCeti's `isEven_integralLattice_iff_isIsotropic`). -/
theorem thetaSeries_codeLattice_one_vadd_cyclic (C : AddSubgroup (ι → ZMod m))
    (hC : AddSubgroup.toZModSubmodule m C ≤ (AddSubgroup.toZModSubmodule m C).euclideanDual)
    (hE : (ConstructionA.integralLattice m C hC).IsEven) (τ : ℍ) :
    thetaSeries (codeLattice m C hC) ((1 : ℝ) +ᵥ τ) = thetaSeries (codeLattice m C hC) τ := by
  classical
  have hS : ∀ c, c ∈ Finset.univ.filter (· ∈ C) ↔ c ∈ C := by simp
  rw [thetaSeries_codeLattice_eq_completeWeight C hC hE _ hS,
    thetaSeries_codeLattice_eq_completeWeight C hC hE _ hS, Finset.sum_subtype _ hS,
    Finset.sum_subtype _ hS]
  exact sum_completeWeight_cyclicTheta_one_vadd m hm ι C
    ((ConstructionA.isEven_integralLattice_iff_isIsotropic m hm C hC).mp hE) τ

end ThetaVector

/-! ## Witness: Klemm's codes over `ℤ/4` -/

section Klemm

open TauCeti.IntegralLattice ZLattice Matrix

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **Klemm's code** `K_ι ⊂ (ℤ/4)^ι`: the words whose coordinates all have one parity
(`2(c_i − c_j) = 0`) and sum to `0`. -/
def klemm : AddSubgroup (ι → ZMod 4) where
  carrier := {c | (∀ i j, 2 * (c i - c j) = 0) ∧ ∑ i, c i = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun i j ↦ ?_, ?_⟩
    · simp only [Pi.add_apply]
      linear_combination ha i j + hb i j
    · simp only [Pi.add_apply, Finset.sum_add_distrib, ha', hb', add_zero]
  zero_mem' := by simp
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨fun i j ↦ ?_, ?_⟩
    · simp only [Pi.neg_apply]
      linear_combination -(ha i j)
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, ha', neg_zero]

omit [DecidableEq ι] in
theorem mem_klemm {c : ι → ZMod 4} :
    c ∈ klemm ι ↔ (∀ i j, 2 * (c i - c j) = 0) ∧ ∑ i, c i = 0 := Iff.rfl

theorem two_mul_mul_eq_zero : ∀ u v : ZMod 4, 2 * u = 0 → 2 * v = 0 → u * v = 0 := by decide

omit [DecidableEq ι] in
/-- Two words of `K_ι` are orthogonal when `4 ∣ n`: with `x_i = x_j + d_i`, `y_i = y_j + e_i` and
`d_i, e_i ∈ {0, 2}`, `x ⬝ y = x_j Σ y + y_j (Σ x − n x_j) + Σ d_i e_i = 0`. -/
theorem klemm_dotProduct (h4 : 4 ∣ Fintype.card ι) {x y : ι → ZMod 4} (hx : x ∈ klemm ι)
    (hy : y ∈ klemm ι) : x ⬝ᵥ y = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · simp [dotProduct]
  have key (i : ι) : x i * y i = x j * y i + y j * (x i - x j) := by
    linear_combination two_mul_mul_eq_zero _ _ (hx.1 i j) (hy.1 i j)
  rw [dotProduct, Finset.sum_congr rfl fun i _ ↦ key i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hy.2, Finset.sum_sub_distrib, hx.2, Finset.sum_const, Finset.card_univ]
  obtain ⟨r, hr⟩ := h4
  have h40 : (4 : ZMod 4) = 0 := by decide
  rw [hr, nsmul_eq_mul]
  push_cast
  rw [h40]
  ring

omit [DecidableEq ι] in
/-- `K_ι` is self-orthogonal for `4 ∣ n`. -/
theorem klemm_le_euclideanDual (h4 : 4 ∣ Fintype.card ι) :
    AddSubgroup.toZModSubmodule 4 (klemm ι) ≤
      (AddSubgroup.toZModSubmodule 4 (klemm ι)).euclideanDual :=
  fun _ hy ↦ Submodule.mem_euclideanDual.mpr fun _ hx ↦ klemm_dotProduct ι h4 hx hy

/-- **`K_ι` is self-dual for `4 ∣ n`**: orthogonality to `2(e_i + e_j)` forces one parity, and
orthogonality to `(1, …, 1)` forces sum `0`. -/
theorem mem_orthogonalComplement_klemm (h4 : 4 ∣ Fintype.card ι) (y : cyclicPower 4 ⟨2, rfl⟩ ι) :
    y ∈ (cyclicPower 4 ⟨2, rfl⟩ ι).toFiniteBilinearModule.orthogonalComplement (klemm ι) ↔
      y ∈ klemm ι := by
  change y ∈ ((FiniteBilinearModule.zmodStandard 4).coordinatePower ι).orthogonalComplement
    (klemm ι) ↔ _
  rw [orthogonalComplement_coordinatePower_zmodStandard, Submodule.mem_toAddSubgroup,
    Submodule.mem_euclideanDual]
  have h40 : (4 : ZMod 4) = 0 := by decide
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, ?_⟩
    · let v : ι → ZMod 4 := fun a ↦ (if a = i then 2 else 0) + (if a = j then 2 else 0)
      have hv2 (a : ι) : 2 * v a = 0 := by
        simp only [v]
        split_ifs <;> decide
      have hv : v ∈ klemm ι := by
        refine ⟨fun a b ↦ ?_, ?_⟩
        · rw [mul_sub, hv2, hv2, sub_zero]
        · simp only [v, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          linear_combination h40
      have hvy := h v hv
      simp only [v, dotProduct, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hvy
      linear_combination hvy - y j * h40
    · have hone : (fun _ ↦ (1 : ZMod 4)) ∈ klemm ι := by
        refine ⟨fun a b ↦ by simp, ?_⟩
        obtain ⟨r, hr⟩ := h4
        rw [Finset.sum_const, Finset.card_univ, hr, nsmul_eq_mul]
        push_cast
        rw [h40]
        ring
      have := h _ hone
      simpa [dotProduct] using this
  · intro hy x hx
    exact klemm_dotProduct ι h4 hx hy

/-- `A₄(K_ι)` is unimodular for `4 ∣ n` (TauCeti's `isUnimodular_integralLattice_iff`). -/
theorem isUnimodular_klemm (h4 : 4 ∣ Fintype.card ι) :
    (ConstructionA.integralLattice 4 (klemm ι) (klemm_le_euclideanDual ι h4)).IsUnimodular := by
  refine (ConstructionA.isUnimodular_integralLattice_iff 4 _ _).mpr
    (le_antisymm (klemm_le_euclideanDual ι h4) fun y hy ↦ ?_)
  refine (mem_orthogonalComplement_klemm ι h4 y).mp ?_
  change y ∈ ((FiniteBilinearModule.zmodStandard 4).coordinatePower ι).orthogonalComplement
    (klemm ι)
  rw [orthogonalComplement_coordinatePower_zmodStandard]
  exact hy

omit [DecidableEq ι] in
/-- **`A₄(K_ι)` is even for `8 ∣ n`**: on a word of one even parity `val² = 2 val` mod `8` and
`Σ val ≡ 0` mod `4`; on a word of odd parity `val² ≡ 1` mod `8` and `n ≡ 0` mod `8`. -/
theorem isEven_klemm (h8 : 8 ∣ Fintype.card ι) :
    (ConstructionA.integralLattice 4 (klemm ι)
      (klemm_le_euclideanDual ι (dvd_trans (by norm_num) h8))).IsEven := by
  rw [ConstructionA.isEven_integralLattice_iff 4 ⟨2, rfl⟩]
  intro x hx
  show 8 ∣ _
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · simp
  have hpar (i : ι) : 2 * x i = 2 * x j := by linear_combination hx.1 i j
  by_cases hj : 2 * x j = 0
  · have hA : ∀ u : ZMod 4, 2 * u = 0 →
        (((u.val ^ 2 : ℕ)) : ZMod 8) = 2 * ((u.val : ℕ) : ZMod 8) := by decide
    rw [Finset.sum_congr rfl fun i _ ↦ hA (x i) ((hpar i).trans hj), ← Finset.mul_sum,
      ← Nat.cast_sum]
    have h4 : 4 ∣ ∑ i, (x i).val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
      simp only [ZMod.natCast_zmod_val]
      exact hx.2
    obtain ⟨t, ht⟩ := h4
    rw [ht]
    push_cast
    have h80 : (8 : ZMod 8) = 0 := by decide
    linear_combination (t : ZMod 8) * h80
  · have hB : ∀ u : ZMod 4, 2 * u ≠ 0 → (((u.val ^ 2 : ℕ)) : ZMod 8) = 1 := by decide
    rw [Finset.sum_congr rfl fun i _ ↦ hB (x i) fun h ↦ hj ((hpar i).symm.trans h),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h8

/-- **Witness**: for Klemm's code with `8 ∣ n` the hypotheses hold, and the coding-side `S`-law is
the weight-`n/2` law `Θ_{A₄(K_ι)}(−1/τ) = τ^{n/2} Θ_{A₄(K_ι)}(τ)` (at `n = 8`, `Θ_{E₈}`). -/
theorem thetaSeries_klemm_S_smul (h8 : 8 ∣ Fintype.card ι) (τ : ℍ) :
    thetaSeries (codeLattice 4 (klemm ι) (klemm_le_euclideanDual ι (dvd_trans (by norm_num) h8)))
        (ModularGroup.S • τ) =
      (τ : ℂ) ^ (Fintype.card ι / 2) *
        thetaSeries (codeLattice 4 (klemm ι)
          (klemm_le_euclideanDual ι (dvd_trans (by norm_num) h8))) τ := by
  obtain ⟨r, hr⟩ := h8
  rw [thetaSeries_codeLattice_S_smul_cyclic 4 ⟨2, rfl⟩ ι (klemm ι) _ (isEven_klemm ι ⟨r, hr⟩)
    (mem_orthogonalComplement_klemm ι ⟨2 * r, by omega⟩) (k := 4 * r) (by omega) τ]
  have h1 : (-I) ^ (4 * r) = (1 : ℂ) := by
    rw [pow_mul, neg_pow, I_pow_four]
    norm_num
  rw [h1, one_mul, show Fintype.card ι / 2 = 4 * r by omega]

end Klemm

end TauTrack.Braiding
