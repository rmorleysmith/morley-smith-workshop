import TauTrack.Braiding.LatticeTheta
import TauTrack.S75.HeckeThetaInversion
import TauTrack.S75.HeckeRayClassSum
import TauTrack.S75.HeckeKernelFE
import TauTrack.S41.EpsteinFE
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation
import TauCeti.Algebra.Module.ZLattice.Scaling
import Mathlib.Tactic

/-!
# Hecke's theta inversion as the Weil `S` of a lattice (S75, link B4)

S76 (`TauTrack/Braiding/LatticeTheta.lean`) shows that the theta vector `Θ_L = (θ_a)_{a ∈ A_L}` of
an even lattice `L` transforms under `τ ↦ −1/τ` by the Weil operator `S` of its discriminant form:
`Θ_L(−1/τ) = (−i)^k τ^k S Θ_L(τ)` (`thetaVec_S_smul`). S75 (`HeckeThetaInversion.lean`) proves
Hecke's theta inversion for every Größencharakter (`heckeTheta_inv`). This file reads the second,
at the trivial character of an imaginary quadratic field `K`, as the `0`-row of the first.

* `thetaSeries_sqrtTwoLattice`: in Mathlib's Euclidean model of the mixed space, Hecke's theta
  series `θ(𝓞_K, s) = Σ_a e^{−πs Σ_w w(a)²}` is the theta series of `L = √2 · 𝓞_K` at
  `τ = is/2`, for every number field.
* `isEven_sqrtTwoLattice`: for `K` imaginary quadratic `‖√2 a‖² = 2N(a)`, so `L` is even;
  `card_discriminantGroup_sqrtTwoLattice`: `|A_L| = |d_K|`, from the covolume `√|d_K|`.
* `thetaSeries_S_smul_eq_sum`: the `0`-row of `thetaVec_S_smul`,
  `θ_L(−1/τ) = (−i)^k τ^k |A_L|^{−1/2} Σ_a θ_a(τ)`.
* `latticeTheta_one_inv`: `heckeTheta_inv` at the trivial character, `𝔞 = 1`, `y₀ = 1`:
  `θ(𝓞_K, y) = 2^{r₂} |d_K|^{−1/2} N(y)^{−1/2} θ(𝔡⁻¹, 4/y)`.
* `sum_thetaVec_eq_latticeTheta_dualOne`: **comparing the two,
  `Σ_{a ∈ A_L} θ_a(is/2) = θ(𝔡⁻¹, s)`**.
  The discriminant cosets of `√2 · 𝓞_K` assemble to Hecke's theta series of the inverse different.
  `thetaSeries_dual_sqrtTwoLattice`: the same for the dual lattice, `θ_{L^∨}(is/2) = θ(𝔡⁻¹, s)`.

Classical: Hecke (1920), the theta inversion behind the functional equation of `ζ_K`; Weil (1964),
the representation of `SL₂` attached to a quadratic form. For `K = ℚ(i)`, `L = A₁ ⊕ A₁`.
-/

noncomputable section

namespace TauTrack.S75.HeckeWeilS

open Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module
  TauCeti TauCeti.LFunctions TauCeti.NumberField.mixedEmbedding TauCeti.GlobalNumberFields ZLattice
open scoped UpperHalfPlane Pointwise Classical nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

/-! ### The lattice `√2 · 𝓞_K` -/

/-- `√2 · 𝓞_K` in Mathlib's Euclidean model of the mixed space. -/
abbrev sqrtTwoLattice : Submodule ℤ (euclidean.mixedSpace K) :=
  √((2 : ℕ) : ℝ) • euclidean.integerLattice K

/-- The squared Euclidean length is `Σ_w ‖x‖_w²`, each complex place counted once. -/
theorem norm_sq_euclidean (v : euclidean.mixedSpace K) :
    ‖v‖ ^ 2 = ∑ w, normAtPlace w (euclidean.toMixed K v) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← mixedInner_toMixed, mixedInner_self_eq_sum]

theorem mem_euclidean_integerLattice {v : euclidean.mixedSpace K} :
    v ∈ euclidean.integerLattice K ↔
      ∃ a : 𝓞 K, mixedEmbedding K (a : K) = euclidean.toMixed K v := by
  simp [euclidean.integerLattice, ZLattice.comap, mixedEmbedding.integerLattice]

/-- The point `√2 · a` of `√2 · 𝓞_K`. -/
def sqrtTwoPoint (a : 𝓞 K) : euclidean.mixedSpace K :=
  √((2 : ℕ) : ℝ) • (euclidean.toMixed K).symm (mixedEmbedding K (a : K))

theorem sqrtTwoPoint_mem (a : 𝓞 K) : sqrtTwoPoint K a ∈ sqrtTwoLattice K :=
  Submodule.smul_mem_pointwise_smul _ _ _
    ((mem_euclidean_integerLattice K).mpr ⟨a, by simp⟩)

/-- `‖√2 · a‖² = 2 Σ_w w(a)²`. -/
theorem norm_sq_sqrtTwoPoint (a : 𝓞 K) :
    ‖sqrtTwoPoint K a‖ ^ 2 = 2 * ∑ w : InfinitePlace K, w (a : K) ^ 2 := by
  rw [sqrtTwoPoint, _root_.norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num), norm_sq_euclidean]
  simp [normAtPlace_apply]

theorem sqrtTwoPoint_injective : Function.Injective (sqrtTwoPoint K) := by
  intro a b h
  have h2 : √((2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [sqrtTwoPoint, sqrtTwoPoint, smul_right_inj h2] at h
  exact RingOfIntegers.coe_injective
    (mixedEmbedding_injective K ((euclidean.toMixed K).symm.injective h))

theorem exists_sqrtTwoPoint_eq {v : euclidean.mixedSpace K} (hv : v ∈ sqrtTwoLattice K) :
    ∃ a : 𝓞 K, sqrtTwoPoint K a = v := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hv
  obtain ⟨a, ha⟩ := (mem_euclidean_integerLattice K).mp hx
  exact ⟨a, by rw [sqrtTwoPoint, ha, ContinuousLinearEquiv.symm_apply_apply]⟩

/-- `𝓞_K ≃ √2 · 𝓞_K`, `a ↦ √2 · a`. -/
def sqrtTwoEquiv : 𝓞 K ≃ sqrtTwoLattice K :=
  Equiv.ofBijective (fun a ↦ ⟨sqrtTwoPoint K a, sqrtTwoPoint_mem K a⟩)
    ⟨fun _ _ h ↦ sqrtTwoPoint_injective K (congrArg Subtype.val h),
      fun v ↦ (exists_sqrtTwoPoint_eq K v.2).imp fun _ h ↦ Subtype.ext h⟩

theorem coe_sqrtTwoEquiv (a : 𝓞 K) :
    (sqrtTwoEquiv K a : euclidean.mixedSpace K) = sqrtTwoPoint K a :=
  rfl

/-- **Over an imaginary quadratic field `√2 · 𝓞_K` is even**: `‖√2 · a‖² = 2 N(a)`. -/
theorem isEven_sqrtTwoLattice [IsTotallyComplex K] (h2 : finrank ℚ K = 2) :
    IsEven (sqrtTwoLattice K) := by
  have hc : nrComplexPlaces K = 1 := by
    have := IsTotallyComplex.finrank (K := K)
    omega
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, hc]
  obtain ⟨w₀, hw₀⟩ := Fintype.card_eq_one_iff.mp hcard
  rw [ZLattice.isEven_smul_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (mem_euclidean_integerLattice K).mp hx
  refine ⟨|Algebra.norm ℤ a|, ?_⟩
  have hsum : ∑ w : InfinitePlace K, w (a : K) ^ 2 = ∏ w, w (a : K) ^ mult w := by
    rw [Fintype.sum_eq_single w₀ (fun w hw ↦ absurd (hw₀ w) hw),
      Fintype.prod_eq_single w₀ (fun w hw ↦ absurd (hw₀ w) hw),
      (IsTotallyComplex.isComplex w₀).mult_eq_two]
  rw [Real.sq_sqrt (by norm_num), norm_sq_euclidean, ← ha]
  simp only [normAtPlace_apply]
  rw [hsum, prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  ring

/-! ### Hecke's theta series of `𝓞_K` is the theta series of `√2 · 𝓞_K` -/

/-- `𝓞_K ≃ σ(𝓞_K)`, the ideal lattice of `(1)`. -/
def idealOneEquiv : 𝓞 K ≃ idealLattice K 1 :=
  Equiv.ofBijective (fun a ↦ ⟨mixedEmbedding K (a : K), (mem_idealLattice K 1).mpr
      ⟨(a : K), by simp [FractionalIdeal.mem_one_iff], rfl⟩⟩)
    ⟨fun _ _ h ↦ RingOfIntegers.coe_injective (mixedEmbedding_injective K
        (congrArg Subtype.val h)),
      fun x ↦ by
        obtain ⟨y, hy, hx⟩ := (mem_idealLattice K 1).mp x.2
        obtain ⟨a, rfl⟩ : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = y := by simpa using hy
        exact ⟨a, Subtype.ext hx⟩⟩

theorem coe_idealOneEquiv (a : 𝓞 K) :
    (idealOneEquiv K a : mixedSpace K) = mixedEmbedding K (a : K) :=
  rfl

/-- The point `τ = is/2` of `ℍ`. -/
def tauHalf {s : ℝ} (hs : 0 < s) : ℍ :=
  UpperHalfPlane.mk (I * ((s / 2 : ℝ) : ℂ)) (by simp [hs])

/-- **Hecke's theta series of `𝓞_K` is the theta series of the lattice `√2 · 𝓞_K`**:
`Σ_{a ∈ 𝓞_K} e^{−πs Σ_w w(a)²} = Σ_{v ∈ √2 𝓞_K} e^{πi‖v‖² τ}` at `τ = is/2`. -/
theorem thetaSeries_sqrtTwoLattice {s : ℝ} (hs : 0 < s) :
    thetaSeries (sqrtTwoLattice K) (tauHalf hs) = latticeTheta (idealLattice K 1) fun _ ↦ s := by
  rw [thetaSeries, latticeTheta_def, ← (sqrtTwoEquiv K).tsum_eq, ← (idealOneEquiv K).tsum_eq]
  refine tsum_congr fun a ↦ ?_
  rw [coe_sqrtTwoEquiv, coe_idealOneEquiv, archGaussian_apply, norm_sq_sqrtTwoPoint,
    Complex.ofReal_exp]
  congr 1
  simp only [normAtPlace_apply, tauHalf, UpperHalfPlane.coe_mk]
  push_cast
  rw [← Finset.mul_sum]
  ring_nf
  rw [I_sq]
  ring

/-! ### The `0`-row of the Weil `S` -/

variable {K}

/-- `S · (is/2) = i(4/s)/2`. -/
theorem S_smul_tauHalf {s : ℝ} (hs : 0 < s) :
    ModularGroup.S • tauHalf hs = tauHalf (show 0 < 4 / s by positivity) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, tauHalf, tauHalf,
    UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  rw [I_sq]
  ring

/-- **The `0`-row of `thetaVec_S_smul`**: `θ_L(−1/τ) = (−i)^k τ^k |A_L|^{−1/2} Σ_a θ_a(τ)`. -/
theorem thetaSeries_S_smul_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : IsEven L) [Fintype (DiscriminantGroup L)]
    [Fintype (TauTrack.Braiding.latticeModule hL)] {k : ℕ} (hk : finrank ℝ E = 2 * k) (τ : ℍ) :
    thetaSeries L (ModularGroup.S • τ) = (-I) ^ k * (τ : ℂ) ^ k *
      ((√(Nat.card (TauTrack.Braiding.latticeModule hL)) : ℂ)⁻¹ *
        ∑ a, TauTrack.Braiding.thetaVec hL τ a) := by
  rw [← TauTrack.Braiding.thetaVec_zero hL, TauTrack.Braiding.thetaVec_S_smul hL hk τ,
    Pi.smul_apply, smul_eq_mul, TauTrack.Braiding.WeilOwn.weilS_apply, finsum_eq_sum_of_fintype]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [FiniteBilinearModule.pairing_zero_left, neg_zero, AddChar.map_zero_eq_one, one_mul]

/-! ### Hecke's inversion for the trivial character -/

variable (K)

/-- The trivial Grössencharacter, presented at conductor one. -/
abbrev trivialChar : Grossencharacter K (1 : PrimitiveRayClassCharacter K).conductor :=
  rayGrossencharacter 1

theorem finitePart_conductor_trivialChar : (trivialChar K).conductor.finitePart = ⊤ := by
  rw [Grossencharacter.finitePart_conductor, finiteConductor_rayGrossencharacter,
    PrimitiveRayClassCharacter.conductor_one, Modulus.one_finitePart]

theorem heckeEpsilon_trivialChar : (trivialChar K).heckeEpsilon = 1 := by
  rw [heckeEpsilon_rayGrossencharacter]
  simp [PrimitiveRayClassCharacter.conductor_one]

theorem harmonicDegree_trivialChar : (trivialChar K).harmonicDegree = 0 := by
  rw [harmonicDegree_rayGrossencharacter, PrimitiveRayClassCharacter.conductor_one,
    Modulus.one_infinitePart, Finset.card_empty]

/-- The inverse different `𝔡⁻¹ = (1)^∨`, the trace dual of `𝓞_K`. -/
def dualOne : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ 1) (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

variable [IsTotallyComplex K]

/-- **Hecke's inversion for the theta series of `𝓞_K`** (S75's `heckeTheta_inv` at the trivial
character, `𝔞 = 1`, `y₀ = 1`):
`θ(𝓞_K, y) = 2^{r₂} |d_K|^{−1/2} N(y)^{−1/2} θ(𝔡⁻¹, 4/y)`. -/
theorem latticeTheta_one_inv {y : realSpace K} (hy : ∀ w, 0 < y w) :
    latticeTheta (idealLattice K 1) y =
      (2 : ℂ) ^ nrComplexPlaces K / ((√|discr K| : ℝ) : ℂ) * (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        latticeTheta (idealLattice K (dualOne K)) fun w ↦ 4 / y w := by
  have hf := finitePart_conductor_trivialChar K
  have h1 : (1 : K) ∈ (FractionalIdeal.dual ℤ ℚ
      ((trivialChar K).conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) := by
    rw [hf, FractionalIdeal.coeIdeal_top]
    exact FractionalIdeal.one_le_dual_one ℤ ℚ (FractionalIdeal.one_mem_one _)
  have hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((⟨1, h1⟩ :
      (FractionalIdeal.dual ℤ ℚ ((trivialChar K).conductor.finitePart :
        FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) : K) *
      (trivialChar K).conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) +
        (trivialChar K).conductor.finitePart = 1 := by
    show FractionalIdeal.spanSingleton (𝓞 K)⁰ (1 : K) * _ * _ + _ = _
    rw [hf, FractionalIdeal.coeIdeal_top, map_one, one_mul, one_mul,
      ← FractionalIdeal.sup_eq_add]
    exact sup_eq_right.mpr FractionalIdeal.coeIdeal_le_one
  have hJ : ((dualOne K : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((⟨1, h1⟩ :
        (FractionalIdeal.dual ℤ ℚ ((trivialChar K).conductor.finitePart :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) : K)⁻¹ *
        FractionalIdeal.dual ℤ ℚ (((trivialChar K).conductor.finitePart *
          ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    show _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (1 : K)⁻¹ * _
    rw [inv_one, map_one, one_mul, hf, OneMemClass.coe_one,
      Ideal.one_eq_top, Ideal.top_mul, FractionalIdeal.coeIdeal_top]
    rfl
  have h𝔞 : ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ⊔ (trivialChar K).conductor.finitePart = ⊤ := by
    rw [OneMemClass.coe_one, Ideal.one_eq_top, top_sup_eq]
  have h := heckeTheta_inv (trivialChar K) 1 h𝔞 ⟨1, h1⟩ hy₀ (dualOne K) hJ hy
  have hε := heckeEpsilon_trivialChar K
  have hεi : (trivialChar K).inverse.heckeEpsilon = 1 := by
    rw [heckeEpsilon_inverse, hε]
  have hP (w : InfinitePlace K) : (trivialChar K).harmonicExponent w = 0 :=
    harmonicExponent_rayGrossencharacter_of_isComplex 1 (IsTotallyComplex.isComplex w)
  have hy' : ∀ w, 0 < (fun w ↦ ((mult w : ℝ) * w ((⟨1, h1⟩ : (FractionalIdeal.dual ℤ ℚ
      ((trivialChar K).conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
        Submodule (𝓞 K) K)) : K)) ^ 2 / y w) w := fun w ↦ by
    show 0 < ((mult w : ℝ) * w (1 : K)) ^ 2 / y w
    rw [map_one, mul_one]
    exact div_pos (pow_pos (Nat.cast_pos.mpr w.mult_pos) 2) (hy w)
  rw [map_one, Grossencharacter.heckeTheta_eq_latticeTheta _ hε _ hy,
    Grossencharacter.heckeTheta_eq_latticeTheta _ hεi _ hy'] at h
  rw [h, Grossencharacter.gaussSum_of_finitePart_eq_top _ hf,
    Grossencharacter.harmonicFactor_eq_one_of_harmonicDegree_eq_zero _
      (harmonicDegree_trivialChar K)]
  have h4 : (fun w : InfinitePlace K ↦ ((w.mult : ℝ) * w ((⟨1, h1⟩ : (FractionalIdeal.dual ℤ ℚ
      ((trivialChar K).conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
        Submodule (𝓞 K) K)) : K)) ^ 2 / y w) = fun w ↦ 4 / y w := by
    funext w
    show ((w.mult : ℝ) * w (1 : K)) ^ 2 / y w = 4 / y w
    rw [map_one, (IsTotallyComplex.isComplex w).mult_eq_two]
    norm_num
  rw [h4, show Ideal.absNorm (trivialChar K).conductor.finitePart = 1 by
      rw [hf, Ideal.absNorm_top],
    OneMemClass.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, harmonicDegree_trivialChar]
  simp only [hP, pow_zero, Finset.prod_const_one, map_one, mul_one, Nat.cast_one, one_mul,
    Complex.ofReal_one]

/-! ### Hecke's inversion is the `0`-row of the Weil `S` -/

variable {K}

/-- S41's `nrComplexPlaces_eq_one`, restated. -/
theorem nrComplexPlaces_eq_one (h2 : finrank ℚ K = 2) : nrComplexPlaces K = 1 :=
  S41.nrComplexPlaces_eq_one h2

omit [IsTotallyComplex K] in
theorem finrank_euclidean (h2 : finrank ℚ K = 2) :
    finrank ℝ (euclidean.mixedSpace K) = 2 * 1 := by
  rw [euclidean.finrank, h2]

/-- `N(c, …, c) = c²` over an imaginary quadratic field. -/
theorem archNorm_const (h2 : finrank ℚ K = 2) (c : ℝ) :
    archNorm (fun _ : InfinitePlace K ↦ c) = c ^ 2 := by
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
      nrComplexPlaces_eq_one h2]
  obtain ⟨w₀, hw₀⟩ := Fintype.card_eq_one_iff.mp hcard
  rw [archNorm_apply, Fintype.prod_eq_single w₀ (fun w hw ↦ absurd (hw₀ w) hw),
    (IsTotallyComplex.isComplex w₀).mult_eq_two]

/-- **Hecke's inversion read through the Weil `S`**: for `K` imaginary quadratic and `s > 0`, the
sum of the theta vector of the even lattice `√2 · 𝓞_K` over its discriminant group, at
`τ = is/2`, is `√|A_L| / √|d_K|` times Hecke's theta series of the inverse different `𝔡⁻¹`.
The proof compares the `0`-row of `thetaVec_S_smul` with `latticeTheta_one_inv`. -/
theorem sum_thetaVec_eq_mul_latticeTheta_dualOne (h2 : finrank ℚ K = 2)
    [Fintype (DiscriminantGroup (sqrtTwoLattice K))]
    [Fintype (TauTrack.Braiding.latticeModule (isEven_sqrtTwoLattice K h2))]
    {s : ℝ} (hs : 0 < s) :
    ∑ a, TauTrack.Braiding.thetaVec (isEven_sqrtTwoLattice K h2) (tauHalf hs) a =
      (√(Nat.card (TauTrack.Braiding.latticeModule (isEven_sqrtTwoLattice K h2))) : ℂ) /
        ((√|discr K| : ℝ) : ℂ) * latticeTheta (idealLattice K (dualOne K)) fun _ ↦ s := by
  have hW := thetaSeries_S_smul_eq_sum (isEven_sqrtTwoLattice K h2) (finrank_euclidean h2)
    (tauHalf hs)
  have hs4 : 0 < 4 / s := by positivity
  rw [S_smul_tauHalf hs, thetaSeries_sqrtTwoLattice K hs4, latticeTheta_one_inv K
    (fun _ ↦ hs4), archNorm_const h2, Real.sqrt_sq hs4.le, nrComplexPlaces_eq_one h2] at hW
  have hy : (fun _ : InfinitePlace K ↦ 4 / (4 / s)) = fun _ ↦ s := by
    funext w
    field_simp
  rw [hy] at hW
  have hA :
      (√(Nat.card (TauTrack.Braiding.latticeModule (isEven_sqrtTwoLattice K h2))) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
  have hd : ((√|discr K| : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
    exact_mod_cast (Real.sqrt_pos.mpr this).ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have key : (-I) ^ 1 * ((tauHalf hs : ℍ) : ℂ) ^ 1 = ((s / 2 : ℝ) : ℂ) := by
    simp only [tauHalf, UpperHalfPlane.coe_mk, pow_one]
    ring_nf
    rw [I_sq]
    ring
  rw [key] at hW
  push_cast at hW
  field_simp at hW ⊢
  linear_combination (-1 / 4 : ℂ) * hW

/-- The covolume of `√2 · 𝓞_K` is `(√2)² · √|d_K| / 2 = √|d_K|` (Mathlib's
`covolume_integerLattice`). -/
theorem covolume_sqrtTwoLattice (h2 : finrank ℚ K = 2) :
    covolume (sqrtTwoLattice K) MeasureTheory.volume = √|(discr K : ℝ)| := by
  refine (ZLattice.covolume_smul (L := euclidean.integerLattice K) (c := √((2 : ℕ) : ℝ))
    MeasureTheory.volume).trans ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _), euclidean.finrank, h2, euclidean.integerLattice,
    ZLattice.covolume_comap (L := mixedEmbedding.integerLattice K)
      (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
      (euclidean.volumePreserving_toMixed K),
    covolume_integerLattice, nrComplexPlaces_eq_one h2, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

/-- **`|A_L| = |d_K|`** for `L = √2 · 𝓞_K`: the covolume `√|d_K|` of `L` is `√|A_L|` for an
integral lattice. -/
theorem card_discriminantGroup_sqrtTwoLattice (h2 : finrank ℚ K = 2) :
    (Nat.card (DiscriminantGroup (sqrtTwoLattice K)) : ℝ) = |(discr K : ℝ)| := by
  have hcov := (isEven_sqrtTwoLattice K h2).isIntegral.covolume_eq_sqrt_card_discriminantGroup
  rw [covolume_sqrtTwoLattice h2] at hcov
  exact ((Real.sqrt_inj (Nat.cast_nonneg _) (abs_nonneg _)).mp hcov.symm)

/-- **The discriminant cosets of `√2 · 𝓞_K` assemble to Hecke's theta series of `𝔡⁻¹`**: for `K`
imaginary quadratic and `s > 0`, `Σ_{a ∈ A_L} θ_a(is/2) = θ(𝔡⁻¹, s)`. This is the `0`-row of the
Weil `S` of the braiding of `L` (S76, `thetaVec_S_smul`) against Hecke's inversion (S75,
`heckeTheta_inv`). -/
theorem sum_thetaVec_eq_latticeTheta_dualOne (h2 : finrank ℚ K = 2)
    [Fintype (DiscriminantGroup (sqrtTwoLattice K))]
    [Fintype (TauTrack.Braiding.latticeModule (isEven_sqrtTwoLattice K h2))]
    {s : ℝ} (hs : 0 < s) :
    ∑ a, TauTrack.Braiding.thetaVec (isEven_sqrtTwoLattice K h2) (tauHalf hs) a =
      latticeTheta (idealLattice K (dualOne K)) fun _ ↦ s := by
  rw [sum_thetaVec_eq_mul_latticeTheta_dualOne h2 hs,
    TauTrack.Braiding.natCard_latticeModule, card_discriminantGroup_sqrtTwoLattice h2]
  have hd : ((√|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
    exact_mod_cast (Real.sqrt_pos.mpr this).ne'
  rw [div_self hd, one_mul]

/-- **The dual lattice of `√2 · 𝓞_K` and the inverse different have one theta series**:
`θ_{L^∨}(is/2) = θ(𝔡⁻¹, s)`, with TauCeti's `θ_{L^∨} = Σ_a θ_a` for an integral lattice. -/
theorem thetaSeries_dual_sqrtTwoLattice (h2 : finrank ℚ K = 2) {s : ℝ} (hs : 0 < s) :
    thetaSeries (dual (sqrtTwoLattice K)) (tauHalf hs) =
      latticeTheta (idealLattice K (dualOne K)) fun _ ↦ s := by
  have hL := isEven_sqrtTwoLattice K h2
  have : Fintype (DiscriminantGroup (sqrtTwoLattice K)) :=
    @Fintype.ofFinite _ hL.isIntegral.finite_discriminantGroup
  have : Fintype (TauTrack.Braiding.latticeModule hL) :=
    Fintype.ofEquiv _ (TauTrack.Braiding.latticeEquiv hL).toEquiv
  rw [hL.isIntegral.thetaSeries_dual_eq_sum, ← sum_thetaVec_eq_latticeTheta_dualOne h2 hs]
  exact Fintype.sum_equiv (TauTrack.Braiding.latticeEquiv hL).toEquiv _ _ fun γ ↦ by
    simp [TauTrack.Braiding.thetaVec]

end TauTrack.S75.HeckeWeilS
