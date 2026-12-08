import TauTrack.Grossen.IdealData
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.UnitaryWeight

/-!
# The Grössencharakter of Hecke's ideal data

Let `K` be a totally complex number field and `D` Hecke's ideal data for a modulus `𝔪`
(`IdealData`): a character `Ψ` of the fractional ideals prime to `𝔪` and an infinity type `n`,
with `Ψ((β)) · ∏_w σ_w(β)^{n σ_w} conj(σ_w β)^{n σ̄_w} = 1` for `β ≡ 1 mod^× 𝔪`. `IdealData.lean`
built the idele class character `χ = D.toHeckeCharacter`. Here it is presented as a TauCeti
`Grossencharacter K 𝔪`, the input of Hecke's functional equation (S75).

* `coe_zConjPow_eq`: `z^a conj(z)^b = |z|^{a+b} (z/|z|)^{a−b}`.
* `IdealData.toHeckeCharacter_ofCompletion`: the component of `χ` at an infinite place `w` is
  `archAt n w`; `IdealData.infinityType_toHeckeCharacter`: **the infinity type of `χ` is `n`**.
* `IdealData.shift_toHeckeCharacter`: when `n σ + n σ̄ = k` for every embedding (`IsPureType n k`),
  **the shift of `χ` is `k/2`**: `χ = χ_u · |·|^{k/2}` with `χ_u` unitary.
* `IdealData.toHeckeCharacter_ofAdicCompletion`: at a prime `v ∤ 𝔪`, **`χ` takes the value
  `Ψ(v)` on a uniformizer at `v`**; `unitaryPart_ofAdicCompletion`: **`χ_u` takes the value
  `Ψ(v) N(v)^{k/2}`** there.
* `IdealData.unitaryWeight`: `Ψ(𝔞) N(𝔞)^{k/2}` on the integral ideals prime to `𝔪`, extended by
  `0` (`twistedWeight`); it is unitary (`norm_twistedWeight_apply_prime`).
* `IdealData.toGrossencharacter`: **the Grössencharakter of `D`**, with Hecke character `χ`, ideal
  weight `Ψ N^{k/2}` and infinity type `n`.
* `IdealData.conductorExponent_le`: `χ` has conductor exponent at most `𝔪.exponent v` at every
  `v`; it is unramified outside `𝔪`, and there `χ.unitaryIdealWeight` is `Ψ N^{k/2}`
  (`unitaryIdealWeight_apply_of_not_mem`).
* `IdealData.finiteComponent_algebraMap`: **the component at a prime `v` of `𝔪` on a global
  element.** If `γ ∈ Kˣ` is a unit at `v` and `γ ≡ 1` modulo `𝔪` at the other primes of `𝔪`,
  then `χ_v(γ) = (Ψ((γ)) · archValue n γ)⁻¹`. So `χ` is ramified at `v` as soon as one such `γ`
  has `Ψ((γ)) · archValue n γ ≠ 1` (`conductorExponent_ne_zero_of_algebraMap`).
* `IdealData.unitaryIdealWeight_eq`: if `χ` is ramified at every prime of `𝔪`, the primitive
  weight `χ.unitaryIdealWeight` of TauCeti (the coefficients of S75's `L(s, χ_u)`) is `Ψ N^{k/2}`
  extended by `0`.

Classical sources: E. Hecke, Math. Z. 1 (1918) and 6 (1920); J. Tate, *Fourier analysis in number
fields and Hecke's zeta-functions* (1950), §3; J. Neukirch, *Algebraic Number Theory*, Chapter
VII, §6, Propositions (6.11)–(6.12); A. Weil, *Basic Number Theory*, Chapter VII, §3.
-/

noncomputable section

namespace TauTrack.Grossen

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.InfinitePlace TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField ComplexConjugate nonZeroDivisors

/-! ### The archimedean factor in polar form -/

/-- **`z^a conj(z)^b = |z|^{a+b} (z/|z|)^{a−b}`.** -/
theorem coe_zConjPow_eq (a b : ℤ) (z : ℂˣ) :
    (zConjPow a b z : ℂ) = (complexUnitsCharacter ((a : ℂ) + b) (a - b) z : ℂ) := by
  rw [coe_zConjPow_apply, coe_complexUnitsCharacter_apply]
  set A : ℂ := (z : ℂ)
  have hA : A ≠ 0 := z.ne_zero
  set R : ℂ := ((‖A‖ : ℝ) : ℂ)
  have hR : R ≠ 0 := by simp [R, hA]
  have hc : conj A = R ^ (2 : ℤ) * A⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hA, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [R]
  have hcp : R ^ ((a : ℂ) + b) = R ^ (a + b) := by
    rw [← Int.cast_add, Complex.cpow_intCast]
  have hRab : R ^ (a + b) = R ^ ((2 : ℤ) * b) * R ^ (a - b) := by
    rw [← zpow_add₀ hR]; congr 1; ring
  have hAab : A ^ (a - b) = A ^ a * A ^ (-b) := by
    rw [← zpow_add₀ hA, sub_eq_add_neg]
  rw [hc, hcp, hRab, div_zpow, hAab, mul_zpow, ← zpow_mul, inv_zpow']
  have hRab' : R ^ (a - b) ≠ 0 := zpow_ne_zero _ hR
  field_simp

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

omit [NumberField K] in
theorem not_isReal_of_isTotallyComplex (w : InfinitePlace K) : ¬ w.IsReal :=
  not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w)

/-- A **pure infinity type of weight `k`**: `n σ + n σ̄ = k` for every complex embedding `σ`. -/
def IsPureType (n : AlgebraicInfinityType K) (k : ℤ) : Prop :=
  ∀ σ : K →+* ℂ, n σ + n (ComplexEmbedding.conjugate σ) = k

namespace IdealData

variable {𝔪 : Modulus K} (D : IdealData K 𝔪)

/-! ### The infinite components -/

theorem ofCompletion_mem (w : InfinitePlace K) (u : w.Completionˣ) :
    IdeleGroup.ofCompletion (𝓞 K) K w u ∈ ideleCongrOneSubgroup 𝔪 :=
  mem_ideleCongrOneSubgroup_iff.mpr
    ⟨fun v _ ↦ by simp, fun w' _ ↦ absurd w'.2 (not_isReal_of_isTotallyComplex _)⟩

/-- **The component of `χ` at an infinite place `w` is `archAt n w`.** -/
theorem toHeckeCharacter_ofCompletion (w : InfinitePlace K) (u : w.Completionˣ) :
    D.toHeckeCharacter (IdeleClassGroup.ofCompletion (𝓞 K) K w u) = archAt D.infType w u := by
  rw [IdeleClassGroup.ofCompletion_apply,
    D.toHeckeCharacter_mk_of_mem (ofCompletion_mem (𝔪 := 𝔪) w u)]
  have h1 : idealOfCongr 𝔪 ⟨_, ofCompletion_mem (𝔪 := 𝔪) w u⟩ = 1 :=
    Subtype.ext (by rw [coe_idealOfCongr]; simp)
  rw [h1, map_one, one_mul, archChar_apply, Finset.prod_eq_single w]
  · simp
  · intro w' _ hw'
    simp [InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne w' hw']
  · simp

theorem complexComponent_toHeckeCharacter (w : {w : InfinitePlace K // w.IsComplex}) (z : ℂˣ) :
    D.toHeckeCharacter.complexComponent w z =
      zConjPow (D.infType w.val.embedding)
        (D.infType (ComplexEmbedding.conjugate w.val.embedding)) z := by
  rw [HeckeCharacter.complexComponent_apply, HeckeCharacter.infiniteComponent_apply,
    toHeckeCharacter_ofCompletion, archAt, MonoidHom.comp_apply]
  congr 1
  exact Units.ext (by simp)

/-- **The infinity type of `χ` is `n`.** -/
theorem infinityType_toHeckeCharacter :
    D.toHeckeCharacter.infinityType = AlgebraicInfinityType.toContinuous D.infType := by
  refine HeckeCharacter.infinityType_eq_iff.mpr
    ⟨fun w ↦ absurd w.2 (not_isReal_of_isTotallyComplex _), fun w ↦ ?_⟩
  ext z
  rw [complexComponent_toHeckeCharacter, coe_zConjPow_eq]
  simp [AlgebraicInfinityType.toContinuous]

/-- **The shift of `χ` is `k/2`** for a pure infinity type of weight `k`. -/
theorem shift_toHeckeCharacter {k : ℤ} (hk : IsPureType D.infType k) :
    D.toHeckeCharacter.shift = k / 2 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h := D.toHeckeCharacter.re_complexExponent_infinityType ⟨w, IsTotallyComplex.isComplex w⟩
  rw [infinityType_toHeckeCharacter] at h
  have h0 := hk w.embedding
  simp only [AlgebraicInfinityType.toContinuous, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  have h0' : ((D.infType w.embedding : ℂ) + D.infType (ComplexEmbedding.conjugate w.embedding)) =
      (k : ℂ) := by exact_mod_cast h0
  rw [h0', Complex.intCast_re] at h
  linarith

/-! ### The finite components -/

/-- A prime `v` outside `𝔪`, as an element of the ideals prime to `𝔪`. -/
def primeIdeal {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) : idealsPrimeTo 𝔪 :=
  NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support
    ⟨v.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
      (Ideal.isPrimeTo_asIdeal_iff.mpr hv)⟩

theorem ofAdicCompletion_mem {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support)
    (π : (v.adicCompletion K)ˣ) :
    IdeleGroup.ofAdicCompletion (𝓞 K) K v π ∈ ideleCongrOneSubgroup 𝔪 := by
  refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v' hv' ↦ ?_, fun w _ ↦ ?_⟩
  · have hne : v' ≠ v := fun he ↦ hv ((Modulus.mem_support_iff 𝔪 v).mpr (he ▸ hv'))
    simp [ideleFiniteCoord_ofAdicCompletion_of_ne v' hne]
  · exact absurd w.2 (not_isReal_of_isTotallyComplex _)

/-- **At a prime `v ∤ 𝔪`, `χ` takes the value `Ψ(v)` on a uniformizer.** -/
theorem toHeckeCharacter_ofAdicCompletion {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support)
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1)) :
    D.toHeckeCharacter (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π) =
      D.ideal (primeIdeal hv) := by
  rw [IdeleClassGroup.ofAdicCompletion_apply,
    D.toHeckeCharacter_mk_of_mem (ofAdicCompletion_mem hv π)]
  have harch : archChar D.infType (IdeleGroup.ofAdicCompletion (𝓞 K) K v π) = 1 := by
    rw [archChar_apply]
    exact Finset.prod_eq_one fun w _ ↦ by simp
  have hI : idealOfCongr 𝔪 ⟨_, ofAdicCompletion_mem hv π⟩ = primeIdeal hv := by
    refine Subtype.ext (Units.ext ?_)
    rw [coe_idealOfCongr, IdeleGroup.toFiniteIdele_ofAdicCompletion,
      toFractionalIdeal_unitsOfAdicCompletion_of_valued_eq_exp_neg_one v hπ, coe_unitOfPrime,
      primeIdeal, NumberFieldArithmetic.coe_integralIdealsAwayHom]
  rw [harch, mul_one, hI]

/-- **The unitary part at a uniformizer outside `𝔪`**: `χ_u(π_v) = Ψ(v) N(v)^{k/2}`. -/
theorem unitaryPart_ofAdicCompletion {k : ℤ} (hk : IsPureType D.infType k)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) {π : (v.adicCompletion K)ˣ}
    (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1)) :
    ((D.toHeckeCharacter.unitaryPart.finiteComponent v π : ℂˣ) : ℂ) =
      (D.ideal (primeIdeal hv) : ℂ) * (v.asIdeal.absNorm : ℂ) ^ ((k : ℂ) / 2) := by
  have harg : (v.asIdeal.absNorm : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.unitaryPart_apply,
    ← HeckeCharacter.finiteComponent_apply, HeckeCharacter.finiteComponent_apply,
    D.toHeckeCharacter_ofAdicCompletion hv hπ, D.shift_toHeckeCharacter hk,
    IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
    coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hπ]
  push_cast
  rw [Complex.inv_cpow _ _ harg, ← Complex.cpow_neg, neg_neg]

/-! ### The unitary weight -/

/-- `Ψ` on the integral ideals prime to `𝔪`, extended by `0`. -/
def weight : MultiplicativeIdealWeight K :=
  MultiplicativeIdealWeight.ofIntegralIdealsAway 𝔪.support
    (D.ideal.comp (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support))

omit [IsTotallyComplex K] in
theorem weight_apply_prime {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) :
    D.weight v.asIdeal = (D.ideal (primeIdeal hv) : ℂ) := by
  rw [weight, MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_isPrimeTo _
    (Ideal.isPrimeTo_asIdeal_iff.mpr hv)]
  rfl

omit [IsTotallyComplex K] in
theorem weight_apply_of_not_isCoprimeTo {I : Ideal (𝓞 K)} (hI : ¬ 𝔪.IsCoprimeTo I) :
    D.weight I = 0 :=
  MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_not_isPrimeTo _ hI

omit [IsTotallyComplex K] in
theorem badPrimes_weight : D.weight.badPrimes = 𝔪.support :=
  MultiplicativeIdealWeight.badPrimes_ofIntegralIdealsAway _

/-- The weight `Ψ(𝔞) N(𝔞)^{k/2}` of the unitary part. -/
def twistedWeight (k : ℤ) : MultiplicativeIdealWeight K :=
  MultiplicativeIdealWeight.normTwist (-((k : ℂ) / 2)) D.weight

omit [IsTotallyComplex K] in
theorem twistedWeight_apply_prime (k : ℤ) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) :
    D.twistedWeight k v.asIdeal =
      (D.ideal (primeIdeal hv) : ℂ) * (v.asIdeal.absNorm : ℂ) ^ ((k : ℂ) / 2) := by
  rw [twistedWeight, MultiplicativeIdealWeight.normTwist_apply, D.weight_apply_prime hv, neg_neg]

/-- **`Ψ(v) N(v)^{k/2}` has absolute value `1`.** -/
theorem norm_twistedWeight_apply_prime {k : ℤ} (hk : IsPureType D.infType k)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) : ‖D.twistedWeight k v.asIdeal‖ = 1 := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨π, hπ⟩ := exists_isUniformizer (v.adicCompletion K)
  rw [D.twistedWeight_apply_prime k hv, ← D.unitaryPart_ofAdicCompletion hk hv
    (v.isUniformizer_iff_valued_eq_exp_neg_one.1 hπ)]
  exact HeckeCharacter.norm_unitaryPart _ _

/-- The unitary ideal weight of `D`: `Ψ(𝔞) N(𝔞)^{k/2}` on the ideals prime to `𝔪`. -/
def unitaryWeight {k : ℤ} (hk : IsPureType D.infType k) : UnitaryIdealWeight K :=
  ⟨D.twistedWeight k, fun 𝔭 h𝔭 ↦ by
    have h : 𝔭 ∉ 𝔪.support := by
      rw [twistedWeight, MultiplicativeIdealWeight.badPrimes_normTwist, D.badPrimes_weight] at h𝔭
      exact_mod_cast h𝔭
    exact D.norm_twistedWeight_apply_prime hk h⟩

/-! ### The Grössencharakter -/

/-- **The Grössencharakter of Hecke's ideal data.** -/
def toGrossencharacter {k : ℤ} (hk : IsPureType D.infType k) : Grossencharacter K 𝔪 where
  toHeckeCharacter := D.toHeckeCharacter
  unitaryWeight := D.unitaryWeight hk
  infinityType := D.infType
  eq_one_of_mem y hy hinf := by
    rw [toHeckeCharacter_mk, D.toIdele_of_mem_ideleCongruenceSubgroup hy, archChar_apply]
    exact Finset.prod_eq_one fun w _ ↦ by rw [hinf w, map_one]
  agreesOnIdentityComponent := by
    rw [infinityType_toHeckeCharacter]
    exact ⟨rfl, rfl, rfl⟩
  realParity_eq w _ := by rw [infinityType_toHeckeCharacter]
  unitaryWeight_eq_zero _ hI := by
    show D.twistedWeight k _ = 0
    rw [twistedWeight, MultiplicativeIdealWeight.normTwist_apply,
      D.weight_apply_of_not_isCoprimeTo hI, zero_mul]
  unitaryWeight_apply v hv u hu := by
    have hv' : v ∉ 𝔪.support := (𝔪.mem_support_iff v).not.mpr hv
    show D.twistedWeight k _ = _
    rw [D.twistedWeight_apply_prime k hv', D.unitaryPart_ofAdicCompletion hk hv' hu]

@[simp]
theorem toGrossencharacter_toHeckeCharacter {k : ℤ} (hk : IsPureType D.infType k) :
    (D.toGrossencharacter hk).toHeckeCharacter = D.toHeckeCharacter :=
  rfl

@[simp]
theorem toGrossencharacter_unitaryWeight {k : ℤ} (hk : IsPureType D.infType k) :
    (D.toGrossencharacter hk).unitaryWeight = D.unitaryWeight hk :=
  rfl

@[simp]
theorem toGrossencharacter_infinityType {k : ℤ} (hk : IsPureType D.infType k) :
    (D.toGrossencharacter hk).infinityType = D.infType :=
  rfl

/-! ### Ramification -/

omit [IsTotallyComplex K] in
theorem finiteComponent_eq_one_of_mem_unitFiltration {v : HeightOneSpectrum (𝓞 K)}
    {u : (v.adicCompletion K)ˣ}
    (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) (𝔪.exponent v)) :
    D.toHeckeCharacter.finiteComponent v u = 1 := by
  rw [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply,
    toHeckeCharacter_mk,
    D.toIdele_of_mem_ideleCongruenceSubgroup (ofAdicCompletion_mem_ideleCongruenceSubgroup_iff.mpr
      hu), archChar_apply]
  exact Finset.prod_eq_one fun w _ ↦ by simp

omit [IsTotallyComplex K] in
/-- `χ` has conductor exponent at most `𝔪.exponent v` at every finite place. -/
theorem conductorExponent_le (v : HeightOneSpectrum (𝓞 K)) :
    D.toHeckeCharacter.conductorExponent v ≤ 𝔪.exponent v :=
  (HeckeCharacter.conductorExponent_le_iff _ v _).mpr fun _ hu ↦
    D.finiteComponent_eq_one_of_mem_unitFiltration hu

omit [IsTotallyComplex K] in
theorem not_dvd_finiteConductor {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) :
    ¬ v.asIdeal ∣ D.toHeckeCharacter.finiteConductor := by
  rw [HeckeCharacter.dvd_finiteConductor_iff, not_not]
  have h := D.conductorExponent_le v
  rwa [show 𝔪.exponent v = 0 from not_not.mp ((𝔪.mem_support_iff_exponent_ne_zero v).not.mp hv),
    Nat.le_zero] at h

/-- **Outside `𝔪`, the primitive weight of `χ` is `Ψ N^{k/2}`.** -/
theorem unitaryIdealWeight_apply_of_not_mem {k : ℤ} (hk : IsPureType D.infType k)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) :
    D.toHeckeCharacter.unitaryIdealWeight.val v.asIdeal = D.twistedWeight k v.asIdeal := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨π, hπ⟩ := exists_isUniformizer (v.adicCompletion K)
  have hπ' := v.isUniformizer_iff_valued_eq_exp_neg_one.1 hπ
  rw [HeckeCharacter.unitaryIdealWeight_apply_prime _ v (D.not_dvd_finiteConductor hv) π hπ',
    D.unitaryPart_ofAdicCompletion hk hv hπ', D.twistedWeight_apply_prime k hv]

/-- **If `χ` is ramified at every prime of `𝔪`, its primitive weight is `Ψ N^{k/2}` extended by
`0`.** -/
theorem unitaryIdealWeight_eq {k : ℤ} (hk : IsPureType D.infType k)
    (hram : ∀ v ∈ 𝔪.support, D.toHeckeCharacter.conductorExponent v ≠ 0) :
    D.toHeckeCharacter.unitaryIdealWeight = D.unitaryWeight hk := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  by_cases hv : v ∈ 𝔪.support
  · rw [HeckeCharacter.unitaryIdealWeight_apply_of_dvd _
      ((HeckeCharacter.dvd_finiteConductor_iff _ v).mpr (hram v hv))]
    have hb : v ∈ (D.twistedWeight k).badPrimes := by
      rw [twistedWeight, MultiplicativeIdealWeight.badPrimes_normTwist, D.badPrimes_weight]
      exact_mod_cast hv
    exact (MultiplicativeIdealWeight.mem_badPrimes.mp hb).symm
  · exact D.unitaryIdealWeight_apply_of_not_mem hk hv

end IdealData

end TauTrack.Grossen
