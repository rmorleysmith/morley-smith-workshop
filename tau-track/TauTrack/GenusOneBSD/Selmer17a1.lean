module

public import TauTrack.BSDLadder.Curve17a1
public import TauTrack.BSDBridge.AnalyticCurves
public import TauTrack.S51.ShaTwo
public import TauTrack.S52.ParityObstruction
public import TauTrack.S56.ShaTransfer
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The 2-Selmer group of 17a1, rank 0, `Ш(17a1)[2] = 0`, and unconditional `WeakBSD`

Cremona's `17a1` (`Level17.E17Q : y² + xy + y = x³ − x² − x − 14`, `Δ = −17⁴`) is carried by
`variableChange17 = ⟨1/2, 11/4, −1/2, −15/8⟩` to the characteristic-`≠ 2` normal form

  `curve17a1Model : Y² = f(X) = X³ + 30X² + 289X = X · (X² + 30X + 289)`

with `disc f = −2⁸ · 17⁴` and `Δ = −2¹² · 17⁴`. Its étale algebra splits as
`A = ℚ[X]⧸(f) ≃ ℚ × K₁`, where `K₁ = ℚ[X]⧸(X² + 30X + 289) ≃ ℚ(i)` via `i = (X + 15) / 8`.

* `selmerGroup₂_curve17a1Model_le_selmerGroupA`: every 2-Selmer class is unramified outside
  `{2, 17}`.
* `psi17_injective_on_ker_normM`: the norm condition `a · N(α) ∈ (ℚˣ)²` determines the `ℚ`-factor
  uniquely mod squares from the `K₁`-factor, so `Sel₂` embeds into `K₁ˣ / (K₁ˣ)²`.
* `gaussianInt_mod_sq_of_even_outside`: `K₁` is the fraction field of `ℤ[i]` (`gaussIntToQuad`),
  and since `ℤ[i]` is a Euclidean domain with units `⟨i⟩` and primes `1 + i`, `4 + i`, `4 − i`
  above `2` and `17`, every class unramified outside `{2, 17}` lies in
  `⟨i, 1 + i, 4 + i, 4 − i⟩` mod squares.
* **Local condition at `ℚ₁₇`**: using the root `i17 ∈ ℤ₁₇` of `X² + 1` with `i17 ≡ 4 (mod 17)`,
  the embedding `embNeg : K₁ →+* ℚ₁₇` (`T ↦ −15 − 8 i17`, so `i ↦ −i17`) sends the `K₁`-component
  of every local point in `(W/ℚ₁₇)(ℚ₁₇)` to a square in `ℚ₁₇` (`isSquare_evR2_of_localCondition`),
  killing both `1 + i` (non-square unit mod 17) and `4 + i` (valuation 1 at 17). Thus `Sel₂`
  embeds into the 4-element subgroup `{1, [i], [4 − i], [i(4 − i)]}`.
* **Local condition at `ℚ₂`**: the class `[(1, i)]` (`uI17`) fails the local condition at `ℚ₂`
  modulo 16 (`uI17_notMem_localCondition`), so at most one of `[4 − i]` and `[i(4 − i)]` can
  occur in `Sel₂`, giving `#Sel₂ ≤ 2` (`card_selmerGroup₂_curve17a1Model_le_two`).
* Since `(0, 0)` is a nonzero 2-torsion point, `2^r · 2 ≤ #Sel₂ ≤ 2`, yielding:
  - `finrank_point_curve17a1Model`, `finrank_point_E17Q`: **`rank 17a1(ℚ) = 0`**;
  - `card_ker_nsmul_two_curve17a1Model`, `card_selmerGroup₂_curve17a1Model_eq_two`:
    **`#E(ℚ)[2] = 2`** and **`#Sel₂ = 2`**;
  - `sha_torsionBy_two_curve17a1Model`, `sha_torsionBy_two_E17Q`: **`Ш(17a1)[2] = 0`**;
  - `weakBSD_curve17a1`: **unconditional `FormalConjectures.WeakBSD` for `17a1`.**
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.BSDLadder
open scoped NumberField

namespace TauTrack.GenusOneBSD

/-! ### 1. The short model `Y² = X³ + 30X² + 289X` of `17a1` and change of variables -/

/-- The characteristic-`≠ 2` normal form `Y² = X³ + 30X² + 289X` of `17a1`. -/
abbrev curve17a1Model : WeierstrassCurve ℚ := ⟨0, 30, 0, 289, 0⟩

instance : curve17a1Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve17a1Model : curve17a1Model.Δ = -342102016 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve17a1Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve17a1Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables carrying `17a1` (`Level17.E17Q`) to `curve17a1Model`. -/
def variableChange17 : VariableChange ℚ :=
  ⟨Units.mk0 (1 / 2) (by norm_num), 11 / 4, -1 / 2, -15 / 8⟩

theorem variableChange17_smul : variableChange17 • Level17.E17Q = curve17a1Model := by
  ext <;> simp [variableChange17, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Level17.E17Q, Level17.curve17a1] <;> norm_num

theorem f_curve17a1Model : curve17a1Model.toAffine.f = X ^ 3 + C 30 * X ^ 2 + C 289 * X := by
  simp only [Affine.f, map_zero, add_zero]

theorem f_curve17a1Model_eq_mul :
    curve17a1Model.toAffine.f = X * (X ^ 2 + C 30 * X + C 289) := by
  rw [f_curve17a1Model]
  ring

theorem discr_f_curve17a1Model : curve17a1Model.toAffine.f.discr = -(2 ^ 8 * 17 ^ 4) := by
  rw [f_curve17a1Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

/-! ### 2. Factors of `f = X · (X² + 30X + 289)` and `ℤ[i]` inside `K₁ = ℚ[X]/(X² + 30X + 289)` -/

/-- The quadratic factor `X² + 30X + 289` of `f`. -/
noncomputable abbrev quad17 : ℚ[X] := X ^ 2 + C 30 * X + C 289

theorem monic_quad17 : quad17.Monic := by
  unfold quad17
  monicity!

theorem natDegree_quad17 : quad17.natDegree = 2 := by
  unfold quad17
  compute_degree!

theorem irreducible_quad17 : Irreducible quad17 := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_quad17]; decide) fun x hx => ?_
  simp only [IsRoot, quad17, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  nlinarith [sq_nonneg (x + 15)]

/-- The linear factor `p₀ = X` of `f`. -/
noncomputable def factorZero17 : curve17a1Model.toAffine.f.Factors :=
  ⟨X, irreducible_X, monic_X, by rw [f_curve17a1Model_eq_mul]; exact dvd_mul_right _ _⟩

/-- The quadratic factor `p₁ = X² + 30X + 289` of `f`. -/
noncomputable def factorQuad17 : curve17a1Model.toAffine.f.Factors :=
  ⟨quad17, irreducible_quad17, monic_quad17,
    by rw [f_curve17a1Model_eq_mul]; exact dvd_mul_left _ _⟩

theorem factorZero17_ne_factorQuad17 : factorZero17 ≠ factorQuad17 := by
  intro h
  have hd := congrArg (fun p : curve17a1Model.toAffine.f.Factors => (p : ℚ[X]).natDegree) h
  rw [show (factorZero17 : ℚ[X]) = X from rfl, show (factorQuad17 : ℚ[X]) = quad17 from rfl,
    natDegree_X, natDegree_quad17] at hd
  exact absurd hd (by norm_num)

theorem factor_eq_zero_or_quad (p : curve17a1Model.toAffine.f.Factors) :
    p = factorZero17 ∨ p = factorQuad17 := by
  have hdvd : (p : ℚ[X]) ∣ X * quad17 := by
    rw [← f_curve17a1Model_eq_mul]
    exact p.dvd
  rcases (p.irreducible.prime.dvd_or_dvd hdvd) with h0 | h1
  · left
    exact Subtype.ext (eq_of_monic_of_associated p.monic monic_X
      (p.irreducible.associated_of_dvd irreducible_X h0))
  · right
    exact Subtype.ext (eq_of_monic_of_associated p.monic monic_quad17
      (p.irreducible.associated_of_dvd irreducible_quad17 h1))

noncomputable instance : Fintype curve17a1Model.toAffine.f.Factors where
  elems := {factorZero17, factorQuad17}
  complete p := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact factor_eq_zero_or_quad p

private theorem factorZero17_val : (factorZero17 : ℚ[X]) = X := rfl

/-- `ℚ[X]/(X) ≃ₐ[ℚ] ℚ` sending `X ↦ 0` (using `AdjoinRoot.instAlgebra` so it matches `projFactor`). -/
noncomputable def equivZero17 :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (factorZero17 : ℚ[X]) (AlgHom.id ℚ ℚ) (0 : ℚ)
      (by rw [factorZero17_val, eval₂_X]))
    (@Algebra.ofId ℚ (AdjoinRoot (factorZero17 : ℚ[X])) _ _ (AdjoinRoot.instAlgebra _))
    (AlgHom.ext fun q => by simp)
    (AdjoinRoot.algHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root, map_zero]
      have h0 : AdjoinRoot.root (factorZero17 : ℚ[X]) = 0 := by
        have h := AdjoinRoot.eval₂_root (factorZero17 : ℚ[X])
        rw [factorZero17_val, eval₂_X] at h
        exact h
      exact h0.symm)

/-- The quadratic field factor `K₁ = ℚ[X]/(X² + 30X + 289) ≃ ℚ(i)`. -/
abbrev K17 : Type := AdjoinRoot (factorQuad17 : ℚ[X])

/-- The imaginary unit `i` in `GaussianInt`. -/
abbrev gI : GaussianInt := ⟨0, 1⟩

theorem gI_sq : gI ^ 2 = -1 := by
  ext <;> simp [gI, sq]

theorem root_factorQuad17_eq :
    AdjoinRoot.root (factorQuad17 : ℚ[X]) ^ 2 + 30 * AdjoinRoot.root (factorQuad17 : ℚ[X]) + 289 =
      0 := by
  have h : aeval (AdjoinRoot.root (factorQuad17 : ℚ[X])) quad17 = 0 :=
    (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa [quad17] using h

/-- `i = (T + 15) / 8` in `K17`. -/
noncomputable def quadI : K17 :=
  (AdjoinRoot.root (factorQuad17 : ℚ[X]) + 15) / 8

theorem quadI_sq : quadI ^ 2 = -1 := by
  unfold quadI
  have h := root_factorQuad17_eq
  have h8 : (8 : K17) ≠ 0 := by norm_num
  field_simp
  linear_combination h

/-- The embedding `ℤ[i] →+* K17` sending `i ↦ (T + 15) / 8`. -/
noncomputable def gaussIntToQuad : GaussianInt →+* K17 :=
  Zsqrtd.lift ⟨quadI, by simpa [sq] using quadI_sq⟩

theorem gaussIntToQuad_injective : Function.Injective gaussIntToQuad :=
  Zsqrtd.lift_injective _ fun n h => by nlinarith

theorem gaussIntToQuad_mk (a b : ℤ) :
    gaussIntToQuad ⟨a, b⟩ = (a : K17) + (b : K17) * quadI := rfl

theorem gaussIntToQuad_gI : gaussIntToQuad gI = quadI := by
  rw [gaussIntToQuad_mk]
  simp

/-- Every element of `K17` is of the form `a + b · quadI` with `a, b ∈ ℚ`. -/
theorem exists_rat_coords_K17 (x : K17) :
    ∃ a b : ℚ, x = AdjoinRoot.of (factorQuad17 : ℚ[X]) a +
      AdjoinRoot.of (factorQuad17 : ℚ[X]) b * quadI := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hmonic : (factorQuad17 : ℚ[X]).Monic := monic_quad17
  have hs : AdjoinRoot.mk (factorQuad17 : ℚ[X]) (p %ₘ (factorQuad17 : ℚ[X])) =
      AdjoinRoot.mk (factorQuad17 : ℚ[X]) p := by
    have h := AdjoinRoot.mk_leftInverse hmonic (AdjoinRoot.mk (factorQuad17 : ℚ[X]) p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg2 : (factorQuad17 : ℚ[X]).natDegree = 2 := natDegree_quad17
  have hne1 : (factorQuad17 : ℚ[X]) ≠ 1 := fun h => by
    rw [h, natDegree_one] at hdeg2; exact absurd hdeg2 (by norm_num)
  set q := p %ₘ (factorQuad17 : ℚ[X]) with hq_def
  have hlt : q.natDegree < 2 := by
    have h := natDegree_modByMonic_lt p hmonic hne1
    rw [← hq_def] at h
    omega
  let c0 : ℚ := q.coeff 0
  let c1 : ℚ := q.coeff 1
  have hq : q = C c1 * X + C c0 := by
    ext n
    rcases n with _ | _ | n
    · simp [c0]
    · simp [c1]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2)]
      simp
  refine ⟨c0 - 15 * c1, 8 * c1, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_ofNat]
  unfold quadI
  have h8 : (8 : K17) ≠ 0 := by norm_num
  field_simp
  ring

/-- `K17` is the field of fractions of `ℤ[i]` via `gaussIntToQuad`. -/
theorem exists_gaussInt_div_K17 (x : K17) :
    ∃ a b : GaussianInt, b ≠ 0 ∧ gaussIntToQuad a / gaussIntToQuad b = x := by
  obtain ⟨r, s, rfl⟩ := exists_rat_coords_K17 x
  let d : ℤ := (r.den : ℤ) * (s.den : ℤ)
  have hd : d ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr r.den_nz) (Int.natCast_ne_zero.mpr s.den_nz)
  let a : GaussianInt := ⟨r.num * (s.den : ℤ), s.num * (r.den : ℤ)⟩
  let b : GaussianInt := (d : GaussianInt)
  have hb : b ≠ 0 := by
    intro h0
    exact hd (Int.cast_eq_zero.mp h0)
  refine ⟨a, b, hb, ?_⟩
  have hbK : gaussIntToQuad b ≠ 0 :=
    (map_ne_zero_iff _ gaussIntToQuad_injective).mpr hb
  have hof : ∀ q : ℚ, AdjoinRoot.of (factorQuad17 : ℚ[X]) q = (q.num : K17) / (q.den : K17) :=
    fun q => by
      have h1 : AdjoinRoot.of (factorQuad17 : ℚ[X]) ((q.num : ℚ) / (q.den : ℚ)) =
          AdjoinRoot.of (factorQuad17 : ℚ[X]) q := by rw [Rat.num_div_den]
      rw [← h1, map_div₀, map_intCast, map_natCast]
  rw [div_eq_iff hbK, gaussIntToQuad_mk, show gaussIntToQuad b = (d : K17) by simp [b], hof r,
    hof s]
  have hrden : ((r.den : ℤ) : K17) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr r.den_nz)
  have hsden : ((s.den : ℤ) : K17) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr s.den_nz)
  push_cast [a, d]
  have hrden' : (r.den : K17) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hsden' : (s.den : K17) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
  field_simp [hrden', hsden']

/-! ### 3. Integral closure `ringOfIntegersFactor p₁ ≃+* ℤ[i]` and Gaussian-integer factorization -/

theorem isIntegral_gaussianInt (z : GaussianInt) : IsIntegral ℤ z := by
  refine ⟨X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2), by monicity!, ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  ext
  · simp [sq, Zsqrtd.re_mul]
    ring
  · simp [sq, Zsqrtd.im_mul]
    ring

theorem isIntegral_K17_iff (x : K17) :
    IsIntegral ℤ x ↔ ∃ z : GaussianInt, gaussIntToQuad z = x := by
  let _ : Algebra GaussianInt K17 := gaussIntToQuad.toAlgebra
  have _ : FaithfulSMul GaussianInt K17 :=
    (faithfulSMul_iff_algebraMap_injective GaussianInt K17).mpr gaussIntToQuad_injective
  have _ : IsFractionRing GaussianInt K17 :=
    IsFractionRing.of_field GaussianInt K17 fun w => by
      obtain ⟨a, b, -, hab⟩ := exists_gaussInt_div_K17 w
      exact ⟨a, b, hab.symm⟩
  constructor
  · intro hx
    have hxG : IsIntegral GaussianInt x := hx.tower_top
    exact IsIntegrallyClosed.isIntegral_iff.mp hxG
  · rintro ⟨z, rfl⟩
    exact (isIntegral_gaussianInt z).map (RingHom.toIntAlgHom gaussIntToQuad)

instance isIntegralClosure_factorQuad17 :
    IsIntegralClosure (curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17) ℤ K17 := by
  have : IsIntegralClosure (curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17) (𝓞 ℚ)
      K17 := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

private theorem isIntegral_algebraMap_factorQuad17
    (b : curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17) :
    IsIntegral ℤ (algebraMap _ K17 b) :=
  (IsIntegralClosure.isIntegral_iff (R := ℤ)
    (A := curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17) (B := K17)).mpr ⟨b, rfl⟩

/-- The ring of integers of `K17 = AdjoinRoot factorQuad17` is isomorphic to `GaussianInt`. -/
noncomputable def factorQuad17RingEquiv :
    curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17 ≃+* GaussianInt := by
  have hfwd : ∀ b : curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17,
      ∃ z : GaussianInt, gaussIntToQuad z = algebraMap _ K17 b := fun b =>
    (isIntegral_K17_iff _).mp (isIntegral_algebraMap_factorQuad17 b)
  have hbwd : ∀ z : GaussianInt,
      ∃ b : curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17,
        algebraMap _ K17 b = gaussIntToQuad z := fun z =>
    (IsIntegralClosure.isIntegral_iff (R := ℤ)
        (A := curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17) (B := K17)).mp
      ((isIntegral_K17_iff _).mpr ⟨z, rfl⟩)
  let toF := fun b => (hfwd b).choose
  let invF := fun z => (hbwd z).choose
  have hto : ∀ b, gaussIntToQuad (toF b) = algebraMap _ K17 b := fun b => (hfwd b).choose_spec
  have hinv : ∀ z, algebraMap _ K17 (invF z) = gaussIntToQuad z := fun z => (hbwd z).choose_spec
  have hinjR : Function.Injective
      (algebraMap (curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17) K17) :=
    IsIntegralClosure.algebraMap_injective _ ℤ K17
  exact {
    toFun := toF
    invFun := invF
    left_inv := fun b => hinjR <| by rw [hinv, hto]
    right_inv := fun z => gaussIntToQuad_injective <| by rw [hto, hinv]
    map_mul' := fun a b => gaussIntToQuad_injective <| by
      rw [hto, RingHom.map_mul, RingHom.map_mul, ← hto, ← hto]
    map_add' := fun a b => gaussIntToQuad_injective <| by
      rw [hto, RingHom.map_add, RingHom.map_add, ← hto, ← hto] }

theorem gaussIntToQuad_factorQuad17RingEquiv
    (b : curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17) :
    gaussIntToQuad (factorQuad17RingEquiv b) = algebraMap _ K17 b :=
  ((isIntegral_K17_iff (algebraMap _ K17 b)).mp (isIntegral_algebraMap_factorQuad17 b)).choose_spec

theorem algebraMap_factorQuad17RingEquiv_symm (z : GaussianInt) :
    algebraMap (curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17) K17
        (factorQuad17RingEquiv.symm z) = gaussIntToQuad z := by
  have h := gaussIntToQuad_factorQuad17RingEquiv (factorQuad17RingEquiv.symm z)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

/-- Any Gaussian integer of prime norm is irreducible. -/
private theorem gaussianInt_irreducible_of_prime_norm {z : GaussianInt}
    (hz : Nat.Prime z.norm.natAbs) : Irreducible z := by
  refine ⟨fun hu => hz.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu), fun a b hab => ?_⟩
  have hnorm : z.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
  rcases hz.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnorm⟩ with ha | ha
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
  · have hb : b.norm.natAbs = 1 := by
      have hpos := hz.pos
      nlinarith
    exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)

/-- The primes `1 + i`, `4 + i`, `4 − i` in `ℤ[i]`. -/
abbrev gOnePlusI : GaussianInt := ⟨1, 1⟩
abbrev gFourPlusI : GaussianInt := ⟨4, 1⟩
abbrev gFourMinusI : GaussianInt := ⟨4, -1⟩

theorem gI_ne_zero : gI ≠ 0 := by decide
theorem gOnePlusI_ne_zero : gOnePlusI ≠ 0 := by decide
theorem gFourPlusI_ne_zero : gFourPlusI ≠ 0 := by decide
theorem gFourMinusI_ne_zero : gFourMinusI ≠ 0 := by decide

theorem norm_gOnePlusI : gOnePlusI.norm.natAbs = 2 := by decide
theorem norm_gFourPlusI : gFourPlusI.norm.natAbs = 17 := by decide
theorem norm_gFourMinusI : gFourMinusI.norm.natAbs = 17 := by decide

theorem irreducible_gOnePlusI : Irreducible gOnePlusI :=
  gaussianInt_irreducible_of_prime_norm (by rw [norm_gOnePlusI]; exact Nat.prime_two)

theorem irreducible_gFourPlusI : Irreducible gFourPlusI :=
  gaussianInt_irreducible_of_prime_norm (by rw [norm_gFourPlusI]; exact Level17.prime_17)

theorem irreducible_gFourMinusI : Irreducible gFourMinusI :=
  gaussianInt_irreducible_of_prime_norm (by rw [norm_gFourMinusI]; exact Level17.prime_17)

theorem two_eq_gaussianInt : (2 : GaussianInt) = (-gI) * gOnePlusI ^ 2 := by
  ext <;> simp [gI, gOnePlusI, sq]

theorem seventeen_eq_gaussianInt : (17 : GaussianInt) = gFourPlusI * gFourMinusI := by
  ext <;> simp [gFourPlusI, gFourMinusI]

theorem gaussianInt_unit_cases {z : GaussianInt} (hz : IsUnit z) :
    z = 1 ∨ z = -1 ∨ z = gI ∨ z = -gI := by
  have hn : z.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) z).mpr hz
  simp only [Zsqrtd.norm, neg_mul, one_mul, sub_neg_eq_add] at hn
  have hre : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by
    have : z.re * z.re ≤ 1 := by nlinarith
    have : -1 ≤ z.re ∧ z.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  have him : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by
    have : z.im * z.im ≤ 1 := by nlinarith
    have : -1 ≤ z.im ∧ z.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases hre with h | h | h <;> rcases him with h' | h' | h'
  all_goals try nlinarith
  · right; left; ext <;> simp [h, h']
  · right; right; right; ext <;> simp [gI, h, h']
  · right; right; left; ext <;> simp [h, h']
  · left; ext <;> simp [h, h']

/-- The square-class group `K17ˣ / (K17ˣ)²`. -/
abbrev K17ModSq : Type :=
  K17ˣ ⧸ (powMonoidHom 2 : K17ˣ →* K17ˣ).range

/-- Lift a nonzero Gaussian integer to its square class in `K17ModSq`. -/
noncomputable def mkGaussModSq (z : GaussianInt) (hz : z ≠ 0) : K17ModSq :=
  QuotientGroup.mk (Units.mk0 (gaussIntToQuad z)
    ((map_ne_zero_iff _ gaussIntToQuad_injective).mpr hz))

theorem mkGaussModSq_congr {a b : GaussianInt} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0) :
    mkGaussModSq a ha = mkGaussModSq b hb := by
  subst h; rfl

theorem mkGaussModSq_one : mkGaussModSq 1 one_ne_zero = 1 := by
  change QuotientGroup.mk (Units.mk0 (gaussIntToQuad 1) _) = 1
  have : Units.mk0 (gaussIntToQuad 1)
      ((map_ne_zero_iff _ gaussIntToQuad_injective).mpr one_ne_zero) = 1 :=
    Units.ext (map_one _)
  rw [this, QuotientGroup.mk_one]

theorem mkGaussModSq_mul {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0) :
    mkGaussModSq (a * b) (mul_ne_zero ha hb) = mkGaussModSq a ha * mkGaussModSq b hb := by
  unfold mkGaussModSq
  rw [← QuotientGroup.mk_mul]
  congr 1
  exact Units.ext (map_mul _ _ _)

theorem mkGaussModSq_sq (a : GaussianInt) (ha : a ≠ 0) :
    mkGaussModSq (a ^ 2) (pow_ne_zero 2 ha) = 1 := by
  rw [mkGaussModSq_congr (sq a) (pow_ne_zero 2 ha) (mul_ne_zero ha ha), mkGaussModSq_mul ha ha]
  unfold mkGaussModSq
  rw [← QuotientGroup.mk_mul, ← sq, ← powMonoidHom_apply]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩

/-- The four generators `[i]`, `[1 + i]`, `[4 + i]`, `[4 − i]` in `K17ModSq`. -/
noncomputable def clsI : K17ModSq := mkGaussModSq gI gI_ne_zero
noncomputable def cls1pI : K17ModSq := mkGaussModSq gOnePlusI gOnePlusI_ne_zero
noncomputable def cls4pI : K17ModSq := mkGaussModSq gFourPlusI gFourPlusI_ne_zero
noncomputable def cls4mI : K17ModSq := mkGaussModSq gFourMinusI gFourMinusI_ne_zero

theorem cls_sq_eq_one (c : K17ModSq) : c * c = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_mul, ← sq, ← powMonoidHom_apply]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

private theorem k17_one_mul (c : K17ModSq) : 1 * c = c := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_one, ← QuotientGroup.mk_mul, one_mul]

private theorem k17_mul_one (c : K17ModSq) : c * 1 = c := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_one, ← QuotientGroup.mk_mul, mul_one]

private theorem k17_mul_comm (a b : K17ModSq) : a * b = b * a := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm]

private theorem k17_mul_assoc (a b c : K17ModSq) : a * b * c = a * (b * c) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    mul_assoc]

private theorem k17_mul_left_comm (a b c : K17ModSq) : a * (b * c) = b * (a * c) := by
  rw [← k17_mul_assoc, k17_mul_comm a b, k17_mul_assoc]

/-- The product `(if bI then [i] else 1) * (if b2 then [1+i] else 1) * ...` in `K17ModSq`. -/
noncomputable def genProd (bI b2 b4p b4m : Bool) : K17ModSq :=
  (if bI then clsI else 1) * (if b2 then cls1pI else 1) *
  (if b4p then cls4pI else 1) * (if b4m then cls4mI else 1)

private theorem cls1pI_mul_genProd (bI b2 b4p b4m : Bool) :
    cls1pI * genProd bI b2 b4p b4m = genProd bI (!b2) b4p b4m := by
  unfold genProd
  set xI := if bI = true then clsI else 1
  cases b2
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [k17_mul_one xI, ← k17_mul_assoc, ← k17_mul_assoc, k17_mul_comm cls1pI xI]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [k17_mul_one xI, ← k17_mul_assoc, ← k17_mul_assoc, ← k17_mul_assoc,
      k17_mul_comm cls1pI xI, k17_mul_assoc xI cls1pI cls1pI, cls_sq_eq_one, k17_mul_one xI]

private theorem cls4pI_mul_genProd (bI b2 b4p b4m : Bool) :
    cls4pI * genProd bI b2 b4p b4m = genProd bI b2 (!b4p) b4m := by
  unfold genProd
  set xI2 := (if bI = true then clsI else 1) * (if b2 = true then cls1pI else 1)
  cases b4p
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [k17_mul_one xI2, ← k17_mul_assoc, k17_mul_comm cls4pI xI2]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [k17_mul_one xI2, ← k17_mul_assoc, ← k17_mul_assoc,
      k17_mul_comm cls4pI xI2, k17_mul_assoc xI2 cls4pI cls4pI, cls_sq_eq_one, k17_mul_one xI2]

private theorem cls4mI_mul_genProd (bI b2 b4p b4m : Bool) :
    cls4mI * genProd bI b2 b4p b4m = genProd bI b2 b4p (!b4m) := by
  unfold genProd
  set y := (if bI = true then clsI else 1) * (if b2 = true then cls1pI else 1) *
    (if b4p = true then cls4pI else 1)
  cases b4m
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [k17_mul_one y, k17_mul_comm]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [k17_mul_one y, ← k17_mul_assoc, k17_mul_comm cls4mI y, k17_mul_assoc,
      cls_sq_eq_one, k17_mul_one]

/-- **Strong induction in `ℤ[i]`**: every nonzero Gaussian integer whose multiplicity at every
prime not dividing `2` or `17` is even lies in `⟨i, 1 + i, 4 + i, 4 − i⟩` modulo squares in
`K17ˣ`. -/
theorem gaussianInt_mod_sq_of_even_outside :
    ∀ (n : ℕ) (z : GaussianInt) (hz : z ≠ 0), z.norm.natAbs = n →
      (∀ π : GaussianInt, Prime π → ¬ (π ∣ 2) → ¬ (π ∣ 17) →
        ∀ (k : ℕ) (a : GaussianInt), z = π ^ k * a → ¬ (π ∣ a) → Even k) →
      ∃ bI b2 b4p b4m : Bool, mkGaussModSq z hz = genProd bI b2 b4p b4m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz hn heven
    by_cases hu : IsUnit z
    · rcases gaussianInt_unit_cases hu with rfl | rfl | rfl | rfl
      · exact ⟨false, false, false, false, by
          simp only [genProd, Bool.false_eq_true, ↓reduceIte,
            mkGaussModSq_congr rfl hz one_ne_zero, mkGaussModSq_one, k17_mul_one]⟩
      · refine ⟨false, false, false, false, ?_⟩
        rw [mkGaussModSq_congr gI_sq.symm hz (pow_ne_zero 2 gI_ne_zero),
          mkGaussModSq_sq gI gI_ne_zero]
        simp only [genProd, Bool.false_eq_true, ↓reduceIte, k17_mul_one]
      · exact ⟨true, false, false, false, by
          simp only [genProd, Bool.false_eq_true, ↓reduceIte, clsI,
            mkGaussModSq_congr rfl hz gI_ne_zero, k17_mul_one]⟩
      · refine ⟨true, false, false, false, ?_⟩
        have h : (-gI : GaussianInt) = gI * gI ^ 2 := by rw [gI_sq]; ring
        rw [mkGaussModSq_congr h hz (mul_ne_zero gI_ne_zero (pow_ne_zero 2 gI_ne_zero)),
          mkGaussModSq_mul gI_ne_zero (pow_ne_zero 2 gI_ne_zero),
          mkGaussModSq_sq gI gI_ne_zero]
        simp only [genProd, Bool.false_eq_true, ↓reduceIte, clsI, k17_mul_one]
    · obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hz
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      by_cases h2 : π ∣ (2 : GaussianInt)
      · have hπ1 : π ∣ gOnePlusI := by
          rw [two_eq_gaussianInt] at h2
          rcases hπ_prime.dvd_or_dvd h2 with hneg | hsq
          · have hu_negI : IsUnit (-gI) :=
              (IsUnit.of_mul_eq_one (-gI) (by ext <;> simp [gI])).neg
            exact absurd (isUnit_of_dvd_unit hneg hu_negI) hπ_irr.not_isUnit
          · exact hπ_prime.dvd_of_dvd_pow hsq
        have h1dvd : gOnePlusI ∣ z :=
          ((hπ_irr.associated_of_dvd irreducible_gOnePlusI hπ1).symm.dvd).trans hπ_dvd
        obtain ⟨z', hz'⟩ := h1dvd
        have hz'0 : z' ≠ 0 := right_ne_zero_of_mul (hz' ▸ hz)
        have hlt : z'.norm.natAbs < n := by
          rw [← hn, hz', Zsqrtd.norm_mul, Int.natAbs_mul, norm_gOnePlusI]
          have hpos : 0 < z'.norm.natAbs :=
            Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hz'0)
          omega
        obtain ⟨bI, b2, b4p, b4m, hrec⟩ := ih _ hlt z' hz'0 rfl (fun q hq hq2 hq17 k a hza hqa => by
          refine heven q hq hq2 hq17 k (gOnePlusI * a) (by rw [hz', hza]; ring) fun hd => ?_
          rcases hq.dvd_or_dvd hd with hq1 | hqa'
          · apply hq2
            rw [two_eq_gaussianInt]
            exact dvd_mul_of_dvd_right (dvd_pow hq1 (by norm_num)) _
          · exact hqa hqa')
        refine ⟨bI, !b2, b4p, b4m, ?_⟩
        rw [mkGaussModSq_congr hz' hz (mul_ne_zero gOnePlusI_ne_zero hz'0),
          mkGaussModSq_mul gOnePlusI_ne_zero hz'0, hrec]
        exact cls1pI_mul_genProd bI b2 b4p b4m
      · by_cases h17 : π ∣ (17 : GaussianInt)
        · rw [seventeen_eq_gaussianInt] at h17
          rcases hπ_prime.dvd_or_dvd h17 with h4p | h4m
          · have h4pdvd : gFourPlusI ∣ z :=
              ((hπ_irr.associated_of_dvd irreducible_gFourPlusI h4p).symm.dvd).trans hπ_dvd
            obtain ⟨z', hz'⟩ := h4pdvd
            have hz'0 : z' ≠ 0 := right_ne_zero_of_mul (hz' ▸ hz)
            have hlt : z'.norm.natAbs < n := by
              rw [← hn, hz', Zsqrtd.norm_mul, Int.natAbs_mul, norm_gFourPlusI]
              have hpos : 0 < z'.norm.natAbs :=
                Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hz'0)
              omega
            obtain ⟨bI, b2, b4p, b4m, hrec⟩ :=
              ih _ hlt z' hz'0 rfl (fun q hq hq2 hq17 k a hza hqa => by
                refine heven q hq hq2 hq17 k (gFourPlusI * a) (by rw [hz', hza]; ring) fun hd => ?_
                rcases hq.dvd_or_dvd hd with hq4 | hqa'
                · exact hq17 (by rw [seventeen_eq_gaussianInt]; exact dvd_mul_of_dvd_left hq4 _)
                · exact hqa hqa')
            refine ⟨bI, b2, !b4p, b4m, ?_⟩
            rw [mkGaussModSq_congr hz' hz (mul_ne_zero gFourPlusI_ne_zero hz'0),
              mkGaussModSq_mul gFourPlusI_ne_zero hz'0, hrec]
            exact cls4pI_mul_genProd bI b2 b4p b4m
          · have h4mdvd : gFourMinusI ∣ z :=
              ((hπ_irr.associated_of_dvd irreducible_gFourMinusI h4m).symm.dvd).trans hπ_dvd
            obtain ⟨z', hz'⟩ := h4mdvd
            have hz'0 : z' ≠ 0 := right_ne_zero_of_mul (hz' ▸ hz)
            have hlt : z'.norm.natAbs < n := by
              rw [← hn, hz', Zsqrtd.norm_mul, Int.natAbs_mul, norm_gFourMinusI]
              have hpos : 0 < z'.norm.natAbs :=
                Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hz'0)
              omega
            obtain ⟨bI, b2, b4p, b4m, hrec⟩ :=
              ih _ hlt z' hz'0 rfl (fun q hq hq2 hq17 k a hza hqa => by
                refine heven q hq hq2 hq17 k (gFourMinusI * a) (by rw [hz', hza]; ring) fun hd => ?_
                rcases hq.dvd_or_dvd hd with hq4 | hqa'
                · exact hq17 (by rw [seventeen_eq_gaussianInt]; exact dvd_mul_of_dvd_right hq4 _)
                · exact hqa hqa')
            refine ⟨bI, b2, b4p, !b4m, ?_⟩
            rw [mkGaussModSq_congr hz' hz (mul_ne_zero gFourMinusI_ne_zero hz'0),
              mkGaussModSq_mul gFourMinusI_ne_zero hz'0, hrec]
            exact cls4mI_mul_genProd bI b2 b4p b4m
        · obtain ⟨a, hza, hna⟩ :=
            (FiniteMultiplicity.of_not_isUnit hπ_irr.not_isUnit hz).exists_eq_pow_mul_and_not_dvd
          set k := multiplicity π z
          have hk_even : Even k := heven π hπ_prime h2 h17 k a hza hna
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            rw [hk0', pow_zero, one_mul] at hza
            exact hna (hza ▸ hπ_dvd)
          obtain ⟨m, hm⟩ := hk_even
          have hm_pos : 1 ≤ m := by omega
          let z' : GaussianInt := π ^ (2 * m - 2) * a
          have hz_eq : z = π ^ 2 * z' := by
            dsimp [z']
            rw [hza, hm]
            have hpow : π ^ (m + m) = π ^ 2 * π ^ (2 * m - 2) := by
              rw [← pow_add]
              congr 1
              omega
            rw [hpow, mul_assoc]
          have hπ0 : π ≠ 0 := hπ_prime.ne_zero
          have hz'0 : z' ≠ 0 := right_ne_zero_of_mul (hz_eq ▸ hz)
          have hπ_gt : 1 < π.norm.natAbs := by
            have hpos : 0 < π.norm.natAbs :=
              Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hπ0)
            have hne1 : π.norm.natAbs ≠ 1 := fun h => hπ_irr.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h)
            omega
          have hlt : z'.norm.natAbs < n := by
            have hnorm : z.norm.natAbs = π.norm.natAbs * π.norm.natAbs * z'.norm.natAbs := by
              rw [hz_eq, Zsqrtd.norm_mul, Int.natAbs_mul, sq, Zsqrtd.norm_mul, Int.natAbs_mul]
            have hpos : 0 < z'.norm.natAbs :=
              Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hz'0)
            have hsq : 1 < π.norm.natAbs * π.norm.natAbs := by nlinarith
            rw [← hn, hnorm]
            nlinarith
          obtain ⟨bI, b2, b4p, b4m, hrec⟩ :=
            ih _ hlt z' hz'0 rfl (fun q hq hq2 hq17 r b hzb hqb => by
              by_cases hqp : q ∣ π
              · have hassoc : Associated q π :=
                  (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hq).associated_of_dvd
                    hπ_irr hqp
                obtain ⟨u, hu⟩ := hassoc
                have hz_q : z = q ^ (r + 2) * ((u : GaussianInt) ^ 2 * b) := by
                  rw [hz_eq, hzb, ← hu]
                  ring
                have hqnb : ¬ (q ∣ (u : GaussianInt) ^ 2 * b) := fun hd => by
                  rcases hq.dvd_or_dvd hd with hqu | hqb'
                  · exact hq.not_isUnit (isUnit_of_dvd_unit (hq.dvd_of_dvd_pow hqu) u.isUnit)
                  · exact hqb hqb'
                have he := heven q hq hq2 hq17 (r + 2) _ hz_q hqnb
                obtain ⟨t, ht⟩ := he
                exact ⟨t - 1, by omega⟩
              · refine heven q hq hq2 hq17 r (π ^ 2 * b) (by rw [hz_eq, hzb]; ring) fun hd => ?_
                rcases hq.dvd_or_dvd hd with hqπ | hqb'
                · exact hqp (hq.dvd_of_dvd_pow hqπ)
                · exact hqb hqb')
          refine ⟨bI, b2, b4p, b4m, ?_⟩
          rw [mkGaussModSq_congr hz_eq hz (mul_ne_zero (pow_ne_zero 2 hπ0) hz'0),
            mkGaussModSq_mul (pow_ne_zero 2 hπ0) hz'0, mkGaussModSq_sq π hπ0, k17_one_mul, hrec]

/-! ### 4. Projection to `K17ˣ / (K17ˣ)²`, norm injectivity, and unramifiedness outside `{2, 17}` -/

/-- The places `2` and `17` of `ℚ`. -/
def placesTwoSeventeen : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (2 : 𝓞 ℚ) ∈ v.asIdeal ∨ (17 : 𝓞 ℚ) ∈ v.asIdeal}

theorem valuation_two_of_notMem_2_17 {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesTwoSeventeen) : v.valuation ℚ 2 = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 2, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact fun h => hv (Or.inl h)

theorem valuation_seventeen_of_notMem_2_17 {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesTwoSeventeen) : v.valuation ℚ 17 = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 17, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact fun h => hv (Or.inr h)

/-- Every 2-Selmer class of `curve17a1Model` is unramified outside `{2, 17}`. -/
theorem selmerGroup₂_curve17a1Model_le_selmerGroupA {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve17a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curve17a1Model.toAffine.selmerGroupA (𝓞 ℚ) placesTwoSeventeen := by
  refine curve17a1Model.toAffine.selmerGroup₂_le_selmerGroupA Loc
    (S := placesTwoSeventeen) ?_ ?_ ?_ ?_
  · intro v _
    change v.valuation ℚ 30 ≤ 1
    rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 30, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 30
  · intro v _
    change v.valuation ℚ 289 ≤ 1
    rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 289, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 289
  · intro v _
    change v.valuation ℚ 0 ≤ 1
    rw [map_zero]
    exact zero_le
  · intro v hv
    rw [discr_f_curve17a1Model, Valuation.map_neg, map_mul, map_pow, map_pow,
      valuation_two_of_notMem_2_17 hv, valuation_seventeen_of_notMem_2_17 hv]
    simp only [one_pow, mul_one]
    exact WithZero.exp_le_one_iff.mpr (by norm_num)

/-- The projection `W.A →ₐ[ℚ] K17` onto the quadratic factor. -/
noncomputable abbrev projK17 :=
  AdjoinRoot.projFactor curve17a1Model.toAffine.f_ne_zero
    curve17a1Model.toAffine.squarefree_f factorQuad17

/-- The induced homomorphism `psi17 : W.M →* K17ˣ / (K17ˣ)²`. -/
noncomputable def psi17 : curve17a1Model.toAffine.M →* K17ModSq :=
  (Pi.evalMonoidHom _ factorQuad17).comp
    (AdjoinRoot.modPowEquivPiFactors curve17a1Model.toAffine.f_ne_zero
      curve17a1Model.toAffine.squarefree_f 2).toMonoidHom

@[simp]
theorem psi17_mk (u : curve17a1Model.toAffine.Aˣ) :
    psi17 (QuotientGroup.mk u) =
      QuotientGroup.mk (Units.map projK17.toRingHom.toMonoidHom u) := by
  simp only [psi17, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Pi.evalMonoidHom_apply,
    AdjoinRoot.modPowEquivPiFactors_mk]

/-- **Norm injectivity**: on `ker(normM)`, a class in `W.M` is uniquely determined by its
`K17`-component `psi17 m`. -/
theorem psi17_injective_on_ker_normM {m₁ m₂ : curve17a1Model.toAffine.M}
    (h1 : curve17a1Model.toAffine.normM m₁ = 1) (h2 : curve17a1Model.toAffine.normM m₂ = 1)
    (heq : psi17 m₁ = psi17 m₂) : m₁ = m₂ := by
  suffices h : m₁ * m₂⁻¹ = 1 from mul_inv_eq_one.mp h
  have hN : curve17a1Model.toAffine.normM (m₁ * m₂⁻¹) = 1 := by
    rw [map_mul, map_inv, h1, h2, inv_one, mul_one]
  have hpsi : psi17 (m₁ * m₂⁻¹) = 1 := by
    rw [map_mul, map_inv, heq, mul_inv_cancel]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (m₁ * m₂⁻¹)
  rw [← hu] at hN hpsi ⊢
  rw [psi17_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hpsi
  obtain ⟨γ, hγ⟩ := hpsi
  have hγ' : γ ^ 2 = AdjoinRoot.projFactor curve17a1Model.toAffine.f_ne_zero
      curve17a1Model.toAffine.squarefree_f factorQuad17 (u : curve17a1Model.toAffine.A) := hγ
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hγ'
    exact (u.isUnit.map projK17).ne_zero hγ'.symm
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨c, hc⟩ := hN
  have hc' : c ^ 2 = Algebra.norm ℚ (u : curve17a1Model.toAffine.A) := hc
  have hprod := AdjoinRoot.norm_eq_prod_norm_projFactor curve17a1Model.toAffine.f_ne_zero
    curve17a1Model.toAffine.squarefree_f (u : curve17a1Model.toAffine.A)
  have huniv : (Finset.univ : Finset curve17a1Model.toAffine.f.Factors) =
      {factorZero17, factorQuad17} := rfl
  rw [huniv, Finset.prod_pair factorZero17_ne_factorQuad17, ← hγ', map_pow] at hprod
  have hnorm0 : @Algebra.norm ℚ (AdjoinRoot (factorZero17 : ℚ[X])) _ _ (AdjoinRoot.instAlgebra _)
        (AdjoinRoot.projFactor curve17a1Model.toAffine.f_ne_zero
          curve17a1Model.toAffine.squarefree_f factorZero17 (u : curve17a1Model.toAffine.A)) =
      equivZero17 (AdjoinRoot.projFactor curve17a1Model.toAffine.f_ne_zero
        curve17a1Model.toAffine.squarefree_f factorZero17 (u : curve17a1Model.toAffine.A)) := by
    rw [← Algebra.norm_eq_of_algEquiv equivZero17, Algebra.norm_self]
    rfl
  set Nγ : ℚ := @Algebra.norm ℚ (AdjoinRoot (factorQuad17 : ℚ[X])) _ _ (AdjoinRoot.instAlgebra _) γ
  have hNγ_ne : Nγ ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis
      (AdjoinRoot.powerBasis factorQuad17.irreducible.ne_zero).basis).mpr hγ_ne
  have h0_sq : (equivZero17.symm (c / Nγ)) ^ 2 =
      AdjoinRoot.projFactor curve17a1Model.toAffine.f_ne_zero
        curve17a1Model.toAffine.squarefree_f factorZero17 (u : curve17a1Model.toAffine.A) := by
    apply equivZero17.injective
    rw [map_pow, AlgEquiv.apply_symm_apply, ← hnorm0, div_pow, hc', hprod,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hNγ_ne)]
  rw [AdjoinRoot.modPow_mk_eq_one_iff_forall_factors curve17a1Model.toAffine.f_ne_zero
    curve17a1Model.toAffine.squarefree_f 2 u]
  intro p
  rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  rcases factor_eq_zero_or_quad p with rfl | rfl
  · exact ⟨equivZero17.symm (c / Nγ), h0_sq⟩
  · exact ⟨γ, hγ⟩

/-- Every element of `A({2, 17}, 2)` projects under `psi17` into `⟨i, 1 + i, 4 + i, 4 − i⟩`. -/
theorem psi17_mem_gen_of_mem_selmerGroupA {m : curve17a1Model.toAffine.M}
    (hm : m ∈ curve17a1Model.toAffine.selmerGroupA (𝓞 ℚ) placesTwoSeventeen) :
    ∃ bI b2 b4p b4m : Bool, psi17 m = genProd bI b2 b4p b4m := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  have hfac := (mem_selmerGroupA_iff _ _ _ _).mp hm factorQuad17
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hfac
  set u₁ : K17ˣ := Units.map projK17.toRingHom.toMonoidHom u with hu₁_def
  obtain ⟨x, y, hy0, hxy⟩ := exists_gaussInt_div_K17 (u₁ : K17)
  have hyK : gaussIntToQuad y ≠ 0 := (map_ne_zero_iff _ gaussIntToQuad_injective).mpr hy0
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at hxy
    exact u₁.ne_zero hxy.symm
  let z : GaussianInt := x * y
  have hz0 : z ≠ 0 := mul_ne_zero hx0 hy0
  have hz_eq : gaussIntToQuad z = (u₁ : K17) * (gaussIntToQuad y) ^ 2 := by
    dsimp [z]
    rw [map_mul, ← hxy]
    field_simp [hyK]
  have hpsi_eq : psi17 (QuotientGroup.mk u) = mkGaussModSq z hz0 := by
    rw [psi17_mk, mkGaussModSq, QuotientGroup.eq]
    refine ⟨Units.mk0 (gaussIntToQuad y) hyK, ?_⟩
    apply Units.ext
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, hz_eq]
    rw [← hu₁_def]
    field_simp [u₁.ne_zero]
  rw [hpsi_eq]
  refine gaussianInt_mod_sq_of_even_outside z.norm.natAbs z hz0 rfl ?_
  intro π hπ hπ2 hπ17 k a hza hna
  let R₁ := curve17a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuad17
  let e := factorQuad17RingEquiv
  let πR : R₁ := e.symm π
  have hπR_prime : Prime πR := by
    refine ⟨fun h0 => hπ.ne_zero (by simpa [πR] using congrArg e h0),
      fun hu => hπ.not_isUnit (by simpa [πR] using hu.map e), fun a b hab => ?_⟩
    have hab' : π ∣ e a * e b := by
      obtain ⟨c, hc⟩ := hab
      refine ⟨e c, ?_⟩
      have := congrArg e hc
      simpa [πR, map_mul] using this
    rcases hπ.dvd_or_dvd hab' with ha | hb
    · left
      obtain ⟨c, hc⟩ := ha
      refine ⟨e.symm c, ?_⟩
      have := congrArg e.symm hc
      simpa [πR, map_mul] using this
    · right
      obtain ⟨c, hc⟩ := hb
      refine ⟨e.symm c, ?_⟩
      have := congrArg e.symm hc
      simpa [πR, map_mul] using this
  have hw_prime : (Ideal.span {πR}).IsPrime :=
    (Ideal.span_singleton_prime hπR_prime.ne_zero).mpr hπR_prime
  have hw_bot : Ideal.span {πR} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hπR_prime.ne_zero
  let w : HeightOneSpectrum R₁ := ⟨Ideal.span {πR}, hw_prime, hw_bot⟩
  have hw_notMem : w ∉ HeightOneSpectrum.primesAbove (𝓞 ℚ) R₁ placesTwoSeventeen := by
    rw [HeightOneSpectrum.mem_primesAbove_iff]
    rintro (h2w | h17w)
    · have h2R : (2 : R₁) ∈ w.asIdeal := by
        rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h2w
        exact h2w
      rw [show w.asIdeal = Ideal.span {πR} from rfl, Ideal.mem_span_singleton] at h2R
      obtain ⟨c, hc⟩ := h2R
      apply hπ2
      refine ⟨e c, ?_⟩
      have hc' := congrArg e hc
      rw [map_ofNat, map_mul, RingEquiv.apply_symm_apply] at hc'
      exact hc'
    · have h17R : (17 : R₁) ∈ w.asIdeal := by
        rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h17w
        exact h17w
      rw [show w.asIdeal = Ideal.span {πR} from rfl, Ideal.mem_span_singleton] at h17R
      obtain ⟨c, hc⟩ := h17R
      apply hπ17
      refine ⟨e c, ?_⟩
      have hc' := congrArg e hc
      rw [map_ofNat, map_mul, RingEquiv.apply_symm_apply] at hc'
      exact hc'
  have h2dvd : (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u₁) := hfac w hw_notMem
  have hzK : algebraMap R₁ K17 (e.symm z) = (u₁ : K17) * (algebraMap R₁ K17 (e.symm y)) ^ 2 := by
    rw [algebraMap_factorQuad17RingEquiv_symm z, algebraMap_factorQuad17RingEquiv_symm y]
    exact hz_eq
  have ha_notMem : e.symm a ∉ w.asIdeal := by
    rw [show w.asIdeal = Ideal.span {πR} from rfl, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    apply hna
    refine ⟨e c, ?_⟩
    have hc' := congrArg e hc
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at hc'
    exact hc'
  have hval_z : w.valuation K17 (algebraMap R₁ K17 (e.symm z)) = WithZero.exp (-(k : ℤ)) := by
    have hzaR : e.symm z = πR ^ k * e.symm a := by
      rw [hza, map_mul, map_pow]
    rw [hzaR, map_mul, map_pow, map_mul, map_pow, w.valuation_of_algebraMap,
      w.intValuation_singleton hπR_prime.ne_zero rfl,
      (w.valuation_eq_one_iff_notMem (K := K17)).mpr ha_notMem, mul_one, ← WithZero.exp_nsmul]
    simp
  have hval_u₁ : w.valuation K17 (u₁ : K17) =
      WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero u₁)) := by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq]
    rfl
  have hyK_ne : algebraMap R₁ K17 (e.symm y) ≠ 0 := by
    rw [algebraMap_factorQuad17RingEquiv_symm]
    exact hyK
  obtain ⟨vy, hvy⟩ := WithZero.ne_zero_iff_exists.mp
    ((Valuation.ne_zero_iff (w.valuation K17)).mpr hyK_ne)
  have hval_eq := congrArg (w.valuation K17) hzK
  rw [hval_z, map_mul, map_pow, hval_u₁, ← hvy, ← WithZero.coe_pow] at hval_eq
  have hval_eq' : ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) :
      WithZero (Multiplicative ℤ)) =
      ((Multiplicative.ofAdd (Multiplicative.toAdd (w.valuationOfNeZero u₁)) * vy ^ 2 :
        Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [WithZero.coe_mul]
    exact hval_eq
  have hlog : (-(k : ℤ)) = Multiplicative.toAdd (w.valuationOfNeZero u₁) +
      2 * Multiplicative.toAdd vy := by
    have h'' := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hval_eq')
    simpa [toAdd_mul, toAdd_pow] using h''
  obtain ⟨t, ht⟩ := h2dvd
  have h2k : (2 : ℤ) ∣ (k : ℤ) := ⟨-(t + Multiplicative.toAdd vy), by omega⟩
  obtain ⟨s, hs⟩ := h2k
  refine ⟨s.toNat, ?_⟩
  omega

/-! ### 5. Local condition at `ℚ₁₇`: eliminating `1 + i` and `4 + i` -/

section Local17

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance : Fact (Nat.Prime 17) := ⟨Level17.prime_17⟩

private theorem padicInt_coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : ℤ_[17]) : ℚ_[17]) = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := ℤ_[17]), PadicInt.coe_natCast, Nat.cast_ofNat]

theorem toZMod_eq_zero_iff_norm_lt_one (x : ℤ_[17]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem toZMod_ne_zero_iff_norm_eq_one (x : ℤ_[17]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h),
    fun h => by rw [h]; exact lt_irrefl _⟩

/-- **Hensel square criterion in `ℤ_[17]`**: a unit whose residue mod 17 is a nonzero square is a
square in `ℤ_[17]`. -/
theorem isSquare_of_toZMod_eq_sq {u : ℤ_[17]} {c : ZMod 17} (hc : c ≠ 0)
    (hu : PadicInt.toZMod u = c ^ 2) : IsSquare (u : ℚ_[17]) := by
  let a : ℤ_[17] := (c.val : ℤ_[17])
  let F : Polynomial ℤ_[17] := X ^ 2 - C u
  have ha_mod : PadicInt.toZMod a = c := by simp [a]
  have hFa_mod : PadicInt.toZMod (F.aeval a) = 0 := by simp [F, ha_mod, hu]
  have hFa_lt : ‖F.aeval a‖ < 1 := (toZMod_eq_zero_iff_norm_lt_one _).mp hFa_mod
  have hderiv : F.derivative.aeval a = 2 * a := by
    simp only [F, derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, map_pow,
      aeval_X, map_ofNat, Nat.cast_ofNat]
    norm_num
  have hd_ne : PadicInt.toZMod (F.derivative.aeval a) ≠ 0 := by
    rw [hderiv, map_mul, map_ofNat, ha_mod]
    have h2 : (2 : ZMod 17) ≠ 0 := by decide
    exact mul_ne_zero h2 hc
  have hd_one : ‖F.derivative.aeval a‖ = 1 := (toZMod_ne_zero_iff_norm_eq_one _).mp hd_ne
  have hnorm : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa_lt
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨(z : ℚ_[17]), ?_⟩
  have hz' := congrArg ((↑) : ℤ_[17] → ℚ_[17]) hz
  simp only [F, map_sub, aeval_X, aeval_C, map_pow, Algebra.algebraMap_self, RingHom.id_apply,
    PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_zero, sub_eq_zero] at hz'
  rw [← sq, hz']

/-- Any `1 + x` in `ℚ_[17]` with `‖x‖ < 1` is a square in `ℚ_[17]`. -/
theorem isSquare_one_add_of_norm_lt_one {x : ℚ_[17]} (hx : ‖x‖ < 1) : IsSquare (1 + x) := by
  let xZ : ℤ_[17] := ⟨x, hx.le⟩
  have hx_mod : PadicInt.toZMod xZ = 0 := (toZMod_eq_zero_iff_norm_lt_one xZ).mpr hx
  have hsq : IsSquare (((1 + xZ : ℤ_[17]) : ℚ_[17])) :=
    isSquare_of_toZMod_eq_sq (c := 1) (by decide) (by simp [hx_mod])
  have hcoe : ((1 + xZ : ℤ_[17]) : ℚ_[17]) = 1 + x := rfl
  rwa [hcoe] at hsq

/-- Existence of `i17 : ℤ_[17]` with `i17² = −1` and `i17 ≡ 4 (mod 17)`. -/
theorem exists_i17 : ∃ z : ℤ_[17], z ^ 2 = -1 ∧ PadicInt.toZMod z = 4 := by
  let F : Polynomial ℤ_[17] := X ^ 2 + 1
  have hFa : ‖F.aeval (4 : ℤ_[17])‖ < 1 := by
    refine (toZMod_eq_zero_iff_norm_lt_one _).mp ?_
    simp only [F, map_add, map_pow, aeval_X, map_one, map_ofNat]
    decide
  have hderiv : F.derivative.aeval (4 : ℤ_[17]) = 8 := by
    simp [F]
    norm_num
  have hd_one : ‖F.derivative.aeval (4 : ℤ_[17])‖ = 1 := by
    rw [hderiv]
    refine (toZMod_ne_zero_iff_norm_eq_one _).mp ?_
    simp only [map_ofNat]
    decide
  have hnorm : ‖F.aeval (4 : ℤ_[17])‖ < ‖F.derivative.aeval (4 : ℤ_[17])‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa
  obtain ⟨z, hz, hdist, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_add, map_pow, aeval_X, map_one] at hz
    linear_combination hz
  · rw [hd_one] at hdist
    have h0 : PadicInt.toZMod (z - 4) = 0 := (toZMod_eq_zero_iff_norm_lt_one _).mpr hdist
    rw [map_sub, map_ofNat, sub_eq_zero] at h0
    exact h0

/-- The chosen square root `i17 ∈ ℤ_[17]` of `−1` congruent to `4 (mod 17)`. -/
noncomputable def i17 : ℤ_[17] := exists_i17.choose

theorem i17_sq : i17 ^ 2 = -1 := exists_i17.choose_spec.1
theorem toZMod_i17 : PadicInt.toZMod i17 = 4 := exists_i17.choose_spec.2

theorem i17_coe_sq : (i17 : ℚ_[17]) ^ 2 = -1 := by
  have h := congrArg ((↑) : ℤ_[17] → ℚ_[17]) i17_sq
  simpa using h

/-- The two nonzero roots of `f` in `ℚ_[17]`:
`r₁ = −15 + 8 i17 = −(4 − i17)²` (`v₁₇(r₁) = 2`) and
`r₂ = −15 − 8 i17 = −(4 + i17)²` (`v₁₇(r₂) = 0`). -/
noncomputable def r1_17 : ℚ_[17] := -15 + 8 * (i17 : ℚ_[17])
noncomputable def r2_17 : ℚ_[17] := -15 - 8 * (i17 : ℚ_[17])

theorem r1_17_eq : r1_17 = -((4 - (i17 : ℚ_[17])) ^ 2) := by
  unfold r1_17
  linear_combination i17_coe_sq

theorem r2_17_eq : r2_17 = -((4 + (i17 : ℚ_[17])) ^ 2) := by
  unfold r2_17
  linear_combination i17_coe_sq

/-- The field embedding `embNeg : K17 →+* ℚ_[17]` sending `T ↦ r₂ = −15 − 8 i17` (so `i ↦ −i17`). -/
noncomputable def embNeg : K17 →+* ℚ_[17] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[17]) r2_17 (by
    rw [show (factorQuad17 : ℚ[X]) = quad17 from rfl]
    simp only [quad17, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_ofNat]
    unfold r2_17
    linear_combination 64 * i17_coe_sq)

theorem embNeg_root : embNeg (AdjoinRoot.root (factorQuad17 : ℚ[X])) = r2_17 :=
  AdjoinRoot.lift_root _

theorem embNeg_quadI : embNeg quadI = -(i17 : ℚ_[17]) := by
  rw [quadI, map_div₀, map_add, map_ofNat, map_ofNat, embNeg_root, r2_17]
  have h8 : (8 : ℚ_[17]) ≠ 0 := by norm_num
  field_simp
  ring

theorem embNeg_mk (a b : ℤ) :
    embNeg (gaussIntToQuad ⟨a, b⟩) = (a : ℚ_[17]) - (b : ℚ_[17]) * (i17 : ℚ_[17]) := by
  rw [gaussIntToQuad_mk, map_add, map_mul, map_intCast, map_intCast, embNeg_quadI]
  ring

theorem embNeg_gaussInt_ne_zero {z : GaussianInt} (hz : z ≠ 0) :
    embNeg (gaussIntToQuad z) ≠ 0 := by
  intro h0
  have h1 : gaussIntToQuad z = 0 := embNeg.injective (h0.trans (map_zero embNeg).symm)
  exact hz (gaussIntToQuad_injective (h1.trans (map_zero gaussIntToQuad).symm))

theorem f_baseChange_17_eq :
    (curve17a1Model.baseChange ℚ_[17]).toAffine.f =
      X * (X - C r1_17) * (X - C r2_17) := by
  have h1 : r1_17 + r2_17 = -30 := by unfold r1_17 r2_17; ring
  have h2 : r1_17 * r2_17 = 289 := by unfold r1_17 r2_17; linear_combination -64 * i17_coe_sq
  rw [baseChange_f, f_curve17a1Model]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  have h30 : algebraMap ℚ ℚ_[17] 30 = -(r1_17 + r2_17) := by rw [h1]; norm_num
  have h289 : algebraMap ℚ ℚ_[17] 289 = r1_17 * r2_17 := by rw [h2]; norm_num
  rw [h30, h289, map_neg, map_add, map_mul]
  ring

theorem eval_f_17 (x : ℚ_[17]) :
    (curve17a1Model.baseChange ℚ_[17]).toAffine.f.eval x =
      x * (x - r1_17) * (x - r2_17) := by
  rw [f_baseChange_17_eq]
  simp

theorem eval_f_17_r2 : (curve17a1Model.baseChange ℚ_[17]).toAffine.f.eval r2_17 = 0 := by
  rw [eval_f_17]
  simp

/-- The place `17` of `ℚ`. -/
noncomputable def placeSeventeen : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨17, Level17.prime_17⟩

/-- The `ℚ`-algebra equivalence `placeSeventeen.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[17]`. -/
noncomputable def completionSeventeenEquiv :
    placeSeventeen.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[17] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨17, Level17.prime_17⟩).symm.toAlgEquiv

/-- Evaluation of `(curve17a1Model ⁄ ℚ₁₇).A` at `r₂ = −15 − 8 i17`, composed with
`completionSeventeenEquiv`. -/
noncomputable def evR2 :
    (curve17a1Model.baseChange (placeSeventeen.adicCompletion ℚ)).toAffine.A →+* ℚ_[17] :=
  AdjoinRoot.lift completionSeventeenEquiv.toRingHom r2_17 (by
    have hmap : (curve17a1Model.baseChange (placeSeventeen.adicCompletion ℚ)).toAffine.f.map
        completionSeventeenEquiv.toRingHom =
        (curve17a1Model.baseChange ℚ_[17]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, eval_f_17_r2])

theorem evR2_comp_mapA :
    evR2.comp (curve17a1Model.toAffine.mapA (placeSeventeen.adicCompletion ℚ)) =
      embNeg.comp projK17.toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : curve17a1Model.toAffine.mapA (placeSeventeen.adicCompletion ℚ)
        (AdjoinRoot.root curve17a1Model.toAffine.f) =
        AdjoinRoot.root (curve17a1Model.baseChange (placeSeventeen.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : projK17 (AdjoinRoot.root curve17a1Model.toAffine.f) =
        AdjoinRoot.root (factorQuad17 : ℚ[X]) := by
      rw [projK17, ← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, evR2, AdjoinRoot.lift_root, embNeg_root]

open scoped Classical in
/-- **Core 17-adic computation**: for every point `P` of `curve17a1Model` over `ℚ₁₇`,
the `r₂`-component `evR2` of `μ(P)` is a square in `ℚ_[17]`. -/
theorem isSquare_evR2_of_localCondition {u : curve17a1Model.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : curve17a1Model.toAffine.M) ∈
      curve17a1Model.toAffine.localCondition (placeSeventeen.adicCompletion ℚ)) :
    IsSquare (embNeg (projK17 (u : curve17a1Model.toAffine.A))) := by
  let L := placeSeventeen.adicCompletion ℚ
  let e := completionSeventeenEquiv
  have hev : embNeg (projK17 (u : curve17a1Model.toAffine.A)) =
      evR2 (curve17a1Model.toAffine.mapA L (u : curve17a1Model.toAffine.A)) :=
    (RingHom.congr_fun evR2_comp_mapA (u : curve17a1Model.toAffine.A)).symm
  rw [hev]
  rw [mem_localCondition_iff, localRes_mk] at hu
  obtain ⟨P, hP⟩ := hu
  have hP' : (curve17a1Model.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      (QuotientGroup.mk (Units.map (curve17a1Model.toAffine.mapA L).toMonoidHom u) :
        (curve17a1Model.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  have sq_of_eq : ∀ {a : (curve17a1Model.baseChange L).toAffine.Aˣ},
      (QuotientGroup.mk a : (curve17a1Model.baseChange L).toAffine.M) =
        (QuotientGroup.mk (Units.map (curve17a1Model.toAffine.mapA L).toMonoidHom u) :
          (curve17a1Model.baseChange L).toAffine.M) →
      IsSquare (evR2 (a : (curve17a1Model.baseChange L).toAffine.A)) →
      IsSquare (evR2 (curve17a1Model.toAffine.mapA L (u : curve17a1Model.toAffine.A))) := by
    intro a ha ⟨s, hs⟩
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp ha
    have hu_eq : Units.map (curve17a1Model.toAffine.mapA L).toMonoidHom u = a * z ^ 2 := by
      have hz' : z ^ 2 = a⁻¹ * Units.map (curve17a1Model.toAffine.mapA L).toMonoidHom u := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg (fun x : _ˣ => evR2 (x : (curve17a1Model.baseChange L).toAffine.A)) hu_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow, hs] at hv
    exact ⟨s * evR2 (z : _), by rw [hv]; ring⟩
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    exact sq_of_eq hP' ⟨1, by simp⟩
  · rw [hPt, μ₀_some] at hP'
    set x' : ℚ_[17] := e x
    set y' : ℚ_[17] := e y
    have hevalf : e ((curve17a1Model.baseChange L).toAffine.f.eval x) =
        (curve17a1Model.baseChange ℚ_[17]).toAffine.f.eval x' := by
      rw [baseChange_f, baseChange_f, f_curve17a1Model]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
      rw [e.commutes, e.commutes]
    have heq' : y' ^ 2 = x' * (x' - r1_17) * (x' - r2_17) := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg e heqL
      rw [hevalf, eval_f_17, map_pow] at h1
      exact h1.symm
    by_cases hfx : (curve17a1Model.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine sq_of_eq hP' ?_
      have hx' : x' * (x' - r1_17) * (x' - r2_17) = 0 := by
        rw [← eval_f_17, ← hevalf, hfx, map_zero]
      have hev_mk : ∀ q : L[X],
          evR2 (AdjoinRoot.mk (curve17a1Model.baseChange L).toAffine.f q) =
            (q.map e.toRingHom).eval r2_17 := fun q => by
        rw [evR2, AdjoinRoot.lift_mk, Polynomial.eval_map]
      have hC : evR2 (AdjoinRoot.mk (curve17a1Model.baseChange L).toAffine.f (C x)) = x' := by
        rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]; rfl
      have hX : evR2 (AdjoinRoot.mk (curve17a1Model.baseChange L).toAffine.f X) = r2_17 := by
        rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
      have hfc : evR2 (AdjoinRoot.mk (curve17a1Model.baseChange L).toAffine.f
            ((curve17a1Model.baseChange L).toAffine.fCofactor x)) =
          r2_17 ^ 2 + (x' + 30) * r2_17 + (x' ^ 2 + 30 * x' + 289) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : e.toRingHom (curve17a1Model.baseChange L).toAffine.a₂ = 30 := by
          change e (algebraMap ℚ L 30) = 30
          rw [e.commutes]; norm_num
        have ha4 : e.toRingHom (curve17a1Model.baseChange L).toAffine.a₄ = 289 := by
          change e (algebraMap ℚ L 289) = 289
          rw [e.commutes]; norm_num
        have hx : e.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evR2, map_sub evR2, hC, hX, hfc]
      rcases mul_eq_zero.mp hx' with h01 | hr2
      · rcases mul_eq_zero.mp h01 with hx0 | hr1
        · rw [hx0]
          refine ⟨4 + (i17 : ℚ_[17]), ?_⟩
          have hr2_q : r2_17 ^ 2 + 30 * r2_17 + 289 = 0 := by
            unfold r2_17; linear_combination 64 * i17_coe_sq
          rw [r2_17_eq] at hr2_q ⊢
          linear_combination hr2_q
        · have hxr1 : x' = r1_17 := sub_eq_zero.mp hr1
          rw [hxr1]
          have hval : r1_17 - r2_17 + (r2_17 ^ 2 + (r1_17 + 30) * r2_17 +
              (r1_17 ^ 2 + 30 * r1_17 + 289)) = ((16 * i17 : ℤ_[17]) : ℚ_[17]) := by
            rw [PadicInt.coe_mul, padicInt_coe_ofNat]
            unfold r1_17 r2_17
            linear_combination 64 * i17_coe_sq
          rw [hval]
          exact isSquare_of_toZMod_eq_sq (c := 8) (by decide) (by
            simp only [map_mul, map_ofNat, toZMod_i17]
            decide)
      · have hxr2 : x' = r2_17 := sub_eq_zero.mp hr2
        rw [hxr2]
        let r2Z : ℤ_[17] := -15 - 8 * i17
        have hr2Z : (r2Z : ℚ_[17]) = r2_17 := by
          simp only [r2Z, r2_17, PadicInt.coe_sub, PadicInt.coe_neg, PadicInt.coe_mul]
          rw [padicInt_coe_ofNat, padicInt_coe_ofNat]
        have hval : r2_17 - r2_17 + (r2_17 ^ 2 + (r2_17 + 30) * r2_17 +
            (r2_17 ^ 2 + 30 * r2_17 + 289)) =
            ((3 * r2Z ^ 2 + 60 * r2Z + 289 : ℤ_[17]) : ℚ_[17]) := by
          simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, hr2Z]
          rw [padicInt_coe_ofNat, padicInt_coe_ofNat, padicInt_coe_ofNat]
          ring
        rw [hval]
        exact isSquare_of_toZMod_eq_sq (c := 4) (by decide) (by
          simp only [r2Z, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, toZMod_i17]
          decide)
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine sq_of_eq hP' ?_
      have hC : evR2 (AdjoinRoot.mk (curve17a1Model.baseChange L).toAffine.f (C x)) = x' := by
        rw [evR2, AdjoinRoot.lift_mk, Polynomial.eval₂_C]; rfl
      have hX : evR2 (AdjoinRoot.mk (curve17a1Model.baseChange L).toAffine.f X) = r2_17 := by
        rw [evR2, AdjoinRoot.lift_mk, Polynomial.eval₂_X]
      rw [IsUnit.unit_spec, map_sub, map_sub evR2, hC, hX]
      have hy'0 : y' ≠ 0 := by
        intro h0
        have hfx' : (curve17a1Model.baseChange ℚ_[17]).toAffine.f.eval x' = 0 := by
          rw [eval_f_17, ← heq', h0, zero_pow two_ne_zero]
        exact hfx (e.injective (by rw [hevalf, hfx', map_zero]))
      have hnorm4p : ‖(4 + (i17 : ℚ_[17]))‖ = 1 := by
        have h := (toZMod_ne_zero_iff_norm_eq_one (4 + i17)).mp (by
          simp only [map_add, map_ofNat, toZMod_i17]; decide)
        exact_mod_cast h
      by_cases hxnorm : ‖x'‖ < 1
      · have h4p0 : (4 + (i17 : ℚ_[17])) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hnorm4p; norm_num at hnorm4p
        have hlt : ‖x' / (4 + (i17 : ℚ_[17])) ^ 2‖ < 1 := by
          rw [norm_div, norm_pow, hnorm4p, one_pow, div_one]
          exact hxnorm
        obtain ⟨s, hs⟩ := isSquare_one_add_of_norm_lt_one hlt
        refine ⟨(4 + (i17 : ℚ_[17])) * s, ?_⟩
        have hmul : x' - r2_17 =
            (4 + (i17 : ℚ_[17])) ^ 2 * (1 + x' / (4 + (i17 : ℚ_[17])) ^ 2) := by
          rw [r2_17_eq]
          field_simp [h4p0]
          ring
        rw [hmul, hs]
        ring
      · have hx1 : 1 ≤ ‖x'‖ := not_lt.mp hxnorm
        have hx'0 : x' ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hx1; norm_num at hx1
        have hnorm4m : ‖(4 - (i17 : ℚ_[17]))‖ < 1 := by
          have h := (toZMod_eq_zero_iff_norm_lt_one (4 - i17)).mp (by
            simp only [map_sub, map_ofNat, toZMod_i17]; decide)
          exact_mod_cast h
        have hr1_lt : ‖r1_17‖ < 1 := by
          rw [r1_17_eq, norm_neg, norm_pow]
          nlinarith [norm_nonneg (4 - (i17 : ℚ_[17]))]
        have hlt : ‖-(r1_17 * x'⁻¹)‖ < 1 := by
          rw [norm_neg, norm_mul, norm_inv]
          have hinv : ‖x'‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
          calc ‖r1_17‖ * ‖x'‖⁻¹ ≤ ‖r1_17‖ * 1 :=
                mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
            _ < 1 := by linarith
        obtain ⟨s, hs⟩ := isSquare_one_add_of_norm_lt_one hlt
        have hxx : x' * (x' - r1_17) = (x' * s) ^ 2 := by
          have h1 : 1 - r1_17 * x'⁻¹ = s * s := by
            simpa [sub_eq_add_neg] using hs
          calc x' * (x' - r1_17) = x' ^ 2 * (1 - r1_17 * x'⁻¹) := by field_simp [hx'0]
            _ = x' ^ 2 * (s * s) := by rw [h1]
            _ = (x' * s) ^ 2 := by ring
        have hxs0 : x' * s ≠ 0 := by
          intro h0
          rw [h0, zero_pow two_ne_zero] at hxx
          rw [hxx, zero_mul] at heq'
          exact hy'0 (sq_eq_zero_iff.mp heq')
        refine ⟨y' / (x' * s), ?_⟩
        rw [← sq, div_pow, ← hxx, heq',
          mul_div_cancel_left₀ _ (by rw [hxx]; exact pow_ne_zero 2 hxs0)]

/-- `embNeg i = −i17` is a nonzero square in `ℚ_[17]` (`−4 ≡ 13 = 8²`). -/
theorem isSquare_embNeg_gI : IsSquare (embNeg (gaussIntToQuad gI)) := by
  have h : embNeg (gaussIntToQuad gI) = ((-i17 : ℤ_[17]) : ℚ_[17]) := by
    rw [embNeg_mk]; simp
  rw [h]
  exact isSquare_of_toZMod_eq_sq (c := 8) (by decide) (by
    simp only [map_neg, toZMod_i17]; decide)

/-- `embNeg (4 − i) = 4 + i17` is a nonzero square in `ℚ_[17]` (`4 + 4 = 8 = 5²`). -/
theorem isSquare_embNeg_gFourMinusI : IsSquare (embNeg (gaussIntToQuad gFourMinusI)) := by
  have h : embNeg (gaussIntToQuad gFourMinusI) = ((4 + i17 : ℤ_[17]) : ℚ_[17]) := by
    rw [embNeg_mk, PadicInt.coe_add, padicInt_coe_ofNat]
    norm_num
  rw [h]
  exact isSquare_of_toZMod_eq_sq (c := 5) (by decide) (by
    simp only [map_add, map_ofNat, toZMod_i17]; decide)

/-- `embNeg (1 + i) = 1 − i17` is a 17-adic unit that is NOT a square (`1 − 4 ≡ 14`, non-square mod 17). -/
theorem not_isSquare_embNeg_gOnePlusI : ¬ IsSquare (embNeg (gaussIntToQuad gOnePlusI)) := by
  rintro ⟨z, hz⟩
  have h1 : embNeg (gaussIntToQuad gOnePlusI) = ((1 - i17 : ℤ_[17]) : ℚ_[17]) := by
    rw [embNeg_mk]; simp
  rw [h1] at hz
  have hnorm1 : ‖(1 - i17 : ℤ_[17])‖ = 1 :=
    (toZMod_ne_zero_iff_norm_eq_one (1 - i17)).mp (by
      simp only [map_sub, map_one, toZMod_i17]; decide)
  have hznorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      have h := congrArg norm hz
      rw [norm_mul, ← sq, ← PadicInt.norm_def, hnorm1] at h
      exact h.symm
    nlinarith [norm_nonneg z]
  let zZ : ℤ_[17] := ⟨z, hznorm.le⟩
  have hzZ : (1 - i17 : ℤ_[17]) = zZ * zZ := by
    apply Subtype.ext
    change ((1 - i17 : ℤ_[17]) : ℚ_[17]) = z * z
    exact hz
  have hmod := congrArg PadicInt.toZMod hzZ
  simp only [map_sub, map_one, map_mul, toZMod_i17] at hmod
  have hno : ∀ c : ZMod 17, (1 - 4 : ZMod 17) ≠ c * c := by decide
  exact hno (PadicInt.toZMod zZ) hmod

/-- `v₁₇(embNeg (4 + i)) = 1`. -/
theorem valuation_embNeg_gFourPlusI :
    Padic.valuation (embNeg (gaussIntToQuad gFourPlusI)) = 1 := by
  have h4p : embNeg (gaussIntToQuad gFourPlusI) = ((4 - i17 : ℤ_[17]) : ℚ_[17]) := by
    rw [embNeg_mk, PadicInt.coe_sub, padicInt_coe_ofNat]
    norm_num
  have hprod : (4 - i17 : ℤ_[17]) * (4 + i17 : ℤ_[17]) = ((17 : ℕ) : ℤ_[17]) := by
    push_cast
    linear_combination -i17_sq
  have h4m_norm : ‖(4 + i17 : ℤ_[17])‖ = 1 :=
    (toZMod_ne_zero_iff_norm_eq_one (4 + i17)).mp (by
      simp only [map_add, map_ofNat, toZMod_i17]; decide)
  have h4m_ne : (4 + i17 : ℤ_[17]) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h4m_norm; norm_num at h4m_norm
  have h4m_val : (4 + i17 : ℤ_[17]).valuation = 0 := by
    by_contra hne
    have hpos : 1 ≤ (4 + i17 : ℤ_[17]).valuation := Nat.one_le_iff_ne_zero.mpr hne
    have hle := (PadicInt.norm_le_pow_iff_le_valuation (4 + i17) h4m_ne 1).mpr hpos
    rw [h4m_norm] at hle
    norm_num at hle
  have h4p_ne : (4 - i17 : ℤ_[17]) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (by norm_num : (0 : ℤ_[17]) ≠ ((17 : ℕ) : ℤ_[17])) hprod
  have hval_prod := congrArg PadicInt.valuation hprod
  rw [PadicInt.valuation_mul h4p_ne h4m_ne, h4m_val, add_zero, PadicInt.valuation_p] at hval_prod
  rw [h4p, PadicInt.valuation_coe, hval_prod]
  rfl

/-- `v₁₇(embNeg (1 + i)) = 0`. -/
theorem valuation_embNeg_gOnePlusI :
    Padic.valuation (embNeg (gaussIntToQuad gOnePlusI)) = 0 := by
  have h1 : embNeg (gaussIntToQuad gOnePlusI) = ((1 - i17 : ℤ_[17]) : ℚ_[17]) := by
    rw [embNeg_mk]; simp
  have hnorm : ‖(1 - i17 : ℤ_[17])‖ = 1 :=
    (toZMod_ne_zero_iff_norm_eq_one (1 - i17)).mp (by
      simp only [map_sub, map_one, toZMod_i17]; decide)
  have hne : (1 - i17 : ℤ_[17]) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hval : (1 - i17 : ℤ_[17]).valuation = 0 := by
    by_contra hne0
    have hpos : 1 ≤ (1 - i17 : ℤ_[17]).valuation := Nat.one_le_iff_ne_zero.mpr hne0
    have hle := (PadicInt.norm_le_pow_iff_le_valuation (1 - i17) hne 1).mpr hpos
    rw [hnorm] at hle
    norm_num at hle
  rw [h1, PadicInt.valuation_coe, hval]
  rfl

open scoped Classical in
/-- **After imposing the 17-adic condition, `psi17 m` lies in `{1, [i], [4 − i], [i(4 − i)]}`.** -/
theorem psi17_mem_four_of_mem_selmerGroup₂ {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)]
    {m : curve17a1Model.toAffine.M} (hm : m ∈ curve17a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) :
    psi17 m = 1 ∨ psi17 m = clsI ∨ psi17 m = cls4mI ∨ psi17 m = clsI * cls4mI := by
  have hmA := selmerGroup₂_curve17a1Model_le_selmerGroupA Loc hm
  obtain ⟨bI, b2, b4p, b4m, hpsi_orig⟩ := psi17_mem_gen_of_mem_selmerGroupA hmA
  have hloc17 := ((curve17a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1 placeSeventeen
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  have hsq_u : IsSquare (embNeg (projK17 (u : curve17a1Model.toAffine.A))) :=
    isSquare_evR2_of_localCondition hloc17
  let g1 : GaussianInt := if bI then gI else 1
  let g2 : GaussianInt := if b2 then gOnePlusI else 1
  let g3 : GaussianInt := if b4p then gFourPlusI else 1
  let g4 : GaussianInt := if b4m then gFourMinusI else 1
  have hg1 : g1 ≠ 0 := by dsimp [g1]; cases bI <;> decide
  have hg2 : g2 ≠ 0 := by dsimp [g2]; cases b2 <;> decide
  have hg3 : g3 ≠ 0 := by dsimp [g3]; cases b4p <;> decide
  have hg4 : g4 ≠ 0 := by dsimp [g4]; cases b4m <;> decide
  let prodG : GaussianInt := g1 * g2 * g3 * g4
  have hprodG_ne : prodG ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hg1 hg2) hg3) hg4
  have hmk_prod : mkGaussModSq prodG hprodG_ne = genProd bI b2 b4p b4m := by
    have h1 : mkGaussModSq g1 hg1 = if bI then clsI else 1 := by
      dsimp [g1]; cases bI <;> simp [clsI, mkGaussModSq_one]
    have h2 : mkGaussModSq g2 hg2 = if b2 then cls1pI else 1 := by
      dsimp [g2]; cases b2 <;> simp [cls1pI, mkGaussModSq_one]
    have h3 : mkGaussModSq g3 hg3 = if b4p then cls4pI else 1 := by
      dsimp [g3]; cases b4p <;> simp [cls4pI, mkGaussModSq_one]
    have h4 : mkGaussModSq g4 hg4 = if b4m then cls4mI else 1 := by
      dsimp [g4]; cases b4m <;> simp [cls4mI, mkGaussModSq_one]
    dsimp [prodG, genProd]
    rw [mkGaussModSq_mul (mul_ne_zero (mul_ne_zero hg1 hg2) hg3) hg4,
      mkGaussModSq_mul (mul_ne_zero hg1 hg2) hg3, mkGaussModSq_mul hg1 hg2, h1, h2, h3, h4]
  have hpsi := hpsi_orig
  rw [← hmk_prod, psi17_mk, mkGaussModSq, QuotientGroup.eq] at hpsi
  obtain ⟨z, hz⟩ := hpsi
  have hval_eq : gaussIntToQuad prodG =
      projK17 (u : curve17a1Model.toAffine.A) * (z : K17) ^ 2 := by
    have hz' : Units.mk0 (gaussIntToQuad prodG)
          ((map_ne_zero_iff _ gaussIntToQuad_injective).mpr hprodG_ne) =
        Units.map projK17.toRingHom.toMonoidHom u * z ^ 2 := by
      have h : z ^ 2 = (Units.map projK17.toRingHom.toMonoidHom u)⁻¹ *
          Units.mk0 (gaussIntToQuad prodG) _ := hz
      rw [h, mul_inv_cancel_left]
    have hv := congrArg Units.val hz'
    simpa [Units.val_pow_eq_pow_val] using hv
  have hsq_prod : IsSquare (embNeg (gaussIntToQuad prodG)) := by
    rw [hval_eq, map_mul, map_pow]
    obtain ⟨s, hs⟩ := hsq_u
    exact ⟨s * embNeg (z : K17), by rw [hs]; ring⟩
  have hsq_rem : IsSquare (embNeg (gaussIntToQuad (g2 * g3))) := by
    have hfactor : embNeg (gaussIntToQuad prodG) =
        embNeg (gaussIntToQuad g1) * embNeg (gaussIntToQuad g4) *
        embNeg (gaussIntToQuad (g2 * g3)) := by
      dsimp [prodG]
      simp only [map_mul]
      ring
    have hsqI : IsSquare (embNeg (gaussIntToQuad g1)) := by
      dsimp [g1]; cases bI
      · exact ⟨1, by simp⟩
      · exact isSquare_embNeg_gI
    have hsq4m : IsSquare (embNeg (gaussIntToQuad g4)) := by
      dsimp [g4]; cases b4m
      · exact ⟨1, by simp⟩
      · exact isSquare_embNeg_gFourMinusI
    have hneI : embNeg (gaussIntToQuad g1) ≠ 0 := embNeg_gaussInt_ne_zero hg1
    have hne4m : embNeg (gaussIntToQuad g4) ≠ 0 := embNeg_gaussInt_ne_zero hg4
    obtain ⟨s, hs⟩ := hsq_prod
    obtain ⟨s1, hs1⟩ := hsqI
    obtain ⟨s2, hs2⟩ := hsq4m
    have hs1_ne : s1 ≠ 0 := by rintro rfl; rw [mul_zero] at hs1; exact hneI hs1
    have hs2_ne : s2 ≠ 0 := by rintro rfl; rw [mul_zero] at hs2; exact hne4m hs2
    refine ⟨s / (s1 * s2), ?_⟩
    rw [hfactor, hs1, hs2] at hs
    field_simp [hs1_ne, hs2_ne]
    linear_combination hs
  have hb4p_false : b4p = false := by
    by_contra hb4p
    have hb4p' : b4p = true := Bool.eq_true_of_not_eq_false hb4p
    have hg3_eq : g3 = gFourPlusI := by dsimp [g3]; rw [hb4p']; simp
    rw [hg3_eq] at hsq_rem
    obtain ⟨w, hw⟩ := hsq_rem
    have hne1 : embNeg (gaussIntToQuad g2) ≠ 0 := embNeg_gaussInt_ne_zero hg2
    have hne4p : embNeg (gaussIntToQuad gFourPlusI) ≠ 0 := embNeg_gaussInt_ne_zero gFourPlusI_ne_zero
    have hval_lhs : Padic.valuation (embNeg (gaussIntToQuad (g2 * gFourPlusI))) = 1 := by
      rw [map_mul, map_mul, Padic.valuation_mul hne1 hne4p, valuation_embNeg_gFourPlusI]
      dsimp [g2]
      cases b2
      · simp
      · simp [valuation_embNeg_gOnePlusI]
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [mul_zero, map_mul, map_mul] at hw
      exact mul_ne_zero hne1 hne4p hw
    have hval_rhs : Padic.valuation (w * w) = 2 * Padic.valuation w := by
      rw [Padic.valuation_mul hw0 hw0]; omega
    rw [hw, hval_rhs] at hval_lhs
    omega
  have hb2_false : b2 = false := by
    by_contra hb2
    have hb2' : b2 = true := Bool.eq_true_of_not_eq_false hb2
    have hg2_eq : g2 = gOnePlusI := by dsimp [g2]; rw [hb2']; simp
    have hg3_eq : g3 = 1 := by dsimp [g3]; rw [hb4p_false]; simp
    rw [hg2_eq, hg3_eq, mul_one] at hsq_rem
    exact not_isSquare_embNeg_gOnePlusI hsq_rem
  rw [hpsi_orig, hb2_false, hb4p_false]
  cases bI <;> cases b4m <;> simp [genProd, k17_one_mul, k17_mul_one]

end Local17

/-! ### 6. Local condition at `ℚ₂` modulo 16: eliminating `[(1, i)]` -/

section Local2

theorem uI17_mul_inv :
    (1 + algebraMap ℚ curve17a1Model.toAffine.A (79 / 2312) *
        AdjoinRoot.root curve17a1Model.toAffine.f -
      algebraMap ℚ curve17a1Model.toAffine.A (7 / 2312) *
        AdjoinRoot.root curve17a1Model.toAffine.f ^ 2) *
    (1 + algebraMap ℚ curve17a1Model.toAffine.A (401 / 2312) *
        AdjoinRoot.root curve17a1Model.toAffine.f +
      algebraMap ℚ curve17a1Model.toAffine.A (23 / 2312) *
        AdjoinRoot.root curve17a1Model.toAffine.f ^ 2) = 1 := by
  set T := AdjoinRoot.root curve17a1Model.toAffine.f
  have hT : T ^ 3 + 30 * T ^ 2 + 289 * T = 0 := by
    have h : aeval T (X ^ 3 + C 30 * X ^ 2 + C 289 * X : ℚ[X]) = 0 := by
      rw [← f_curve17a1Model]
      exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat] at h
    exact h
  set inv2312 : curve17a1Model.toAffine.A := algebraMap ℚ _ (1 / 2312)
  have h2312 : 2312 * inv2312 = 1 := by
    rw [← map_ofNat (algebraMap ℚ _) 2312, ← map_mul]; norm_num
  have h79 : algebraMap ℚ curve17a1Model.toAffine.A (79 / 2312) = 79 * inv2312 := by
    rw [div_eq_mul_inv, map_mul, map_ofNat, ← one_div]
  have h7 : algebraMap ℚ curve17a1Model.toAffine.A (7 / 2312) = 7 * inv2312 := by
    rw [div_eq_mul_inv, map_mul, map_ofNat, ← one_div]
  have h401 : algebraMap ℚ curve17a1Model.toAffine.A (401 / 2312) = 401 * inv2312 := by
    rw [div_eq_mul_inv, map_mul, map_ofNat, ← one_div]
  have h23 : algebraMap ℚ curve17a1Model.toAffine.A (23 / 2312) = 23 * inv2312 := by
    rw [div_eq_mul_inv, map_mul, map_ofNat, ← one_div]
  rw [h79, h7, h401, h23]
  linear_combination
    inv2312 ^ 2 * (-161 * T + 3840) * hT -
    inv2312 * (480 * T + 16 * T ^ 2) * h2312

/-- The explicit unit `uI17 = 1 + (79/2312) T − (7/2312) T²` of `curve17a1Model.toAffine.A`,
corresponding to `(1, i) ∈ ℚ × K17`. -/
noncomputable def uI17 : curve17a1Model.toAffine.Aˣ where
  val := 1 + algebraMap ℚ _ (79 / 2312) * AdjoinRoot.root curve17a1Model.toAffine.f -
    algebraMap ℚ _ (7 / 2312) * AdjoinRoot.root curve17a1Model.toAffine.f ^ 2
  inv := 1 + algebraMap ℚ _ (401 / 2312) * AdjoinRoot.root curve17a1Model.toAffine.f +
    algebraMap ℚ _ (23 / 2312) * AdjoinRoot.root curve17a1Model.toAffine.f ^ 2
  val_inv := uI17_mul_inv
  inv_val := by rw [mul_comm]; exact uI17_mul_inv

theorem val_uI17 :
    (uI17 : curve17a1Model.toAffine.A) =
      1 + algebraMap ℚ _ (79 / 2312) * AdjoinRoot.root curve17a1Model.toAffine.f -
        algebraMap ℚ _ (7 / 2312) * AdjoinRoot.root curve17a1Model.toAffine.f ^ 2 := rfl

theorem projFactor_zero_uI17 :
    AdjoinRoot.projFactor curve17a1Model.toAffine.f_ne_zero curve17a1Model.toAffine.squarefree_f
      factorZero17 (uI17 : curve17a1Model.toAffine.A) = 1 := by
  have hr : AdjoinRoot.projFactor curve17a1Model.toAffine.f_ne_zero
      curve17a1Model.toAffine.squarefree_f factorZero17
      (AdjoinRoot.root curve17a1Model.toAffine.f) = 0 := by
    rw [← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    have h := AdjoinRoot.eval₂_root (factorZero17 : ℚ[X])
    rw [show (factorZero17 : ℚ[X]) = X from rfl, eval₂_X] at h
    exact h
  rw [val_uI17, map_sub, map_add, map_one, map_mul, map_mul, map_pow, hr]
  simp

theorem projK17_uI17 :
    projK17 (uI17 : curve17a1Model.toAffine.A) = quadI := by
  have hr : projK17 (AdjoinRoot.root curve17a1Model.toAffine.f) =
      AdjoinRoot.root (factorQuad17 : ℚ[X]) := by
    rw [projK17, ← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
  have h79 : projK17 (algebraMap ℚ _ (79 / 2312)) = 79 / 2312 := by
    rw [AlgHom.commutes, map_div₀, map_ofNat, map_ofNat]
  have h7 : projK17 (algebraMap ℚ _ (7 / 2312)) = 7 / 2312 := by
    rw [AlgHom.commutes, map_div₀, map_ofNat, map_ofNat]
  rw [val_uI17, map_sub, map_add, map_one, map_mul, map_mul, map_pow, hr, h79, h7, quadI]
  have h8 : (8 : K17) ≠ 0 := by norm_num
  have h2312 : (2312 : K17) ≠ 0 := by norm_num
  field_simp [h8, h2312]
  linear_combination -56 * root_factorQuad17_eq

theorem psi17_uI17 :
    psi17 (QuotientGroup.mk uI17 : curve17a1Model.toAffine.M) = clsI := by
  rw [psi17_mk, clsI, mkGaussModSq]
  congr 1
  apply Units.ext
  exact projK17_uI17.trans gaussIntToQuad_gI.symm

theorem normM_uI17 :
    curve17a1Model.toAffine.normM (QuotientGroup.mk uI17 : curve17a1Model.toAffine.M) = 1 := by
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  refine ⟨1, ?_⟩
  change (1 : ℚ) ^ 2 = Algebra.norm ℚ (uI17 : curve17a1Model.toAffine.A)
  rw [one_pow]
  have hprod := AdjoinRoot.norm_eq_prod_norm_projFactor curve17a1Model.toAffine.f_ne_zero
    curve17a1Model.toAffine.squarefree_f (uI17 : curve17a1Model.toAffine.A)
  have huniv : (Finset.univ : Finset curve17a1Model.toAffine.f.Factors) =
      {factorZero17, factorQuad17} := rfl
  rw [huniv, Finset.prod_pair factorZero17_ne_factorQuad17, projFactor_zero_uI17, map_one,
    one_mul] at hprod
  rw [hprod]
  have hproj : projK17 (uI17 : curve17a1Model.toAffine.A) =
      AdjoinRoot.of (factorQuad17 : ℚ[X]) (-1 / 8) *
        (AdjoinRoot.of (factorQuad17 : ℚ[X]) (-15) - AdjoinRoot.root (factorQuad17 : ℚ[X])) := by
    rw [projK17_uI17, quadI]
    have h1 : AdjoinRoot.of (factorQuad17 : ℚ[X]) (-1 / 8) = -1 / 8 := by
      rw [map_div₀, map_neg, map_one, map_ofNat]
    have h2 : AdjoinRoot.of (factorQuad17 : ℚ[X]) (-15) = -15 := by
      rw [map_neg, map_ofNat]
    rw [h1, h2]
    ring
  rw [show AdjoinRoot.projFactor curve17a1Model.toAffine.f_ne_zero
      curve17a1Model.toAffine.squarefree_f factorQuad17 (uI17 : curve17a1Model.toAffine.A) =
      AdjoinRoot.of (factorQuad17 : ℚ[X]) (-1 / 8) *
        (AdjoinRoot.of (factorQuad17 : ℚ[X]) (-15) - AdjoinRoot.root (factorQuad17 : ℚ[X]))
    from hproj]
  rw [map_mul, AdjoinRoot.norm_algebraMap_sub_root factorQuad17.monic, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis factorQuad17.irreducible.ne_zero).basis,
    Fintype.card_fin, AdjoinRoot.powerBasis_dim]
  rw [show (factorQuad17 : ℚ[X]) = quad17 from rfl, natDegree_quad17]
  simp only [quad17, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  norm_num

/-! #### Elementary modulo-16 arithmetic (one-variable `decide`s only) -/

private theorem mod16_neg_one_not_sq : ∀ x : ZMod 16, x ^ 2 ≠ -1 := by decide
private theorem mod16_eight_cases : ∀ x : ZMod 16, 8 * x = 0 ∨ 8 * x = 8 := by decide
private theorem mod16_four_sq_cases : ∀ x : ZMod 16, 4 * x ^ 2 = 0 ∨ 4 * x ^ 2 = 4 := by decide
private theorem mod16_eight_sq_iff : ∀ x : ZMod 16, 8 * x = 0 ↔ 8 * x ^ 2 = 0 := by decide
private theorem mod16_exists_two_mul : ∀ x : ZMod 16, 8 * x = 0 → ∃ y : ZMod 16, x = 2 * y := by
  decide

private theorem mod16_two_mul_sq_even (a d : ZMod 16)
    (h : 2 * a ^ 2 = d ^ 2 ∨ 2 * a ^ 2 = -(d ^ 2)) : 8 * a = 0 ∧ 8 * d = 0 := by
  have h4 : 8 * a ^ 2 = 4 * d ^ 2 ∨ 8 * a ^ 2 = -(4 * d ^ 2) := by
    rcases h with h | h
    · left; linear_combination 4 * h
    · right; linear_combination 4 * h
  have ha_cases := mod16_eight_cases (a ^ 2)
  have hd_cases := mod16_four_sq_cases d
  have h8a : 8 * a ^ 2 = 0 := by
    rcases ha_cases with h1 | h1 <;> rcases hd_cases with h2 | h2 <;> rcases h4 with h3 | h3
    all_goals try exact h1
    all_goals rw [h1, h2] at h3
    all_goals exact absurd h3 (by decide)
  have h4d : 4 * d ^ 2 = 0 := by
    rcases hd_cases with h2 | h2
    · exact h2
    · rcases h4 with h3 | h3 <;> rw [h8a, h2] at h3 <;> exact absurd h3 (by decide)
  have h8d : 8 * d ^ 2 = 0 := by linear_combination 2 * h4d
  exact ⟨(mod16_eight_sq_iff a).mpr h8a, (mod16_eight_sq_iff d).mpr h8d⟩

private theorem mod16_point17_even (a b c d : ZMod 16)
    (h1 : a ^ 2 - b ^ 2 + 8 * d ^ 2 = 0) (h2 : -(2 * a * b) = c ^ 2 + 15 * d ^ 2) :
    8 * a = 0 ∧ 8 * b = 0 ∧ 8 * c = 0 ∧ 8 * d = 0 := by
  have h2_4 : 8 * a * b = 4 * c ^ 2 - 4 * d ^ 2 := by
    have hmul : -(8 * a * b) = 4 * c ^ 2 + 60 * d ^ 2 := by linear_combination 4 * h2
    linear_combination hmul + (a * b) * (by decide : (16 : ZMod 16) = 0) +
      d ^ 2 * (by decide : (64 : ZMod 16) = 0)
  have hab_or : 8 * a = 0 ∨ 8 * b = 0 := by
    by_contra hnot
    push Not at hnot
    have ha8 : 8 * a = 8 := (mod16_eight_cases a).resolve_left hnot.1
    have hb8 : 8 * b = 8 := (mod16_eight_cases b).resolve_left hnot.2
    have hab8 : 8 * a * b = 8 := by rw [ha8, hb8]
    rw [hab8] at h2_4
    rcases mod16_four_sq_cases c with hc | hc <;> rcases mod16_four_sq_cases d with hd | hd <;>
      rw [hc, hd] at h2_4 <;> exact absurd h2_4 (by decide)
  have h1_8 : 8 * a ^ 2 = 8 * b ^ 2 := by
    linear_combination 8 * h1 - d ^ 2 * (by decide : (64 : ZMod 16) = 0)
  have ha0 : 8 * a = 0 := by
    rcases hab_or with ha | hb
    · exact ha
    · exact (mod16_eight_sq_iff a).mpr (h1_8.trans ((mod16_eight_sq_iff b).mp hb))
  have hb0 : 8 * b = 0 := (mod16_eight_sq_iff b).mpr (h1_8.symm.trans ((mod16_eight_sq_iff a).mp ha0))
  obtain ⟨a', rfl⟩ := mod16_exists_two_mul a ha0
  obtain ⟨b', rfl⟩ := mod16_exists_two_mul b hb0
  have hd_eq : 8 * d ^ 2 = 4 * b' ^ 2 - 4 * a' ^ 2 := by linear_combination h1
  have hd0 : 8 * d = 0 := by
    refine (mod16_eight_sq_iff d).mpr ?_
    rcases mod16_eight_cases (d ^ 2) with hd | hd
    · exact hd
    · rw [hd] at hd_eq
      rcases mod16_four_sq_cases b' with hb' | hb' <;>
        rcases mod16_four_sq_cases a' with ha' | ha' <;>
        rw [hb', ha'] at hd_eq <;> exact absurd hd_eq (by decide)
  have hc0 : 8 * c = 0 := by
    refine (mod16_eight_sq_iff c).mpr ?_
    have h8d2 : 8 * d ^ 2 = 0 := (mod16_eight_sq_iff d).mp hd0
    have hmul : -(16 * (2 * a') * (2 * b')) = 8 * c ^ 2 + 120 * d ^ 2 := by
      linear_combination 8 * h2
    have h16 : (16 : ZMod 16) = 0 := by decide
    have h120 : (120 : ZMod 16) = 8 := by decide
    rw [h16, zero_mul, zero_mul, neg_zero, h120, h8d2, add_zero] at hmul
    exact hmul.symm
  exact ⟨ha0, hb0, hc0, hd0⟩

/-! #### Valuation-ring obstruction over any `ℚ`-field with `O →+* ZMod 16` -/

private theorem neg_one_not_sq_of_mod16 {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 16) (w : L) : w ^ 2 ≠ -1 := by
  intro hw
  rcases O.mem_or_inv_mem w with h | h
  · let wO : O := ⟨w, h⟩
    have e : wO ^ 2 = -1 := Subtype.ext (by simpa [wO] using hw)
    have E := congrArg ρ e
    simp only [map_pow, map_neg, map_one] at E
    exact mod16_neg_one_not_sq _ E
  · have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    let wO : O := ⟨w⁻¹, h⟩
    have e : wO ^ 2 = -1 := by
      apply Subtype.ext
      change (w⁻¹) ^ 2 = -1
      rw [inv_pow, hw, inv_neg, inv_one]
    have E := congrArg ρ e
    simp only [map_pow, map_neg, map_one] at E
    exact mod16_neg_one_not_sq _ E

private theorem no_two_mul_sq_of_mod16 {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 16) (A D : L) (hD : D ≠ 0)
    (h : 2 * A ^ 2 = D ^ 2 ∨ 2 * A ^ 2 = -(D ^ 2)) : False := by
  obtain ⟨t, ha, -, -, hd, hone⟩ := TauTrack.S52.exists_scaling O A A A D hD
  let a : O := ⟨A * t, ha⟩
  let d : O := ⟨D * t, hd⟩
  have e : 2 * a ^ 2 = d ^ 2 ∨ 2 * a ^ 2 = -(d ^ 2) := by
    rcases h with h | h
    · left; apply Subtype.ext; push_cast
      change 2 * (A * t) ^ 2 = (D * t) ^ 2; linear_combination t ^ 2 * h
    · right; apply Subtype.ext; push_cast
      change 2 * (A * t) ^ 2 = -((D * t) ^ 2); linear_combination t ^ 2 * h
  have E : 2 * (ρ a) ^ 2 = (ρ d) ^ 2 ∨ 2 * (ρ a) ^ 2 = -((ρ d) ^ 2) := by
    rcases e with e | e
    · left; simpa [map_mul, map_pow, map_ofNat] using congrArg ρ e
    · right; simpa [map_mul, map_pow, map_ofNat, map_neg] using congrArg ρ e
  obtain ⟨Ha, Hd⟩ := mod16_two_mul_sq_even _ _ E
  have h81 : (8 : ZMod 16) * 1 ≠ 0 := by decide
  rcases hone with h1 | h1 | h1 | h1
  · exact h81 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h1.symm]; exact Ha)
  · exact h81 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h1.symm]; exact Ha)
  · exact h81 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h1.symm]; exact Ha)
  · exact h81 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h1.symm]; exact Hd)

private theorem no_point17_of_mod16 {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 16) (A B C D : L) (hD : D ≠ 0)
    (h1 : A ^ 2 - B ^ 2 + 8 * D ^ 2 = 0) (h2 : -(2 * A * B) = C ^ 2 + 15 * D ^ 2) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := TauTrack.S52.exists_scaling O A B C D hD
  let a : O := ⟨A * t, ha⟩
  let b : O := ⟨B * t, hb⟩
  let c : O := ⟨C * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e1 : a ^ 2 - b ^ 2 + 8 * d ^ 2 = 0 := by
    apply Subtype.ext; push_cast
    change (A * t) ^ 2 - (B * t) ^ 2 + 8 * (D * t) ^ 2 = 0
    linear_combination t ^ 2 * h1
  have e2 : -(2 * a * b) = c ^ 2 + 15 * d ^ 2 := by
    apply Subtype.ext; push_cast
    change -(2 * (A * t) * (B * t)) = (C * t) ^ 2 + 15 * (D * t) ^ 2
    linear_combination t ^ 2 * h2
  have E1 := congrArg ρ e1
  have E2 := congrArg ρ e2
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_zero] at E1 E2
  obtain ⟨Ha, Hb, Hc, Hd⟩ := mod16_point17_even _ _ _ _ E1 E2
  have h81 : (8 : ZMod 16) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h81 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h81 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h81 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h81 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

section OverL

variable (L : Type*) [Field L] [Algebra ℚ L]

/-- The quadratic algebra `L[X] / (X² + 1)`. -/
abbrev QuadL : Type _ := AdjoinRoot (X ^ 2 + 1 : L[X])

/-- The canonical root `I_L` of `X² + 1` in `QuadL L`. -/
noncomputable abbrev I_L : QuadL L := AdjoinRoot.root (X ^ 2 + 1 : L[X])

omit [Algebra ℚ L] in
theorem I_L_sq : (I_L L) ^ 2 = -1 := by
  have h : aeval (I_L L) (X ^ 2 + 1 : L[X]) = 0 :=
    (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, aeval_X, map_one] at h
  linear_combination h

omit [Algebra ℚ L] in
theorem exists_coords_QuadL (s : QuadL L) :
    ∃ A B : L, s = algebraMap L (QuadL L) A + algebraMap L (QuadL L) B * I_L L := by
  have hmonic : (X ^ 2 + 1 : L[X]).Monic := by monicity!
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk (X ^ 2 + 1 : L[X]) (p %ₘ (X ^ 2 + 1 : L[X])) =
      AdjoinRoot.mk (X ^ 2 + 1 : L[X]) p := by
    have h := AdjoinRoot.mk_leftInverse hmonic (AdjoinRoot.mk (X ^ 2 + 1 : L[X]) p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg2 : (X ^ 2 + 1 : L[X]).natDegree = 2 := by compute_degree!
  have hne1 : (X ^ 2 + 1 : L[X]) ≠ 1 := fun h => by
    rw [h, natDegree_one] at hdeg2; exact absurd hdeg2 (by norm_num)
  set q := p %ₘ (X ^ 2 + 1 : L[X]) with hq_def
  have hlt : q.natDegree < 2 := by
    have h := natDegree_modByMonic_lt p hmonic hne1
    rw [← hq_def] at h
    omega
  let c0 : L := q.coeff 0
  let c1 : L := q.coeff 1
  have hq : q = C c1 * X + C c0 := by
    ext n
    rcases n with _ | _ | n
    · simp [c0]
    · simp [c1]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2)]
      simp
  refine ⟨c0, c1, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  ring

omit [Algebra ℚ L] in
theorem coords_eq_zero_QuadL (A B : L)
    (h : algebraMap L (QuadL L) A + algebraMap L (QuadL L) B * I_L L = 0) :
    A = 0 ∧ B = 0 := by
  have hpoly : AdjoinRoot.mk (X ^ 2 + 1 : L[X]) (C B * X + C A) = 0 := by
    rw [← h]
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hdeg2 : (X ^ 2 + 1 : L[X]).natDegree = 2 := by compute_degree!
  have hdeg_le : (C B * X + C A : L[X]).natDegree ≤ 1 := by compute_degree!
  have hdeg_lt : (C B * X + C A : L[X]).natDegree < (X ^ 2 + 1 : L[X]).natDegree := by omega
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly hdeg_lt
  have h0 := congrArg (fun q : L[X] => q.coeff 0) hz
  have h1 := congrArg (fun q : L[X] => q.coeff 1) hz
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h0 h1
  norm_num at h0 h1
  exact ⟨h0, h1⟩

theorem f_curve17a1Model_baseChange :
    (curve17a1Model.baseChange L).toAffine.f = X ^ 3 + C (30 : L) * X ^ 2 + C (289 : L) * X := by
  rw [baseChange_f, f_curve17a1Model]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  simp only [map_ofNat]

/-- Evaluation at `T = 0`: `(W ⁄ L).A →+* L`. -/
noncomputable def ev0L : (curve17a1Model.baseChange L).toAffine.A →+* L :=
  AdjoinRoot.lift (RingHom.id L) 0 (by
    rw [f_curve17a1Model_baseChange]
    simp)

/-- Projection `T ↦ −15 + 8 I_L`: `(W ⁄ L).A →+* QuadL L`. -/
noncomputable def projQL : (curve17a1Model.baseChange L).toAffine.A →+* QuadL L :=
  AdjoinRoot.lift (algebraMap L (QuadL L)) (-15 + 8 * I_L L) (by
    rw [f_curve17a1Model_baseChange]
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_ofNat]
    linear_combination 64 * (-15 + 8 * I_L L) * I_L_sq L)

theorem ev0L_mapA_uI17 :
    ev0L L (curve17a1Model.toAffine.mapA L (uI17 : curve17a1Model.toAffine.A)) = 1 := by
  have hroot : curve17a1Model.toAffine.mapA L (AdjoinRoot.root curve17a1Model.toAffine.f) =
      AdjoinRoot.root (curve17a1Model.baseChange L).toAffine.f := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  rw [val_uI17, map_sub, map_add, map_one, map_mul, map_mul, map_pow, hroot,
    map_sub, map_add, map_one, map_mul, map_mul, map_pow, ev0L, AdjoinRoot.lift_root]
  simp

theorem projQL_mapA_uI17 :
    projQL L (curve17a1Model.toAffine.mapA L (uI17 : curve17a1Model.toAffine.A)) = I_L L := by
  have hroot : curve17a1Model.toAffine.mapA L (AdjoinRoot.root curve17a1Model.toAffine.f) =
      AdjoinRoot.root (curve17a1Model.baseChange L).toAffine.f := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  have halg : ∀ q : ℚ, projQL L (curve17a1Model.toAffine.mapA L (algebraMap ℚ _ q)) =
      algebraMap ℚ (QuadL L) q := fun q => by
    have hcomp : ((projQL L).comp (curve17a1Model.toAffine.mapA L)).comp
        (algebraMap ℚ curve17a1Model.toAffine.A) = algebraMap ℚ (QuadL L) :=
      RingHom.ext_rat _ _
    exact RingHom.congr_fun hcomp q
  rw [val_uI17, map_sub, map_add, map_one, map_mul, map_mul, map_pow, hroot,
    map_sub, map_add, map_one, map_mul, map_mul, map_pow, halg, halg, projQL, AdjoinRoot.lift_root]
  have h79' : algebraMap ℚ (QuadL L) (79 / 2312) =
      (79 : QuadL L) * algebraMap ℚ (QuadL L) (1 / 2312) := by
    rw [div_eq_mul_inv, map_mul, map_ofNat, ← one_div]
  have h7' : algebraMap ℚ (QuadL L) (7 / 2312) =
      (7 : QuadL L) * algebraMap ℚ (QuadL L) (1 / 2312) := by
    rw [div_eq_mul_inv, map_mul, map_ofNat, ← one_div]
  have h2312 : (2312 : QuadL L) * algebraMap ℚ (QuadL L) (1 / 2312) = 1 := by
    rw [← map_ofNat (algebraMap ℚ (QuadL L)) 2312, ← map_mul]; norm_num
  rw [h79', h7']
  linear_combination
    (-448 * algebraMap ℚ (QuadL L) (1 / 2312)) * I_L_sq L +
    (I_L L - 1) * h2312

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 16)

include ρ

omit [Algebra ℚ L] in
theorem I_L_ne_sq (s : QuadL L) : I_L L ≠ s ^ 2 := by
  intro h
  obtain ⟨A, B, rfl⟩ := exists_coords_QuadL L s
  have hsq : (algebraMap L (QuadL L) A + algebraMap L (QuadL L) B * I_L L) ^ 2 =
      algebraMap L (QuadL L) (A ^ 2 - B ^ 2) + algebraMap L (QuadL L) (2 * A * B) * I_L L := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (algebraMap L (QuadL L) B) ^ 2 * I_L_sq L
  rw [hsq] at h
  have hz : algebraMap L (QuadL L) (A ^ 2 - B ^ 2) +
      algebraMap L (QuadL L) (2 * A * B - 1) * I_L L = 0 := by
    simp only [map_sub, map_mul, map_one, map_ofNat] at h ⊢
    linear_combination -h
  obtain ⟨hre, him⟩ := coords_eq_zero_QuadL L _ _ hz
  have hAB : B = A ∨ B = -A := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hre).symm
  refine no_two_mul_sq_of_mod16 O ρ A 1 one_ne_zero ?_
  rcases hAB with rfl | rfl
  · left; linear_combination him
  · right; linear_combination -him

open scoped Classical in
/-- **The class of `uI17` (`(1, i)`) fails the local condition at any `ℚ`-field with valuation
ring reducing modulo 16** (in particular `ℚ₂`). -/
theorem uI17_notMem_localCondition :
    (QuotientGroup.mk uI17 : curve17a1Model.toAffine.M) ∉
      curve17a1Model.toAffine.localCondition L := by
  have : CharZero L := algebraRat.charZero L
  rw [mem_localCondition_iff, localRes_mk]
  set uL := Units.map (curve17a1Model.toAffine.mapA L).toMonoidHom uI17
  rintro ⟨P, hP⟩
  have hP' : (curve17a1Model.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      QuotientGroup.mk uL := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    have h1 : (QuotientGroup.mk uL : (curve17a1Model.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have hval := congrArg (projQL L) hz
    rw [map_pow] at hval
    have huQ : projQL L (uL : _) = I_L L := projQL_mapA_uI17 L
    rw [huQ] at hval
    exact I_L_ne_sq O ρ _ hval.symm
  · rw [hPt, μ₀_some] at hP'
    by_cases hx0 : x = 0
    · have hfx : (curve17a1Model.baseChange L).toAffine.f.eval x = 0 := by
        rw [hx0, f_curve17a1Model_baseChange]; simp
      rw [μX_of_eval_f_eq_zero hfx] at hP'
      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
      have hu_eq : uL = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hfx).unit * z ^ 2 := by
        have hz' : z ^ 2 = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hfx).unit⁻¹ * uL := hz
        rw [hz', mul_inv_cancel_left]
      have hval := congrArg (fun a : _ˣ => projQL L (a : _)) hu_eq
      simp only [uL, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        projQL_mapA_uI17, Units.val_mul, IsUnit.unit_spec, Units.val_pow_eq_pow_val,
        map_mul, map_pow] at hval
      have hproj0 : projQL L (AdjoinRoot.mk (curve17a1Model.baseChange L).toAffine.f
          (C x - X + (curve17a1Model.baseChange L).toAffine.fCofactor x)) = (4 - I_L L) ^ 2 := by
        rw [hx0, projQL, AdjoinRoot.lift_mk]
        simp only [Affine.fCofactor, map_zero, zero_sub, eval₂_add, eval₂_neg, eval₂_X,
          eval₂_X_pow, eval₂_mul, eval₂_C]
        have ha2 : (curve17a1Model.baseChange L).toAffine.a₂ = 30 := by
          change algebraMap ℚ L 30 = 30; norm_num
        have ha4 : (curve17a1Model.baseChange L).toAffine.a₄ = 289 := by
          change algebraMap ℚ L 289 = 289; norm_num
        rw [ha2, ha4]
        simp only [zero_add, zero_pow two_ne_zero, mul_zero, map_ofNat]
        linear_combination 63 * I_L_sq L
      rw [hproj0, ← mul_pow] at hval
      exact I_L_ne_sq O ρ _ hval
    · have hfx : (curve17a1Model.baseChange L).toAffine.f.eval x ≠ 0 := by
        rw [f_curve17a1Model_baseChange]
        simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
        intro h0
        have hq : x ^ 2 + 30 * x + 289 = 0 := by
          have : x * (x ^ 2 + 30 * x + 289) = 0 := by linear_combination h0
          exact (mul_eq_zero.mp this).resolve_left hx0
        refine neg_one_not_sq_of_mod16 O ρ ((x + 15) / 8) ?_
        have h8 : (8 : L) ≠ 0 := by norm_num
        field_simp
        linear_combination hq
      rw [μX_of_eval_f_ne_zero hfx] at hP'
      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
      have hxT : (isUnit_mk_sub_X_of_eval_f_ne_zero hfx).unit = uL * (z⁻¹) ^ 2 := by
        have hz' : z ^ 2 = (isUnit_mk_sub_X_of_eval_f_ne_zero hfx).unit⁻¹ * uL := hz
        have hmul : (isUnit_mk_sub_X_of_eval_f_ne_zero hfx).unit * z ^ 2 = uL := by
          rw [hz', mul_inv_cancel_left]
        rw [inv_pow, ← hmul, mul_inv_cancel_right]
      set w := (z⁻¹ : (curve17a1Model.baseChange L).toAffine.Aˣ)
      have hxT_val : AdjoinRoot.mk (curve17a1Model.baseChange L).toAffine.f (C x - X) =
          (uL : (curve17a1Model.baseChange L).toAffine.A) * (w : _) ^ 2 := by
        have hv := congrArg Units.val hxT
        simpa [IsUnit.unit_spec, Units.val_mul, Units.val_pow_eq_pow_val] using hv
      have hev0 := congrArg (ev0L L) hxT_val
      have h0_lhs : ev0L L (AdjoinRoot.mk (curve17a1Model.baseChange L).toAffine.f (C x - X)) = x := by
        rw [ev0L, AdjoinRoot.lift_mk]; simp
      rw [h0_lhs, map_mul, map_pow] at hev0
      have hu0 : ev0L L (uL : _) = 1 := ev0L_mapA_uI17 L
      rw [hu0, one_mul] at hev0
      set c0 : L := ev0L L (w : _)
      have hproj := congrArg (projQL L) hxT_val
      have hq_lhs : projQL L (AdjoinRoot.mk (curve17a1Model.baseChange L).toAffine.f (C x - X)) =
          algebraMap L (QuadL L) (x + 15) + algebraMap L (QuadL L) (-8) * I_L L := by
        rw [projQL, AdjoinRoot.lift_mk]
        simp only [eval₂_sub, eval₂_C, eval₂_X, map_add, map_neg, map_ofNat]
        ring
      rw [hq_lhs, map_mul, map_pow] at hproj
      have huQ : projQL L (uL : _) = I_L L := projQL_mapA_uI17 L
      rw [huQ] at hproj
      obtain ⟨A, B, hAB⟩ := exists_coords_QuadL L (projQL L (w : _))
      rw [hAB] at hproj
      have hq_rhs : I_L L * (algebraMap L (QuadL L) A + algebraMap L (QuadL L) B * I_L L) ^ 2 =
          algebraMap L (QuadL L) (-(2 * A * B)) + algebraMap L (QuadL L) (A ^ 2 - B ^ 2) * I_L L := by
        simp only [map_neg, map_sub, map_mul, map_pow, map_ofNat]
        generalize algebraMap L (QuadL L) A = a
        generalize algebraMap L (QuadL L) B = b
        linear_combination (2 * a * b + b ^ 2 * I_L L) * I_L_sq L
      rw [hq_rhs] at hproj
      have hzQ : algebraMap L (QuadL L) (x + 15 + 2 * A * B) +
          algebraMap L (QuadL L) (-8 - (A ^ 2 - B ^ 2)) * I_L L = 0 := by
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hproj ⊢
        linear_combination hproj
      obtain ⟨hre, him⟩ := coords_eq_zero_QuadL L _ _ hzQ
      exact no_point17_of_mod16 O ρ A B c0 1 one_ne_zero
        (by linear_combination -him) (by linear_combination -hre + hev0)

end OverL

/-- The place `2` of `ℚ` (private to avoid clashing with `Selmer19a3.placeTwo`). -/
private noncomputable def placeTwo17 : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

/-- Reduction modulo 16 on the integers of the completion of `ℚ` at 2: `ℤ₂ → ℤ/16`. -/
noncomputable def reductionModSixteen : placeTwo17.adicCompletionIntegers ℚ →+* ZMod 16 :=
  ((ZMod.ringEquivCongr (by norm_num : 2 ^ 4 = 16)).toRingHom.comp
    (PadicInt.toZModPow (p := ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)) 4)).comp
    (RingHomClass.toRingHom (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm)

open scoped Classical in
/-- No 2-Selmer class of `curve17a1Model` maps to `[i]` under `psi17`. -/
theorem psi17_ne_clsI_of_mem_selmerGroup₂ {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)]
    {m : curve17a1Model.toAffine.M} (hm : m ∈ curve17a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) :
    psi17 m ≠ clsI := by
  intro hI
  have hm' := (curve17a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  have hmeq : m = QuotientGroup.mk uI17 :=
    psi17_injective_on_ker_normM hm'.1 normM_uI17 (hI.trans psi17_uI17.symm)
  exact @uI17_notMem_localCondition _ _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo17)
    (placeTwo17.adicCompletionIntegers ℚ) reductionModSixteen (hmeq ▸ hm'.2.1 placeTwo17)

end Local2

/-! ### 7. `#Sel₂ = 2`, `rank 17a1(ℚ) = 0`, `Ш(17a1)[2] = 0`, and unconditional `WeakBSD` -/

open scoped Classical in
/-- **`#Sel₂(curve17a1Model/ℚ) ≤ 2`**, for every auxiliary family `Loc`. -/
theorem card_selmerGroup₂_curve17a1Model_le_two {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (curve17a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ 2 := by
  let S := curve17a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc
  have hfin : Finite S := curve17a1Model.toAffine.finite_selmerGroup₂ Loc
  have hcard_pair : ∀ c : K17ModSq,
      (∀ m : S, psi17 (m : curve17a1Model.toAffine.M) = 1 ∨
        psi17 (m : curve17a1Model.toAffine.M) = c) →
      Nat.card S ≤ 2 := by
    intro c hc
    let f : S → Fin 2 := fun m =>
      if psi17 (m : curve17a1Model.toAffine.M) = 1 then 0 else 1
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ hfeq
      have h1 := ((curve17a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp m₁.property).1
      have h2 := ((curve17a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp m₂.property).1
      apply Subtype.ext
      refine psi17_injective_on_ker_normM h1 h2 ?_
      dsimp [f] at hfeq
      split_ifs at hfeq with hm1 hm2 hm2
      · exact hm1.trans hm2.symm
      · exact absurd hfeq (by decide)
      · exact absurd hfeq (by decide)
      · exact ((hc m₁).resolve_left hm1).trans ((hc m₂).resolve_left hm2).symm
    exact (Nat.card_le_card_of_injective f hf_inj).trans (by simp)
  by_cases h4m : ∃ m₁ : S, psi17 (m₁ : curve17a1Model.toAffine.M) = cls4mI
  · obtain ⟨m₁, hm₁⟩ := h4m
    refine hcard_pair cls4mI fun m => ?_
    rcases psi17_mem_four_of_mem_selmerGroup₂ Loc m.property with h | h | h | h
    · exact Or.inl h
    · exact absurd h (psi17_ne_clsI_of_mem_selmerGroup₂ Loc m.property)
    · exact Or.inr h
    · exfalso
      have hprod : (m₁ : curve17a1Model.toAffine.M) * m ∈ S := S.mul_mem m₁.property m.property
      apply psi17_ne_clsI_of_mem_selmerGroup₂ Loc hprod
      rw [map_mul, hm₁, h, k17_mul_left_comm, cls_sq_eq_one, k17_mul_one]
  · push Not at h4m
    refine hcard_pair (clsI * cls4mI) fun m => ?_
    rcases psi17_mem_four_of_mem_selmerGroup₂ Loc m.property with h | h | h | h
    · exact Or.inl h
    · exact absurd h (psi17_ne_clsI_of_mem_selmerGroup₂ Loc m.property)
    · exact absurd h (h4m m)
    · exact Or.inr h

theorem nonsingular_T0_curve17a1Model : curve17a1Model.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff']
  norm_num

/-- The rational 2-torsion point `T₀ = (0, 0)` on `curve17a1Model`. -/
noncomputable def T0_curve17a1Model : curve17a1Model.toAffine.Point :=
  .some 0 0 nonsingular_T0_curve17a1Model

theorem T0_curve17a1Model_ne_zero : T0_curve17a1Model ≠ 0 := Point.some_ne_zero _

theorem two_nsmul_T0_curve17a1Model [DecidableEq ℚ] :
    2 • T0_curve17a1Model = 0 := by
  rw [two_nsmul, T0_curve17a1Model, Point.add_self_of_Y_eq (by simp [Affine.negY])]

section RankClassical
noncomputable local instance (priority := high) : DecidableEq ℚ :=
  fun a b => Classical.propDecidable (a = b)

private theorem card_range_μ_curve17a1Model_le_two_cl :
    Nat.card (μ (W := curve17a1Model.toAffine)).range ≤ 2 := by
  have : Finite (curve17a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ)) :=
    curve17a1Model.toAffine.finite_selmerGroup₂ _
  exact (Subgroup.card_le_of_le
    (curve17a1Model.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ))).trans
    (card_selmerGroup₂_curve17a1Model_le_two (fun _ : Unit => ℝ))

private theorem two_le_card_ker_nsmul_two_curve17a1Model_cl :
    2 ≤ Nat.card (nsmulAddMonoidHom (α := curve17a1Model.toAffine.Point) 2).ker := by
  have hfg : AddGroup.FG curve17a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve17a1Model.toAffine)
  have hfin_sel : Finite (curve17a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ)) :=
    curve17a1Model.toAffine.finite_selmerGroup₂ _
  have hfin_rng : Finite (μ (W := curve17a1Model.toAffine)).range :=
    Finite.of_injective _ (Subgroup.inclusion_injective
      (curve17a1Model.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ)))
  have hpos : 0 < Nat.card (μ (W := curve17a1Model.toAffine)).range := Nat.card_pos
  rw [curve17a1Model.toAffine.card_range_μ] at hpos
  have hker_ne : Nat.card (nsmulAddMonoidHom (α := curve17a1Model.toAffine.Point) 2).ker ≠ 0 :=
    right_ne_zero_of_mul hpos.ne'
  have : Finite (nsmulAddMonoidHom (α := curve17a1Model.toAffine.Point) 2).ker :=
    Nat.finite_of_card_ne_zero hker_ne
  refine Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨0, ⟨T0_curve17a1Model, ?_⟩, ?_⟩⟩
  · rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    exact two_nsmul_T0_curve17a1Model
  · intro h
    exact T0_curve17a1Model_ne_zero (congrArg Subtype.val h).symm

private theorem finrank_point_curve17a1Model_cl :
    finrank ℤ curve17a1Model.toAffine.Point = 0 := by
  have hfg : AddGroup.FG curve17a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve17a1Model.toAffine)
  have hle := card_range_μ_curve17a1Model_le_two_cl
  rw [curve17a1Model.toAffine.card_range_μ] at hle
  have h2pow : 2 ^ finrank ℤ curve17a1Model.toAffine.Point * 2 ≤ 2 :=
    (Nat.mul_le_mul_left _ two_le_card_ker_nsmul_two_curve17a1Model_cl).trans hle
  by_contra hr
  have hge := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  omega

private theorem card_ker_nsmul_two_curve17a1Model_cl :
    Nat.card (nsmulAddMonoidHom (α := curve17a1Model.toAffine.Point) 2).ker = 2 := by
  have hfg : AddGroup.FG curve17a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve17a1Model.toAffine)
  have hle := card_range_μ_curve17a1Model_le_two_cl
  rw [curve17a1Model.toAffine.card_range_μ, finrank_point_curve17a1Model_cl, pow_zero, one_mul] at hle
  have hker := two_le_card_ker_nsmul_two_curve17a1Model_cl
  omega

end RankClassical

/-- **The rank of `curve17a1Model` over `ℚ` is 0**, whichever decidable equality the group law uses. -/
theorem finrank_point_curve17a1Model [inst : DecidableEq ℚ] :
    finrank ℤ curve17a1Model.toAffine.Point = 0 := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact finrank_point_curve17a1Model_cl

/-- **`#W(ℚ)[2] = 2`** for `curve17a1Model`. -/
theorem card_ker_nsmul_two_curve17a1Model [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curve17a1Model.toAffine.Point) 2).ker = 2 := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact card_ker_nsmul_two_curve17a1Model_cl

open scoped Classical in
/-- **`#Sel₂(curve17a1Model/ℚ) = 2`**, for every auxiliary family `Loc`. -/
theorem card_selmerGroup₂_curve17a1Model_eq_two {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (curve17a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = 2 := by
  have hle := card_selmerGroup₂_curve17a1Model_le_two Loc
  have hge := curve17a1Model.toAffine.pow_rank_le_card_selmerGroup₂ Loc
  rw [finrank_point_curve17a1Model_cl, card_ker_nsmul_two_curve17a1Model_cl] at hge
  omega

/-- **`Ш(curve17a1Model)[2] = 0`**. -/
theorem sha_torsionBy_two_curve17a1Model :
    AddSubgroup.torsionBy curve17a1Model.sha 2 = ⊥ := by
  refine TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [card_selmerGroup₂_curve17a1Model_eq_two, finrank_point_curve17a1Model,
    card_ker_nsmul_two_curve17a1Model]
  norm_num

/-- The points of `curve17a1Model` and `17a1` (`Level17.E17Q`) correspond under `variableChange17`. -/
noncomputable def pointEquiv17 :
    curve17a1Model.toAffine.Point ≃+ Level17.E17Q.toAffine.Point := by
  rw [← variableChange17_smul]
  exact Point.addEquivVariableChange Level17.E17Q variableChange17

/-- **The rank of `17a1` (`Level17.E17Q`) over `ℚ` is 0.** -/
theorem finrank_point_E17Q : finrank ℤ Level17.E17Q.toAffine.Point = 0 := by
  rw [← pointEquiv17.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve17a1Model

/-- **`Ш(17a1)[2] = 0`**, for the Cremona model `y² + xy + y = x³ − x² − x − 14`. -/
theorem sha_torsionBy_two_E17Q :
    AddSubgroup.torsionBy Level17.E17Q.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange17
    variableChange17_smul 2 sha_torsionBy_two_curve17a1Model

/-- **Unconditional `WeakBSD` for `17a1`** (`y² + xy + y = x³ − x² − x − 14`, rank 0) in the
vocabulary of `google-deepmind/formal-conjectures`. -/
theorem weakBSD_curve17a1 : BSDBridge.FormalConjectures.WeakBSD Level17.E17Q.toAffine :=
  BSDBridge.weakBSD_17a1_iff_finrank_eq_zero.mpr finrank_point_E17Q

end TauTrack.GenusOneBSD
