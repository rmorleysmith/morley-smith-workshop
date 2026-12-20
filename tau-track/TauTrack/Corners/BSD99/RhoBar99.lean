module

public import TauTrack.Corners.Twists.Twist99
public import TauTrack.LocalTamagawa.PrimePower
public import TauTrack.Kolyvagin.RhoBar

/-!
# `ρ̄_{E₉₉,p}` is surjective for every prime `p ∉ {2, 5}`

`E₉₉ = 11a3 ⊗ χ₋₃` is the quadratic twist of `11a3` by `t² − 4n = −3`
(`Twist99.twist_curve99`). Let `S = ℚˢ` and `α ∈ S` with `α² = −3`. The change of variables

  `C = (u, r, s, t) = (α, 0, 0, (3 − 3α)/2)`

carries `E₉₉` to `11a3` over `S` (`smul_E99_eq_curve11a3`), so the point map
`Ψ(x, y) = (α²x, α³y + (3 − 3α)/2)` is an isomorphism `11a3(S) ≅ E₉₉(S)`. It is defined over
`ℚ(α)`, and it is equivariant up to the quadratic character `χ` of `ℚ(α)/ℚ`:

  `Ψ(σP) = χ(σ) · σΨ(P)`   (`twistPointEquiv_map`).

**Twisting keeps a surjective image** (`exists_smul_eq_of_twist`). Let `ρ : G → Aut(V₂)` be
onto, `Φ : V₂ ≅ V₁` with `Φ(σw) = χ(σ)σΦ(w)`, and suppose `V₂` has an automorphism `R` with
`R² = −1`. Given `A ∈ Aut(V₁)`, pick `σ₁` acting on `V₂` as `Φ⁻¹AΦ`. If `χ(σ₁) = 1`, then `σ₁`
acts on `V₁` as `A`. Otherwise pick `γ` acting as `R`: then `σ₁γ²` acts on `V₂` as `−Φ⁻¹AΦ`, and
`χ(σ₁γ²) = −1`, so it acts on `V₁` as `A`. On `E[p] ≅ 𝔽_p²`, `R` is the rotation
`e₁ ↦ e₂ ↦ −e₁`. No case analysis on `p` is needed.

**Input for `11a3`.** `|Δ(11a3)| = 11`, `c₄ = 16` is prime to `Δ`, and `a₂(11a3) = −2`, so
`ρ̄_{11a3,p}` is onto for every odd `p` with `−2 ≢ 3 (mod p)`, that is `p ≠ 5`
(`LocalTamagawa.rhoBarSurjective_of_natAbs_disc`, Serre's argument through the Tate curve at `11`
and a transvection). At `p = 5` the image is reducible: `E₉₉` has a rational `5`-isogeny.

## Main results

* `exists_smul_eq_of_twist`: a quadratic twist of a surjective representation on a module with a
  square root of `−1` is surjective.
* `rhoBarSurjective_curve11a3`: `RhoBarSurjective (11a3⁄ℚ) p` for odd `p ≠ 5`.
* `rhoBarSurjective_E99`: `RhoBarSurjective E₉₉ p` for odd `p ≠ 5`.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), §5.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, X.2 and X.5 (twists).
-/

@[expose] public section

open WeierstrassCurve TauCeti TauTrack.Kolyvagin
open TauCeti.WorkedExamples (curve11a3 Δ_curve11a3)
open TauTrack.Corners.Twists.Twist99 (curve99 E99)

namespace TauTrack.Corners.BSD99

/-! ### Twisting a surjective representation -/

section Abstract

variable {G V₁ V₂ : Type*} [Group G] [AddCommGroup V₁] [AddCommGroup V₂]
  [DistribMulAction G V₁] [DistribMulAction G V₂]

/-- **A quadratic twist of a surjective representation is surjective**, provided the module has
an automorphism `R` with `R² = −1`. Here `Φ : V₂ ≅ V₁` intertwines the action on `V₂`, twisted by
the character `χ`, with the action on `V₁`. -/
theorem exists_smul_eq_of_twist (χ : G →* ℤˣ) (Φ : V₂ ≃+ V₁)
    (hΦ : ∀ (σ : G) (w : V₂), Φ (σ • w) = (χ σ : ℤ) • (σ • Φ w))
    (R : V₂ ≃+ V₂) (hR : ∀ w, R (R w) = -w)
    (hsurj : ∀ A : V₂ ≃+ V₂, ∃ σ : G, ∀ w, σ • w = A w) (A : V₁ ≃+ V₁) :
    ∃ σ : G, ∀ v, σ • v = A v := by
  -- an element acting on `V₂` as `χ(σ) Φ⁻¹AΦ` acts on `V₁` as `A`
  have key : ∀ σ : G, (∀ w, σ • w = (χ σ : ℤ) • Φ.symm (A (Φ w))) → ∀ v, σ • v = A v := by
    intro σ hσ v
    have h := hΦ σ (Φ.symm v)
    simp only [hσ, map_zsmul, AddEquiv.apply_symm_apply] at h
    rcases Int.units_eq_one_or (χ σ) with h1 | h1
    · simpa [h1] using h.symm
    · simpa [h1] using h.symm
  obtain ⟨σ₁, h₁⟩ := hsurj ((Φ.trans A).trans Φ.symm)
  have h₁' : ∀ w, σ₁ • w = Φ.symm (A (Φ w)) := fun w ↦ h₁ w
  rcases Int.units_eq_one_or (χ σ₁) with h1 | h1
  · exact ⟨σ₁, key σ₁ fun w ↦ by rw [h1, Units.val_one, one_zsmul, h₁']⟩
  · obtain ⟨γ, hγ⟩ := hsurj R
    have hχ : χ (σ₁ * (γ * γ)) = -1 := by
      rw [map_mul, map_mul, h1]
      rcases Int.units_eq_one_or (χ γ) with h | h <;> simp [h]
    refine ⟨σ₁ * (γ * γ), key _ fun w ↦ ?_⟩
    rw [hχ, mul_smul, mul_smul, hγ, hγ, hR, smul_neg, h₁', Units.val_neg, Units.val_one,
      neg_one_zsmul]

end Abstract

/-! ### A rotation of `E[p]` -/

section Rotation

variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime]

/-- The rotation `e₁ ↦ e₂ ↦ −e₁` of `E(Fˢ)[p]` in the basis `torsionCoeffBasis`, as a linear map.
-/
noncomputable def rotationLin (hp : IsUnit (p : F)) :
    W.TorsionCoeff p →ₗ[ZMod p] W.TorsionCoeff p :=
  (torsionCoeffBasis W p hp).constr (ZMod p)
    ![torsionCoeffBasis W p hp 1, -torsionCoeffBasis W p hp 0]

theorem rotationLin_rotationLin (hp : IsUnit (p : F)) (v : W.TorsionCoeff p) :
    rotationLin W p hp (rotationLin W p hp v) = -v := by
  have h : (rotationLin W p hp).comp (rotationLin W p hp) = -LinearMap.id :=
    (torsionCoeffBasis W p hp).ext fun i ↦ by
      fin_cases i <;> simp [rotationLin]
  exact LinearMap.congr_fun h v

/-- **A square root of `−1` in `Aut(E[p])`**: the rotation `e₁ ↦ e₂ ↦ −e₁`. -/
noncomputable def rotation (hp : IsUnit (p : F)) : W.TorsionCoeff p ≃+ W.TorsionCoeff p where
  toFun := rotationLin W p hp
  invFun v := -rotationLin W p hp v
  left_inv v := by simp [rotationLin_rotationLin]
  right_inv v := by simp [map_neg, rotationLin_rotationLin]
  map_add' := map_add _

theorem rotation_rotation (hp : IsUnit (p : F)) (v : W.TorsionCoeff p) :
    rotation W p hp (rotation W p hp v) = -v :=
  rotationLin_rotationLin W p hp v

end Rotation

/-! ### The twist isomorphism `11a3 ≅ E₉₉` over `ℚ(√−3)` -/

section TwistIso

open scoped Classical

/-- **`E₉₉ ≅ 11a3` over any field containing `√−3`**: for `α² = −3` and a unit `u = α`, the change
of variables `(u, 0, 0, (3 − 3α)/2)` carries `E₉₉` to `11a3`. -/
theorem smul_curve99_eq_curve11a3 {F : Type*} [Field F] [Algebra ℚ F] [CharZero F] {α : F}
    (h : α ^ 2 = -3) {u : Fˣ} (hui : ((u⁻¹ : Fˣ) : F) = -α / 3) :
    (⟨u, 0, 0, (3 - 3 * α) / 2⟩ : VariableChange F) • ((curve99⁄ℚ)⁄F) = (curve11a3⁄ℚ)⁄F := by
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, hui] <;>
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  · linear_combination (1 / 3 : F) * h
  · linear_combination ((α ^ 2 - 3) / 9) * h
  · right; linear_combination (-9 / 4 : F) * h

local notation "S" => SeparableClosure ℚ

/-- A square root of `−3` in `ℚˢ`. -/
theorem exists_sq_eq_neg_three : ∃ α : S, α ^ 2 = -3 :=
  IsSepClosed.exists_pow_nat_eq (-3 : S) 2

/-- A fixed square root `α` of `−3` in `ℚˢ`. -/
noncomputable def sqrtNegThree : S := exists_sq_eq_neg_three.choose

theorem sqrtNegThree_sq : sqrtNegThree ^ 2 = -3 := exists_sq_eq_neg_three.choose_spec

local notation "α" => sqrtNegThree

theorem sqrtNegThree_ne_neg : α ≠ -α := by
  intro h
  have h2 : α = 0 := by
    have : (2 : S) * α = 0 := by linear_combination h
    simpa using this
  have := sqrtNegThree_sq
  rw [h2] at this
  norm_num at this

/-- Every `σ ∈ G_ℚ` sends `α` to `±α`. -/
theorem apply_sqrtNegThree (σ : AbsoluteGaloisGroup ℚ) : σ α = α ∨ σ α = -α := by
  have h : (σ α) ^ 2 = α ^ 2 := by
    rw [← map_pow, sqrtNegThree_sq, map_neg, map_ofNat]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- **The quadratic character `χ₋₃` of `ℚ(√−3)/ℚ`**, read on `G_ℚ`: `σ α = χ(σ) α`. -/
noncomputable def twistChar : AbsoluteGaloisGroup ℚ →* ℤˣ where
  toFun σ := by classical exact if σ α = α then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hne' : -α ≠ α := fun h ↦ sqrtNegThree_ne_neg h.symm
    rcases apply_sqrtNegThree τ with hτ | hτ <;> rcases apply_sqrtNegThree σ with hσ | hσ <;>
      simp [AlgEquiv.mul_apply, hτ, hσ, hne', map_neg]

theorem twistChar_of_eq {σ : AbsoluteGaloisGroup ℚ} (hσ : σ α = α) : twistChar σ = 1 := by
  simp [twistChar, hσ]

theorem twistChar_of_eq_neg {σ : AbsoluteGaloisGroup ℚ} (hσ : σ α = -α) : twistChar σ = -1 := by
  have hne : -α ≠ α := fun h ↦ sqrtNegThree_ne_neg h.symm
  simp [twistChar, hσ, hne]

/-- The scaling unit `u = α`, with inverse `−α/3`. -/
noncomputable def twistUnit : Sˣ :=
  ⟨α, -α / 3, by linear_combination (-1 / 3 : S) * sqrtNegThree_sq,
    by linear_combination (-1 / 3 : S) * sqrtNegThree_sq⟩

/-- **The change of variables `(α, 0, 0, (3 − 3α)/2)`** carrying `E₉₉` to `11a3` over `ℚˢ`. -/
noncomputable def twistChange : VariableChange S := ⟨twistUnit, 0, 0, (3 - 3 * α) / 2⟩

/-- **`E₉₉ ≅ 11a3` over `ℚ(√−3)`**: `C • E₉₉ = 11a3`. -/
theorem smul_E99_eq_curve11a3 : twistChange • ((curve99⁄ℚ)⁄S) = (curve11a3⁄ℚ)⁄S :=
  smul_curve99_eq_curve11a3 sqrtNegThree_sq (u := twistUnit) rfl

/-- **The point isomorphism `11a3(ℚˢ) ≅ E₉₉(ℚˢ)`**, `(x, y) ↦ (α²x, α³y + (3 − 3α)/2)`. -/
noncomputable def twistPointEquiv :
    ((curve11a3⁄ℚ)⁄S).toAffine.Point ≃+ ((curve99⁄ℚ)⁄S).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve S ↦ V.toAffine.Point)
      smul_E99_eq_curve11a3.symm).trans
    (Affine.Point.addEquivVariableChange ((curve99⁄ℚ)⁄S) twistChange)

/-- **Equivariance up to `χ₋₃`**: `Ψ(σP) = χ(σ) · σΨ(P)` for every `σ ∈ G_ℚ`. -/
theorem twistPointEquiv_map (σ : AbsoluteGaloisGroup ℚ) (P : ((curve11a3⁄ℚ)⁄S).toAffine.Point) :
    twistPointEquiv (Affine.Point.map σ.toAlgHom P) =
      (twistChar σ : ℤ) • Affine.Point.map σ.toAlgHom (twistPointEquiv P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · simp only [twistPointEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply, Affine.Point.map_some]
    rw [Affine.Point.cast_some smul_E99_eq_curve11a3.symm,
      Affine.Point.cast_some smul_E99_eq_curve11a3.symm, Affine.Point.coe_addEquivVariableChange,
      Affine.Point.equivVariableChange_some, Affine.Point.equivVariableChange_some]
    rcases apply_sqrtNegThree σ with hσ | hσ
    · rw [twistChar_of_eq hσ, Units.val_one, one_zsmul, Affine.Point.map_some,
        Affine.Point.some.injEq]
      simp [twistChange, twistUnit, map_add, map_mul, map_pow, map_sub, map_div₀, map_ofNat, hσ]
    · rw [twistChar_of_eq_neg hσ, Units.val_neg, Units.val_one, neg_one_zsmul,
        Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq]
      simp [twistChange, twistUnit, map_add, map_mul, map_pow, map_sub, map_div₀, map_ofNat, hσ,
        Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      ring

/-- The twist isomorphism on the Galois modules `E(ℚˢ)`. -/
noncomputable def twistPointCoeffEquiv : (curve11a3⁄ℚ).PointCoeff ≃+ E99.PointCoeff :=
  ((curve11a3⁄ℚ).pointCoeffEquiv.symm.trans twistPointEquiv).trans E99.pointCoeffEquiv

theorem twistPointCoeffEquiv_smul (σ : AbsoluteGaloisGroup ℚ) (P : (curve11a3⁄ℚ).PointCoeff) :
    twistPointCoeffEquiv (σ • P) = (twistChar σ : ℤ) • (σ • twistPointCoeffEquiv P) := by
  obtain ⟨P, rfl⟩ := (curve11a3⁄ℚ).pointCoeffEquiv.surjective P
  simp only [twistPointCoeffEquiv, AddEquiv.trans_apply, smul_pointCoeffEquiv,
    AddEquiv.symm_apply_apply, twistPointEquiv_map, map_zsmul]

/-- The twist isomorphism on `p`-torsion, `11a3(ℚˢ)[p] ≅ E₉₉(ℚˢ)[p]`. -/
noncomputable def twistTorsionEquiv (p : ℕ) :
    (curve11a3⁄ℚ).TorsionCoeff p ≃+ E99.TorsionCoeff p :=
  AddEquiv.torsionByCongr twistPointCoeffEquiv p

theorem twistTorsionEquiv_smul (p : ℕ) (σ : AbsoluteGaloisGroup ℚ)
    (P : (curve11a3⁄ℚ).TorsionCoeff p) :
    twistTorsionEquiv p (σ • P) = (twistChar σ : ℤ) • (σ • twistTorsionEquiv p P) := by
  apply Subtype.ext
  simp only [twistTorsionEquiv, AddEquiv.torsionByCongr_apply_coe, coe_smul_torsionCoeff,
    AddSubgroup.coe_zsmul, twistPointCoeffEquiv_smul]

end TwistIso

/-! ### Surjectivity -/

section Surjective

variable {p : ℕ} [Fact p.Prime]

theorem c₄_curve11a3 : curve11a3.c₄ = 16 := by
  norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

theorem frobeniusTrace_curve11a3_two :
    (curve11a3.map (Int.castRingHom (ZMod 2))).frobeniusTrace = -2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [TauTrack.RankTwoTwist.Rule.frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`ρ̄_{11a3,p}` is onto `GL(E[p])`** for every odd prime `p ≠ 5`: `|Δ| = 11`, `c₄ = 16` is prime
to `Δ`, and `a₂ = −2 ≢ 3 (mod p)`. -/
theorem rhoBarSurjective_curve11a3 (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    RhoBarSurjective (curve11a3⁄ℚ) p := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hΔ : curve11a3.Δ.natAbs = 11 ^ 1 := by rw [Δ_curve11a3]; rfl
  have hcop : IsCoprime curve11a3.c₄ curve11a3.Δ := by
    rw [c₄_curve11a3, Δ_curve11a3]
    exact ⟨-2, -3, by norm_num⟩
  have hp1 : ¬ p ∣ 1 := Nat.Prime.not_dvd_one Fact.out
  have htr : ((curve11a3⁄(ZMod 2)).frobeniusTrace : ZMod p) ≠ 3 := by
    change (((curve11a3.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℤ) : ZMod p) ≠ 3
    rw [frobeniusTrace_curve11a3_two]
    intro h
    have h5 : ((5 : ℕ) : ZMod p) = 0 := by
      have : ((-2 : ℤ) : ZMod p) - 3 = 0 := by rw [h]; ring
      push_cast at this ⊢
      linear_combination -this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp h5))
  exact LocalTamagawa.rhoBarSurjective_of_natAbs_disc curve11a3 (N := 11) (k := 1) (by norm_num)
    hΔ hcop hp2 hp1 htr

/-- **`ρ̄_{E₉₉,p}` is onto `GL(E[p])`** for every odd prime `p ≠ 5**, by twisting `11a3`. -/
theorem rhoBarSurjective_E99 (hp2 : p ≠ 2) (hp5 : p ≠ 5) : RhoBarSurjective E99 p := by
  have : (curve11a3⁄ℚ).IsElliptic := LargeImage.isElliptic_Q curve11a3 (by rw [Δ_curve11a3]; norm_num)
  have hpu : IsUnit (p : ℚ) := (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
  intro A
  exact exists_smul_eq_of_twist twistChar (twistTorsionEquiv p) (twistTorsionEquiv_smul p)
    (rotation (curve11a3⁄ℚ) p hpu) (rotation_rotation (curve11a3⁄ℚ) p hpu)
    (rhoBarSurjective_curve11a3 hp2 hp5) A

end Surjective

end TauTrack.Corners.BSD99
