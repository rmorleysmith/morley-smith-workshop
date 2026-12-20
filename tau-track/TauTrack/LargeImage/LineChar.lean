module

public import TauTrack.LargeImage.Minkowski
public import TauTrack.HodgeRho.LocalInertia

/-!
# The character of a Galois-stable line in `E[p]`, and the mod-`p` cyclotomic character

For `E` over `ℚ` and a point `P ≠ 0` of `E(ℚ̄)[p]` whose line `⟨P⟩` is stable under `G_ℚ`, every
`σ` acts on `P` as a scalar: **`lineChar`** `: G_ℚ →* (ℤ/p)ˣ`, `σ P = χ(σ) P`
(`lineChar_spec`). **`omegaG`** is the mod-`p` cyclotomic character of `G_ℚ` (Mathlib's
`modularCyclotomicCharacter` on `ℚ̄`), `σ ζ = ζ^{ω(σ)}` on `μ_p`.

Local comparisons, through `iota : ℚ̄ → ℚ̄_ℓ` and `glob` (HodgeRho/LocalFrobenius):

* `omegaG_glob`: `ω(glob τ)` is the local mod-`p` cyclotomic character of `τ ∈ G_{ℚ_ℓ}`.
* `omegaG_glob_inertia`: `ω` is trivial on `glob '' I_ℓ` for `ℓ ≠ p`.
* `map_loc`, `lineFun_glob_eq`: on the image `Q` of `P` in `E(ℚ̄_ℓ)` (cast to any equal model),
  `τ Q = χ(glob τ) Q`, and conversely `τ Q = n Q` gives `χ(glob τ) = n`.
-/

@[expose] public section

open TauCeti WeierstrassCurve
open scoped Classical

namespace TauTrack.LargeImage

open TauTrack.HodgeRho.LocalFrobenius TauTrack.HodgeRho.LocalInertia

local notation "Qbar" => AlgebraicClosure ℚ

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Exponents modulo `p` -/

theorem natCast_eq_of_nsmul_eq {G : Type*} [AddCommGroup G] {Q : G} (hQ : p • Q = 0)
    (hQ0 : Q ≠ 0) {m n : ℕ} (h : m • Q = n • Q) : (m : ZMod p) = n := by
  have ho : addOrderOf Q = p := addOrderOf_eq_prime hQ hQ0
  rw [ZMod.natCast_eq_natCast_iff, ← ho]
  exact nsmul_eq_nsmul_iff_modEq.1 h

theorem zsmul_eq_val_nsmul {G : Type*} [AddCommGroup G] {Q : G} (hQ : p • Q = 0) (k : ℤ) :
    k • Q = (k : ZMod p).val • Q := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← natCast_zsmul, ZMod.val_intCast]
  conv_lhs => rw [← Int.emod_add_mul_ediv k p]
  rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hQ, zsmul_zero, add_zero]

theorem val_mul_nsmul {G : Type*} [AddCommGroup G] {Q : G} (hQ : p • Q = 0) (a b : ZMod p) :
    (a * b).val • Q = a.val • b.val • Q := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [ZMod.val_mul, ← nsmul_eq_mod_nsmul _ hQ, mul_nsmul']

/-! ### The mod-`p` cyclotomic character of `G_ℚ` -/

/-- `σ ↦ σ` as a ring automorphism. -/
noncomputable def galRingEquiv : Gal(Qbar/ℚ) →* (Qbar ≃+* Qbar) where
  toFun σ := σ.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

section Omega

variable (p) in
theorem natCard_rootsOfUnity_qbar : Nat.card (rootsOfUnity p Qbar) = p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity Qbar p

variable (p) in
/-- **The mod-`p` cyclotomic character `ω` of `G_ℚ`.** -/
noncomputable def omegaG : Gal(Qbar/ℚ) →* (ZMod p)ˣ :=
  have : NeZero p := ⟨hp.out.ne_zero⟩
  (modularCyclotomicCharacter Qbar (natCard_rootsOfUnity_qbar p)).comp galRingEquiv

theorem omegaG_spec (σ : Gal(Qbar/ℚ)) {ζ : Qbar} (hζ : ζ ^ p = 1) :
    σ ζ = ζ ^ ((omegaG p σ : (ZMod p)ˣ) : ZMod p).val := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h0 : ζ ≠ 0 := fun h ↦ by simp [h, zero_pow hp.out.ne_zero] at hζ
  have ht : Units.mk0 ζ h0 ∈ rootsOfUnity p Qbar := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simpa using hζ)
  have := modularCyclotomicCharacter.spec Qbar (natCard_rootsOfUnity_qbar p) σ.toRingEquiv ht
  have e : omegaG p σ = modularCyclotomicCharacter Qbar (natCard_rootsOfUnity_qbar p)
      σ.toRingEquiv := rfl
  rw [e]
  simpa using this

/-- `ω(σ) = k` as soon as `σ ζ = ζ^k` on `μ_p(ℚ̄)`. -/
theorem omegaG_eq_of (σ : Gal(Qbar/ℚ)) (k : ℕ) (h : ∀ ζ : Qbar, ζ ^ p = 1 → σ ζ = ζ ^ k) :
    ((omegaG p σ : (ZMod p)ˣ) : ZMod p) = k := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine (modularCyclotomicCharacter.unique Qbar (natCard_rootsOfUnity_qbar p) σ.toRingEquiv
    fun t ht ↦ ?_).symm
  have ht' : (t : Qbar) ^ p = 1 := by
    have := (mem_rootsOfUnity p t).1 ht
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  have e := h t ht'
  change σ (t : Qbar) = ((t ^ (k : ZMod p).val : Qbarˣ) : Qbar)
  rw [Units.val_pow_eq_pow_val, ZMod.val_natCast, ← pow_eq_pow_mod _ ht']
  exact e

/-- **`ω(glob τ)` is the local cyclotomic character** of `τ ∈ G_{ℚ_ℓ}`. -/
theorem omegaG_glob (ℓ : ℕ) [Fact ℓ.Prime] (τ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    ((omegaG p (glob τ) : (ZMod p)ˣ) : ZMod p) =
      (modularCyclotomicCharacter (AlgebraicClosure ℚ_[ℓ])
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ p) τ.toRingEquiv : ZMod p) := by
  intro _
  set c := (modularCyclotomicCharacter (AlgebraicClosure ℚ_[ℓ])
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ p) τ.toRingEquiv : ZMod p)
  rw [← ZMod.natCast_zmod_val c]
  refine omegaG_eq_of _ _ fun ζ hζ ↦ ?_
  have h0 : iota (p := ℓ) ζ ≠ 0 := fun h ↦ by
    have := congrArg (· ^ p) h
    simp [← map_pow, hζ, zero_pow hp.out.ne_zero] at this
  have ht : Units.mk0 (iota (p := ℓ) ζ) h0 ∈ rootsOfUnity p (AlgebraicClosure ℚ_[ℓ]) := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simp [← map_pow, hζ])
  have := modularCyclotomicCharacter.spec (AlgebraicClosure ℚ_[ℓ])
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ p) τ.toRingEquiv ht
  have key : iota (p := ℓ) (glob τ ζ) = iota (p := ℓ) (ζ ^ c.val) := by
    rw [iota_glob, map_pow]
    simpa using this
  exact (iota (p := ℓ)).injective key

/-- **`ω` is unramified away from `p`**: trivial on `glob '' I_ℓ`, `ℓ ≠ p`. -/
theorem omegaG_glob_inertia {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    {τ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])} (hτ : τ ∈ inertiaSubgroup ℚ_[ℓ]) :
    omegaG p (glob τ) = 1 := by
  have hcop : p.Coprime ℓ := (Nat.coprime_primes hp.out Fact.out).2 (Ne.symm hℓ)
  refine Units.ext ?_
  rw [Units.val_one, ← Nat.cast_one]
  exact omegaG_eq_of _ 1 fun ζ hζ ↦ by rw [pow_one]; exact glob_root_inertia hτ hcop hζ

end Omega

/-! ### The character of a stable line -/

section Line

variable {E : WeierstrassCurve ℚ} {P : (E⁄Qbar).toAffine.Point}
  (hstab : ∀ σ : Gal(Qbar/ℚ),
    Affine.Point.map σ.toAlgHom P ∈ AddSubgroup.zmultiples P)

include hstab in
theorem exists_zsmul_eq (σ : Gal(Qbar/ℚ)) : ∃ k : ℤ, k • P = Affine.Point.map σ.toAlgHom P :=
  AddSubgroup.mem_zmultiples_iff.1 (hstab σ)

variable (p) in
/-- The scalar by which `σ` acts on the stable line `⟨P⟩`. -/
noncomputable def lineFun (σ : Gal(Qbar/ℚ)) : ZMod p :=
  ((exists_zsmul_eq hstab σ).choose : ZMod p)

variable (hP : p • P = 0) (hP0 : P ≠ 0)

include hP in
theorem lineFun_spec (σ : Gal(Qbar/ℚ)) :
    Affine.Point.map σ.toAlgHom P = (lineFun p hstab σ).val • P := by
  rw [← (exists_zsmul_eq hstab σ).choose_spec, zsmul_eq_val_nsmul hP]
  rfl

include hP hP0 in
theorem lineFun_eq_of (σ : Gal(Qbar/ℚ)) (n : ℕ) (h : Affine.Point.map σ.toAlgHom P = n • P) :
    lineFun p hstab σ = n := by
  rw [← ZMod.natCast_zmod_val (lineFun p hstab σ)]
  exact natCast_eq_of_nsmul_eq hP hP0 ((lineFun_spec hstab hP σ).symm.trans h)

theorem map_one_gal (Q : (E⁄Qbar).toAffine.Point) :
    Affine.Point.map (1 : Gal(Qbar/ℚ)).toAlgHom Q = Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · rfl
  · simp [Affine.Point.map_some]

theorem map_mul_gal (σ τ : Gal(Qbar/ℚ)) (Q : (E⁄Qbar).toAffine.Point) :
    Affine.Point.map (σ * τ).toAlgHom Q =
      Affine.Point.map σ.toAlgHom (Affine.Point.map τ.toAlgHom Q) := by
  rw [Affine.Point.map_map]
  rfl

variable (p) in
include hP hP0 in
/-- **The character `χ : G_ℚ → (ℤ/p)ˣ` of the stable line `⟨P⟩`.** -/
noncomputable def lineChar : Gal(Qbar/ℚ) →* (ZMod p)ˣ :=
  MonoidHom.toHomUnits
    { toFun := lineFun p hstab
      map_one' := by
        rw [lineFun_eq_of hstab hP hP0 1 1 (by rw [map_one_gal, one_nsmul]), Nat.cast_one]
      map_mul' σ τ := by
        rw [lineFun_eq_of hstab hP hP0 (σ * τ) ((lineFun p hstab τ).val *
            (lineFun p hstab σ).val) (by
          rw [map_mul_gal, lineFun_spec hstab hP τ, map_nsmul, lineFun_spec hstab hP σ,
            ← mul_nsmul, mul_comm]),
          Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm] }

theorem lineChar_apply (σ : Gal(Qbar/ℚ)) :
    ((lineChar p hstab hP hP0 σ : (ZMod p)ˣ) : ZMod p) = lineFun p hstab σ :=
  rfl

theorem lineChar_spec (σ : Gal(Qbar/ℚ)) :
    Affine.Point.map σ.toAlgHom P = ((lineChar p hstab hP hP0 σ : (ZMod p)ˣ) : ZMod p).val • P :=
  lineFun_spec hstab hP σ

theorem lineChar_eq_of (σ : Gal(Qbar/ℚ)) (n : ℕ) (h : Affine.Point.map σ.toAlgHom P = n • P) :
    ((lineChar p hstab hP hP0 σ : (ZMod p)ˣ) : ZMod p) = n :=
  lineFun_eq_of hstab hP hP0 σ n h

/-! ### Through `ι_ℓ` -/

variable {ℓ : ℕ} [Fact ℓ.Prime] {R : Type*} [CommRing R] [Algebra R (AlgebraicClosure ℚ_[ℓ])]
  {V : WeierstrassCurve R}

/-- The image of `P` in `V(ℚ̄_ℓ)`, for a model `V` equal to `E` over `ℚ̄_ℓ`. -/
noncomputable def locPt (h : E⁄(AlgebraicClosure ℚ_[ℓ]) = V⁄(AlgebraicClosure ℚ_[ℓ]))
    (Q : (E⁄Qbar).toAffine.Point) : (V⁄(AlgebraicClosure ℚ_[ℓ])).toAffine.Point :=
  ptCast h (Affine.Point.map (iota (p := ℓ)) Q)

theorem locPt_injective (h : E⁄(AlgebraicClosure ℚ_[ℓ]) = V⁄(AlgebraicClosure ℚ_[ℓ])) :
    Function.Injective (locPt h) :=
  (ptCast h).injective.comp (Affine.Point.map_injective _)

theorem locPt_nsmul (h : E⁄(AlgebraicClosure ℚ_[ℓ]) = V⁄(AlgebraicClosure ℚ_[ℓ])) (n : ℕ)
    (Q : (E⁄Qbar).toAffine.Point) : locPt h (n • Q) = n • locPt h Q := by
  rw [locPt, locPt, map_nsmul, map_nsmul]

/-- `glob τ` on `E(ℚ̄)` is `τ` on `V(ℚ̄_ℓ)`. -/
theorem locPt_map_glob (h : E⁄(AlgebraicClosure ℚ_[ℓ]) = V⁄(AlgebraicClosure ℚ_[ℓ]))
    (τ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]))
    (τ' : AlgebraicClosure ℚ_[ℓ] →ₐ[R] AlgebraicClosure ℚ_[ℓ]) (hτ : ∀ x, τ' x = τ x)
    (Q : (E⁄Qbar).toAffine.Point) :
    locPt h (Affine.Point.map (glob τ).toAlgHom Q) = Affine.Point.map τ' (locPt h Q) := by
  set σ' : AlgebraicClosure ℚ_[ℓ] →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ] := (τ.restrictScalars ℚ).toAlgHom
  have hcomm : (iota (p := ℓ)).comp (glob τ).toAlgHom = σ'.comp iota :=
    AlgHom.ext fun x ↦ iota_glob τ x
  rw [locPt, locPt, Affine.Point.map_map, hcomm, ← Affine.Point.map_map]
  exact ptCast_map h σ' τ' (fun x ↦ (hτ x).symm) _

theorem locPt_ne_zero (h : E⁄(AlgebraicClosure ℚ_[ℓ]) = V⁄(AlgebraicClosure ℚ_[ℓ]))
    {Q : (E⁄Qbar).toAffine.Point} (hQ0 : Q ≠ 0) : locPt h Q ≠ 0 := fun h0 ↦
  hQ0 (locPt_injective h (h0.trans (by rw [locPt, map_zero, map_zero])))

omit hp in
theorem locPt_p (h : E⁄(AlgebraicClosure ℚ_[ℓ]) = V⁄(AlgebraicClosure ℚ_[ℓ]))
    {Q : (E⁄Qbar).toAffine.Point} (hQ : p • Q = 0) : p • locPt h Q = 0 := by
  rw [← locPt_nsmul, hQ, locPt, map_zero, map_zero]

/-- **The local line**: `τ` acts on the image of `P` by `χ(glob τ)`. -/
theorem map_locPt (h : E⁄(AlgebraicClosure ℚ_[ℓ]) = V⁄(AlgebraicClosure ℚ_[ℓ]))
    (τ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]))
    (τ' : AlgebraicClosure ℚ_[ℓ] →ₐ[R] AlgebraicClosure ℚ_[ℓ]) (hτ : ∀ x, τ' x = τ x) :
    Affine.Point.map τ' (locPt h P) =
      ((lineChar p hstab hP hP0 (glob τ) : (ZMod p)ˣ) : ZMod p).val • locPt h P := by
  rw [← locPt_map_glob h τ τ' hτ, lineChar_spec hstab hP hP0, locPt_nsmul]

/-- **Conversely**: if `τ` acts on the image of `P` by `n`, then `χ(glob τ) = n`. -/
theorem lineChar_glob_eq (h : E⁄(AlgebraicClosure ℚ_[ℓ]) = V⁄(AlgebraicClosure ℚ_[ℓ]))
    (τ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]))
    (τ' : AlgebraicClosure ℚ_[ℓ] →ₐ[R] AlgebraicClosure ℚ_[ℓ]) (hτ : ∀ x, τ' x = τ x) (n : ℕ)
    (hn : Affine.Point.map τ' (locPt h P) = n • locPt h P) :
    ((lineChar p hstab hP hP0 (glob τ) : (ZMod p)ˣ) : ZMod p) = n := by
  rw [← ZMod.natCast_zmod_val ((lineChar p hstab hP hP0 (glob τ) : (ZMod p)ˣ) : ZMod p)]
  exact natCast_eq_of_nsmul_eq (locPt_p h hP) (locPt_ne_zero h hP0)
    ((map_locPt hstab hP hP0 h τ τ' hτ).symm.trans hn)

end Line

end TauTrack.LargeImage
