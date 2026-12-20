module

public import TauTrack.LargeImage.LineChar
public import TauTrack.FontaineLaffaille.TateModel
public import TauTrack.FontaineLaffaille.OrdinaryReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.SplitMultiplicative
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Specialization
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauTrack.FontaineLaffaille.OmegaTwo
import all TauTrack.FontaineLaffaille.TateComparison
import all TauTrack.FontaineLaffaille.TateModel
import all TauTrack.HodgeRho.FourfoldClasses
import all TauTrack.HodgeRho.LocalFrobenius
import all TauTrack.LargeImage.LineChar
import all TauTrack.Siegel.Hodge

/-!
# Stable lines at multiplicative reduction

For `E/ℚ_ℓ` with multiplicative reduction and `Q ∈ E(ℚ̄_ℓ)[p]` spanning an inertia-stable line,
inertia acts on the line either trivially or through the cyclotomic character `ω` mod `p`, the
same alternative for every element of inertia (`mult_dichotomy`). For `ℓ ≠ p` the two coincide on
inertia, so the character of the line is unramified; for `ℓ = p` it is `1` or `ω`.

* **The Tate curve** (`tate_dichotomy`). On `E_q(ℚ̄_ℓ) = ℚ̄_ℓ^×/q^ℤ` (TateModel's
  `tateAlgClHom`), the image `U` of `μ_p` is stable, with `σ` acting by `ω(σ)`, and every
  `σ ∈ G_{ℚ_ℓ}` moves a `p`-torsion point `[x]` by `[σx/x] ∈ U`, since `(σx/x)^p = σ(x^p)/x^p = 1`
  (`x^p ∈ q^ℤ`). A stable line is `U` (character `ω`) or meets `U` trivially (character `1`), for
  all `σ ∈ G_{ℚ_ℓ}` at once.
* **The twist is unramified** (`inertia_fix_root`). TauCeti's `exists_smul_eq_quadraticTwistOf_
  tateCurveAt` writes `E` as the twist of `E_q` by `(T, N)` with `T² − 4N` a unit. A root `θ` of
  `X² − TX + N` is integral, and inertia fixes it: the other root is `T − θ`, at distance
  `‖T² − 4N‖^{1/2} = 1`, while inertia moves integers by less than `1`.
* **The inertia-equivariant isomorphism** (`exists_inertia_tateEquiv`): the change of variables
  over `K(θ)` undoing the twist has coefficients fixed by inertia (`vcPt_map`).
* `hasMult_int`: `ℓ ∣ Δ` and `ℓ ∤ c₄` give multiplicative reduction of `W/ℚ_ℓ` for `W` over `ℤ`.

Classical: Tate (1959); Serre (1972, §1.12); Silverman, *Advanced Topics*, V.5.
-/

@[expose] public section

open TauCeti WeierstrassCurve
open scoped Classical NormedField Valued

namespace TauTrack.LargeImage

open TauTrack.HodgeRho.LocalFrobenius TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-! ### The local cyclotomic character -/

variable (p) in
/-- `ω` mod `p` on `G_{ℚ_ℓ}`. -/
noncomputable def omegaLoc (σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])) : ZMod p :=
  have : NeZero p := ⟨hp.out.ne_zero⟩
  (modularCyclotomicCharacter (AlgebraicClosure ℚ_[ℓ])
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ p) σ.toRingEquiv : ZMod p)

theorem omegaG_glob_eq (τ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])) :
    ((omegaG p (glob τ) : (ZMod p)ˣ) : ZMod p) = omegaLoc p τ :=
  omegaG_glob ℓ τ

theorem galUnits_root (σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])) {t : (PadicAlgCl ℓ)ˣ}
    (ht : t ^ p = 1) : galUnits σ t = t ^ (omegaLoc p σ).val := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h := modularCyclotomicCharacter.spec (AlgebraicClosure ℚ_[ℓ])
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ p) σ.toRingEquiv (t := t)
    ((mem_rootsOfUnity _ _).2 ht)
  exact Units.ext (by simpa [omegaLoc] using h)

theorem nsmul_eq_of_natCast_eq {G : Type*} [AddCommGroup G] {Q : G} (hQ : p • Q = 0)
    {a b : ℕ} (h : (a : ZMod p) = b) : a • Q = b • Q := by
  rw [nsmul_eq_mod_nsmul a hQ, nsmul_eq_mod_nsmul b hQ, (ZMod.natCast_eq_natCast_iff' a b p).1 h]

/-! ### The Tate curve -/

/-- **A stable line of `E_q[p]`** is either `μ_p` (character `ω`) or meets it trivially
(character `1`), for every `σ ∈ G_{ℚ_ℓ}` at once. -/
theorem tate_dichotomy (q : ℚ_[ℓ]ˣ) (hq : ‖(q : ℚ_[ℓ])‖ < 1)
    {Q : ((tateCurveAt q hq)⁄(PadicAlgCl ℓ)).toAffine.Point} (hQ : p • Q = 0) (hQ0 : Q ≠ 0) :
    (∀ (σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])) (n : ℕ),
      Affine.Point.map σ.toAlgHom Q = n • Q → (n : ZMod p) = 1) ∨
    (∀ (σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])) (n : ℕ),
      Affine.Point.map σ.toAlgHom Q = n • Q → (n : ZMod p) = omegaLoc p σ) := by
  by_cases hU : ∃ t : (PadicAlgCl ℓ)ˣ, t ^ p = 1 ∧ tateAlgClHom q hq (.ofMul t) = Q
  · right
    obtain ⟨t, ht, rfl⟩ := hU
    intro σ n hn
    have h1 : Affine.Point.map σ.toAlgHom (tateAlgClHom q hq (.ofMul t)) =
        (omegaLoc p σ).val • tateAlgClHom q hq (.ofMul t) := by
      rw [← tateAlgClHom_galUnits, galUnits_root σ ht, ofMul_pow, map_nsmul]
    have := natCast_eq_of_nsmul_eq hQ hQ0 (hn.symm.trans h1)
    rwa [ZMod.natCast_zmod_val] at this
  · left
    intro σ n hn
    by_contra hn1
    apply hU
    obtain ⟨x, hx⟩ := tateAlgClHom_surjective q hq Q
    obtain ⟨x, rfl⟩ := Additive.ofMul.surjective x
    have hxp : tateAlgClHom q hq (.ofMul (x ^ p)) = 0 := by
      rw [ofMul_pow, map_nsmul, hx, hQ]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((tateAlgClHom_eq_zero_iff q hq _).1 hxp)
    set t := galUnits σ x * x⁻¹ with ht_def
    have ht : t ^ p = 1 := by
      rw [ht_def, mul_pow, inv_pow, ← map_pow, ← hk, map_zpow, galUnits_toAlgClUnits,
        mul_inv_cancel]
    have hd : Affine.Point.map σ.toAlgHom Q = Q + tateAlgClHom q hq (.ofMul t) := by
      rw [← hx, ← tateAlgClHom_galUnits, ← map_add, ← ofMul_mul, ht_def, mul_comm x,
        inv_mul_cancel_right]
    set c : ZMod p := (n : ZMod p) - 1
    have hc : c ≠ 0 := sub_ne_zero.2 hn1
    set m := (c⁻¹).val
    have hm : ((m * n : ℕ) : ZMod p) = ((m + 1 : ℕ) : ZMod p) := by
      have e : (n : ZMod p) = c + 1 := by ring
      push_cast
      rw [ZMod.natCast_zmod_val, e, mul_add, inv_mul_cancel₀ hc, mul_one, add_comm]
    refine ⟨t ^ m, by rw [← pow_mul, mul_comm, pow_mul, ht, one_pow], ?_⟩
    have h2 := congrArg (m • ·) (hn.symm.trans hd)
    simp only [smul_add, smul_smul] at h2
    rw [nsmul_eq_of_natCast_eq hQ hm, add_smul, one_smul, ← map_nsmul, ← ofMul_pow] at h2
    exact (add_left_cancel h2).symm

/-! ### The twist is unramified -/

/-- **Inertia fixes a root of `X² − TX + N`** when `T, N` are integral and `T² − 4N` is a unit:
the other root is at distance `1`. -/
theorem inertia_fix_root {T N : ℚ_[ℓ]} (hT : ‖T‖ ≤ 1) (hN : ‖N‖ ≤ 1) (hD : ‖T ^ 2 - 4 * N‖ = 1)
    {θ : PadicAlgCl ℓ}
    (hθ : θ ^ 2 - algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) T * θ + algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) N = 0)
    {σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])} (hσ : σ ∈ inertiaSubgroup ℚ_[ℓ]) : σ θ = θ := by
  set T' := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) T
  set N' := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) N
  have hT' : ‖T'‖ ≤ 1 := by rw [PadicAlgCl.norm_extends]; exact hT
  have hN' : ‖N'‖ ≤ 1 := by rw [PadicAlgCl.norm_extends]; exact hN
  have hθ1 : ‖θ‖ ≤ 1 := by
    by_contra h
    replace h := not_le.1 h
    have e : θ ^ 2 = T' * θ + -N' := by linear_combination hθ
    have h1 : ‖T' * θ + -N'‖ ≤ ‖θ‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hT')
      · rw [norm_neg]
        exact hN'.trans h.le
    have h2 : ‖θ‖ < ‖θ ^ 2‖ := by
      rw [norm_pow, sq]
      exact lt_mul_left (by linarith) h
    rw [e] at h2
    linarith
  have hroot : (σ θ - θ) * (σ θ - (T' - θ)) = 0 := by
    have hσθ : (σ θ) ^ 2 - T' * σ θ + N' = 0 := by
      have := congrArg σ hθ
      simpa [map_sub, map_add, map_mul, map_pow, T', N'] using this
    linear_combination hσθ - hθ
  rcases mul_eq_zero.1 hroot with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have hlt := norm_inertia_sub_lt_one hσ hθ1
    have e : σ θ - θ = T' - 2 * θ := by linear_combination h
    have e2 : (T' - 2 * θ) ^ 2 = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (T ^ 2 - 4 * N) := by
      simp only [map_sub, map_pow, map_mul, map_ofNat]
      linear_combination 4 * hθ
    have h1 : ‖T' - 2 * θ‖ ^ 2 = 1 := by
      rw [← norm_pow, e2, PadicAlgCl.norm_extends, hD]
    rw [e] at hlt
    have : ‖T' - 2 * θ‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
    linarith

/-! ### Changes of variables with fixed coefficients -/

section VC

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- The points of `W₂ = D • W₁` over `M` as points of `W₁`. -/
noncomputable def vcPt {W₁ W₂ : WeierstrassCurve K} {D : VariableChange M}
    (hD : D • (W₁⁄M) = W₂⁄M) : (W₂⁄M).toAffine.Point ≃+ (W₁⁄M).toAffine.Point :=
  (ptCast hD.symm).trans (Affine.Point.addEquivVariableChange (W₁⁄M) D)

/-- **`vcPt` commutes with `σ` when `σ` fixes the coefficients of `D`.** -/
theorem vcPt_map {W₁ W₂ : WeierstrassCurve K} {D : VariableChange M}
    (hD : D • (W₁⁄M) = W₂⁄M) (σ : M →ₐ[K] M) (hu : σ D.u = D.u) (hr : σ D.r = D.r)
    (hs : σ D.s = D.s) (ht : σ D.t = D.t) (P : (W₂⁄M).toAffine.Point) :
    vcPt hD (Affine.Point.map σ P) = Affine.Point.map σ (vcPt hD P) := by
  cases P with
  | zero =>
    change vcPt hD (Affine.Point.map σ 0) = Affine.Point.map σ (vcPt hD 0)
    rw [map_zero, map_zero, map_zero]
  | some x y h =>
    simp only [vcPt, AddEquiv.trans_apply, Affine.Point.map_some, ptCast_some,
      Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
      map_add, map_mul, map_pow, hu, hr, hs, ht]

theorem vcPt_symm_map {W₁ W₂ : WeierstrassCurve K} {D : VariableChange M}
    (hD : D • (W₁⁄M) = W₂⁄M) (σ : M →ₐ[K] M) (hu : σ D.u = D.u) (hr : σ D.r = D.r)
    (hs : σ D.s = D.s) (ht : σ D.t = D.t) (P : (W₁⁄M).toAffine.Point) :
    (vcPt hD).symm (Affine.Point.map σ P) = Affine.Point.map σ ((vcPt hD).symm P) := by
  apply (vcPt hD).injective
  rw [AddEquiv.apply_symm_apply, vcPt_map hD σ hu hr hs ht, AddEquiv.apply_symm_apply]

end VC

/-! ### The inertia-equivariant isomorphism with the Tate curve -/

/-- Undoing the twist by `(T, N)` over `ℚ̄_ℓ`, at a root `θ` of `X² − TX + N`. -/
theorem twist_vc (E : WeierstrassCurve ℚ_[ℓ]) {T N : ℚ_[ℓ]} {θ : PadicAlgCl ℓ}
    (hθ : θ ^ 2 - algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) T * θ + algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) N = 0)
    (hne : algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) T - 2 * θ ≠ 0) :
    (E⁄(PadicAlgCl ℓ)).quadraticTwistOfVariableChange 1 0 (Units.mk0 _ hne) θ •
      ((E.quadraticTwistOf T N)⁄(PadicAlgCl ℓ)) = E⁄(PadicAlgCl ℓ) := by
  have h := (E⁄(PadicAlgCl ℓ)).quadraticTwistOfVariableChange_smul 1 0 (Units.mk0 _ hne) θ
  rw [quadraticTwistOf_one_zero] at h
  rw [baseChange_quadraticTwistOf]
  convert h using 3
  · simp only [Units.val_mk0]; ring
  · simp only [Units.val_mk0]; linear_combination hθ

/-- **Multiplicative reduction: `E(ℚ̄_ℓ) ≅ E_q(ℚ̄_ℓ)` compatibly with inertia**, with
`|q| = |j(E)|⁻¹`. -/
theorem exists_inertia_tateEquiv (E : WeierstrassCurve ℚ_[ℓ]) [E.IsElliptic]
    [IsDiscreteValuationRing 𝒪[ℚ_[ℓ]]] [hE : E.HasMultiplicativeReduction 𝒪[ℚ_[ℓ]]] :
    ∃ (q : ℚ_[ℓ]ˣ) (hq : ‖(q : ℚ_[ℓ])‖ < 1)
      (Ψ : (E⁄(PadicAlgCl ℓ)).toAffine.Point ≃+ ((tateCurveAt q hq)⁄(PadicAlgCl ℓ)).toAffine.Point),
      ‖(q : ℚ_[ℓ])‖ = ‖E.j‖⁻¹ ∧
      ∀ σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] → ∀ P,
        Ψ (Affine.Point.map σ.toAlgHom P) = Affine.Point.map σ.toAlgHom (Ψ P) := by
  obtain ⟨C, hC⟩ := exists_smul_eq_quadraticTwistOf_tateCurveAt E
  set q := tateParameterOfJ E.j hE.one_lt_norm_j
  set hq := norm_tateParameterOfJ_lt_one E.j hE.one_lt_norm_j
  set T := -E.a₁
  set N := E.nodePolynomial.coeff 0 / E.c₄
  obtain ⟨n₀, -, hD, hn₀⟩ := E.exists_algebraMap_eq_nodePolynomial_coeff_zero_div 𝒪[ℚ_[ℓ]]
  have ha₁ := integralModel_a₁_eq 𝒪[ℚ_[ℓ]] E
  have hnorm (r : 𝒪[ℚ_[ℓ]]) : ‖algebraMap 𝒪[ℚ_[ℓ]] ℚ_[ℓ] r‖ ≤ 1 :=
    Valued.integer.mem_iff.1 r.2
  have hT : ‖T‖ ≤ 1 := by rw [norm_neg, ← ha₁]; exact hnorm _
  have hN : ‖N‖ ≤ 1 := by rw [show N = _ from hn₀.symm]; exact hnorm _
  have hDn : ‖T ^ 2 - 4 * N‖ = 1 := by
    have e : T ^ 2 - 4 * N = algebraMap 𝒪[ℚ_[ℓ]] ℚ_[ℓ]
        ((E.integralModel 𝒪[ℚ_[ℓ]]).a₁ ^ 2 - 4 * n₀) := by
      rw [map_sub, map_pow, map_mul, map_ofNat, ha₁, hn₀, neg_sq]
    rw [e]
    exact (Valued.integer.isUnit_iff_norm_eq_one.1 hD)
  set T' := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) T
  set N' := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) N
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (T' ^ 2 - 4 * N') two_pos
  have hθ : ((T' + s) / 2) ^ 2 - T' * ((T' + s) / 2) + N' = 0 := by
    linear_combination (1 / 4 : PadicAlgCl ℓ) * hs
  set θ := (T' + s) / 2
  have hne : T' - 2 * θ ≠ 0 := by
    intro h0
    have e2 : (T' - 2 * θ) ^ 2 = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (T ^ 2 - 4 * N) := by
      simp only [map_sub, map_pow, map_mul, map_ofNat, T']
      linear_combination 4 * hθ
    have := congrArg norm e2
    rw [h0, PadicAlgCl.norm_extends, hDn] at this
    simp at this
  set D := ((tateCurveAt q hq)⁄(PadicAlgCl ℓ)).quadraticTwistOfVariableChange 1 0
    (Units.mk0 _ hne) θ
  have hD2 : D • (((tateCurveAt q hq).quadraticTwistOf T N)⁄(PadicAlgCl ℓ)) =
      (tateCurveAt q hq)⁄(PadicAlgCl ℓ) := twist_vc _ hθ hne
  have hC' : (C • E)⁄(PadicAlgCl ℓ) = ((tateCurveAt q hq).quadraticTwistOf T N)⁄(PadicAlgCl ℓ) :=
    congrArg (·⁄(PadicAlgCl ℓ)) hC
  refine ⟨q, hq, ((E.pointEquivVariableChange (PadicAlgCl ℓ) C).symm.trans
    (ptCast hC')).trans (vcPt hD2).symm, norm_tateParameterOfJ _ _, fun σ hσ P ↦ ?_⟩
  have hσθ : σ θ = θ := inertia_fix_root hT hN hDn hθ hσ
  simp only [AddEquiv.trans_apply]
  rw [← map_pointEquivVariableChange_symm, ptCast_map hC' σ.toAlgHom σ.toAlgHom (fun _ ↦ rfl)]
  refine vcPt_symm_map hD2 σ.toAlgHom ?_ ?_ ?_ ?_ _
  · simp [D, hσθ, T', map_ofNat]
  · simp [D]
  · simp [D, hσθ, WeierstrassCurve.baseChange]
  · simp [D, T', WeierstrassCurve.baseChange]

/-- **The stable-line dichotomy at multiplicative reduction**: inertia acts on an inertia-stable
line of `E[p]` trivially or through `ω`, the same alternative for all of inertia. -/
theorem mult_dichotomy (E : WeierstrassCurve ℚ_[ℓ]) [E.IsElliptic]
    [IsDiscreteValuationRing 𝒪[ℚ_[ℓ]]] [E.HasMultiplicativeReduction 𝒪[ℚ_[ℓ]]]
    {Q : (E⁄(PadicAlgCl ℓ)).toAffine.Point} (hQ : p • Q = 0) (hQ0 : Q ≠ 0) :
    (∀ σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] → ∀ n : ℕ,
      Affine.Point.map σ.toAlgHom Q = n • Q → (n : ZMod p) = 1) ∨
    (∀ σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] → ∀ n : ℕ,
      Affine.Point.map σ.toAlgHom Q = n • Q → (n : ZMod p) = omegaLoc p σ) := by
  obtain ⟨q, hq, Ψ, -, hΨ⟩ := exists_inertia_tateEquiv E
  have hQ' : p • Ψ Q = 0 := by rw [← map_nsmul, hQ, map_zero]
  have hQ0' : Ψ Q ≠ 0 := fun h ↦ hQ0 (Ψ.injective (h.trans (map_zero Ψ).symm))
  rcases tate_dichotomy q hq hQ' hQ0' with h | h
  · exact Or.inl fun σ hσ n hn ↦ h σ n (by rw [← hΨ σ hσ, hn, map_nsmul])
  · exact Or.inr fun σ hσ n hn ↦ h σ n (by rw [← hΨ σ hσ, hn, map_nsmul])

/-! ### Curves over `ℤ` -/

/-- `𝒪[ℚ_ℓ]` (the closed unit ball) is `ℤ_ℓ`. -/
noncomputable def integerEquiv : 𝒪[ℚ_[ℓ]] ≃+* ℤ_[ℓ] where
  toFun x := ⟨x, Valued.integer.mem_iff.1 x.2⟩
  invFun y := ⟨y, Valued.integer.mem_iff.2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance : IsDiscreteValuationRing 𝒪[ℚ_[ℓ]] :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (integerEquiv (ℓ := ℓ)).symm

theorem isUnit_int_iff (k : ℤ) :
    IsUnit (algebraMap ℤ 𝒪[ℚ_[ℓ]] k) ↔ ¬ (ℓ : ℤ) ∣ k := by
  rw [Valued.integer.isUnit_iff_norm_eq_one, AddSubgroupClass.coe_norm, eq_intCast,
    SubringClass.coe_intCast, ← Padic.norm_intCast_lt_one_iff]
  exact ⟨fun h ↦ by rw [h]; exact lt_irrefl 1,
    fun h ↦ le_antisymm (Padic.norm_int_le_one k) (not_lt.1 h)⟩

section Int

variable (W : WeierstrassCurve ℤ)

theorem bc_int_eq : (W.map (algebraMap ℤ 𝒪[ℚ_[ℓ]]))⁄ℚ_[ℓ] = W⁄ℚ_[ℓ] := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1

instance isIntegral_int : IsIntegral 𝒪[ℚ_[ℓ]] (W⁄ℚ_[ℓ]) :=
  ⟨⟨W.map (algebraMap ℤ 𝒪[ℚ_[ℓ]]), (bc_int_eq W).symm⟩⟩

theorem integralModel_int :
    integralModel 𝒪[ℚ_[ℓ]] (W⁄ℚ_[ℓ]) = W.map (algebraMap ℤ 𝒪[ℚ_[ℓ]]) :=
  WeierstrassCurve.map_injective (IsFractionRing.injective 𝒪[ℚ_[ℓ]] ℚ_[ℓ])
    ((baseChange_integralModel_eq 𝒪[ℚ_[ℓ]] (W⁄ℚ_[ℓ])).trans (bc_int_eq W).symm)

/-- **`ℓ ∣ Δ` and `ℓ ∤ c₄`: multiplicative reduction.** -/
theorem hasMult_int (hΔ : (ℓ : ℤ) ∣ W.Δ) (hc : ¬ (ℓ : ℤ) ∣ W.c₄) :
    (W⁄ℚ_[ℓ]).HasMultiplicativeReduction 𝒪[ℚ_[ℓ]] := by
  refine (hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄ 𝒪[ℚ_[ℓ]]
    _).2 ?_
  rw [integralModel_int, map_Δ, map_c₄, isUnit_int_iff, isUnit_int_iff]
  exact ⟨not_not.2 hΔ, hc⟩

theorem isElliptic_int (hΔ0 : W.Δ ≠ 0) : (W⁄ℚ_[ℓ]).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, eq_intCast]
  exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hΔ0)

/-- **The dichotomy for a curve over `ℤ`** at a prime `ℓ ∣ Δ`, `ℓ ∤ c₄`. -/
theorem mult_dichotomy_int (hΔ0 : W.Δ ≠ 0) (hΔ : (ℓ : ℤ) ∣ W.Δ) (hc : ¬ (ℓ : ℤ) ∣ W.c₄)
    {Q : ((W⁄ℚ_[ℓ])⁄(PadicAlgCl ℓ)).toAffine.Point} (hQ : p • Q = 0) (hQ0 : Q ≠ 0) :
    (∀ σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] → ∀ n : ℕ,
      Affine.Point.map σ.toAlgHom Q = n • Q → (n : ZMod p) = 1) ∨
    (∀ σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] → ∀ n : ℕ,
      Affine.Point.map σ.toAlgHom Q = n • Q → (n : ZMod p) = omegaLoc p σ) := by
  have := isElliptic_int (ℓ := ℓ) W hΔ0
  have := hasMult_int (ℓ := ℓ) W hΔ hc
  exact mult_dichotomy _ hQ hQ0

end Int

end TauTrack.LargeImage
