module

public import TauTrack.LargeImage.AtP

/-!
# The irreducibility criterion for semistable `E/ℚ`

Let `W/ℤ` be a Weierstrass equation with `Δ ≠ 0` and `gcd(c₄, Δ) = 1`, so that `E = W/ℚ` is
semistable with minimal model `W`, and let `p` be an odd prime. If `E[p]` has a `G_ℚ`-stable line
`⟨P⟩` with character `χ` (LineChar's `lineChar`), then

* **`lineChar_eq_one_or_omega`**: `χ = 1` or `χ = ω`, the cyclotomic character mod `p`;
* **`trace_congr`**: `a_ℓ ≡ 1 + ℓ (mod p)` for every prime `ℓ ∤ pΔ`.

The local inputs:

* `ℓ ≠ p` good: `χ` is trivial on `I_ℓ` (`lineChar_good`; lane C's `glob_fix`, Néron–Ogg–
  Shafarevich);
* `ℓ ≠ p` multiplicative: `χ` is trivial on `I_ℓ` (`lineChar_mult`; TateTwist's
  `mult_dichotomy_int`, where the alternative `ω` is trivial on `I_ℓ` too);
* at `p` (`lineChar_at_p`): `χ = 1` on `I_p` or `χ = ω` on `I_p`, by `mult_dichotomy_int` at
  multiplicative `p` and AtP's `good_dichotomy` at good `p`.

So `χ` or `χ ω⁻¹` is unramified everywhere, and trivial by Minkowski (`eq_one_of_glob_inertia`,
for the number field `ℚ(x_P, y_P, ζ_p)`). For the congruence, an arithmetic Frobenius `σ` at
`ℓ ∤ pΔ` satisfies `σ² − a_ℓ σ + ℓ = 0` on `E[p]` (`glob_rel`) and acts on `P` by `χ(σ) ∈ {1, ℓ}`;
both roots give `a_ℓ ≡ 1 + ℓ`. No Weil pairing is needed.

Classical: Serre (1972, §5.4, Prop. 21); Mazur (1977, 1978).
-/

@[expose] public section

open TauCeti WeierstrassCurve ValuativeRel
open scoped Classical

namespace TauTrack.LargeImage

open TauTrack.HodgeRho.LocalFrobenius TauTrack.HodgeRho.LocalInertia TauTrack.FontaineLaffaille

local notation "Qbar" => AlgebraicClosure ℚ

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Models of `W` -/

section Models

variable (W : WeierstrassCurve ℤ) (ℓ : ℕ) [Fact ℓ.Prime]

theorem bcQ_alg : (W⁄ℚ)⁄(AlgebraicClosure ℚ_[ℓ]) = W⁄(AlgebraicClosure ℚ_[ℓ]) := by
  simp only [WeierstrassCurve.baseChange, map_map]
  congr 1

theorem bcQ_padic :
    (W⁄ℚ)⁄(AlgebraicClosure ℚ_[ℓ]) = (W⁄ℚ_[ℓ])⁄(AlgebraicClosure ℚ_[ℓ]) := by
  simp only [WeierstrassCurve.baseChange, map_map]
  congr 1

/-- `W` over `𝒪[ℚ_ℓ]`. -/
noncomputable abbrev wO : WeierstrassCurve 𝒪[ℚ_[ℓ]] := W.map (algebraMap ℤ 𝒪[ℚ_[ℓ]])

theorem bcQ_O : (W⁄ℚ)⁄(AlgebraicClosure ℚ_[ℓ]) = ((wO W ℓ)⁄ℚ_[ℓ])⁄(AlgebraicClosure ℚ_[ℓ]) := by
  simp only [wO, WeierstrassCurve.baseChange, map_map]
  congr 1

theorem isUnit_wO (hΔ : ¬ (ℓ : ℤ) ∣ W.Δ) : IsUnit (wO W ℓ).Δ := by
  rw [wO, map_Δ, eq_intCast]
  exact Padic.isUnit_intCast_integerRing hΔ

theorem trace_wO [IsMinimal 𝒪[ℚ_[ℓ]] ((wO W ℓ)⁄ℚ_[ℓ])] :
    (((wO W ℓ)⁄ℚ_[ℓ]).reduction 𝒪[ℚ_[ℓ]]).frobeniusTrace = (W⁄(ZMod ℓ)).frobeniusTrace := by
  have e : (wO W ℓ).map (((resEquiv (p := ℓ)) : 𝓀[ℚ_[ℓ]] →+* ZMod ℓ).comp
      (IsLocalRing.residue 𝒪[ℚ_[ℓ]])) = W⁄(ZMod ℓ) := by
    simp only [wO, WeierstrassCurve.baseChange, map_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [trace_reduction_bc, e]

theorem not_dvd_c₄ {ℓ' : ℕ} [hℓ : Fact ℓ'.Prime] (hcop : IsCoprime W.c₄ W.Δ)
    (hΔ : (ℓ' : ℤ) ∣ W.Δ) : ¬ (ℓ' : ℤ) ∣ W.c₄ := fun hc ↦
  hℓ.out.not_dvd_one (Int.natCast_dvd_natCast.1
    (isUnit_iff_dvd_one.1 (hcop.isUnit_of_dvd' hc hΔ) |>.trans (by norm_num)))

end Models

theorem intCast_eq_of_zsmul_eq {G : Type*} [AddCommGroup G] {Q : G} (hQ : p • Q = 0)
    (hQ0 : Q ≠ 0) {m n : ℤ} (h : m • Q = n • Q) : (m : ZMod p) = n := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← addOrderOf_eq_prime hQ hQ0]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.2 (by rw [sub_smul, h, sub_self])

/-! ### The local behaviour of `χ` -/

section Line

variable {W : WeierstrassCurve ℤ} {P : ((W⁄ℚ)⁄Qbar).toAffine.Point}
  (hstab : ∀ σ : Gal(Qbar/ℚ), Affine.Point.map σ.toAlgHom P ∈ AddSubgroup.zmultiples P)
  (hP : p • P = 0) (hP0 : P ≠ 0)

include hstab hP hP0

/-- **Good reduction at `ℓ ≠ p`**: `χ` is trivial on `I_ℓ`. -/
theorem lineChar_good {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (hΔ : ¬ (ℓ : ℤ) ∣ W.Δ)
    {τ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])} (hτ : τ ∈ inertiaSubgroup ℚ_[ℓ]) :
    lineChar p hstab hP hP0 (glob τ) = 1 := by
  have hn : ¬ ℓ ∣ p := fun h ↦ hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out hp.out).1 h)
  have hfix := glob_fix (wO W ℓ) (isUnit_wO W ℓ hΔ) (bcQ_O W ℓ) hτ hn hP
  refine Units.ext ?_
  rw [lineChar_eq_of hstab hP hP0 _ 1 (by rw [one_smul]; exact hfix), Nat.cast_one, Units.val_one]

/-- **Multiplicative reduction at `ℓ ≠ p`**: `χ` is trivial on `I_ℓ`. -/
theorem lineChar_mult {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (hΔ0 : W.Δ ≠ 0)
    (hΔ : (ℓ : ℤ) ∣ W.Δ) (hc : ¬ (ℓ : ℤ) ∣ W.c₄) {τ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])}
    (hτ : τ ∈ inertiaSubgroup ℚ_[ℓ]) : lineChar p hstab hP hP0 (glob τ) = 1 := by
  have hω : omegaLoc p τ = 1 := by
    rw [← omegaG_glob_eq, omegaG_glob_inertia hℓ hτ, Units.val_one]
  have hn := map_locPt hstab hP hP0 (bcQ_padic W ℓ) τ τ.toAlgHom fun _ ↦ rfl
  refine Units.ext ?_
  rw [Units.val_one]
  rcases mult_dichotomy_int W hΔ0 hΔ hc (locPt_p (bcQ_padic W ℓ) hP)
    (locPt_ne_zero (bcQ_padic W ℓ) hP0) with h1 | h1
  · have := h1 τ hτ _ hn
    rwa [ZMod.natCast_zmod_val] at this
  · have := h1 τ hτ _ hn
    rwa [ZMod.natCast_zmod_val, hω] at this

/-- **At `p`**: `χ = 1` on `I_p` or `χ = ω` on `I_p`. -/
theorem lineChar_at_p (hp2 : p ≠ 2) (hΔ0 : W.Δ ≠ 0) (hcop : IsCoprime W.c₄ W.Δ) :
    (∀ τ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]), τ ∈ inertiaSubgroup ℚ_[p] →
      lineChar p hstab hP hP0 (glob τ) = 1) ∨
    (∀ τ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]), τ ∈ inertiaSubgroup ℚ_[p] →
      lineChar p hstab hP hP0 (glob τ) = omegaG p (glob τ)) := by
  by_cases hΔ : (p : ℤ) ∣ W.Δ
  · have hn (τ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) :=
      map_locPt hstab hP hP0 (bcQ_padic W p) τ τ.toAlgHom fun _ ↦ rfl
    rcases mult_dichotomy_int W hΔ0 hΔ (not_dvd_c₄ W hcop hΔ) (locPt_p (bcQ_padic W p) hP)
      (locPt_ne_zero (bcQ_padic W p) hP0) with h1 | h1
    · refine Or.inl fun τ hτ ↦ Units.ext ?_
      have := h1 τ hτ _ (hn τ)
      rwa [ZMod.natCast_zmod_val, ← Units.val_one] at this
    · refine Or.inr fun τ hτ ↦ Units.ext ?_
      have := h1 τ hτ _ (hn τ)
      rwa [ZMod.natCast_zmod_val, ← omegaG_glob_eq] at this
  · have hn (τ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) :
        Affine.Point.map (τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) (locPt (bcQ_alg W p) P) =
          ((lineChar p hstab hP hP0 (glob τ) : (ZMod p)ˣ) : ZMod p).val •
            locPt (bcQ_alg W p) P :=
      (map_congr_alg _ ((τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).restrictScalars ℤ)
        (fun _ ↦ rfl) _).trans
        (map_locPt hstab hP hP0 (bcQ_alg W p) τ _ fun _ ↦ rfl)
    rcases good_dichotomy W hp2 hΔ (locPt_p (bcQ_alg W p) hP)
      (locPt_ne_zero (bcQ_alg W p) hP0) (fun τ _ ↦ ⟨_, hn τ⟩) with h1 | h1
    · refine Or.inl fun τ hτ ↦ Units.ext ?_
      have := h1 τ hτ _ (hn τ)
      rwa [ZMod.natCast_zmod_val, ← Units.val_one] at this
    · refine Or.inr fun τ hτ ↦ Units.ext ?_
      have := h1 τ hτ _ (hn τ)
      rwa [ZMod.natCast_zmod_val, ← omegaG_glob_eq] at this

/-- **The irreducibility criterion for semistable `E/ℚ`**: the character of a `G_ℚ`-stable line
of `E[p]`, `p` odd, is `1` or `ω`. -/
theorem lineChar_eq_one_or_omega (hp2 : p ≠ 2) (hΔ0 : W.Δ ≠ 0) (hcop : IsCoprime W.c₄ W.Δ) :
    lineChar p hstab hP hP0 = 1 ∨ lineChar p hstab hP hP0 = omegaG p := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar p
  obtain ⟨x, y, hxy, hPxy⟩ : ∃ x y h, P = Affine.Point.some x y h := by
    cases P with
    | zero => exact absurd rfl hP0
    | some x y h => exact ⟨x, y, h, rfl⟩
  set F := IntermediateField.adjoin ℚ ({x, y, ζ} : Set Qbar)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have hfixF (σ : Gal(Qbar/ℚ)) (hσ : σ ∈ F.fixingSubgroup) (z : Qbar)
      (hz : z ∈ ({x, y, ζ} : Set Qbar)) : σ z = z :=
    (IntermediateField.mem_fixingSubgroup_iff F σ).1 hσ z (IntermediateField.subset_adjoin _ _ hz)
  have hχF (σ : Gal(Qbar/ℚ)) (hσ : σ ∈ F.fixingSubgroup) : lineChar p hstab hP hP0 σ = 1 := by
    refine Units.ext ?_
    rw [lineChar_eq_of hstab hP hP0 σ 1 ?_, Nat.cast_one, Units.val_one]
    rw [one_smul, hPxy, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hfixF σ hσ x (by simp), hfixF σ hσ y (by simp)⟩
  have hωF (σ : Gal(Qbar/ℚ)) (hσ : σ ∈ F.fixingSubgroup) : omegaG p σ = 1 := by
    refine Units.ext ?_
    rw [Units.val_one, ← Nat.cast_one]
    refine omegaG_eq_of σ 1 fun z hz ↦ ?_
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, hfixF σ hσ ζ (by simp), pow_one]
  have hout {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ p) {τ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])}
      (hτ : τ ∈ inertiaSubgroup ℚ_[ℓ]) : lineChar p hstab hP hP0 (glob τ) = 1 := by
    by_cases hΔ : (ℓ : ℤ) ∣ W.Δ
    · exact lineChar_mult hstab hP hP0 hℓ hΔ0 hΔ (not_dvd_c₄ W hcop hΔ) hτ
    · exact lineChar_good hstab hP hP0 hℓ hΔ hτ
  rcases lineChar_at_p hstab hP hP0 hp2 hΔ0 hcop with h | h
  · refine Or.inl (eq_one_of_glob_inertia _ F hχF ?_)
    intro ℓ _ τ hτ
    by_cases hℓ : ℓ = p
    · subst hℓ
      exact h τ hτ
    · exact hout hℓ hτ
  · refine Or.inr (mul_inv_eq_one.1 (eq_one_of_glob_inertia _ F (fun σ hσ ↦ ?_) ?_))
    · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hχF σ hσ, hωF σ hσ, inv_one, mul_one]
    intro ℓ _ τ hτ
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one]
    by_cases hℓ : ℓ = p
    · subst hℓ
      exact h τ hτ
    · rw [hout hℓ hτ, omegaG_glob_inertia hℓ hτ]

/-- **The Eisenstein congruence**: a `G_ℚ`-stable line in `E[p]`, `p` odd, forces
`a_ℓ ≡ 1 + ℓ (mod p)` for every prime `ℓ ∤ pΔ`. -/
theorem trace_congr (hp2 : p ≠ 2) (hΔ0 : W.Δ ≠ 0) (hcop : IsCoprime W.c₄ W.Δ) {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (hΔ : ¬ (ℓ : ℤ) ∣ W.Δ) :
    ((W⁄(ZMod ℓ)).frobeniusTrace : ZMod p) = 1 + ℓ := by
  obtain ⟨τ, hτ⟩ := exists_isArithFrobeniusLift ℚ_[ℓ]
  have hn : ¬ ℓ ∣ p := fun h ↦ hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out hp.out).1 h)
  have hW := hasGood_bc (wO W ℓ) (isUnit_wO W ℓ hΔ)
  have hrel := glob_rel hW (bcQ_O W ℓ) hτ hn hP
  rw [trace_wO] at hrel
  set a := (W⁄(ZMod ℓ)).frobeniusTrace
  set c := ((lineChar p hstab hP hP0 (glob τ) : (ZMod p)ˣ) : ZMod p)
  have hc := lineChar_spec hstab hP hP0 (glob τ)
  rw [hc, map_nsmul, hc] at hrel
  have key : c * c = a * c - ℓ := by
    have e : ((c.val * c.val : ℕ) : ℤ) • P = (a * c.val - ℓ) • P := by
      rw [natCast_zsmul, ← smul_smul, hrel, sub_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    have := intCast_eq_of_zsmul_eq hP hP0 e
    push_cast at this
    rwa [ZMod.natCast_zmod_val] at this
  have hcop' : p.Coprime ℓ := (Nat.coprime_primes hp.out Fact.out).2 (Ne.symm hℓ)
  have hω : ((omegaG p (glob τ) : (ZMod p)ˣ) : ZMod p) = ℓ :=
    omegaG_eq_of _ ℓ fun ζ hζ ↦ iota_glob_root hτ hcop' hζ
  have hℓ0 : (ℓ : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hℓ ((Nat.prime_dvd_prime_iff_eq hp.out Fact.out).1 h).symm
  rcases lineChar_eq_one_or_omega hstab hP hP0 hp2 hΔ0 hcop with h | h
  · have hc1 : c = 1 := by simp only [c, h, MonoidHom.one_apply, Units.val_one]
    rw [hc1] at key
    linear_combination (-1 : ZMod p) * key
  · have hcℓ : c = ℓ := by simp only [c, h, hω]
    rw [hcℓ] at key
    have h2 : (ℓ : ZMod p) * (a - 1 - ℓ) = 0 := by linear_combination (-1 : ZMod p) * key
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hℓ0
    · linear_combination h3

end Line

end TauTrack.LargeImage
