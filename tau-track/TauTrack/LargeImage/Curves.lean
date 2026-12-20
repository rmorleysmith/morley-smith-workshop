module

public import TauTrack.LargeImage.GaloisImage
public import TauTrack.Szpiro.ShaThree11

/-!
# Large image for 11a1 and 37a1

* **11a1** (`y² + y = x³ − x² − 10x − 20`, TauCeti's `curve11a2`, `Δ = −11⁵`): `ρ̄_{E,p}` is onto
  `GL(E[p])` for every odd `p ≠ 5` (`galRep_surjective_11a1`). The trace `a₂ = −2` rules out a
  stable line when `p ∤ 5`, and inertia at `11` gives a transvection since `p ∤ v₁₁(Δ) = 5`;
  for `p = 11` it is wild. At `p = 5` the curve has the rational point `(5, 5)` of order 5
  (`TauTrack.ElevenFive.addOrderOf_P`), so `5` is a genuine exception.
* **37a1** (`y² + y = x³ − x`, `Δ = 37`): `ρ̄_{E,p}` is onto for every odd `p`
  (`galRep_surjective_37a1`), using `a₂ = −2` for `p ≠ 5`, `a₃ = −3` for `p = 5`, and inertia at
  `37`, where `v₃₇(Δ) = 1`; for `p = 37` the transvection is wild.

Both are restated as "every additive automorphism of `E[p]` is the action of some `σ ∈ G_ℚ`",
the form taken by the Kolyvagin argument.

**Cross-check at `p = 3`** (`galRep_irreducible_three_11a1`): lane E's `ψ₃` argument
(`TauTrack.Szpiro.ShaThree.xCoord_notMem_range_of_three_nsmul_eq_zero`: a nonzero point of
`E[3]` has an irrational abscissa) gives the no-stable-line statement for 11a1 independently of
Frobenius traces.

The traces come from `frobeniusTrace_baseChange_zmod`, `a_ℓ = ℓ − #{affine points mod ℓ}` for any
`W/ℤ`, and a finite count.

Classical: Serre, Invent. Math. 15 (1972), §5.5 (conductor 11) and §5.4, Prop. 21.
-/

@[expose] public section

open TauCeti WeierstrassCurve TauCeti.WorkedExamples
open scoped Classical

namespace TauTrack.LargeImage

local notation "Qbar" => AlgebraicClosure ℚ

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Traces and arithmetic -/

/-- `a_ℓ(W) = ℓ − #{(x, y) ∈ 𝔽_ℓ² : y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆}` for `W/ℤ`. -/
theorem frobeniusTrace_baseChange_zmod (W : WeierstrassCurve ℤ) (ℓ : ℕ) [Fact ℓ.Prime] :
    (W⁄(ZMod ℓ)).frobeniusTrace = (ℓ : ℤ) - Nat.card {q : ZMod ℓ × ZMod ℓ //
      q.2 ^ 2 + W.a₁ * q.1 * q.2 + W.a₃ * q.2 = q.1 ^ 3 + W.a₂ * q.1 ^ 2 + W.a₄ * q.1 + W.a₆} := by
  rw [frobeniusTrace_def, pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ ?_),
    Nat.card_zmod]
  · push_cast
    ring
  · rw [Affine.equation_iff]
    simp [WeierstrassCurve.baseChange]

theorem frobeniusTrace_curve11a2_two : (curve11a2⁄(ZMod 2)).frobeniusTrace = -2 := by
  rw [frobeniusTrace_baseChange_zmod, Nat.card_eq_fintype_card]
  decide

theorem frobeniusTrace_curve37a1_two : (curve37a1⁄(ZMod 2)).frobeniusTrace = -2 := by
  rw [frobeniusTrace_baseChange_zmod, Nat.card_eq_fintype_card]
  decide

theorem frobeniusTrace_curve37a1_three : (curve37a1⁄(ZMod 3)).frobeniusTrace = -3 := by
  rw [frobeniusTrace_baseChange_zmod, Nat.card_eq_fintype_card]
  decide

/-- `a ≢ b (mod p)` from `p ∤ a − b`. -/
theorem intCast_ne_of_not_dvd {a b : ℤ} (h : ¬ (p : ℤ) ∣ a - b) : (a : ZMod p) ≠ b := by
  intro hab
  apply h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hab, sub_self]

/-- The trace condition `a ≢ 1 + ℓ (mod p)` from `p ∤ a − 1 − ℓ`. -/
theorem trace_ne {a : ℤ} {ℓ : ℕ} (h : ¬ (p : ℤ) ∣ a - (1 + ℓ)) :
    (a : ZMod p) ≠ 1 + (ℓ : ZMod p) := by
  have := intCast_ne_of_not_dvd h
  push_cast at this
  exact this

theorem not_dvd_of_prime_ne {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) : ¬ (p : ℤ) ∣ q := by
  rw [Int.natCast_dvd_natCast]
  exact fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 h)

/-! ### 11a1 -/

theorem padicValInt_Δ_curve11a2 : padicValInt 11 curve11a2.Δ = 5 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [Δ_curve11a2, padicValInt, Int.natAbs_neg, Int.natAbs_pow]
  exact Nat.multiplicity_prime_pow 5

theorem isCoprime_c₄_Δ_curve11a2 : IsCoprime curve11a2.c₄ curve11a2.Δ := by
  rw [c₄_curve11a2, Δ_curve11a2, Int.isCoprime_iff_gcd_eq_one]
  norm_num

/-- **`ρ̄_{E,p}` is onto `GL(E[p])` for 11a1** and every odd prime `p ≠ 5`. -/
theorem galRep_surjective_11a1 (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Function.Surjective (galRep (curve11a2⁄ℚ) p) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine galRep_surjective (ℓ := 2) (r := 11) curve11a2 hp2 (by rw [Δ_curve11a2]; norm_num)
    isCoprime_c₄_Δ_curve11a2 (Ne.symm hp2) (by rw [Δ_curve11a2]; norm_num) ?_
    (by rw [Δ_curve11a2]; norm_num) ?_
  · rw [frobeniusTrace_curve11a2_two]
    exact trace_ne (by norm_num; exact_mod_cast not_dvd_of_prime_ne (q := 5) (by norm_num) hp5)
  · rw [padicValInt_Δ_curve11a2]
    exact fun h ↦ hp5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1 h)

/-- **Every additive automorphism of `E[p]` is Galois** for 11a1, `p` odd, `p ≠ 5`. -/
theorem exists_gal_eq_addEquiv_11a1 (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (A : torsQ (curve11a2⁄ℚ) p ≃+ torsQ (curve11a2⁄ℚ) p) :
    ∃ σ : Gal(Qbar/ℚ), ∀ P : torsQ (curve11a2⁄ℚ) p,
      Affine.Point.map σ.toAlgHom (P : ((curve11a2⁄ℚ)⁄Qbar).toAffine.Point) = A P := by
  obtain ⟨σ, hσ⟩ := galRep_surjective_11a1 hp2 hp5 (A.toLinearEquiv fun c x ↦ ZMod.map_smul A c x)
  refine ⟨σ, fun P ↦ ?_⟩
  rw [← galRep_apply_coe, hσ]
  rfl

/-! ### 37a1 -/

theorem padicValInt_Δ_curve37a1 : padicValInt 37 curve37a1.Δ = 1 := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  rw [Δ_curve37a1]
  exact padicValInt.self (by norm_num)

theorem isCoprime_c₄_Δ_curve37a1 : IsCoprime curve37a1.c₄ curve37a1.Δ := by
  rw [c₄_curve37a1, Δ_curve37a1, Int.isCoprime_iff_gcd_eq_one]
  norm_num

/-- **`ρ̄_{E,p}` is onto `GL(E[p])` for 37a1** and every odd prime `p`. -/
theorem galRep_surjective_37a1 (hp2 : p ≠ 2) : Function.Surjective (galRep (curve37a1⁄ℚ) p) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have hΔ0 : curve37a1.Δ ≠ 0 := by rw [Δ_curve37a1]; norm_num
  have hΔr : ((37 : ℕ) : ℤ) ∣ curve37a1.Δ := by rw [Δ_curve37a1]; norm_num
  have hv : ¬ p ∣ padicValInt 37 curve37a1.Δ := by
    rw [padicValInt_Δ_curve37a1]
    exact hp.out.not_dvd_one
  by_cases hp5 : p = 5
  · subst hp5
    refine galRep_surjective (ℓ := 3) curve37a1 hp2 hΔ0 isCoprime_c₄_Δ_curve37a1 (by norm_num)
      (by rw [Δ_curve37a1]; norm_num) ?_ hΔr hv
    rw [frobeniusTrace_curve37a1_three]
    exact trace_ne (by norm_num)
  · refine galRep_surjective (ℓ := 2) curve37a1 hp2 hΔ0 isCoprime_c₄_Δ_curve37a1 (Ne.symm hp2)
      (by rw [Δ_curve37a1]; norm_num) ?_ hΔr hv
    rw [frobeniusTrace_curve37a1_two]
    exact trace_ne (by norm_num; exact_mod_cast not_dvd_of_prime_ne (q := 5) (by norm_num) hp5)

/-- **Every additive automorphism of `E[p]` is Galois** for 37a1 and every odd `p`. -/
theorem exists_gal_eq_addEquiv_37a1 (hp2 : p ≠ 2)
    (A : torsQ (curve37a1⁄ℚ) p ≃+ torsQ (curve37a1⁄ℚ) p) :
    ∃ σ : Gal(Qbar/ℚ), ∀ P : torsQ (curve37a1⁄ℚ) p,
      Affine.Point.map σ.toAlgHom (P : ((curve37a1⁄ℚ)⁄Qbar).toAffine.Point) = A P := by
  obtain ⟨σ, hσ⟩ := galRep_surjective_37a1 hp2 (A.toLinearEquiv fun c x ↦ ZMod.map_smul A c x)
  refine ⟨σ, fun P ↦ ?_⟩
  rw [← galRep_apply_coe, hσ]
  rfl

/-! ### Cross-check with lane E at `p = 3` -/

/-- **No stable line in `E[3]` for 11a1, from `ψ₃`.** If every `σ` kept `v = (x, y)` on its line
`{0, ±v}`, then `σx = x` for all `σ`, so `x ∈ ℚ`; lane E's `ψ₃` argument forbids that. -/
theorem galRep_irreducible_three_11a1 (v : torsQ (curve11a2⁄ℚ) 3) (hv : v ≠ 0) :
    ∃ k ∈ (galRep (curve11a2⁄ℚ) 3).range, k v ∉ Submodule.span (ZMod 3) {v} := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨P, hP⟩ := v
  cases P with
  | zero => exact hv rfl
  | some x y h =>
    refine Szpiro.ShaThree.xCoord_notMem_range_of_three_nsmul_eq_zero h
      (AddSubgroup.torsionBy.nsmul_iff.1 hP) ((InfiniteGalois.mem_range_algebraMap_iff_fixed x).2
        fun σ ↦ ?_)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hcon _ ⟨σ, rfl⟩)
    have hcv : c • (⟨_, hP⟩ : torsQ (curve11a2⁄ℚ) 3) = c.val • ⟨_, hP⟩ := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]
    have h2 := congrArg Subtype.val hc
    rw [hcv, AddSubgroup.coe_nsmul, galRep_apply_coe, Affine.Point.map_some] at h2
    have h3 : 3 • Affine.Point.some x y h = 0 := AddSubgroup.torsionBy.nsmul_iff.1 hP
    have hlt := ZMod.val_lt c
    generalize c.val = n at h2 hlt
    interval_cases n
    · cases h2
    · rw [one_nsmul] at h2
      injection h2 with hx
      exact hx.symm
    · have h2' : 2 • Affine.Point.some x y h = -Affine.Point.some x y h :=
        eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact h3)
      rw [h2', Affine.Point.neg_some] at h2
      injection h2 with hx
      exact hx.symm

end TauTrack.LargeImage
