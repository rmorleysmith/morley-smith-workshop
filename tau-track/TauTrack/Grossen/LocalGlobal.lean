import TauTrack.Grossen.OfIdealData

/-!
# Local components of Hecke's characters on global elements

Let `χ = D.toHeckeCharacter` be the idele class character of Hecke's ideal data `D` for a modulus
`𝔪` (`IdealData`, `OfIdealData`), with ideal character `Ψ` and infinity type `n`. At a prime `v`
dividing `𝔪`, the local component `χ_v` is not visible on ideals. It is visible on global
elements: for `γ ∈ Kˣ` a unit at `v` and `γ ≡ 1` modulo `𝔪` at the other primes of `𝔪`,

  `χ_v(γ) = (Ψ((γ)) · ∏_w σ_w(γ)^{n σ_w} conj(σ_w γ)^{n σ̄_w})⁻¹`.

Indeed the idele `γ` at `v` and `1` elsewhere is, modulo the principal idele `γ`, the idele
`γ⁻¹` away from `v` and `1` at `v` (`awayIdele`), which is congruent to one modulo `𝔪`.

* `awayIdele_mem`, `toFractionalIdeal_awayIdele`, `archChar_awayIdele`: the idele `γ` away from
  `v` is congruent to one, with ideal `(γ)` and archimedean value `archValue n γ`.
* `IdealData.finiteComponent_algebraMap`: **the local component at `v` on `γ`**.
* `IdealData.conductorExponent_ne_zero_of_algebraMap`: **a ramification criterion**: if
  `Ψ((γ)) · archValue n γ ≠ 1` for one such `γ`, then `χ` is ramified at `v`.
* `IdealData.lt_conductorExponent_of_algebraMap`: **with depth**: if moreover `γ ≡ 1 mod v^m`,
  the conductor exponent at `v` exceeds `m`.

Classical sources: E. Hecke, Math. Z. 6 (1920), §1; J. Neukirch, *Algebraic Number Theory*,
Chapter VII, §6, Proposition (6.12) and its proof; J. Tate, thesis (1950), §3.
-/

noncomputable section

namespace TauTrack.Grossen

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.InfinitePlace TauCeti TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- `γ` in `K_v`. -/
abbrev locUnit (v : HeightOneSpectrum (𝓞 K)) (γ : Kˣ) : (v.adicCompletion K)ˣ :=
  Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom γ

/-- **The idele `γ` away from `v`**: `γ` at every place except `v`, and `1` at `v`. -/
def awayIdele (v : HeightOneSpectrum (𝓞 K)) (γ : Kˣ) : IdeleGroup (𝓞 K) K :=
  IdeleGroup.unitEmbedding (𝓞 K) K γ * (IdeleGroup.ofAdicCompletion (𝓞 K) K v (locUnit v γ))⁻¹

theorem ofAdicCompletion_locUnit (v : HeightOneSpectrum (𝓞 K)) (γ : Kˣ) :
    IdeleGroup.ofAdicCompletion (𝓞 K) K v (locUnit v γ) =
      (awayIdele v γ)⁻¹ * IdeleGroup.unitEmbedding (𝓞 K) K γ := by
  rw [awayIdele, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

variable [IsTotallyComplex K] {𝔪 : Modulus K} {v : HeightOneSpectrum (𝓞 K)} {γ : Kˣ}

/-- The idele `γ` away from `v` is congruent to one modulo `𝔪` when `γ ≡ 1` at the primes of
`𝔪` other than `v`. -/
theorem awayIdele_mem
    (hγ : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ 𝔪.finitePart → w ≠ v →
      w.valuation K ((γ : K) - 1) ≤ WithZero.exp (-(𝔪.exponent w : ℤ))) :
    awayIdele v γ ∈ ideleCongrOneSubgroup 𝔪 := by
  refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun w hw ↦ ?_, fun w' _ ↦
    absurd w'.2 (not_isReal_of_isTotallyComplex _)⟩
  rcases eq_or_ne w v with rfl | hne
  · simp [awayIdele]
  · have hc : w.ideleFiniteCoord (awayIdele v γ) =
        w.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 K) K γ) := by
      simp [awayIdele, ideleFiniteCoord_ofAdicCompletion_of_ne w hne]
    rw [hc, valued_ideleFiniteCoord_unitEmbedding_sub_one]
    exact hγ w hw hne

omit [IsTotallyComplex K] in
/-- The ideal of the idele `γ` away from `v` is `(γ)` when `γ` is a unit at `v`. -/
theorem toFractionalIdeal_awayIdele (hγv : v.valuation K (γ : K) = 1) :
    toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K (awayIdele v γ)) =
      toPrincipalIdeal (𝓞 K) K γ := by
  have hval : Valued.v ((locUnit v γ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    simp only [locUnit, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation', hγv]
  rw [awayIdele, map_mul, map_inv, map_mul, map_inv, IdeleGroup.toFiniteIdele_unitEmbedding,
    toFractionalIdeal_unitEmbedding, IdeleGroup.toFiniteIdele_ofAdicCompletion,
    toFractionalIdeal_unitsOfAdicCompletion, hval, WithZero.log_one, neg_zero, zpow_zero,
    inv_one, mul_one]

omit [IsTotallyComplex K] in
theorem archChar_awayIdele (n : AlgebraicInfinityType K) :
    archChar n (awayIdele v γ) = archValue n γ := by
  have h1 : archChar n (IdeleGroup.ofAdicCompletion (𝓞 K) K v (locUnit v γ)) = 1 := by
    rw [archChar_apply]
    exact Finset.prod_eq_one fun w _ ↦ by simp
  rw [awayIdele, map_mul, map_inv, archChar_unitEmbedding, h1, inv_one, mul_one]

/-- `(γ)` is prime to `𝔪` when `γ` is a unit at `v` and `γ ≡ 1` at the other primes of `𝔪`. -/
theorem toPrincipalIdeal_mem_of_away (hγv : v.valuation K (γ : K) = 1)
    (hγ : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ 𝔪.finitePart → w ≠ v →
      w.valuation K ((γ : K) - 1) ≤ WithZero.exp (-(𝔪.exponent w : ℤ))) :
    toPrincipalIdeal (𝓞 K) K γ ∈ idealsPrimeTo 𝔪 :=
  toFractionalIdeal_awayIdele hγv ▸ toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo
    (awayIdele_mem hγ)

namespace IdealData

variable (D : IdealData K 𝔪)

/-- **The local component of `χ` at `v` on a global element `γ`**, a unit at `v` and `≡ 1` modulo
`𝔪` at the other primes of `𝔪`: `χ_v(γ) = (Ψ((γ)) · archValue n γ)⁻¹`. -/
theorem finiteComponent_algebraMap (hγv : v.valuation K (γ : K) = 1)
    (hγ : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ 𝔪.finitePart → w ≠ v →
      w.valuation K ((γ : K) - 1) ≤ WithZero.exp (-(𝔪.exponent w : ℤ))) :
    D.toHeckeCharacter.finiteComponent v (locUnit v γ) =
      (D.ideal ⟨_, toPrincipalIdeal_mem_of_away hγv hγ⟩ * archValue D.infType γ)⁻¹ := by
  rw [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply,
    ofAdicCompletion_locUnit, toHeckeCharacter_mk, map_mul, D.toIdele_unitEmbedding, mul_one,
    map_inv, D.toIdele_of_mem (awayIdele_mem hγ), onCongr_apply, archChar_awayIdele]
  congr 3
  exact Subtype.ext (by rw [coe_idealOfCongr, toFractionalIdeal_awayIdele hγv])

/-- **A ramification criterion**: if `Ψ((γ)) · archValue n γ ≠ 1` for one `γ ∈ Kˣ`, a unit at
`v` and `≡ 1` modulo `𝔪` at the other primes of `𝔪`, then `χ` is ramified at `v`. -/
theorem conductorExponent_ne_zero_of_algebraMap (hγv : v.valuation K (γ : K) = 1)
    (hγ : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ 𝔪.finitePart → w ≠ v →
      w.valuation K ((γ : K) - 1) ≤ WithZero.exp (-(𝔪.exponent w : ℤ)))
    (hne : D.ideal ⟨_, toPrincipalIdeal_mem_of_away hγv hγ⟩ * archValue D.infType γ ≠ 1) :
    D.toHeckeCharacter.conductorExponent v ≠ 0 := by
  intro h0
  have hval : Valued.v ((locUnit v γ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    simp only [locUnit, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation', hγv]
  have hu : locUnit v γ ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 := by
    rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
    refine ⟨hval, ?_⟩
    rw [Nat.cast_zero, neg_zero, WithZero.exp_zero]
    exact (Valuation.map_sub _ _ _).trans (max_le hval.le (Valuation.map_one _).le)
  have h1 := (HeckeCharacter.conductorExponent_eq_zero_iff _ v).mp h0 _ hu
  rw [D.finiteComponent_algebraMap hγv hγ, inv_eq_one] at h1
  exact hne h1

/-- **A ramification criterion with depth**: if `Ψ((γ)) · archValue n γ ≠ 1` for one `γ ∈ Kˣ`, a
unit at `v` with `γ ≡ 1 mod v^m` and `γ ≡ 1` modulo `𝔪` at the other primes of `𝔪`, then the
conductor exponent of `χ` at `v` exceeds `m`: `χ_v` is nontrivial on `U(K_v, m)`. -/
theorem lt_conductorExponent_of_algebraMap {m : ℕ} (hγv : v.valuation K (γ : K) = 1)
    (hγm : v.valuation K ((γ : K) - 1) ≤ WithZero.exp (-(m : ℤ)))
    (hγ : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ 𝔪.finitePart → w ≠ v →
      w.valuation K ((γ : K) - 1) ≤ WithZero.exp (-(𝔪.exponent w : ℤ)))
    (hne : D.ideal ⟨_, toPrincipalIdeal_mem_of_away hγv hγ⟩ * archValue D.infType γ ≠ 1) :
    m < D.toHeckeCharacter.conductorExponent v := by
  by_contra hle
  have hval : Valued.v ((locUnit v γ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    simp only [locUnit, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation', hγv]
  have hval1 : Valued.v (((locUnit v γ : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) =
      v.valuation K ((γ : K) - 1) := by
    simp only [locUnit, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    rw [← map_one (algebraMap K (v.adicCompletion K)), ← map_sub,
      HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation']
  have hu : locUnit v γ ∈ TauCeti.unitFiltration (v.adicCompletion K) m := by
    rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
    exact ⟨hval, hval1 ▸ hγm⟩
  have h1 := (HeckeCharacter.conductorExponent_le_iff _ v m).mp (not_lt.mp hle) _ hu
  rw [D.finiteComponent_algebraMap hγv hγ, inv_eq_one] at h1
  exact hne h1

end IdealData

end TauTrack.Grossen
