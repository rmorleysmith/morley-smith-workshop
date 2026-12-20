module

public import TauTrack.FontaineLaffaille.RankTwoKummer

/-!
# Every peu ramifié parameter is a Kummer class

`exists_kummer_extModule` takes a primitive `p`-th root of unity `ζ ∈ O` and `β ∈ O` with
`β^p = 1 + pk`. Both exist, every `σ ∈ G_{ℚ_p}` moves them by powers of `ζ`, and every
`c ∈ 𝔽_p` is `−k mod p`, so the statement holds for every `c` with no inputs.

* `exists_pow_eq_one_add_mul`: `β^p = 1 + pk` has a root in `O` (`exists_root_integer`).
* `exists_isPrimitiveRoot_integer`: a primitive `p`-th root of unity in `O`.
* `exists_apply_eq_zeta_pow_mul`: `σ β = ζ^b β` for some `b`, since `σ` fixes `β^p ∈ ℚ_p`.
* **`exists_kummer_extModule_all`**: for every `c ∈ 𝔽_p` (`p` odd) there are `ζ`, `k` with
  `−k ≡ c`, `β^p = 1 + pk`, `f_β ∈ T*(M(1, 1, 1, c))` restricting to `1` on `M_0(1)` and
  `0 ≠ g_ζ ∈ T*(M_1(1))`, such that every `σ` has `σ ζ = ζ^a`, `σ β = ζ^b β`, `σ g_ζ = a g_ζ`
  and `σ f_β = f_β + b (π ≫ g_ζ)`.

Classical: Serre (1987, §2.4); Kummer theory.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_pow_eq_one_add_mul (k : ℤ) :
    ∃ β : 𝒪[PadicAlgCl p], β ^ p = 1 + (p : 𝒪[PadicAlgCl p]) * k := by
  obtain ⟨β, hβ⟩ := exists_root_integer (p := p) 0 (1 + (p : 𝒪[PadicAlgCl p]) * k)
  exact ⟨β, by rw [hβ, zero_mul, zero_add]⟩

theorem exists_isPrimitiveRoot_integer : ∃ ζ : 𝒪[PadicAlgCl p], IsPrimitiveRoot ζ p := by
  have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ζK, hζK⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) p
  have hζn : ‖ζK‖ = 1 := norm_eq_one_of_pow_eq hp.out.ne_zero (by rw [hζK.pow_eq_one, norm_one])
  exact ⟨⟨ζK, Valued.integer.mem_iff.2 hζn.le⟩,
    IsPrimitiveRoot.of_map_of_injective (f := (𝒪[PadicAlgCl p]).subtype) hζK
      Subtype.val_injective⟩

/-- `σ β = ζ^b β` for some `b`: `σ` fixes `β^p = 1 + pk ∈ ℚ_p`. -/
theorem exists_apply_eq_zeta_pow_mul {ζ : 𝒪[PadicAlgCl p]} (hζ : IsPrimitiveRoot ζ p)
    {β : 𝒪[PadicAlgCl p]} {k : ℤ} (hβ : β ^ p = 1 + (p : 𝒪[PadicAlgCl p]) * k)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ b : ℕ, σ (β : PadicAlgCl p) = (ζ : PadicAlgCl p) ^ b * β := by
  have hζK : IsPrimitiveRoot (ζ : PadicAlgCl p) p :=
    hζ.map_of_injective (f := (𝒪[PadicAlgCl p]).subtype) Subtype.val_injective
  have hβK : (β : PadicAlgCl p) ^ p = 1 + (p : PadicAlgCl p) * k := by
    rw [← SubmonoidClass.coe_pow, hβ]
    simp
  have hβ0 : (β : PadicAlgCl p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.out.ne_zero] at hβK
    have h1 : ‖(1 : PadicAlgCl p)‖ = ‖(p : PadicAlgCl p) * k‖ := by
      rw [show (1 : PadicAlgCl p) = -((p : PadicAlgCl p) * k) by linear_combination -hβK,
        norm_neg]
    rw [norm_one, norm_mul] at h1
    have hk : ‖(k : PadicAlgCl p)‖ ≤ 1 := by
      have := Valued.integer.mem_iff.1 (k : 𝒪[PadicAlgCl p]).2
      simpa using this
    have := mul_le_of_le_one_right (norm_nonneg (p : PadicAlgCl p)) hk
    rw [← h1] at this
    exact (not_le.2 norm_natCast_p_lt_one) this
  have hfix : σ ((β : PadicAlgCl p) ^ p) = (β : PadicAlgCl p) ^ p := by
    rw [hβK, map_add, map_one, map_mul, map_natCast, map_intCast]
  have hq : (σ (β : PadicAlgCl p) / β) ^ p = 1 := by
    rw [div_pow, ← map_pow, hfix, div_self (pow_ne_zero _ hβ0)]
  obtain ⟨b, -, hb⟩ := hζK.eq_pow_of_pow_eq_one hq
  exact ⟨b, by rw [hb, div_mul_cancel₀ _ hβ0]⟩

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

/-- **Every peu ramifié parameter `c` is the Kummer class of a unit `1 + pk`, `−k ≡ c`**, with
no inputs: the Kummer data exist and every `σ ∈ G_{ℚ_p}` has its exponents `a`, `b`. -/
theorem exists_kummer_extModule_all (hp2 : p ≠ 2) (c : ZMod p) :
    ∃ (ζ β : 𝒪[PadicAlgCl p]) (k : ℤ), IsPrimitiveRoot ζ p ∧
      β ^ p = 1 + (p : 𝒪[PadicAlgCl p]) * k ∧ -(k : ZMod p) = c ∧
      ∃ (f : extModule 1 le_rfl (1 : ZMod p) 1 c ⟶ crisPeriod hϖ)
        (g : concentrated (0 : ZMod p) ((1 : ZMod p) • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)
          ((1 : ℕ) : ℤ) ⟶ crisPeriod hϖ),
        g ≠ 0 ∧ f.hom ((1 : ZMod p), (0 : ZMod p)) = (1 : WildPeriod p) ∧
        ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∃ a b : ℕ,
          σ (ζ : PadicAlgCl p) = (ζ : PadicAlgCl p) ^ a ∧
          σ (β : PadicAlgCl p) = (ζ : PadicAlgCl p) ^ b * β ∧
          g ≫ crisPeriodGal σ hϖ = a • g ∧
          f ≫ crisPeriodGal σ hϖ = f + b • (extProj 1 le_rfl (1 : ZMod p) 1 c ≫ g) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_integer (p := p)
  obtain ⟨k, hkc⟩ : ∃ k : ℤ, -(k : ZMod p) = c := ⟨-((c.val : ℕ) : ℤ), by
    rw [Int.cast_neg, neg_neg, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  subst hkc
  obtain ⟨β, hβ⟩ := exists_pow_eq_one_add_mul (p := p) k
  obtain ⟨f, g, hg0, hf10, hgσ, hfσ⟩ := exists_kummer_extModule hϖ hp2 hζ hβ
  refine ⟨ζ, β, k, hζ, hβ, rfl, ?_⟩
  refine ⟨f, g, hg0, hf10, fun σ ↦ ?_⟩
  have hζK : IsPrimitiveRoot (ζ : PadicAlgCl p) p :=
    hζ.map_of_injective (f := (𝒪[PadicAlgCl p]).subtype) Subtype.val_injective
  have hσp : (σ (ζ : PadicAlgCl p)) ^ p = 1 := by rw [← map_pow, hζK.pow_eq_one, map_one]
  obtain ⟨a, -, ha⟩ := hζK.eq_pow_of_pow_eq_one hσp
  obtain ⟨b, hb⟩ := exists_apply_eq_zeta_pow_mul hζ hβ σ
  exact ⟨a, b, ha.symm, hb, hgσ σ a ha.symm, hfσ σ b hb⟩

end TauTrack.FontaineLaffaille
