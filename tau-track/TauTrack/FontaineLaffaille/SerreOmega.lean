module

public import TauTrack.FontaineLaffaille.WildGalois
public import Mathlib.NumberTheory.Wilson
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Serre's fundamental character: `σ(π)/π ≡ ω(σ)` for `π^{p−1} = −p`

For `p` odd, the reduction `ζ̄(σ) = kummerRed σ π` of the Kummer character of `π = (−p)^{1/(p−1)}`
is the mod-`p` cyclotomic character, on all of `G_{ℚ_p}`.

* `exists_algebraMap_eq_of_pow_eq_one`, `residue_eq_algebraMap_redRoot`: residues of
  `(p − 1)`-st roots of unity lie in `𝔽_p`.
* `residue_primitiveRoot`, `residue_geom_sum`: `ζ ≡ 1` and `1 + ζ + ⋯ + ζ^{n−1} ≡ n mod 𝔪`.
* **`natCast_p_eq_mul`**: `p = (ζ − 1)^{p−1} P`, `P = ∏_{k=1}^{p−1} (1 + ζ + ⋯ + ζ^{k−1})`, from
  Mathlib's `∏ (1 − ζ^k) = p`; **`residue_prod_geom_sum`**: `P ≡ (p − 1)! ≡ −1` (Wilson).
* **`kummerRed_eq_of_apply_eq_pow`**: if `σ ζ = ζ^a` then `ζ̄(σ) = a`. With `π = (ζ − 1) r`:
  `r^{p−1} = −P ≡ 1`, so `r̄ ∈ 𝔽_p^×` is fixed by `σ`; and `σ(ζ − 1)/(ζ − 1) ≡ a`.
* **`apply_eq_pow_kummerRed`**: `σ ξ = ξ^{ζ̄(σ)}` for every `p`-th root of unity `ξ`.
* **`kummerRed_eq_modularCyclotomicCharacter`**: `ζ̄ = ω`, Mathlib's `modularCyclotomicCharacter`.

Classical: Fontaine–Laffaille (1982); Serre (1972) for the fundamental character.
-/

@[expose] public section

open IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Residues -/

/-- In the residue field `κ = 𝓀[ℚ̄_p]`, a `(p − 1)`-st root of unity lies in `𝔽_p`. -/
theorem exists_algebraMap_eq_of_pow_eq_one {z : 𝓀[PadicAlgCl p]} (hz : z ^ (p - 1) = 1) :
    ∃ m : ZMod p, algebraMap (ZMod p) 𝓀[PadicAlgCl p] m = z := by
  have hfix : z ^ p = z := by
    have h : z ^ (p - 1 + 1) = z := by rw [pow_succ, hz, one_mul]
    rwa [Nat.sub_add_cancel hp.out.one_le] at h
  have hbot := (Subfield.mem_bot_iff_pow_eq_self 𝓀[PadicAlgCl p] p).2 hfix
  rw [Subfield.bot_eq_of_zmod_algebra p] at hbot
  exact RingHom.mem_fieldRange.1 hbot

/-- The residue of a `(p − 1)`-st root of unity `η` is `redRoot η ∈ 𝔽_p`. -/
theorem residue_eq_algebraMap_redRoot {η : 𝒪[PadicAlgCl p]} (hη : η ^ (p - 1) = 1) :
    residue 𝒪[PadicAlgCl p] η =
      algebraMap (ZMod p) 𝓀[PadicAlgCl p] (redRoot (η : PadicAlgCl p)) := by
  rw [← residue_natCast_val, Valued.integer.residue_eq_residue_iff_norm_sub_lt_one,
    Subring.coe_natCast]
  exact (norm_sub_redRoot_le (by rw [← SubmonoidClass.coe_pow, hη, OneMemClass.coe_one])).trans_lt
    norm_natCast_p_lt_one

/-! ## The cyclotomic uniformiser `ζ − 1` -/

section cyclotomic

variable {ζ : 𝒪[PadicAlgCl p]} (hζ : IsPrimitiveRoot ζ p)
include hζ

/-- A `p`-th root of unity reduces to `1`: `(ζ̄ − 1)^p = ζ̄^p − 1 = 0` in characteristic `p`. -/
theorem residue_primitiveRoot : residue 𝒪[PadicAlgCl p] ζ = 1 := by
  have h1 : residue 𝒪[PadicAlgCl p] ζ ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have h2 : (residue 𝒪[PadicAlgCl p] ζ - 1) ^ p = 0 := by
    rw [sub_pow_char, h1, one_pow, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff hp.out.ne_zero).1 h2)

/-- `1 + ζ + ⋯ + ζ^{n−1} ≡ n mod 𝔪`. -/
theorem residue_geom_sum (n : ℕ) :
    residue 𝒪[PadicAlgCl p] (∑ i ∈ Finset.range n, ζ ^ i) = n := by
  simp [map_sum, map_pow, residue_primitiveRoot hζ]

/-- **`p = (ζ − 1)^{p−1} · P`**, `P = ∏_{k=1}^{p−1} (1 + ζ + ⋯ + ζ^{k−1})`, from
`∏_{k=1}^{p−1} (1 − ζ^k) = p` (`p` odd, so `(1 − ζ)^{p−1} = (ζ − 1)^{p−1}`). -/
theorem natCast_p_eq_mul (hp2 : p ≠ 2) :
    (p : 𝒪[PadicAlgCl p]) = (ζ - 1) ^ (p - 1) *
      ∏ k ∈ Finset.range (p - 1), ∑ i ∈ Finset.range (k + 1), ζ ^ i := by
  have hζ' : IsPrimitiveRoot ζ (p - 1 + 1) := by rwa [Nat.sub_add_cancel hp.out.one_le]
  have h := hζ'.prod_one_sub_pow_eq_order
  have hfac : ∀ k ∈ Finset.range (p - 1),
      1 - ζ ^ (k + 1) = (1 - ζ) * ∑ i ∈ Finset.range (k + 1), ζ ^ i :=
    fun k _ ↦ (mul_neg_geom_sum ζ (k + 1)).symm
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    show (1 : 𝒪[PadicAlgCl p]) - ζ = -(ζ - 1) by ring, (hp.out.even_sub_one hp2).neg_pow] at h
  rw [h, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_le]

/-- `P ≡ (p − 1)! ≡ −1 mod 𝔪` (Wilson). -/
theorem residue_prod_geom_sum :
    residue 𝒪[PadicAlgCl p] (∏ k ∈ Finset.range (p - 1), ∑ i ∈ Finset.range (k + 1), ζ ^ i) =
      -1 := by
  rw [map_prod]
  simp only [residue_geom_sum hζ]
  rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial,
    ← map_natCast (algebraMap (ZMod p) 𝓀[PadicAlgCl p]), ZMod.wilsons_lemma, map_neg, map_one]

end cyclotomic

/-! ## Serre: the Kummer character of `(−p)^{1/(p−1)}` is the cyclotomic character mod `p` -/

section serre

variable (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {π : 𝒪[PadicAlgCl p]}
  (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]))
include hπ

/-- **The Kummer ratio reduces to the cyclotomic exponent.** If `σ(ζ) = ζ^a` for a primitive
`p`-th root of unity `ζ`, then `σ(π)/π ≡ a mod p`. Write `π = (ζ − 1) r`. From
`p = (ζ − 1)^{p−1} P` with `P ≡ −1`, `r^{p−1} = −P ≡ 1`, so `r̄ ∈ 𝔽_p^×` is fixed by `σ`; and
`σ(ζ − 1)/(ζ − 1) = 1 + ζ + ⋯ + ζ^{a−1} ≡ a`. -/
theorem kummerRed_eq_of_apply_eq_pow (hp2 : p ≠ 2) {ζ : 𝒪[PadicAlgCl p]}
    (hζ : IsPrimitiveRoot ζ p) {a : ℕ} (hσζ : σ (ζ : PadicAlgCl p) = (ζ : PadicAlgCl p) ^ a) :
    kummerRed σ π = (a : ZMod p) := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  set t : 𝒪[PadicAlgCl p] := ζ - 1 with ht
  set P := ∏ k ∈ Finset.range (p - 1), ∑ i ∈ Finset.range (k + 1), ζ ^ i with hP
  have hpP : (p : 𝒪[PadicAlgCl p]) = t ^ (p - 1) * P := natCast_p_eq_mul hζ hp2
  have hPres : residue 𝒪[PadicAlgCl p] P = -1 := residue_prod_geom_sum hζ
  have hPn : ‖(P : PadicAlgCl p)‖ = 1 := by
    refine le_antisymm (Valued.integer.mem_iff.1 P.2) (not_lt.1 fun h ↦ ?_)
    have := Valued.integer.residue_eq_zero_iff_norm_lt_one.2 h
    rw [hPres] at this
    exact one_ne_zero (neg_eq_zero.1 this)
  have htn : ‖(t : PadicAlgCl p)‖ ^ (p - 1) = ‖(p : PadicAlgCl p)‖ := by
    have := congrArg (fun z : 𝒪[PadicAlgCl p] ↦ ‖(z : PadicAlgCl p)‖) hpP
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow, hPn, mul_one,
      Subring.coe_natCast] at this
    exact this.symm
  have htπ : ‖(t : PadicAlgCl p)‖ = ‖(π : PadicAlgCl p)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hp1).1 (htn.trans (norm_pi_pow hπ).symm)
  have ht0 : t ≠ 0 := by
    rintro h
    rw [h, ZeroMemClass.coe_zero, norm_zero] at htπ
    exact (norm_pi_pos hπ).ne htπ
  obtain ⟨r, hr⟩ : t ∣ π := by rw [Valued.integer.dvd_iff_norm_le, htπ]
  have hrp : r ^ (p - 1) = -P := by
    have h : t ^ (p - 1) * r ^ (p - 1) = t ^ (p - 1) * (-P) := by
      rw [← mul_pow, ← hr, hπ, hpP]
      ring
    exact mul_left_cancel₀ (pow_ne_zero _ ht0) h
  have hrres : residue 𝒪[PadicAlgCl p] r ^ (p - 1) = 1 := by
    rw [← map_pow, hrp, map_neg, hPres, neg_neg]
  have hr0 : residue 𝒪[PadicAlgCl p] r ≠ 0 := by
    intro h
    rw [h, zero_pow hp1] at hrres
    exact zero_ne_one hrres
  obtain ⟨m, hm⟩ := exists_algebraMap_eq_of_pow_eq_one hrres
  have hσr : residue 𝒪[PadicAlgCl p] (galInteger σ r) = residue 𝒪[PadicAlgCl p] r := by
    have h1 : residue 𝒪[PadicAlgCl p] r = residue 𝒪[PadicAlgCl p] ((m.val : ℕ) : 𝒪[PadicAlgCl p]) :=
      by rw [residue_natCast_val, hm]
    have h2 := Valued.integer.residue_eq_residue_iff_norm_sub_lt_one.1 h1
    rw [h1, Valued.integer.residue_eq_residue_iff_norm_sub_lt_one]
    have h3 : (galInteger σ r : PadicAlgCl p) - (((m.val : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p) =
        σ ((r : PadicAlgCl p) - (((m.val : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p)) := by
      rw [map_sub, coe_galInteger_apply, Subring.coe_natCast, map_natCast]
    rw [h3, AlgEquiv.norm_apply]
    exact h2
  have hσt : galInteger σ t = t * ∑ i ∈ Finset.range a, ζ ^ i := by
    apply Subtype.ext
    have hg := geom_sum_mul (ζ : PadicAlgCl p) a
    simp only [ht, coe_galInteger_apply]
    push_cast
    rw [map_sub, map_one, hσζ, ← hg]
    ring
  obtain ⟨η, hση, hη, hηK⟩ := exists_galInteger_eq_mul σ (pi_ne_zero hπ) (galois_pi_pow σ hπ)
  have key : r * η = (∑ i ∈ Finset.range a, ζ ^ i) * galInteger σ r := by
    have h1 : galInteger σ π = t * ((∑ i ∈ Finset.range a, ζ ^ i) * galInteger σ r) := by
      rw [hr, map_mul, hσt]
      ring
    rw [hση, hr, mul_assoc] at h1
    exact mul_left_cancel₀ ht0 h1
  have hres := congrArg (residue 𝒪[PadicAlgCl p]) key
  rw [map_mul, map_mul, hσr, residue_geom_sum hζ] at hres
  have hηres : residue 𝒪[PadicAlgCl p] η = (a : 𝓀[PadicAlgCl p]) :=
    mul_left_cancel₀ hr0 (by rw [hres, mul_comm])
  rw [residue_eq_algebraMap_redRoot hη, hηK, ← map_natCast (algebraMap (ZMod p) 𝓀[PadicAlgCl p])]
    at hηres
  exact (algebraMap (ZMod p) 𝓀[PadicAlgCl p]).injective hηres

/-- **Serre's fundamental character of level one** (`p` odd): every `σ ∈ G_{ℚ_p}` acts on the
`p`-th roots of unity by `ξ ↦ ξ^{ζ̄(σ)}`, where `ζ̄(σ) = kummerRed σ π` is the reduction of the
Kummer character `σ(π)/π` of `π = (−p)^{1/(p−1)}`. So `ζ̄ = ω`, the mod-`p` cyclotomic
character. -/
theorem apply_eq_pow_kummerRed (hp2 : p ≠ 2) {ξ : PadicAlgCl p} (hξ : ξ ^ p = 1) :
    σ ξ = ξ ^ (kummerRed σ π).val := by
  have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ζK, hζK⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) p
  have hζn : ‖ζK‖ = 1 := norm_eq_one_of_pow_eq hp.out.ne_zero (by rw [hζK.pow_eq_one, norm_one])
  set ζ : 𝒪[PadicAlgCl p] := ⟨ζK, Valued.integer.mem_iff.2 hζn.le⟩ with hζdef
  have hζ : IsPrimitiveRoot ζ p :=
    IsPrimitiveRoot.of_map_of_injective (f := (𝒪[PadicAlgCl p]).subtype) hζK Subtype.val_injective
  have hσp : (σ ζK) ^ p = 1 := by rw [← map_pow, hζK.pow_eq_one, map_one]
  obtain ⟨a, ha, hσa⟩ := hζK.eq_pow_of_pow_eq_one hσp
  have hk := kummerRed_eq_of_apply_eq_pow σ hπ hp2 hζ (a := a) hσa.symm
  obtain ⟨i, -, rfl⟩ := hζK.eq_pow_of_pow_eq_one hξ
  rw [map_pow, ← hσa, hk, ZMod.val_natCast_of_lt ha, ← pow_mul, ← pow_mul, mul_comm]

/-- **`ζ̄ = ω`** as an identity with Mathlib's mod-`p` cyclotomic character
`modularCyclotomicCharacter` of `ℚ̄_p` (`p` odd). -/
theorem kummerRed_eq_modularCyclotomicCharacter (hp2 : p ≠ 2) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
    kummerRed σ π = ((modularCyclotomicCharacter (PadicAlgCl p)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
        (ZMod p)ˣ) : ZMod p) := by
  intro _ _
  refine modularCyclotomicCharacter.unique (PadicAlgCl p) _ σ.toRingEquiv fun t ht ↦ ?_
  have ht' : (t : PadicAlgCl p) ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
  exact apply_eq_pow_kummerRed σ hπ hp2 ht'

end serre

end TauTrack.FontaineLaffaille
