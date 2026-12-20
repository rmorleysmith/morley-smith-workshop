module

public import TauTrack.FontaineLaffaille.RankTwoKummerAll
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Kummer classes of the units `1 + pk` in `H¹(G_{ℚ_p}, μ_p)`

Fix a primitive `p`-th root of unity `ζ ∈ ℚ̄_p` (`p` odd) and the cyclotomic character mod `p`,
`σ ζ = ζ^{χ(σ)}` (`IsCycloChar`). A `p`-th root `β` of `1 + pk`, `k ∈ ℤ`, has the Kummer cocycle
`σ β = ζ^{b(σ)} β` (`IsKummerCocycle`); it satisfies `b(στ) = b(σ) + χ(σ) b(τ)`
(`IsKummerCocycle.apply_mul`; `χ` is a character, `IsCycloChar.apply_mul`), and its class in
`H¹(G_{ℚ_p}, μ_p)` is `b` modulo the coboundaries `σ ↦ (χ(σ) − 1) m` (`IsKummerCoboundary`).

* `p_cube_dvd_one_add_pow`: `p³ ∣ (1 + pz)^p − 1 − p²z` for `p` odd.
* `exists_pow_eq_one_add_p_sq` (Hensel in `ℤ_p`, from `a = 1 + pz`): `1 + p²z` is a `p`-th power
  in `ℤ_p`; `dvd_of_pow_eq_one_add_mul`: if `1 + pk` is a `p`-th power in `ℤ_p` then `p ∣ k`.
* `exists_isCycloChar`, `exists_isKummerCocycle`: the cocycles exist.
* **`isKummerCoboundary_add`**: the class of `1 + p(k + k')` is the sum of the classes of `1 + pk`
  and `1 + pk'` (the quotient of the two units is `1 + p²z`, a `p`-th power in `ℚ_p`); with
  `k' = 0` the class does not depend on the root (`isKummerCoboundary_sub_of_eq`).
* **`isKummerCoboundary_iff_dvd`**: the class of `1 + pk` vanishes iff `p ∣ k`. A coboundary
  makes `ζ^{−m} β` Galois-fixed, so `1 + pk` is a `p`-th power in `ℚ_p`.

So `k ↦ [1 + pk]` is a group homomorphism `ℤ → H¹(G_{ℚ_p}, μ_p)` with kernel `pℤ`, injective on
`ℤ/p`. With `exists_kummer_extModule_all`: the Fontaine–Laffaille class `c = −k` of
`extModule 1 1 1 c` goes to the Kummer class of `1 + pk`, and that class vanishes iff `c = 0`
(`isKummerCoboundary_iff_eq_zero`).

Classical: Kummer theory, `H¹(G_K, μ_p) ≅ K^×/K^{×p}`; for `ℚ_p` the units give the line
`U¹/(U¹)^p ≅ ℤ/p` (Serre, *Corps locaux*, XIV).
-/

@[expose] public section

open Polynomial

namespace TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## `p`-th powers in `ℤ_p` -/

/-- `p³ ∣ (1 + pz)^p − 1 − p²z` for `p` odd: the middle binomial coefficients are divisible by `p`
and `p ≥ 3`. -/
theorem p_cube_dvd_one_add_pow {S : Type*} [CommRing S] (hp2 : p ≠ 2) (z : S) :
    (p : S) ^ 3 ∣ (1 + (p : S) * z) ^ p - 1 - (p : S) ^ 2 * z := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  obtain ⟨m, hm⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
  have e : (1 + (p : S) * z) ^ p - 1 - (p : S) ^ 2 * z =
      ∑ i ∈ Finset.range (m + 1), (p.choose (i + 1 + 1) : S) * ((p : S) * z) ^ (i + 1 + 1) +
        ((p : S) * z) ^ p := by
    have key := one_add_pow_succ_eq ((p : S) * z) (m + 2)
    rw [show m + 2 + 1 = p by omega, Finset.sum_range_succ'] at key
    simp only [zero_add, Nat.choose_one_right, pow_one] at key
    rw [key]
    ring
  rw [e]
  refine dvd_add (Finset.dvd_sum fun i hi ↦ ?_) ?_
  · obtain ⟨c, hc⟩ := hp.out.dvd_choose_self (Nat.succ_ne_zero (i + 1))
      (by rw [Finset.mem_range] at hi; omega)
    rw [hc, Nat.cast_mul]
    exact ⟨(c : S) * (p : S) ^ i * z ^ (i + 1 + 1), by ring⟩
  · have hpow : (p : S) ^ p = (p : S) ^ 3 * (p : S) ^ (p - 3) := by
      rw [← pow_add]
      congr 1
      omega
    exact ⟨(p : S) ^ (p - 3) * z ^ p, by rw [mul_pow, hpow]; ring⟩

theorem norm_one_add_p_mul (x : ℤ_[p]) : ‖1 + (p : ℤ_[p]) * x‖ = 1 := by
  have hpx : ‖(p : ℤ_[p]) * x‖ < 1 := by
    rw [norm_mul, PadicInt.norm_p]
    calc (p : ℝ)⁻¹ * ‖x‖ ≤ (p : ℝ)⁻¹ := mul_le_of_le_one_right (by positivity) x.norm_le_one
      _ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  rw [PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact hpx.ne'), norm_one,
    max_eq_left hpx.le]

/-- **`1 + p²z` is a `p`-th power in `ℤ_p`** (`p` odd): Hensel's lemma from `a = 1 + pz`, where
`‖a^p − 1 − p²z‖ ≤ ‖p‖³ < ‖p a^{p−1}‖²`. -/
theorem exists_pow_eq_one_add_p_sq (hp2 : p ≠ 2) (z : ℤ_[p]) :
    ∃ γ : ℤ_[p], γ ^ p = 1 + (p : ℤ_[p]) ^ 2 * z := by
  set a : ℤ_[p] := 1 + (p : ℤ_[p]) * z with ha_def
  obtain ⟨w, hw⟩ := p_cube_dvd_one_add_pow (S := ℤ_[p]) hp2 z
  have hpn0 : 0 < ‖(p : ℤ_[p])‖ := by
    rw [PadicInt.norm_p]
    exact inv_pos.2 (by exact_mod_cast hp.out.pos)
  have hpn : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have ha : ‖a‖ = 1 := norm_one_add_p_mul z
  set F : ℤ_[p][X] := X ^ p - C (1 + (p : ℤ_[p]) ^ 2 * z) with hF_def
  have hF : aeval a F = (p : ℤ_[p]) ^ 3 * w := by
    rw [← hw, hF_def]
    simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hF' : aeval a (derivative F) = (p : ℤ_[p]) * a ^ (p - 1) := by
    rw [hF_def, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    simp
  obtain ⟨γ, hγ, -⟩ := hensels_lemma (F := F) (a := a) (by
    rw [hF, hF', norm_mul, norm_pow, norm_mul, norm_pow, ha, one_pow, mul_one]
    calc ‖(p : ℤ_[p])‖ ^ 3 * ‖w‖ ≤ ‖(p : ℤ_[p])‖ ^ 3 :=
          mul_le_of_le_one_right (by positivity) w.norm_le_one
      _ < ‖(p : ℤ_[p])‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hpn0 hpn (by norm_num))
  refine ⟨γ, ?_⟩
  rw [hF_def] at hγ
  simpa [sub_eq_zero] using hγ

/-- **If `1 + pk` is a `p`-th power in `ℤ_p` then `p ∣ k`** (`p` odd): reducing mod `p`, the root
is `1 + pδ`, and `(1 + pδ)^p ≡ 1 mod p²`. -/
theorem dvd_of_pow_eq_one_add_mul (hp2 : p ≠ 2) {γ : ℤ_[p]} {k : ℤ}
    (h : γ ^ p = 1 + (p : ℤ_[p]) * k) : (p : ℤ) ∣ k := by
  have h1 : PadicInt.toZMod γ = 1 := by
    have := congrArg PadicInt.toZMod h
    rwa [map_pow, ZMod.pow_card, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self,
      zero_mul, add_zero] at this
  have hmem : γ - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  obtain ⟨δ, hδ⟩ := hmem
  obtain ⟨w, hw⟩ := p_cube_dvd_one_add_pow (S := ℤ_[p]) hp2 δ
  have hγ : γ = 1 + (p : ℤ_[p]) * δ := by rw [← hδ]; ring
  have hγp : γ ^ p - 1 = (p : ℤ_[p]) ^ 2 * δ + (p : ℤ_[p]) ^ 3 * w := by
    rw [hγ]
    linear_combination hw
  have hk : (p : ℤ_[p]) * k = (p : ℤ_[p]) * ((p : ℤ_[p]) * (δ + (p : ℤ_[p]) * w)) := by
    linear_combination hγp - h
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [← PadicInt.norm_int_lt_one_iff_dvd, PadicInt.norm_lt_one_iff_dvd]
  exact ⟨_, mul_left_cancel₀ hp0 hk⟩

/-! ## Kummer cocycles -/

/-- `ℤ_p → ℚ̄_p`. -/
noncomputable def intToAlgCl : ℤ_[p] →+* PadicAlgCl p :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

theorem intToAlgCl_injective : Function.Injective (intToAlgCl (p := p)) :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp Subtype.val_injective

theorem gal_intToAlgCl (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : ℤ_[p]) :
    σ (intToAlgCl x) = intToAlgCl x :=
  σ.commutes _

theorem one_add_p_mul_ne_zero (k : ℤ) : (1 + (p : PadicAlgCl p) * k) ≠ 0 := by
  have h : intToAlgCl (1 + (p : ℤ_[p]) * (k : ℤ_[p])) =
      1 + (p : PadicAlgCl p) * (k : PadicAlgCl p) := by
    rw [map_add, map_one, map_mul, map_natCast, map_intCast]
  rw [← h, ← map_zero intToAlgCl, Ne, intToAlgCl_injective.eq_iff]
  intro h0
  have := norm_one_add_p_mul (p := p) (k : ℤ_[p])
  rw [h0, norm_zero] at this
  exact zero_ne_one this

variable {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ p)
include hζ

theorem zeta_pow_val_natCast (n : ℕ) : ζ ^ ((n : ZMod p).val) = ζ ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

theorem zeta_pow_val_add (x y : ZMod p) : ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [← pow_add, ← zeta_pow_val_natCast hζ (x.val + y.val), Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

theorem zeta_pow_val_mul (x y : ZMod p) : ζ ^ (x * y).val = (ζ ^ x.val) ^ y.val := by
  rw [← pow_mul, ← zeta_pow_val_natCast hζ (x.val * y.val), Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

theorem zeta_pow_val_pow (x : ZMod p) : (ζ ^ x.val) ^ p = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

theorem eq_of_zeta_pow_val_mul_eq {x y : ZMod p} {w : PadicAlgCl p} (hw : w ≠ 0)
    (h : ζ ^ x.val * w = ζ ^ y.val * w) : x = y := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt x) (ZMod.val_lt y)
    (mul_right_cancel₀ hw h))

/-- Two `p`-th roots of the same nonzero element differ by a power of `ζ`. -/
theorem exists_eq_zeta_pow_val_mul {β γ : PadicAlgCl p} (hγ : γ ≠ 0) (h : β ^ p = γ ^ p) :
    ∃ m : ZMod p, β = ζ ^ m.val * γ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨n, -, hn⟩ := hζ.eq_pow_of_pow_eq_one
    (show (β / γ) ^ p = 1 by rw [div_pow, h, div_self (pow_ne_zero _ hγ)])
  exact ⟨n, by rw [zeta_pow_val_natCast hζ, hn, div_mul_cancel₀ _ hγ]⟩

omit hζ in
/-- **The cyclotomic character mod `p`**: `σ ζ = ζ^{χ(σ)}`. -/
def IsCycloChar (ζ : PadicAlgCl p) (χ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → ZMod p) :
    Prop :=
  ∀ σ, σ ζ = ζ ^ (χ σ).val

omit hζ in
/-- **A Kummer cocycle of `β`**: `σ β = ζ^{b(σ)} β`. -/
def IsKummerCocycle (ζ β : PadicAlgCl p) (b : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → ZMod p) :
    Prop :=
  ∀ σ, σ β = ζ ^ (b σ).val * β

omit hζ in
/-- **A coboundary** for the action through `χ`: `σ ↦ (χ(σ) − 1) m`. -/
def IsKummerCoboundary (χ b : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → ZMod p) : Prop :=
  ∃ m : ZMod p, ∀ σ, b σ = (χ σ - 1) * m

theorem exists_isCycloChar : ∃ χ, IsCycloChar ζ χ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  choose n hn using fun σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
    hζ.eq_pow_of_pow_eq_one (show (σ ζ) ^ p = 1 by rw [← map_pow, hζ.pow_eq_one, map_one])
  exact ⟨fun σ ↦ (n σ : ZMod p), fun σ ↦ by rw [zeta_pow_val_natCast hζ, (hn σ).2]⟩

theorem exists_isKummerCocycle {β : PadicAlgCl p} {k : ℤ}
    (hβ : β ^ p = 1 + (p : PadicAlgCl p) * k) : ∃ b, IsKummerCocycle ζ β b := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero] at hβ
    exact one_add_p_mul_ne_zero k hβ.symm
  choose m hm using fun σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
    exists_eq_zeta_pow_val_mul hζ hβ0 (show (σ β) ^ p = β ^ p by
      rw [← map_pow, hβ, map_add, map_one, map_mul, map_natCast, map_intCast])
  exact ⟨m, hm⟩

omit hζ in
/-- The `p`-th root of `intToAlgCl (1 + p²z)` that `exists_pow_eq_one_add_p_sq` provides, as a
Galois-fixed element of `ℚ̄_p`. -/
theorem exists_fixed_pow_eq (hp2 : p ≠ 2) (z : ℤ_[p]) :
    ∃ g : PadicAlgCl p, g ≠ 0 ∧ g ^ p = intToAlgCl (1 + (p : ℤ_[p]) ^ 2 * z) ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ g = g := by
  obtain ⟨γ, hγ⟩ := exists_pow_eq_one_add_p_sq hp2 z
  refine ⟨intToAlgCl γ, ?_, by rw [← map_pow, hγ], fun σ ↦ gal_intToAlgCl σ γ⟩
  rw [← map_zero intToAlgCl, Ne, intToAlgCl_injective.eq_iff]
  rintro rfl
  rw [zero_pow hp.out.ne_zero] at hγ
  have := norm_one_add_p_mul (p := p) ((p : ℤ_[p]) * z)
  rw [← mul_assoc, ← sq, ← hγ, norm_zero] at this
  exact zero_ne_one this

variable {χ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → ZMod p} (hχ : IsCycloChar ζ χ)
include hχ

omit hχ in
/-- `χ` is a character: `χ(στ) = χ(σ) χ(τ)`. -/
theorem IsCycloChar.apply_mul (hχ : IsCycloChar ζ χ)
    (σ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : χ (σ * τ) = χ σ * χ τ := by
  refine eq_of_zeta_pow_val_mul_eq hζ one_ne_zero ?_
  rw [mul_one, mul_one, ← hχ (σ * τ), AlgEquiv.mul_apply, hχ τ, map_pow, hχ σ,
    zeta_pow_val_mul hζ]

/-- **The cocycle identity** `b(στ) = b(σ) + χ(σ) b(τ)`. -/
theorem IsKummerCocycle.apply_mul {β : PadicAlgCl p} (hβ0 : β ≠ 0)
    {b : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → ZMod p} (hb : IsKummerCocycle ζ β b)
    (σ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : b (σ * τ) = b σ + χ σ * b τ := by
  refine eq_of_zeta_pow_val_mul_eq hζ hβ0 ?_
  rw [← hb (σ * τ), AlgEquiv.mul_apply, hb τ, map_mul, map_pow, hχ σ, hb σ, zeta_pow_val_add hζ,
    zeta_pow_val_mul hζ]
  ring

/-- If `β = ζ^m g` with `g` Galois-fixed, the cocycle of `β` is the coboundary of `m`. -/
theorem cocycle_eq_of_eq_mul_fixed {β g : PadicAlgCl p} (hg : g ≠ 0)
    (hfix : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ g = g) {m : ZMod p}
    (hβ : β = ζ ^ m.val * g) {b : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → ZMod p}
    (hb : IsKummerCocycle ζ β b) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    χ σ * m = b σ + m := by
  refine eq_of_zeta_pow_val_mul_eq hζ hg ?_
  have h1 := hb σ
  rw [hβ, map_mul, map_pow, hχ σ, hfix σ, ← zeta_pow_val_mul hζ, ← mul_assoc,
    ← zeta_pow_val_add hζ] at h1
  exact h1

/-- **The class of `1 + pk` vanishes iff `p ∣ k`.** -/
theorem isKummerCoboundary_iff_dvd (hp2 : p ≠ 2) {β : PadicAlgCl p} {k : ℤ}
    (hβ : β ^ p = 1 + (p : PadicAlgCl p) * k) {b : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → ZMod p}
    (hb : IsKummerCocycle ζ β b) : IsKummerCoboundary χ b ↔ (p : ℤ) ∣ k := by
  constructor
  · rintro ⟨m, hm⟩
    set γ := ζ ^ (-m).val * β with hγ
    have hfix : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ γ = γ := fun σ ↦ by
      rw [hγ, map_mul, map_pow, hχ σ, hb σ, ← zeta_pow_val_mul hζ, ← mul_assoc,
        ← zeta_pow_val_add hζ, hm σ]
      congr 3
      ring
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed γ).2 hfix
    have hγp : γ ^ p = 1 + (p : PadicAlgCl p) * k := by
      rw [hγ, mul_pow, zeta_pow_val_pow hζ, one_mul, hβ]
    have hqp : q ^ p = 1 + (p : ℚ_[p]) * k := by
      apply (algebraMap ℚ_[p] (PadicAlgCl p)).injective
      rw [map_pow, hq, hγp, map_add, map_one, map_mul, map_natCast, map_intCast]
    have hqn : ‖q‖ ≤ 1 := by
      have h1 : ‖q‖ ^ p ≤ 1 := by
        rw [← norm_pow, hqp]
        have := norm_one_add_p_mul (p := p) (k : ℤ_[p])
        rw [PadicInt.norm_def] at this
        push_cast at this
        exact this.le
      exact (pow_le_one_iff_of_nonneg (norm_nonneg q) hp.out.ne_zero).1 h1
    refine dvd_of_pow_eq_one_add_mul hp2 (γ := ⟨q, hqn⟩) ?_
    apply Subtype.val_injective
    simp only [PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_mul, PadicInt.coe_natCast,
      PadicInt.coe_intCast]
    exact hqp
  · rintro ⟨k₀, rfl⟩
    obtain ⟨g, hg0, hgp, hfix⟩ := exists_fixed_pow_eq hp2 (k₀ : ℤ_[p])
    have hgp' : g ^ p = 1 + (p : PadicAlgCl p) * ((p * k₀ : ℤ) : PadicAlgCl p) := by
      rw [hgp, map_add, map_one, map_mul, map_pow, map_natCast, map_intCast]
      push_cast
      ring
    obtain ⟨m, hm⟩ := exists_eq_zeta_pow_val_mul hζ hg0 (hβ.trans hgp'.symm)
    exact ⟨m, fun σ ↦ by
      linear_combination -(cocycle_eq_of_eq_mul_fixed hζ hχ hg0 hfix hm hb σ)⟩

/-- **The class of `1 + p(k + k')` is the sum of the classes of `1 + pk` and `1 + pk'`**: the
cocycles satisfy `b'' − b − b' ∈ B¹`, since `(1 + pk)(1 + pk') = (1 + p(k + k'))(1 + p²z)` and
`1 + p²z` has a Galois-fixed `p`-th root. -/
theorem isKummerCoboundary_add (hp2 : p ≠ 2) {β β' β'' : PadicAlgCl p} {k k' : ℤ}
    (hβ : β ^ p = 1 + (p : PadicAlgCl p) * k) (hβ' : β' ^ p = 1 + (p : PadicAlgCl p) * k')
    (hβ'' : β'' ^ p = 1 + (p : PadicAlgCl p) * (k + k'))
    {b b' b'' : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → ZMod p} (hb : IsKummerCocycle ζ β b)
    (hb' : IsKummerCocycle ζ β' b') (hb'' : IsKummerCocycle ζ β'' b'') :
    IsKummerCoboundary χ fun σ ↦ b'' σ - b σ - b' σ := by
  set u : ℤ_[p] := 1 + (p : ℤ_[p]) * ((k : ℤ_[p]) + (k' : ℤ_[p])) with hu_def
  have hu : IsUnit u := PadicInt.isUnit_iff.2 (norm_one_add_p_mul _)
  set z : ℤ_[p] := (k : ℤ_[p]) * k' * ↑hu.unit⁻¹ with hz
  have huz : u * (1 + (p : ℤ_[p]) ^ 2 * z) =
      (1 + (p : ℤ_[p]) * k) * (1 + (p : ℤ_[p]) * k') := by
    have : u * ↑hu.unit⁻¹ = 1 := hu.mul_val_inv
    rw [hz]
    linear_combination ((p : ℤ_[p]) ^ 2 * k * k') * this + hu_def
  obtain ⟨g, hg0, hgp, hfix⟩ := exists_fixed_pow_eq hp2 z
  have hβ''0 : β'' ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero] at hβ''
    exact one_add_p_mul_ne_zero (p := p) (k + k') (by push_cast; exact hβ''.symm)
  have hpow : (β * β') ^ p = (β'' * g) ^ p := by
    have := congrArg intToAlgCl huz
    rw [map_mul, hu_def, ← hgp, map_mul] at this
    simp only [map_add, map_one, map_mul, map_natCast, map_intCast] at this
    rw [mul_pow, mul_pow, hβ, hβ', hβ'', ← this]
  obtain ⟨m, hm⟩ := exists_eq_zeta_pow_val_mul hζ (mul_ne_zero hβ''0 hg0) hpow
  refine ⟨-m, fun σ ↦ ?_⟩
  have h1 := congrArg σ hm
  rw [map_mul, hb σ, hb' σ, map_mul, map_pow, hχ σ, map_mul, hb'' σ, hfix σ,
    ← zeta_pow_val_mul hζ] at h1
  have h2 : ζ ^ (b σ + b' σ + m).val * (β'' * g) = ζ ^ (χ σ * m + b'' σ).val * (β'' * g) := by
    rw [zeta_pow_val_add hζ, zeta_pow_val_add hζ, zeta_pow_val_add hζ]
    calc ζ ^ (b σ).val * ζ ^ (b' σ).val * ζ ^ m.val * (β'' * g)
        = ζ ^ (b σ).val * β * (ζ ^ (b' σ).val * β') := by
          rw [mul_assoc _ (ζ ^ m.val), ← hm]
          ring
      _ = ζ ^ (χ σ * m).val * ζ ^ (b'' σ).val * (β'' * g) := by
          rw [h1]
          ring
  have h3 := eq_of_zeta_pow_val_mul_eq hζ (mul_ne_zero hβ''0 hg0) h2
  linear_combination -h3

/-- **The class does not depend on the root**: two cocycles of `p`-th roots of `1 + pk` differ by
a coboundary (`isKummerCoboundary_add` with `k' = 0`, `β' = 1`). -/
theorem isKummerCoboundary_sub_of_eq (hp2 : p ≠ 2) {β β₂ : PadicAlgCl p} {k : ℤ}
    (hβ : β ^ p = 1 + (p : PadicAlgCl p) * k) (hβ₂ : β₂ ^ p = 1 + (p : PadicAlgCl p) * k)
    {b b₂ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → ZMod p} (hb : IsKummerCocycle ζ β b)
    (hb₂ : IsKummerCocycle ζ β₂ b₂) : IsKummerCoboundary χ fun σ ↦ b₂ σ - b σ := by
  obtain ⟨m, hm⟩ := isKummerCoboundary_add hζ hχ hp2 (k' := 0) (β' := 1) hβ (by simp)
    (by simpa using hβ₂) hb (b' := 0) (fun σ ↦ by simp) hb₂
  exact ⟨m, fun σ ↦ by simpa using hm σ⟩

/-- **The Fontaine–Laffaille class `c = −k` is zero iff the Kummer class of `1 + pk` is.** -/
theorem isKummerCoboundary_iff_eq_zero (hp2 : p ≠ 2) {β : PadicAlgCl p} {k : ℤ}
    (hβ : β ^ p = 1 + (p : PadicAlgCl p) * k) {b : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → ZMod p}
    (hb : IsKummerCocycle ζ β b) {c : ZMod p} (hc : -(k : ZMod p) = c) :
    IsKummerCoboundary χ b ↔ c = 0 := by
  rw [isKummerCoboundary_iff_dvd hζ hχ hp2 hβ hb, ← hc, neg_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

end TauTrack.FontaineLaffaille
