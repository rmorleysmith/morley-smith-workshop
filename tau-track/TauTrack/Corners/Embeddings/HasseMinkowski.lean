module

public import TauTrack.Corners.Embeddings.MatrixLift
public import TauTrack.Corners.Embeddings.RamifiedPrime
public import TauTrack.GrossZagier.HasseMinkowskiQuat

/-!
# Hasse–Minkowski embeddings into any `ClassList p c₁ c₃ h`

For every class list `C : MassFormula.ClassList p c₁ c₃ h` of `B_{p,∞} = ℍ[ℚ, c₁, 0, c₃]` (`p` an
odd prime) and every negative discriminant `d < 0` with `¬ p² ∣ d` and `jacobiSym d p ≠ 1` (i.e.
`p` is inert or ramified in `ℚ(√d)` and does not divide the conductor of `O_d`), this module proves
unconditionally that `ℚ(√d)` embeds into `B_{p,∞}`:

* `exists_pure_im_qnrd_eq_of_classList`: `∃ δ : ℍ[ℚ, c₁, 0, c₃], δ.re = 0 ∧ qnrd δ = (-d : ℚ)`
  (hence `δ * δ = (d : ℍ[ℚ, c₁, 0, c₃])`).
* `exists_algHom_of_classList`: `Nonempty (QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])`.

The quaternary quadratic form `Q(t, x, y, z) = d t² − c₁ x² − c₃ y² + c₁ c₃ z²` is locally
isotropic everywhere:
* at `∞`: `d < 0` and `−c₁ > 0`;
* at every finite prime `ℓ ≠ p` (including `ℓ = 2`): directly from
  `MatrixLift.exists_pure_im_padic_isotropic_of_glue`;
* at `p`: pulled back via Gross's ternary basis `Q₀.τ₁` (`qpolar_tau1`) to `d + yᵀ S₁ y = 0`:
  - inert (`p ∤ d`, `legendreSym p d = −1`): `legendreSym p (−d · S₁ k₀ k₀) = 1` via
    `RamifiedPrime.legendreSym_neg_c_eq_neg_one`, followed by Hensel lifting;
  - ramified (`p ‖ d`, `d = p d'`): the orthogonal restriction of `S₁/p` to `ker(μ mod p)` is a
    nondegenerate binary quadratic form over `𝔽_p`, which represents `−d'` smoothly by pigeonhole
    and lifts to `ℤ_[p]` by Hensel's lemma.

Classical (recalled): Hasse–Minkowski theorem for quaternary forms over `ℚ`, local-global principle
for embeddings of quadratic fields into quaternion algebras (Voight, *Quaternion Algebras*,
Thm. 14.6.7). No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix
open TauCeti IsDedekindDomain NumberField NumberField.InfinitePlace

namespace TauTrack.Corners.Embeddings

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky
open TauTrack.GrossZagier TauTrack.GrossZagier.HasseMinkowskiQuat
open TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.MassFormula

variable {c₁ c₃ : ℚ}

/-! ## Nondegenerate binary quadratic forms over `𝔽_p` and `ℤ_[p]` -/

section BinaryQuadPadic

/-- Over `𝔽_p` (`p` odd prime), the squares have cardinality `≥ (p + 1) / 2`, i.e.,
`p + 1 ≤ 2 * |{u² : u ∈ 𝔽_p}|`. -/
private lemma card_squares_zmod_ge {p : ℕ} [Fact p.Prime] :
    p + 1 ≤ 2 * (Finset.univ.image (fun u : ZMod p ↦ u ^ 2)).card := by
  set S := Finset.univ.image (fun u : ZMod p ↦ u ^ 2)
  have h0S : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hfib_sum : Fintype.card (ZMod p) =
      ∑ y ∈ S, (Finset.univ.filter (fun u : ZMod p ↦ u ^ 2 = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun u _ ↦ Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
  have hfib0 : (Finset.univ.filter (fun u : ZMod p ↦ u ^ 2 = 0)).card = 1 := by
    have hset : Finset.univ.filter (fun u : ZMod p ↦ u ^ 2 = 0) = {0} := by
      ext u
      simp
    rw [hset, Finset.card_singleton]
  have hfib_le2 : ∀ y ∈ S, (Finset.univ.filter (fun u : ZMod p ↦ u ^ 2 = y)).card ≤ 2 := by
    intro y hy
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hy
    have hsub : Finset.univ.filter (fun u : ZMod p ↦ u ^ 2 = u₀ ^ 2) ⊆ {u₀, -u₀} := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hu
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [ZMod.card p, ← Finset.add_sum_erase S _ h0S, hfib0] at hfib_sum
  have hle : ∑ y ∈ S.erase 0, (Finset.univ.filter (fun u : ZMod p ↦ u ^ 2 = y)).card ≤
      ∑ _y ∈ S.erase 0, 2 :=
    Finset.sum_le_sum fun y hy ↦ hfib_le2 y (Finset.mem_of_mem_erase hy)
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0S] at hle
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  omega

/-- Over `𝔽_p` (`p` odd prime), every diagonal form `u² + Δ v²` with `Δ ≠ 0` represents every
`t : ZMod p`. -/
private lemma exists_sq_add_mul_sq_zmod {p : ℕ} [Fact p.Prime] {Δ t : ZMod p} (hΔ : Δ ≠ 0) :
    ∃ u v : ZMod p, u ^ 2 + Δ * v ^ 2 = t := by
  set S₁ := Finset.univ.image (fun u : ZMod p ↦ u ^ 2)
  set S₂ := S₁.image (fun z : ZMod p ↦ t - Δ * z)
  have hinj : Function.Injective (fun z : ZMod p ↦ t - Δ * z) := fun a b h ↦ by
    have h1 : Δ * a = Δ * b := by linear_combination -h
    exact mul_left_cancel₀ hΔ h1
  have hS₂_card : S₂.card = S₁.card := Finset.card_image_of_injective S₁ hinj
  have hsum : p + 1 ≤ S₁.card + S₂.card := by
    rw [hS₂_card, ← two_mul]; exact card_squares_zmod_ge
  have hunion : (S₁ ∪ S₂).card ≤ p := by
    have h := Finset.card_le_univ (S₁ ∪ S₂)
    rwa [ZMod.card p] at h
  have hinter : 0 < (S₁ ∩ S₂).card := by
    have h := Finset.card_union_add_card_inter S₁ S₂
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter
  rw [Finset.mem_inter] at hz
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hz.1
  obtain ⟨w, hw, hzw⟩ := Finset.mem_image.mp hz.2
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hw
  refine ⟨u, v, ?_⟩
  rw [hu, ← hzw, ← hv]
  ring

/-- Over `𝔽_p` (`p` odd prime), every nondegenerate binary quadratic form
`α x² + 2 β x y + γ y²` (`α γ − β² ≠ 0`) represents every element `−d'`. -/
private lemma exists_binary_quad_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (α β γ d' : ZMod p) (hdet : α * γ - β ^ 2 ≠ 0) :
    ∃ x y : ZMod p, α * x ^ 2 + 2 * β * x * y + γ * y ^ 2 + d' = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) hd
    have := (Fact.out : p.Prime).two_le
    omega
  by_cases hα : α = 0
  · subst hα
    have hβ : β ≠ 0 := by
      intro h0
      rw [h0] at hdet
      simp at hdet
    have h2β : 2 * β ≠ 0 := mul_ne_zero h2ne hβ
    refine ⟨-(γ + d') * (2 * β)⁻¹, 1, ?_⟩
    have hinv : 2 * β * (2 * β)⁻¹ = 1 := mul_inv_cancel₀ h2β
    calc (0 : ZMod p) * (-(γ + d') * (2 * β)⁻¹) ^ 2 +
          2 * β * (-(γ + d') * (2 * β)⁻¹) * 1 + γ * 1 ^ 2 + d'
        = -(γ + d') * (2 * β * (2 * β)⁻¹) + γ + d' := by ring
      _ = 0 := by rw [hinv]; ring
  · obtain ⟨u, v, huv⟩ := exists_sq_add_mul_sq_zmod (Δ := α * γ - β ^ 2) (t := -(α * d')) hdet
    refine ⟨α⁻¹ * (u - β * v), v, ?_⟩
    have hinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
    have hmul : α * (α * (α⁻¹ * (u - β * v)) ^ 2 + 2 * β * (α⁻¹ * (u - β * v)) * v +
        γ * v ^ 2 + d') = 0 := by
      have h1 : α * (α * (α⁻¹ * (u - β * v)) ^ 2 + 2 * β * (α⁻¹ * (u - β * v)) * v +
          γ * v ^ 2 + d') =
          (α * α⁻¹) ^ 2 * (u - β * v) ^ 2 + (α * α⁻¹) * (2 * β * (u - β * v) * v) +
          α * γ * v ^ 2 + α * d' := by ring
      rw [h1, hinv]
      linear_combination huv
    exact (mul_eq_zero.mp hmul).resolve_left hα

/-- Hensel lift of a 1-variable integer polynomial `a T² + b T + c` over `ℤ_[p]` from a simple root
modulo `p`. -/
private lemma hensel_quad_padicInt {p : ℕ} [Fact p.Prime] (a b c : ℤ) (x₀ : ZMod p)
    (hroot : (a : ZMod p) * x₀ ^ 2 + (b : ZMod p) * x₀ + (c : ZMod p) = 0)
    (hderiv : 2 * (a : ZMod p) * x₀ + (b : ZMod p) ≠ 0) :
    ∃ x : ℤ_[p], (a : ℤ_[p]) * x ^ 2 + (b : ℤ_[p]) * x + (c : ℤ_[p]) = 0 := by
  have hp_prime : p.Prime := Fact.out
  let a₀ : ℤ_[p] := (x₀.val : ℤ_[p])
  let F : Polynomial ℤ_[p] :=
    Polynomial.C (a : ℤ_[p]) * Polynomial.X ^ 2 +
    Polynomial.C (b : ℤ_[p]) * Polynomial.X +
    Polynomial.C (c : ℤ_[p])
  have hmod : (p : ℤ) ∣ a * (x₀.val : ℤ) ^ 2 + b * (x₀.val : ℤ) + c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [ZMod.natCast_zmod_val] using hroot
  obtain ⟨k, hk⟩ := hmod
  have hFa : F.eval a₀ = (p : ℤ_[p]) * (k : ℤ_[p]) := by
    simp only [F, a₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    have hk' : ((a * (x₀.val : ℤ) ^ 2 + b * (x₀.val : ℤ) + c : ℤ) : ℤ_[p]) =
        ((p : ℤ) * k : ℤ) := by exact_mod_cast hk
    simpa using hk'
  have hFder : F.derivative.eval a₀ = ((2 * a * (x₀.val : ℤ) + b : ℤ) : ℤ_[p]) := by
    have hder : F.derivative =
        Polynomial.C (a : ℤ_[p]) * (2 * Polynomial.X) + Polynomial.C (b : ℤ_[p]) := by
      simp [F]
      norm_num
    rw [hder]
    simp only [a₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    ring
  have hder_norm : ‖F.derivative.eval a₀‖ = 1 := by
    rw [hFder, PadicInt.norm_intCast_eq_one_iff]
    have hndvd : ¬ (p : ℤ) ∣ 2 * a * (x₀.val : ℤ) + b := by
      intro hd
      apply hderiv
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      push_cast at hz
      simpa [ZMod.natCast_zmod_val] using hz
    exact ((Nat.prime_iff_prime_int.mp hp_prime).coprime_iff_not_dvd.mpr hndvd).symm
  have hnormF : ‖F.eval a₀‖ < ‖F.derivative.eval a₀‖ ^ 2 := by
    rw [hFa, hder_norm, one_pow, norm_mul, PadicInt.norm_p]
    have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp_prime.one_lt
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _))
      (inv_lt_one_of_one_lt₀ hp_gt)
  obtain ⟨z, hz, _⟩ := hensels_lemma hnormF
  refine ⟨z, ?_⟩
  simpa [F] using hz

/-- Over `ℤ_[p]` (`p` odd prime), every nondegenerate binary quadratic form `α X² + 2 β X Y + γ Y²`
(`p ∤ α γ − β²`) represents every `p`-adic unit `−d'` (`p ∤ d'`). -/
private lemma exists_binary_quad_padicInt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (α β γ d' : ℤ) (hdet : ¬ (p : ℤ) ∣ α * γ - β ^ 2) (hd' : ¬ (p : ℤ) ∣ d') :
    ∃ X Y : ℤ_[p],
      (α : ℤ_[p]) * X ^ 2 + 2 * (β : ℤ_[p]) * X * Y + (γ : ℤ_[p]) * Y ^ 2 + (d' : ℤ_[p]) = 0 := by
  have hdetZ : (α : ZMod p) * (γ : ZMod p) - (β : ZMod p) ^ 2 ≠ 0 := by
    intro h0
    apply hdet
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h0
  have hd'Z : (d' : ZMod p) ≠ 0 := by
    intro h0
    exact hd' ((ZMod.intCast_zmod_eq_zero_iff_dvd d' p).mp h0)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) hd
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨x₀, y₀, hxy⟩ := exists_binary_quad_zmod hp2 (α : ZMod p) (β : ZMod p) (γ : ZMod p)
    (d' : ZMod p) hdetZ
  -- At least one partial derivative is nonzero mod `p`
  have hgrad : 2 * (α : ZMod p) * x₀ + 2 * (β : ZMod p) * y₀ ≠ 0 ∨
      2 * (γ : ZMod p) * y₀ + 2 * (β : ZMod p) * x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hg1, hg2⟩
    have h1 : (α : ZMod p) * x₀ + (β : ZMod p) * y₀ = 0 :=
      (mul_eq_zero.mp (show (2 : ZMod p) * ((α : ZMod p) * x₀ + (β : ZMod p) * y₀) = 0 by
        linear_combination hg1)).resolve_left h2ne
    have h2 : (β : ZMod p) * x₀ + (γ : ZMod p) * y₀ = 0 :=
      (mul_eq_zero.mp (show (2 : ZMod p) * ((β : ZMod p) * x₀ + (γ : ZMod p) * y₀) = 0 by
        linear_combination hg2)).resolve_left h2ne
    have hx0 : x₀ = 0 :=
      (mul_eq_zero.mp (show ((α : ZMod p) * (γ : ZMod p) - (β : ZMod p) ^ 2) * x₀ = 0 by
        linear_combination (γ : ZMod p) * h1 - (β : ZMod p) * h2)).resolve_left hdetZ
    have hy0 : y₀ = 0 :=
      (mul_eq_zero.mp (show ((α : ZMod p) * (γ : ZMod p) - (β : ZMod p) ^ 2) * y₀ = 0 by
        linear_combination (α : ZMod p) * h2 - (β : ZMod p) * h1)).resolve_left hdetZ
    rw [hx0, hy0] at hxy
    simp at hxy
    exact hd'Z hxy
  rcases hgrad with hgx | hgy
  · -- Lift `X` with `Y = y₀.val` fixed
    set yZ : ℤ := (y₀.val : ℤ)
    have hroot : (α : ZMod p) * x₀ ^ 2 + ((2 * β * yZ : ℤ) : ZMod p) * x₀ +
        ((γ * yZ ^ 2 + d' : ℤ) : ZMod p) = 0 := by
      push_cast
      have hy : (yZ : ZMod p) = y₀ := by simp [yZ]
      rw [hy]
      linear_combination hxy
    have hder : 2 * (α : ZMod p) * x₀ + ((2 * β * yZ : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      have hy : (yZ : ZMod p) = y₀ := by simp [yZ]
      rw [hy]
      exact hgx
    obtain ⟨X, hX⟩ := hensel_quad_padicInt α (2 * β * yZ) (γ * yZ ^ 2 + d') x₀ hroot hder
    refine ⟨X, (yZ : ℤ_[p]), ?_⟩
    push_cast at hX
    linear_combination hX
  · -- Lift `Y` with `X = x₀.val` fixed
    set xZ : ℤ := (x₀.val : ℤ)
    have hroot : (γ : ZMod p) * y₀ ^ 2 + ((2 * β * xZ : ℤ) : ZMod p) * y₀ +
        ((α * xZ ^ 2 + d' : ℤ) : ZMod p) = 0 := by
      push_cast
      have hx : (xZ : ZMod p) = x₀ := by simp [xZ]
      rw [hx]
      linear_combination hxy
    have hder : 2 * (γ : ZMod p) * y₀ + ((2 * β * xZ : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      have hx : (xZ : ZMod p) = x₀ := by simp [xZ]
      rw [hx]
      exact hgy
    obtain ⟨Y, hY⟩ := hensel_quad_padicInt γ (2 * β * xZ) (α * xZ ^ 2 + d') y₀ hroot hder
    refine ⟨(xZ : ℤ_[p]), Y, ?_⟩
    push_cast at hY
    linear_combination hY

end BinaryQuadPadic

/-! ## Local isotropy at `p` via Gross's ternary form `S₁` -/

section RamifiedLocalIsotropy

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- Pulling back `−c₁ x² − c₃ y² + c₁ c₃ z²` along `Q₀.τ₁` over `ℚ_[p]` yields `Q₀.S₁`. -/
private lemma padic_pure_im_form_of_tau1 [Fact p.Prime] (u : Fin 3 → ℚ_[p]) :
    let Q₀ := C.glue 0 0
    let xI : ℚ_[p] := ∑ r : Fin 3, ((Q₀.τ₁ r).imI : ℚ_[p]) * u r
    let xJ : ℚ_[p] := ∑ r : Fin 3, ((Q₀.τ₁ r).imJ : ℚ_[p]) * u r
    let xK : ℚ_[p] := ∑ r : Fin 3, ((Q₀.τ₁ r).imK : ℚ_[p]) * u r
    (-(c₁ : ℚ_[p])) * xI ^ 2 + (-(c₃ : ℚ_[p])) * xJ ^ 2 + ((c₁ * c₃ : ℚ) : ℚ_[p]) * xK ^ 2 =
      ∑ r : Fin 3, ∑ s : Fin 3, ((Q₀.S₁ r s : ℤ) : ℚ_[p]) * u r * u s := by
  intro Q₀ xI xJ xK
  have hpol : ∀ r s : Fin 3,
      (-(c₁ : ℚ_[p])) * ((Q₀.τ₁ r).imI : ℚ_[p]) * ((Q₀.τ₁ s).imI : ℚ_[p]) +
      (-(c₃ : ℚ_[p])) * ((Q₀.τ₁ r).imJ : ℚ_[p]) * ((Q₀.τ₁ s).imJ : ℚ_[p]) +
      ((c₁ * c₃ : ℚ) : ℚ_[p]) * ((Q₀.τ₁ r).imK : ℚ_[p]) * ((Q₀.τ₁ s).imK : ℚ_[p]) =
      ((Q₀.S₁ r s : ℤ) : ℚ_[p]) := by
    intro r s
    have hq := qpolar_tau1 Q₀ r s
    rw [qpolar_eq, re_tau1_zero Q₀ r, re_tau1_zero Q₀ s] at hq
    have hcast := congrArg (Rat.cast (K := ℚ_[p])) hq
    simp only [zero_mul, zero_sub, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_intCast] at hcast
    rw [Rat.cast_mul]
    linear_combination hcast
  simp only [xI, xJ, xK, Fin.sum_univ_three]
  have h00 := hpol 0 0
  have h01 := hpol 0 1
  have h02 := hpol 0 2
  have h10 := hpol 1 0
  have h11 := hpol 1 1
  have h12 := hpol 1 2
  have h20 := hpol 2 0
  have h21 := hpol 2 1
  have h22 := hpol 2 2
  linear_combination
    u 0 * u 0 * h00 + u 0 * u 1 * h01 + u 0 * u 2 * h02 +
    u 1 * u 0 * h10 + u 1 * u 1 * h11 + u 1 * u 2 * h12 +
    u 2 * u 0 * h20 + u 2 * u 1 * h21 + u 2 * u 2 * h22

/-- Local isotropy of `d t² − c₁ x² − c₃ y² + c₁ c₃ z²` over `ℚ_[p]` whenever `¬ p² ∣ d` and
`jacobiSym d p ≠ 1`. -/
private lemma exists_padic_p_isotropic (C : ClassList p c₁ c₃ h) [Fact p.Prime] {d : ℤ}
    (hp2_ndvd : ¬ (p : ℤ) ^ 2 ∣ d) (hnot_split : jacobiSym d p ≠ 1) :
    ∃ v : Fin 4 → ℚ_[p], v ≠ 0 ∧
      (QuadraticMap.weightedSumSquares ℚ_[p] fun i ↦
        algebraMap ℚ ℚ_[p] (![(d : ℚ), -c₁, -c₃, c₁ * c₃] i)) v = 0 := by
  set Q₀ := C.glue 0 0
  -- Reduce to finding `u : Fin 3 → ℚ_[p]` with `d + ∑ r s, S₁ r s * u r * u s = 0`
  suffices ∃ u : Fin 3 → ℚ_[p],
      (d : ℚ_[p]) + ∑ r : Fin 3, ∑ s : Fin 3, ((Q₀.S₁ r s : ℤ) : ℚ_[p]) * u r * u s = 0 by
    obtain ⟨u, hu⟩ := this
    let xI : ℚ_[p] := ∑ r : Fin 3, ((Q₀.τ₁ r).imI : ℚ_[p]) * u r
    let xJ : ℚ_[p] := ∑ r : Fin 3, ((Q₀.τ₁ r).imJ : ℚ_[p]) * u r
    let xK : ℚ_[p] := ∑ r : Fin 3, ((Q₀.τ₁ r).imK : ℚ_[p]) * u r
    refine ⟨![1, xI, xJ, xK], fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    have hform := padic_pure_im_form_of_tau1 C u
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eq_ratCast, Rat.cast_intCast, Rat.cast_neg]
    have hsq : ∀ t : ℚ_[p], t * t = t ^ 2 := fun t ↦ (sq t).symm
    simp only [hsq, one_pow, mul_one]
    change (d : ℚ_[p]) + (-(c₁ : ℚ_[p])) * xI ^ 2 + (-(c₃ : ℚ_[p])) * xJ ^ 2 +
        ((c₁ * c₃ : ℚ) : ℚ_[p]) * xK ^ 2 = 0
    linear_combination hform + hu
  obtain ⟨k₀, hk₀⟩ := exists_not_dvd_muL C 0
  by_cases hpdvd : (p : ℤ) ∣ d
  · -- **Case 2 (`p ‖ d`)**: write `d = p * d'` with `p ∤ d'`
    obtain ⟨d', hd'eq⟩ := hpdvd
    have hd'_ndvd : ¬ (p : ℤ) ∣ d' := by
      intro hd
      obtain ⟨t, rfl⟩ := hd
      exact hp2_ndvd ⟨t, by rw [hd'eq]; ring⟩
    -- Polarized mod-`p` congruence: `xᵀ S₁ y ≡ c · (μ·x) · (μ·y) (mod p)`
    have hS_pol : ∀ x y : Fin 3 → ℤ,
        (p : ℤ) ∣ x ⬝ᵥ (Q₀.S₁ *ᵥ y) -
          Q₀.c * muL Q₀.mu ![x 0, x 1, x 2, 0, 0, 0] * muL Q₀.mu ![y 0, y 1, y 2, 0, 0, 0] := by
      intro x y
      have hsq : ∀ z : Fin 3 → ℤ,
          (p : ℤ) ∣ z ⬝ᵥ (Q₀.S₁ *ᵥ z) - Q₀.c * muL Q₀.mu ![z 0, z 1, z 2, 0, 0, 0] ^ 2 := by
        intro z
        have h := Q₀.sq₁ ![z 0, z 1, z 2, 0, 0, 0]
        have hN : N₁ Q₀.S₁ ![z 0, z 1, z 2, 0, 0, 0] = z ⬝ᵥ (Q₀.S₁ *ᵥ z) := by
          simp only [N₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            tf_eq_dotProduct]
        rwa [hN] at h
      have h1 := hsq (x + y)
      have h2 := hsq x
      have h3 := hsq y
      have hmu_add : muL Q₀.mu ![(x + y) 0, (x + y) 1, (x + y) 2, 0, 0, 0] =
          muL Q₀.mu ![x 0, x 1, x 2, 0, 0, 0] + muL Q₀.mu ![y 0, y 1, y 2, 0, 0, 0] := by
        simp [muL]; ring
      rw [hmu_add] at h1
      have hcomb : 2 * (x ⬝ᵥ (Q₀.S₁ *ᵥ y) -
            Q₀.c * muL Q₀.mu ![x 0, x 1, x 2, 0, 0, 0] * muL Q₀.mu ![y 0, y 1, y 2, 0, 0, 0]) =
          ((x + y) ⬝ᵥ (Q₀.S₁ *ᵥ (x + y)) -
            Q₀.c * (muL Q₀.mu ![x 0, x 1, x 2, 0, 0, 0] +
              muL Q₀.mu ![y 0, y 1, y 2, 0, 0, 0]) ^ 2) -
          (x ⬝ᵥ (Q₀.S₁ *ᵥ x) - Q₀.c * muL Q₀.mu ![x 0, x 1, x 2, 0, 0, 0] ^ 2) -
          (y ⬝ᵥ (Q₀.S₁ *ᵥ y) - Q₀.c * muL Q₀.mu ![y 0, y 1, y 2, 0, 0, 0] ^ 2) := by
        simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        rw [dotProduct_mulVec_comm_of_isSymm Q₀.symm₁ y x]
        ring
      have h2dvd : (p : ℤ) ∣ 2 * (x ⬝ᵥ (Q₀.S₁ *ᵥ y) -
          Q₀.c * muL Q₀.mu ![x 0, x 1, x 2, 0, 0, 0] * muL Q₀.mu ![y 0, y 1, y 2, 0, 0, 0]) := by
        rw [hcomb]; exact (h1.sub h2).sub h3
      exact ((hp_int_prime C).dvd_or_dvd h2dvd).resolve_left (not_p_dvd_two C)
    -- Construct `N : Matrix (Fin 3) (Fin 3) ℤ` with `p ∤ det N` and columns 1, 2 in `ker(μ)`
    set a₀ := Q₀.mu 0
    set a₁ := Q₀.mu 1
    set a₂ := Q₀.mu 2
    have hexN : ∃ N : Matrix (Fin 3) (Fin 3) ℤ,
        ¬ (p : ℤ) ∣ N.det ∧
        muL Q₀.mu ![N 0 1, N 1 1, N 2 1, 0, 0, 0] = 0 ∧
        muL Q₀.mu ![N 0 2, N 1 2, N 2 2, 0, 0, 0] = 0 := by
      fin_cases k₀
      · refine ⟨!![1, -a₁, -a₂; 0, a₀, 0; 0, 0, a₀], ?_, ?_, ?_⟩
        · have hdet : (!![1, -a₁, -a₂; 0, a₀, 0; 0, 0, a₀]).det = a₀ ^ 2 := by
            simp [Matrix.det_fin_three]; ring
          rw [hdet]
          exact fun hd ↦ hk₀ ((hp_int_prime C).dvd_of_dvd_pow hd)
        · simp [muL]; ring
        · simp [muL]; ring
      · refine ⟨!![0, a₁, 0; 1, -a₀, -a₂; 0, 0, a₁], ?_, ?_, ?_⟩
        · have hdet : (!![0, a₁, 0; 1, -a₀, -a₂; 0, 0, a₁]).det = -(a₁ ^ 2) := by
            simp [Matrix.det_fin_three]; ring
          rw [hdet]
          exact fun hd ↦ hk₀ ((hp_int_prime C).dvd_of_dvd_pow (dvd_neg.mp hd))
        · simp [muL]; ring
        · simp [muL]; ring
      · refine ⟨!![0, a₂, 0; 0, 0, a₂; 1, -a₀, -a₁], ?_, ?_, ?_⟩
        · have hdet : (!![0, a₂, 0; 0, 0, a₂; 1, -a₀, -a₁]).det = a₂ ^ 2 := by
            simp [Matrix.det_fin_three]; ring
          rw [hdet]
          exact fun hd ↦ hk₀ ((hp_int_prime C).dvd_of_dvd_pow hd)
        · simp [muL]; ring
        · simp [muL]; ring
    obtain ⟨N, hNdet, hNcol1, hNcol2⟩ := hexN
    set T := Nᵀ * Q₀.S₁ * N
    have hTsym : T.IsSymm := by
      unfold Matrix.IsSymm
      simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose, Q₀.symm₁.eq, Matrix.mul_assoc]
    have hT_entry : ∀ r s : Fin 3, T r s = (N.col r) ⬝ᵥ (Q₀.S₁ *ᵥ (N.col s)) := fun r s ↦ by
      have h1 : T r s = (Pi.single r 1) ⬝ᵥ (T *ᵥ (Pi.single s 1)) := by
        simp [single_dotProduct]
      rw [h1]
      dsimp only [T]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    have hp_col : ∀ r : Fin 3, ∀ s : Fin 3, (s = 1 ∨ s = 2) → (p : ℤ) ∣ T r s := by
      intro r s hs
      rw [hT_entry r s]
      have h := hS_pol (N.col r) (N.col s)
      have hzero : muL Q₀.mu ![(N.col s) 0, (N.col s) 1, (N.col s) 2, 0, 0, 0] = 0 := by
        rcases hs with rfl | rfl
        · exact hNcol1
        · exact hNcol2
      rw [hzero, mul_zero, sub_zero] at h
      exact h
    obtain ⟨u₁, hu₁⟩ := hp_col 0 1 (Or.inl rfl)
    obtain ⟨u₂, hu₂⟩ := hp_col 0 2 (Or.inr rfl)
    obtain ⟨α, hα⟩ := hp_col 1 1 (Or.inl rfl)
    obtain ⟨β, hβ⟩ := hp_col 1 2 (Or.inr rfl)
    obtain ⟨γ, hγ⟩ := hp_col 2 2 (Or.inr rfl)
    have hT10 : T 1 0 = (p : ℤ) * u₁ := by rw [hTsym.apply 0 1, hu₁]
    have hT20 : T 2 0 = (p : ℤ) * u₂ := by rw [hTsym.apply 0 2, hu₂]
    have hT21 : T 2 1 = (p : ℤ) * β := by rw [hTsym.apply 1 2, hβ]
    -- Show `¬ p ∣ (α γ - β²)` from `det T = 4 * p² * det(N)²`
    have hBdet : ¬ (p : ℤ) ∣ α * γ - β ^ 2 := by
      intro hd
      have hdetT : T.det = 4 * (p : ℤ) ^ 2 * N.det ^ 2 := by
        simp only [T, Matrix.det_mul, Matrix.det_transpose, Q₀.det₁]
        ring
      have hdet_exp : T.det =
          (p : ℤ) ^ 2 * (T 0 0 * (α * γ - β ^ 2) +
            (p : ℤ) * (2 * u₁ * u₂ * β - u₁ ^ 2 * γ - u₂ ^ 2 * α)) := by
        rw [Matrix.det_fin_three, hu₁, hu₂, hT10, hT20, hα, hβ, hT21, hγ]
        ring
      have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr (hp_ne_zero C))
      have hcancel : 4 * N.det ^ 2 =
          T 0 0 * (α * γ - β ^ 2) + (p : ℤ) * (2 * u₁ * u₂ * β - u₁ ^ 2 * γ - u₂ ^ 2 * α) :=
        mul_left_cancel₀ hp2_ne (by linear_combination hdetT.symm.trans hdet_exp)
      have hp_dvd4N : (p : ℤ) ∣ 4 * N.det ^ 2 := by
        rw [hcancel]
        exact (hd.mul_left _).add (dvd_mul_right _ _)
      rcases (hp_int_prime C).dvd_or_dvd hp_dvd4N with h4 | hN2
      · have h22 : (p : ℤ) ∣ 2 * 2 := by simpa using h4
        exact not_p_dvd_two C (((hp_int_prime C).dvd_or_dvd h22).elim id id)
      · exact hNdet ((hp_int_prime C).dvd_of_dvd_pow hN2)
    obtain ⟨X, Y, hXY⟩ := exists_binary_quad_padicInt (hp_ne_two C) α β γ d' hBdet hd'_ndvd
    have hXYQ : (α : ℚ_[p]) * (X : ℚ_[p]) ^ 2 + 2 * (β : ℚ_[p]) * (X : ℚ_[p]) * (Y : ℚ_[p]) +
        (γ : ℚ_[p]) * (Y : ℚ_[p]) ^ 2 + (d' : ℚ_[p]) = 0 := by
      have h := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hXY
      push_cast at h
      exact h
    -- Pull back `u = N *ᵥ ![0, X, Y]`
    let w : Fin 3 → ℚ_[p] := ![0, (X : ℚ_[p]), (Y : ℚ_[p])]
    let u : Fin 3 → ℚ_[p] := (N.map (Int.cast : ℤ → ℚ_[p])) *ᵥ w
    refine ⟨u, ?_⟩
    have hsum_T : ∑ r : Fin 3, ∑ s : Fin 3, ((Q₀.S₁ r s : ℤ) : ℚ_[p]) * u r * u s =
        ∑ a : Fin 3, ∑ b : Fin 3, ((T a b : ℤ) : ℚ_[p]) * w a * w b := by
      have hTmap : T.map (Int.cast : ℤ → ℚ_[p]) =
          (N.map (Int.cast : ℤ → ℚ_[p]))ᵀ * Q₀.S₁.map (Int.cast : ℤ → ℚ_[p]) *
          N.map (Int.cast : ℤ → ℚ_[p]) := by
        simp only [T, Matrix.map_mul_intCast, Matrix.transpose_map]
      have h1 : ∀ M : Matrix (Fin 3) (Fin 3) ℚ_[p], ∀ v : Fin 3 → ℚ_[p],
          ∑ r : Fin 3, ∑ s : Fin 3, M r s * v r * v s = v ⬝ᵥ (M *ᵥ v) := fun M v ↦ by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      change ∑ r : Fin 3, ∑ s : Fin 3, (Q₀.S₁.map (Int.cast : ℤ → ℚ_[p])) r s * u r * u s =
          ∑ a : Fin 3, ∑ b : Fin 3, (T.map (Int.cast : ℤ → ℚ_[p])) a b * w a * w b
      rw [h1, h1, hTmap]
      simp only [u, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hsum_T]
    simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_add, hα, hβ, hT21, hγ, hd'eq, Int.cast_mul, Int.cast_natCast]
    linear_combination (p : ℚ_[p]) * hXYQ
  · -- **Case 1 (`¬ p ∣ d`, so `legendreSym p d = -1`)**
    have hleg_d : legendreSym p d = -1 := by
      have hd0 : (d : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpdvd
      rcases legendreSym.eq_one_or_neg_one p hd0 with h1 | hm1
      · exfalso
        apply hnot_split
        rwa [← jacobiSym.legendreSym.to_jacobiSym]
      · exact hm1
    set S₀ : ℤ := Q₀.S₁ k₀ k₀
    set μ₀ : ℤ := Q₀.mu (Fin.castAdd 3 k₀)
    have hS₀_mod : (S₀ : ZMod p) = ((Q₀.c * μ₀ ^ 2 : ℤ) : ZMod p) := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      set e₀ : Fin 3 → ℤ := Pi.single k₀ 1
      have hsq := Q₀.sq₁ ![e₀ 0, e₀ 1, e₀ 2, 0, 0, 0]
      have hN : N₁ Q₀.S₁ ![e₀ 0, e₀ 1, e₀ 2, 0, 0, 0] = S₀ := by
        fin_cases k₀ <;> simp [N₁, LatticeCholesky.tf, S₀, e₀]
      have hμ : muL Q₀.mu ![e₀ 0, e₀ 1, e₀ 2, 0, 0, 0] = μ₀ := by
        fin_cases k₀ <;> simp [muL, μ₀, e₀]
      rwa [hN, hμ] at hsq
    have hleg_prod : legendreSym p (-d * S₀) = 1 := by
      have hmod : ((-d * S₀ : ℤ) : ZMod p) = ((d * (-Q₀.c) * μ₀ ^ 2 : ℤ) : ZMod p) := by
        push_cast
        rw [hS₀_mod]
        push_cast
        ring
      have hleg_eq : legendreSym p (-d * S₀) = legendreSym p (d * (-Q₀.c) * μ₀ ^ 2) := by
        simpa [legendreSym] using congrArg (quadraticChar (ZMod p)) hmod
      rw [hleg_eq, legendreSym.mul, legendreSym.mul, hleg_d, legendreSym_neg_c_eq_neg_one C 0]
      have hμ0Z : (μ₀ : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hk₀
      have hμsq : legendreSym p (μ₀ ^ 2) = 1 := by
        rw [sq, legendreSym.mul]
        rcases legendreSym.eq_one_or_neg_one p hμ0Z with h | h <;> rw [h] <;> norm_num
      rw [hμsq]
      norm_num
    obtain ⟨t₀, ht₀, ht₀_ne⟩ := isSquare_zmod_of_legendreSym_eq_one hleg_prod
    obtain ⟨t, ht⟩ := padic_exists_sq_add_const_eq_zero p (hp_ne_two C) (d * S₀) t₀
      (by rw [ht₀]; push_cast; ring) ht₀_ne
    have hS₀_ne : (S₀ : ℚ_[p]) ≠ 0 := by
      intro h0
      have hS₀0 : S₀ = 0 := Int.cast_eq_zero.mp h0
      rw [hS₀0, mul_zero, legendreSym.at_zero] at hleg_prod
      norm_num at hleg_prod
    refine ⟨fun r ↦ if r = k₀ then t / (S₀ : ℚ_[p]) else 0, ?_⟩
    have hsum : ∑ r : Fin 3, ∑ s : Fin 3,
        ((Q₀.S₁ r s : ℤ) : ℚ_[p]) * (if r = k₀ then t / (S₀ : ℚ_[p]) else 0) *
          (if s = k₀ then t / (S₀ : ℚ_[p]) else 0) =
        (S₀ : ℚ_[p]) * (t / (S₀ : ℚ_[p])) ^ 2 := by
      fin_cases k₀ <;> simp [S₀, sq] <;> ring
    rw [hsum]
    push_cast at ht
    field_simp [hS₀_ne]
    linear_combination ht

end RamifiedLocalIsotropy

/-! ## Global Hasse–Minkowski theorem for any `ClassList` -/

section GlobalEmbedding

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- **Global embedding theorem via Hasse–Minkowski**: for any `ClassList p c₁ c₃ h` (`p` odd prime)
and any negative discriminant `d < 0` with `¬ p² ∣ d` and `jacobiSym d p ≠ 1`, there exists a pure
imaginary quaternion `δ : ℍ[ℚ, c₁, 0, c₃]` with `δ.re = 0` and `qnrd δ = −d` (hence `δ² = d`). -/
theorem exists_pure_im_qnrd_eq_of_classList (C : ClassList p c₁ c₃ h) {d : ℤ} (hd_neg : d < 0)
    (hp2_ndvd : ¬ (p : ℤ) ^ 2 ∣ d) (hnot_split : jacobiSym d p ≠ 1) :
    ∃ δ : ℍ[ℚ, c₁, 0, c₃], δ.re = 0 ∧ qnrd δ = (-d : ℚ) := by
  let a : Fin 4 → ℚ := ![(d : ℚ), -c₁, -c₃, c₁ * c₃]
  let Q := QuadraticMap.weightedSumSquares ℚ a
  have hloc : QuadraticForm.IsLocallyIsotropic Q := by
    rw [QuadraticForm.isLocallyIsotropic_iff]
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, v = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ :=
        ⟨Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v,
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v).symm⟩
      have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
      by_cases hℓp : (ℓ : ℕ) = p
      · have hℓ_eq : ℓ = ⟨p, hp_prime C⟩ := Subtype.ext hℓp
        subst hℓ_eq
        have : Fact p.Prime := ⟨hp_prime C⟩
        obtain ⟨x, hx0, hx⟩ := exists_padic_p_isotropic C hp2_ndvd hnot_split
        exact not_anisotropic_weightedSumSquares_rat_of_padic_zero a _ ⟨p, hp_prime C⟩
          (Equiv.apply_symm_apply _ _) x hx0 hx
      · obtain ⟨x, y, z, hne, hiso⟩ :=
          exists_pure_im_padic_isotropic_of_glue (C.glue 0 0) (C.n_glue_diag 0)
            (C.latt_glue_diag 0) (C.star_mem 0) hℓp
        refine not_anisotropic_weightedSumSquares_rat_of_padic_zero a _ ℓ
          (Equiv.apply_symm_apply _ _) ![0, x, y, z] ?_ ?_
        · intro h0
          rcases hne with hx | hy | hz
          · exact hx (by simpa using congrFun h0 1)
          · exact hy (by simpa using congrFun h0 2)
          · exact hz (by simpa using congrFun h0 3)
        · simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            eq_ratCast, Rat.cast_neg, Rat.cast_mul, mul_zero, zero_add]
          linear_combination hiso
    · -- Real place: `d < 0` and `-c₁ > 0`
      let _ : Algebra ℚ ℝ := (embedding_of_isReal w.property).toAlgebra
      have hDpos : (0 : ℝ) < -d := by exact_mod_cast (by omega : (0 : ℤ) < -d)
      have hc1pos : (0 : ℝ) < -c₁ := by exact_mod_cast neg_pos.mpr C.hc₁
      have he := _root_.QuadraticForm.atRealPlaceWeightedSumSquares w a
      let xr : Fin 4 → ℝ := ![Real.sqrt (-c₁ : ℝ), Real.sqrt (-d : ℝ), 0, 0]
      have hxr0 : xr ≠ 0 := by
        intro h0
        have h1 : Real.sqrt (-d : ℝ) = 0 := by simpa [xr] using congrFun h0 1
        exact (Real.sqrt_pos.mpr hDpos).ne' h1
      have hxr : (QuadraticMap.weightedSumSquares ℝ fun i ↦
          embedding_of_isReal w.property (a i)) xr = 0 := by
        have hrat : ∀ r : ℚ, embedding_of_isReal w.property r = (r : ℝ) := fun r ↦ by
          simp
        simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, xr, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hrat,
          mul_zero, add_zero, Rat.cast_intCast, Rat.cast_neg]
        rw [Real.mul_self_sqrt hc1pos.le, Real.mul_self_sqrt hDpos.le]
        ring
      intro hani
      have hz : (_root_.QuadraticForm.atRealPlace Q w) (he.symm xr) = 0 := by
        rw [← he.map_app (he.symm xr), he.apply_symm_apply, hxr]
      exact (fun h ↦ hxr0 (by simpa using congrArg he h)) (hani (he.symm xr) hz)
  have hnot := QuadraticForm.not_anisotropic_of_isLocallyIsotropic_quaternary
    (Module.finrank_fin_fun ℚ (n := 4)) hloc
  obtain ⟨x, hx0, hx⟩ := (QuadraticMap.not_anisotropic_iff_exists Q).mp hnot
  have hc1_neg : c₁ < 0 := C.hc₁
  have hc3_neg : c₃ < 0 := C.hc₃
  have h13_pos : 0 < c₁ * c₃ := mul_pos_of_neg_of_neg hc1_neg hc3_neg
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    simp only [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, h0, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add] at hx
    have e1 := mul_nonneg (neg_nonneg.mpr hc1_neg.le) (mul_self_nonneg (x 1))
    have e2 := mul_nonneg (neg_nonneg.mpr hc3_neg.le) (mul_self_nonneg (x 2))
    have e3 := mul_nonneg h13_pos.le (mul_self_nonneg (x 3))
    have h1 : x 1 = 0 := by
      have : (-c₁) * (x 1 * x 1) = 0 := by linarith
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (neg_pos.mpr hc1_neg).ne')
    have h2 : x 2 = 0 := by
      have : (-c₃) * (x 2 * x 2) = 0 := by linarith
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (neg_pos.mpr hc3_neg).ne')
    have h3 : x 3 = 0 := by
      have : (c₁ * c₃) * (x 3 * x 3) = 0 := by linarith
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h13_pos.ne')
    exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
  refine ⟨⟨0, x 1 / x 0, x 2 / x 0, x 3 / x 0⟩, rfl, ?_⟩
  have hx' : (d : ℚ) * x 0 ^ 2 - c₁ * x 1 ^ 2 - c₃ * x 2 ^ 2 + c₁ * c₃ * x 3 ^ 2 = 0 := by
    simp only [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx
    linear_combination hx
  simp only [qnrd, zero_pow two_ne_zero, zero_sub, div_pow]
  field_simp [hx0_ne]
  linarith

/-- **Existence of a `ℚ`-algebra embedding `ℚ(√d) →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]`** for any `ClassList`
whenever `d < 0`, `¬ p² ∣ d`, and `jacobiSym d p ≠ 1`. -/
theorem exists_algHom_of_classList (C : ClassList p c₁ c₃ h) {d : ℤ} (hd_neg : d < 0)
    (hp2_ndvd : ¬ (p : ℤ) ^ 2 ∣ d) (hnot_split : jacobiSym d p ≠ 1) :
    Nonempty (QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) := by
  obtain ⟨δ, hre, hnrd⟩ := exists_pure_im_qnrd_eq_of_classList C hd_neg hp2_ndvd hnot_split
  have hsq : δ * δ = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
    have hst : star δ = -δ := by
      ext <;> simp [hre]
    have hmul : δ * star δ = ((qnrd δ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := mul_star_eq_qnrd δ
    rw [hst, mul_neg, hnrd] at hmul
    have h1 := congrArg Neg.neg hmul
    simp only [neg_neg] at h1
    rw [h1]
    ext <;> simp
  exact ⟨TauTrack.GrossZagier.QuadFieldConj.algHomOfSq δ hsq⟩

end GlobalEmbedding

end TauTrack.Corners.Embeddings
