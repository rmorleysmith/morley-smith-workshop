import TauTrack.Hub.SchottkyGenusThreePoly

/-!
# Thetanulls with characteristics and the addition formula, in every degree

`Hub/SchottkyGenusTwo.lean` has the second order theta constants
`Θ[α](Z) = Σ_{p ≡ α (2)} exp(πi pᵀZp / 2)` (`theta2`) and the forms
`Q_{e,s}(X) = Σ_α (−1)^{s·α} X_α X_{α+e}` (`qForm`, in `Hub/SchottkyGenusThreePoly.lean`). This file
defines the thetanulls of the first order

  `θ[a; b](Z) = Σ_{m ∈ ℤⁿ} (−1)^{b·m} exp(πi (2m + a)ᵀ Z (2m + a) / 4)`  (`thetaChar`),

for integer vectors `a`, `b` (the classical thetanull of characteristic `(a/2, b/2)` without the
constant `i^{a·b}`, which is `±1` on the even characteristics), and proves the **addition formula**
in every degree `n` (`thetaChar_sq`):

  `θ[a; b](Z)² = Q_{a,b}(Θ(Z)) = Σ_α (−1)^{b·α} Θ[α](Z) Θ[α + a](Z)`.

Proof: the square is a sum over pairs `(m, m′)`; the substitution `u = m + m′ + a`, `v = m − m′`
is injective with image the pairs `u ≡ v + a (mod 2)`, and
`(u + v)ᵀZ(u + v) + (u − v)ᵀZ(u − v) = 2(uᵀZu + vᵀZv)` (`qTerm_add_mul_qTerm_sub`).

Classical (the addition formula for theta functions, here at the zero argument). Script:
`scripts/numerics/schottky_genus3_relation.py`, assertion A. No novelty claimed.
-/

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SchottkyGenusThree

open Complex Matrix TauTrack.Hub.SchottkyGenusTwo TauTrack.Hub.CodeTheta
open scoped Real

section ThetaChar

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Reduction modulo 2 of an integer vector. -/
abbrev red (p : n → ℤ) : n → ZMod 2 := fun i => (p i : ZMod 2)

/-- The term `exp(πi pᵀ Z p / 4)` of the thetanulls of the first order. -/
noncomputable def qTerm (Z : Matrix n n ℂ) (p : n → ℤ) : ℂ :=
  cexp (π * I * (∑ a, ∑ b, (p a : ℂ) * (p b : ℂ) * Z b a) / 4)

/-- **The thetanull with characteristic** `θ[a; b](Z) = Σ_m (−1)^{b·m} exp(πi (2m+a)ᵀZ(2m+a)/4)`. -/
noncomputable def thetaChar (Z : Matrix n n ℂ) (a b : n → ℤ) : ℂ :=
  ∑' m : n → ℤ, bitSgn ((∑ i, b i * m i : ℤ) : ZMod 2) * qTerm Z (fun i => 2 * m i + a i)

theorem norm_bitSgn (x : ZMod 2) : ‖bitSgn x‖ = 1 := by
  rw [bitSgn]; split_ifs <;> simp

theorem bitSgn_mul_self (x : ZMod 2) : bitSgn x * bitSgn x = 1 := by
  rw [bitSgn]; split_ifs <;> simp

theorem qTerm_eq_halfTerm (Z : Matrix n n ℂ) (p : n → ℤ) :
    qTerm Z p = halfTerm ((((1 / 2 : ℝ) : ℂ)) • Z) p := by
  rw [qTerm, halfTerm]
  refine congrArg cexp ?_
  have h : ∑ a, ∑ b, (p a : ℂ) * (p b : ℂ) * ((((1 / 2 : ℝ) : ℂ)) • Z) b a =
      (1 / 2 : ℂ) * ∑ a, ∑ b, (p a : ℂ) * (p b : ℂ) * Z b a := by
    simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast
    ring
  rw [h]
  ring

/-- Absolute convergence of the thetanulls of the first order. -/
theorem summable_norm_qTerm (Z : Matrix n n ℂ) (hZ : (Z.map Complex.im).PosDef) :
    Summable fun p : n → ℤ => ‖qTerm Z p‖ := by
  have hpd : ((((1 / 2 : ℝ) : ℂ) • Z).map Complex.im).PosDef := by
    have h : ((((1 / 2 : ℝ) : ℂ) • Z).map Complex.im) = (1 / 2 : ℝ) • Z.map Complex.im := by
      ext i j; simp
    rw [h]
    exact hZ.smul (by norm_num)
  simpa only [qTerm_eq_halfTerm] using summable_norm_halfTermMatrix _ hpd

theorem affine_injective (a : n → ℤ) :
    Function.Injective fun (m : n → ℤ) (i : n) => 2 * m i + a i := by
  intro m m' h
  funext i
  have := congrFun h i
  simp only at this
  omega

/-- Absolute convergence of the series `thetaChar`. -/
theorem summable_norm_thetaChar_term (Z : Matrix n n ℂ) (hZ : (Z.map Complex.im).PosDef)
    (a b : n → ℤ) :
    Summable fun m : n → ℤ =>
      ‖bitSgn ((∑ i, b i * m i : ℤ) : ZMod 2) * qTerm Z (fun i => 2 * m i + a i)‖ := by
  simp only [norm_mul, norm_bitSgn, one_mul]
  exact (summable_norm_qTerm Z hZ).comp_injective (affine_injective a)

/-- `(u + v)ᵀZ(u + v) + (u − v)ᵀZ(u − v) = 2(uᵀZu + vᵀZv)` on the terms. -/
theorem qTerm_add_mul_qTerm_sub (Z : Matrix n n ℂ) (u v : n → ℤ) :
    qTerm Z (fun i => u i + v i) * qTerm Z (fun i => u i - v i) = halfTerm Z u * halfTerm Z v := by
  rw [qTerm, qTerm, halfTerm, halfTerm, ← Complex.exp_add, ← Complex.exp_add]
  refine congrArg cexp ?_
  have h : ∑ a, ∑ b, (((u a + v a : ℤ) : ℂ)) * ((u b + v b : ℤ) : ℂ) * Z b a +
      ∑ a, ∑ b, (((u a - v a : ℤ) : ℂ)) * ((u b - v b : ℤ) : ℂ) * Z b a =
      2 * (∑ a, ∑ b, (u a : ℂ) * (u b : ℂ) * Z b a + ∑ a, ∑ b, (v a : ℂ) * (v b : ℂ) * Z b a) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast
    ring
  have key : ∀ S1 S2 Su Sv : ℂ, S1 + S2 = 2 * (Su + Sv) →
      π * I * S1 / 4 + π * I * S2 / 4 = π * I * Su / 2 + π * I * Sv / 2 := fun S1 S2 Su Sv h => by
    linear_combination (π * I / 4) * h
  exact key _ _ _ _ h

theorem zmod2_intCast_sub (x y : ℤ) : ((x - y : ℤ) : ZMod 2) = (x : ZMod 2) + (y : ZMod 2) := by
  push_cast
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

/-- **The addition formula**: `θ[a; b](Z)² = Σ_α (−1)^{b·α} Θ[α](Z) Θ[α + a](Z)`, in every
degree. -/
theorem thetaChar_sq {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) (a b : n → ℤ) :
    thetaChar Z a b ^ 2 = qForm (theta2 Z) (red a) (red b) := by
  -- the common value: a sum over the pairs `(u, v)` with `u ≡ v + a`
  let G : (n → ℤ) × (n → ℤ) → ℂ := fun w =>
    if red w.1 = red w.2 + red a then
      bitSgn ((∑ i, b i * w.2 i : ℤ) : ZMod 2) * (halfTerm Z w.1 * halfTerm Z w.2) else 0
  let φ : (n → ℤ) × (n → ℤ) → (n → ℤ) × (n → ℤ) := fun z =>
    (fun i => z.1 i + z.2 i + a i, fun i => z.1 i - z.2 i)
  have hφ : Function.Injective φ := by
    intro z z' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have e1 := congrFun h1 i
      have e2 := congrFun h2 i
      simp only [φ] at e1 e2
      omega
    · have e1 := congrFun h1 i
      have e2 := congrFun h2 i
      simp only [φ] at e1 e2
      omega
  have hsupp : Function.support G ⊆ Set.range φ := by
    intro w hw
    have hc : red w.1 = red w.2 + red a := by
      by_contra hc
      exact hw (ite_eq_right hc)
    have ht : ∀ i, ∃ t : ℤ, w.1 i - w.2 i - a i = 2 * t := fun i => by
      rw [← intCast_zmod2_eq_zero_iff]
      have := congrFun hc i
      simp only [red, Pi.add_apply] at this
      push_cast
      rw [this]
      ring
    choose t ht using ht
    refine ⟨(fun i => w.2 i + t i, t), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · simp only [φ]
      have := ht i
      omega
    · simp only [φ]
      omega
  have hL : thetaChar Z a b ^ 2 = ∑' w, G w := by
    rw [sq, thetaChar, tsum_mul_tsum_of_summable_norm (summable_norm_thetaChar_term Z hZ a b)
      (summable_norm_thetaChar_term Z hZ a b), ← hφ.tsum_eq hsupp]
    refine tsum_congr fun z => ?_
    have hc : red (φ z).1 = red (φ z).2 + red a := by
      funext i
      simp only [red, φ, Pi.add_apply]
      rw [zmod2_intCast_sub]
      push_cast
      ring
    have hs : bitSgn ((∑ i, b i * z.1 i : ℤ) : ZMod 2) * bitSgn ((∑ i, b i * z.2 i : ℤ) : ZMod 2) =
        bitSgn ((∑ i, b i * (φ z).2 i : ℤ) : ZMod 2) := by
      rw [← bitSgn_add]
      congr 1
      simp only [φ]
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
      ring
    have hq : qTerm Z (fun i => 2 * z.1 i + a i) * qTerm Z (fun i => 2 * z.2 i + a i) =
        halfTerm Z (φ z).1 * halfTerm Z (φ z).2 := by
      rw [← qTerm_add_mul_qTerm_sub]
      congr 2
      · funext i
        simp only [φ]
        ring
      · funext i
        simp only [φ]
        ring
    simp only [G]
    rw [ite_eq_left hc, ← hs, ← hq]
    ring
  have hind : ∀ β : n → ZMod 2,
      Summable fun p : n → ℤ => ‖if red p = β then halfTerm Z p else 0‖ := fun β =>
    (summable_norm_halfTermMatrix Z hZ).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
      split_ifs <;> simp
  have hR : qForm (theta2 Z) (red a) (red b) = ∑' w, G w := by
    rw [qForm]
    have hprod : ∀ α : n → ZMod 2, sgn (red b) α * (theta2 Z α * theta2 Z (α + red a)) =
        ∑' w : (n → ℤ) × (n → ℤ), sgn (red b) α *
          ((if red w.1 = α + red a then halfTerm Z w.1 else 0) *
            (if red w.2 = α then halfTerm Z w.2 else 0)) := fun α => by
      rw [tsum_mul_left, mul_comm (theta2 Z α), theta2, theta2,
        tsum_mul_tsum_of_summable_norm (hind _) (hind _)]
    rw [Finset.sum_congr rfl fun α _ => hprod α, ← Summable.tsum_finsetSum fun α _ =>
      (summable_mul_of_summable_norm (hind _) (hind _)).mul_left _]
    refine tsum_congr fun w => ?_
    rw [Finset.sum_eq_single (red w.2)]
    · simp only [G, ite_true]
      have hsg : sgn (red b) (red w.2) = bitSgn ((∑ i, b i * w.2 i : ℤ) : ZMod 2) := by
        rw [sgn]
        congr 1
        push_cast
        rfl
      rw [hsg]
      split_ifs <;> ring
    · intro α _ hα
      rw [ite_eq_right (Ne.symm hα), mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

end ThetaChar

end TauTrack.Hub.SchottkyGenusThree
