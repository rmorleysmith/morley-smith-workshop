import TauTrack.Corners.BSD99.RhoBar99

/-!
# Twisted differences descend: the Galois side of the level-99 Heegner points

The Heegner point of `E₉₉ = 11a3 ⊗ χ₋₃` over `K = ℚ(√−2)` is, numerically, the image under the
twist `Ψ : 11a3 ≅ E₉₉` (defined over `ℚ(√−3)`, `RhoBar99.lean`) of a difference `x − g x` of two
level-11 CM points of conductor `3`, where `g` generates `Gal(K[3]/K)` and `K[3] = K(√−3)`
(`HeegnerPoint99.lean`, `scripts/numerics/corners/bsd99/bsd99_heegner.py`). For a Kolyvagin
conductor `f` prime to `3`, the analogous candidate is `Ψ(x_{3f} − g x_{3f})` with `g` the
generator of `Gal(K[3f]/K[f])`.

This file proves the Galois-theoretic step of that construction, in the generality of a group `G`
acting on two modules intertwined by `Ψ` up to a character `χ : G → {±1}`
(`Ψ(σw) = χ(σ) σΨ(w)`):

* `smul_twist_sub`: if `σ` fixes `P` and `Q` when `χ(σ) = 1` and swaps them when `χ(σ) = −1`,
  then **`σ` fixes `Ψ(P − Q)`**. Applied to `G = Gal(K̄/K[f])`, `P = x_{3f}`, `Q = g x_{3f}`,
  this places `Ψ(x_{3f} − g x_{3f})` in `E₉₉(K[f])`, given `K[3f] = K[f](√−3)`.
* `sum_smul_twist`: on elements with `χ = 1`, **`Ψ` commutes with Galois traces**, which carries
  the level-11 trace relation `Tr x_{3f} = a_q(11) x_{3f/q}` to `E₉₉` with
  `a_q(E₉₉) = χ₋₃(q) a_q(11)` after the sign `c_s = ∏ χ₋₃(q)`.
* `smul_twistPointCoeffEquiv_sub`: the instance `G = Gal(ℚ̄/ℚ)`, `Ψ = twistPointCoeffEquiv`, with
  `χ(σ) = ±1` read off from `σ√−3 = ±√−3`.

What this file does not supply is recorded in `docs/CORNERS-BSD99-2.md` §2.
-/

open WeierstrassCurve TauCeti
open TauCeti.WorkedExamples (curve11a3)
open TauTrack.Corners.Twists.Twist99 (curve99 E99)

namespace TauTrack.Corners.BSD99

section Abstract

variable {G V₁ V₂ : Type*} [Group G] [AddCommGroup V₁] [AddCommGroup V₂]
  [DistribMulAction G V₁] [DistribMulAction G V₂]

/-- **A twisted difference is Galois-fixed.** Let `Ψ(σw) = χ(σ) σΨ(w)`. If `σ` fixes `P` and
`Q` when `χ(σ) = 1` and swaps them when `χ(σ) = −1`, then `σ` fixes `Ψ(P − Q)`. -/
theorem smul_twist_sub (χ : G →* ℤˣ) (Ψ : V₂ ≃+ V₁)
    (hΨ : ∀ (σ : G) (w : V₂), Ψ (σ • w) = (χ σ : ℤ) • (σ • Ψ w)) (σ : G) {P Q : V₂}
    (h₁ : χ σ = 1 → σ • P = P ∧ σ • Q = Q) (h₂ : χ σ = -1 → σ • P = Q ∧ σ • Q = P) :
    σ • Ψ (P - Q) = Ψ (P - Q) := by
  have h := hΨ σ (P - Q)
  rcases Int.units_eq_one_or (χ σ) with hσ | hσ
  · obtain ⟨hP, hQ⟩ := h₁ hσ
    rw [smul_sub, hP, hQ, hσ, Units.val_one, one_smul] at h
    exact h.symm
  · obtain ⟨hP, hQ⟩ := h₂ hσ
    rw [smul_sub, hP, hQ, hσ, Units.val_neg, Units.val_one, neg_one_smul, ← neg_sub, map_neg]
      at h
    exact (neg_inj.mp h).symm

/-- **A twisted sum is Galois-fixed**, by the same argument: if `σ` fixes `P` and `Q` when
`χ(σ) = 1` and swaps them with a sign when `χ(σ) = −1` (`σP = −Q`, `σQ = −P`), then `σ` fixes
`Ψ(P + Q)`. -/
theorem smul_twist_add (χ : G →* ℤˣ) (Ψ : V₂ ≃+ V₁)
    (hΨ : ∀ (σ : G) (w : V₂), Ψ (σ • w) = (χ σ : ℤ) • (σ • Ψ w)) (σ : G) {P Q : V₂}
    (h₁ : χ σ = 1 → σ • P = P ∧ σ • Q = Q) (h₂ : χ σ = -1 → σ • P = -Q ∧ σ • Q = -P) :
    σ • Ψ (P + Q) = Ψ (P + Q) := by
  have h := hΨ σ (P + Q)
  rcases Int.units_eq_one_or (χ σ) with hσ | hσ
  · obtain ⟨hP, hQ⟩ := h₁ hσ
    rw [smul_add, hP, hQ, hσ, Units.val_one, one_smul] at h
    exact h.symm
  · obtain ⟨hP, hQ⟩ := h₂ hσ
    rw [smul_add, hP, hQ, hσ, Units.val_neg, Units.val_one, neg_one_smul, ← neg_add, add_comm,
      map_neg] at h
    exact (neg_inj.mp h).symm

/-- **The twist commutes with traces over elements of trivial character**:
`Σ σΨ(w) = Ψ(Σ σw)` when `χ(σ) = 1` on the summation set. -/
theorem sum_smul_twist (χ : G →* ℤˣ) (Ψ : V₂ ≃+ V₁)
    (hΨ : ∀ (σ : G) (w : V₂), Ψ (σ • w) = (χ σ : ℤ) • (σ • Ψ w)) (s : Finset G)
    (hs : ∀ σ ∈ s, χ σ = 1) (w : V₂) :
    ∑ σ ∈ s, σ • Ψ w = Ψ (∑ σ ∈ s, σ • w) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [hΨ, hs σ hσ, Units.val_one, one_smul]

end Abstract

/-! ### The instance `11a3 → E₉₉` -/

local notation "α" => sqrtNegThree

/-- **The twisted difference of two level-11 points is fixed by `σ`**: if `σ` fixes `P` and `Q`
when `σ√−3 = √−3`, and swaps them when `σ√−3 = −√−3`, then `σ` fixes `Ψ(P − Q) ∈ E₉₉(ℚ̄)`. -/
theorem smul_twistPointCoeffEquiv_sub (σ : AbsoluteGaloisGroup ℚ)
    {P Q : (curve11a3⁄ℚ).PointCoeff}
    (h₁ : σ α = α → σ • P = P ∧ σ • Q = Q) (h₂ : σ α = -α → σ • P = Q ∧ σ • Q = P) :
    σ • twistPointCoeffEquiv (P - Q) = twistPointCoeffEquiv (P - Q) := by
  refine smul_twist_sub twistChar twistPointCoeffEquiv twistPointCoeffEquiv_smul σ
    (fun hσ ↦ h₁ ?_) (fun hσ ↦ h₂ ?_)
  · rcases apply_sqrtNegThree σ with h | h
    · exact h
    · rw [twistChar_of_eq_neg h] at hσ
      exact absurd hσ (by decide)
  · rcases apply_sqrtNegThree σ with h | h
    · rw [twistChar_of_eq h] at hσ
      exact absurd hσ (by decide)
    · exact h

/-- **Traces through the twist**: for `σ` fixing `√−3` on the summation set,
`Σ σΨ(w) = Ψ(Σ σw)`. -/
theorem sum_smul_twistPointCoeffEquiv (s : Finset (AbsoluteGaloisGroup ℚ))
    (hs : ∀ σ ∈ s, σ α = α) (w : (curve11a3⁄ℚ).PointCoeff) :
    ∑ σ ∈ s, σ • twistPointCoeffEquiv w = twistPointCoeffEquiv (∑ σ ∈ s, σ • w) :=
  sum_smul_twist twistChar twistPointCoeffEquiv twistPointCoeffEquiv_smul s
    (fun σ hσ ↦ twistChar_of_eq (hs σ hσ)) w

end TauTrack.Corners.BSD99
