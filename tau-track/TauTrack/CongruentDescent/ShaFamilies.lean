/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.ShaDescent
import TauTrack.CongruentDescent.RankFamiliesPQ

/-!
# `Ш(E_n)[2] = 0` for Genocchi's four families

For `E_n = E_{0, -n²}` and `φ = twoIsogeny 0 (-n²) : E_n → E'_n = E_{0, 4n²}`, the descent of
`CongruentRank.lean` is sharp under the local conditions `CongruentLocal n`: the bound
`#S₁ · #S₂ = 4 · 1` equals `2^{rank} · #E_n(ℚ)[2] = 1 · 4`. So the two Selmer groups are the images
of the 2-torsion, and

* `shafarevichTateGroupKer_congruentCurve_eq_bot`: `Ш(E_n)[φ] = 0` and `Ш(E'_n)[φ̂] = 0`;
* `sha_congruentCurve_two_eq_zero_of_local`: `Ш(E_n)[2] = 0` (Tau Ceti's `sha`, embeddings
  `IsSepClosed.lift`; `shafarevichTateGroup_congruentCurve_two_eq_zero_of_local` for every
  choice of embeddings).

The local conditions hold in the four families (`congruentLocal_of_prime_three_mod_eight`, …), so
`Ш(E_n)[2] = 0` for `n = p` (`p ≡ 3`), `2p` (`p ≡ 5`), `pq` (`p ≡ q ≡ 3`), `2pq`
(`p ≡ q ≡ 5 (mod 8)`).
-/

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain Module
open TauCeti TauCeti.Isogeny TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauTrack.IsogenyBSD TauTrack.GrossZagier.TunnellCongruentNumber

namespace TauTrack.CongruentDescent

theorem congruent_b_ne_zero {n : ℕ} (hn : 0 < n) : -(n : ℤ) ^ 2 ≠ 0 :=
  neg_ne_zero.mpr (pow_ne_zero 2 (by exact_mod_cast hn.ne'))

theorem congruent_disc_ne_zero {n : ℕ} (hn : 0 < n) : (0 : ℤ) ^ 2 - 4 * -(n : ℤ) ^ 2 ≠ 0 := by
  have : (0 : ℤ) ^ 2 - 4 * -(n : ℤ) ^ 2 = 4 * (n : ℤ) ^ 2 := by ring
  rw [this]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (by exact_mod_cast hn.ne'))

/-- **`Ш(E_n)[φ] = 0` and `Ш(E'_n)[φ̂] = 0`** under the local conditions of the descent, for every
choice of embeddings `τ`. -/
theorem shafarevichTateGroupKer_congruentCurve_eq_bot {n : ℕ} (hn : 0 < n) (h : CongruentLocal n)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    letI := isElliptic_twoTorsionCurveQ (congruent_b_ne_zero hn) (congruent_disc_ne_zero hn)
    letI := isElliptic_twoIsogenyTarget (congruent_b_ne_zero hn) (congruent_disc_ne_zero hn)
    (twoIsogeny 0 _ (congruent_b_ne_zero hn) (congruent_disc_ne_zero hn)).shafarevichTateGroupKer
        τ = ⊥ ∧
      (twoIsogeny 0 _ (congruent_b_ne_zero hn)
        (congruent_disc_ne_zero hn)).dual.shafarevichTateGroupKer τ = ⊥ := by
  have hb := congruent_b_ne_zero hn
  have hd := congruent_disc_ne_zero hn
  have hnsq : ¬ IsSquare (((-(n : ℤ) ^ 2 : ℤ)) : ℚ) := by
    rintro ⟨r, hr⟩
    have h1 : (0 : ℚ) < (n : ℚ) ^ 2 := by exact_mod_cast pow_pos hn 2
    have h2 := mul_self_nonneg r
    push_cast at hr
    linarith
  have hS₁ : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ -(n : ℤ) ^ 2 →
      (∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + ((0 : ℤ) : v.Completion) * M ^ 2 * e ^ 2 +
            (((-(n : ℤ) ^ 2 : ℤ) : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ ({1, -1, (n : ℤ), -(n : ℤ)} : Finset ℤ) := fun d hsq _ hdvd hloc ↦ by
    have hdn : d ∣ (n : ℤ) := (hsq.dvd_pow_iff_dvd two_ne_zero).mp (dvd_neg.mp hdvd)
    rcases h.1 d hsq hdn hloc with h | h | h | h <;> simp [h]
  have hS₂ : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ (0 : ℤ) ^ 2 - 4 * -(n : ℤ) ^ 2 →
      (∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + ((-2 * 0 : ℤ) : v.Completion) * M ^ 2 * e ^ 2 +
            ((((0 : ℤ) ^ 2 - 4 * -(n : ℤ) ^ 2 : ℤ) : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ ({1} : Finset ℤ) := fun d hsq hd0 hdvd hloc ↦ by
    have e₁ : (-2 * 0 : ℤ) = 0 := by ring
    have e₂ : (0 : ℤ) ^ 2 - 4 * -(n : ℤ) ^ 2 = 4 * (n : ℤ) ^ 2 := by ring
    rw [e₁, e₂] at hloc
    rw [e₂] at hdvd
    have hdvd' : d ∣ 2 * (n : ℤ) :=
      (hsq.dvd_pow_iff_dvd two_ne_zero).mp (by rw [mul_pow]; norm_num; exact hdvd)
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · exact absurd hloc (not_quarticSoluble_real hneg (by positivity))
    · simp [h.2 d hsq hpos hdvd' hloc]
  obtain ⟨hpos, -⟩ := two_pow_finrank_mul_natCard_le 0 (-(n : ℤ) ^ 2) hb hd hnsq _ _ hS₁ hS₂
  have : Finite (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).ker :=
    Nat.finite_of_card_ne_zero hpos.ne'
  have h4 : 4 ≤ Nat.card (nsmulAddMonoidHom
      (α := (twoTorsionCurveQ 0 (-(n : ℤ) ^ 2)).toAffine.Point) 2).ker :=
    four_le_natCard_ker_two_congruentCurve hn
  have hcard : ({1, -1, (n : ℤ), -(n : ℤ)} : Finset ℤ).card * ({1} : Finset ℤ).card ≤
      2 ^ finrank ℤ (twoTorsionCurveQ 0 (-(n : ℤ) ^ 2)).toAffine.Point *
        Nat.card (nsmulAddMonoidHom
          (α := (twoTorsionCurveQ 0 (-(n : ℤ) ^ 2)).toAffine.Point) 2).ker := by
    rw [Finset.card_singleton, mul_one]
    calc ({1, -1, (n : ℤ), -(n : ℤ)} : Finset ℤ).card ≤ 4 := Finset.card_le_four
      _ ≤ 1 * 4 := by norm_num
      _ ≤ _ := Nat.mul_le_mul Nat.one_le_two_pow h4
  exact shafarevichTateGroupKer_twoIsogeny_eq_bot 0 (-(n : ℤ) ^ 2) hb hd hnsq _ _ hS₁ hS₂ hcard τ

/-- **`Ш(E_n)[2] = 0`** under the local conditions of the descent, for every choice of embeddings
`τ`. -/
theorem shafarevichTateGroup_congruentCurve_two_eq_zero_of_local {n : ℕ} (hn : 0 < n)
    (h : CongruentLocal n)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (c : (congruentCurve n).shafarevichTateGroup τ) (hc : 2 • c = 0) : c = 0 := by
  have := isElliptic_twoTorsionCurveQ (congruent_b_ne_zero hn) (congruent_disc_ne_zero hn)
  have := isElliptic_twoIsogenyTarget (congruent_b_ne_zero hn) (congruent_disc_ne_zero hn)
  obtain ⟨h₁, h₂⟩ := shafarevichTateGroupKer_congruentCurve_eq_bot hn h τ
  exact eq_zero_of_two_nsmul_of_shafarevichTateGroupKer _
    (degree_twoIsogeny 0 _ (congruent_b_ne_zero hn) (congruent_disc_ne_zero hn)) τ h₁ h₂ c hc

/-- **`Ш(E_n)[2] = 0`** for Tau Ceti's `sha`, under the local conditions of the descent. -/
theorem sha_congruentCurve_two_eq_zero_of_local {n : ℕ} (hn : 0 < n) (h : CongruentLocal n) :
    ∀ c ∈ (congruentCurve n).sha, 2 • c = 0 → c = 0 := by
  intro c hc h2
  have key := shafarevichTateGroup_congruentCurve_two_eq_zero_of_local hn h
    (fun _ ↦ IsSepClosed.lift) ⟨c, hc⟩ (Subtype.ext h2)
  exact congrArg Subtype.val key

/-! ### The four families -/

/-- **F1**: `Ш(E_p)[2] = 0` for a prime `p ≡ 3 (mod 8)`. -/
theorem sha_two_congruentCurve_of_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    ∀ c ∈ (congruentCurve p).sha, 2 • c = 0 → c = 0 :=
  sha_congruentCurve_two_eq_zero_of_local hp.pos (congruentLocal_of_prime_three_mod_eight hp h8)

/-- **F2**: `Ш(E_{2p})[2] = 0` for a prime `p ≡ 5 (mod 8)`. -/
theorem sha_two_congruentCurve_of_prime_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) :
    ∀ c ∈ (congruentCurve (2 * p)).sha, 2 • c = 0 → c = 0 :=
  sha_congruentCurve_two_eq_zero_of_local (by have := hp.pos; omega)
    (congruentLocal_of_prime_five_mod_eight hp h8)

/-- **F3**: `Ш(E_{pq})[2] = 0` for distinct primes `p ≡ q ≡ 3 (mod 8)`. -/
theorem sha_two_congruentCurve_of_primes_three_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    ∀ c ∈ (congruentCurve (p * q)).sha, 2 • c = 0 → c = 0 :=
  sha_congruentCurve_two_eq_zero_of_local (Nat.mul_pos hp.pos hq.pos)
    (congruentLocal_of_primes_three_mod_eight hp hq hp8 hq8 hpq)

/-- **F4**: `Ш(E_{2pq})[2] = 0` for distinct primes `p ≡ q ≡ 5 (mod 8)`. -/
theorem sha_two_congruentCurve_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) :
    ∀ c ∈ (congruentCurve (2 * p * q)).sha, 2 • c = 0 → c = 0 :=
  sha_congruentCurve_two_eq_zero_of_local (by have := hp.pos; have := hq.pos; positivity)
    (congruentLocal_of_primes_five_mod_eight hp hq hp8 hq8 hpq)

end TauTrack.CongruentDescent
