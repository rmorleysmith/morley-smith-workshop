module

public import TauTrack.ShimuraKohnen.LiftWitness
public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke

/-!
# Hecke equivariance of the `D = −4` lift: `T(p) ∘ Φ = Φ ∘ T(p²)`

For `h = Σ c(N)qᴺ ∈ S⁺_{λ+½}(Γ₀(4))` the lift `Φ(h) ∈ S_{2λ}(SL(2, ℤ))` (`LiftCusp.shkCusp`) has
coefficients `A(n) = C_λ S(n)` with `S(n) = Σ_{de=n} χ₋₄(d) d^{λ−1} c(4e²)` (`twSum`). At every
prime `p`, including `p = 2`:

* **`kohnenT_sqCoeff`**: Kohnen's `T(p²)` along the square class of `4`,
  `(T(p²)c)(4n²) = c(4p²n²) + [p ∤ n] χ₋₄(p) p^{λ−1} c(4n²) + [p ∣ n] p^{2λ−1} c(4n²/p²)`.
  At odd `p` the last term needs `p ∣ n`; at `p = 2` the plus-space support kills `c(n²)` for
  odd `n`.
* **`conv_heckeStep`**: Hecke's step on a Dirichlet convolution with a twist satisfying
  `tw(pd) = tw(p)tw(d)`, by splitting the divisor pairs of `pm` according to `p ∣ e`
  (**`sum_antidiag_dvd_right`**, **`sum_antidiag_not_dvd_right`**).
* **`twSum_kohnenT`**, **`liftCoeff_plusHecke`**:
  `A_{T(p²)h}(n) = A_h(pn) + [p ∣ n] p^{2λ−1} A_h(n/p)`.
* **`heckeT_shkCusp`**: **`T(p) Φ(h) = Φ(T(p²) h)`** in `S_{2λ}(SL(2, ℤ))`, with `T(p)` TauCeti's
  `heckeTCuspLevelOne` (through `qExpansion_coeff_heckeTCuspLevelOne` and
  `CuspForm.qExpansion_injective`) and `T(p²)` the corpus's `plusHecke`.
* **`heckeT_shkCusp_of_eigen`**: the lift of a `T(p²)`-eigenform is a `T(p)`-eigenform with the same
  eigenvalue. **`heckeT_shkCusp_hTen`**, **`heckeSlash_discriminant_mul_E₆`**: at every prime,
  `T(p)(ΔE₆) = (c(3p²) + (−3/p)p⁸)·ΔE₆`, with `c` the coefficients of `φ_{10,1}`.

**Links reached.** The corpus's Kohnen operator (`HeckePlus.lean`) and TauCeti's level-one Hecke
operators meet through the lift: Shimura's Hecke equivariance at `t = 4`, for every plus-space
form (not only eigenforms), at every prime.

**Not here: Kohnen–Zagier at `D = −4`.** For `h ∈ S⁺_{λ+½}` a Hecke eigenform with Shimura lift `f`
(normalised, weight `2λ`) and a fundamental `D` with `(−1)^λ D > 0`,
`c(|D|)²/⟨h, h⟩ = ((λ−1)!/π^λ) |D|^{λ−½} L(f, D, λ)/⟨f, f⟩` (Kohnen–Zagier 1981 `[memory]`); for
`λ = 9`, `D = −4`: `4/⟨h, h⟩ = (8!/π⁹) 2¹⁷ L(ΔE₆ ⊗ χ₋₄, 9)/⟨ΔE₆, ΔE₆⟩`. The route in the corpus:
the lift as a theta integral (`LiftIntegral.lean`) gives `⟨f, Φ(h)⟩ = ⟨⟨f, K⟩, h⟩` by Fubini, and
the inner pairing `⟨f, K⟩` unfolds (Rankin–Selberg, as in `LiftUnfold.lean`) to the twisted central
value. `scripts/numerics/shk_kohnen_zagier.py` checks the Petersson-free form
`c(|D|)²/(|D|^{17/2} L(ΔE₆, D, 9)) = const` at ten fundamental `D < 0`, to 28 digits.

Sources: Shimura, *Ann. of Math.* 97 (1973), Hecke equivariance of the lift; Kohnen, *Math. Ann.*
248 (1980), `T(p²)` on the plus space; Kohnen–Zagier, *Invent. Math.* 64 (1981); Hecke operators
on level one after Serre, *A Course in Arithmetic*, VII §5 `[memory]`. No named inputs. No novelty
is claimed.
-/

@[expose] public section

open Complex ModularForm ArithmeticFunction
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## Reindexing the divisor pairs of `pm` -/

/-- The pairs `(d, e)` with `de = pm` and `p ∣ e` are the pairs `(d, pe)` with `de = m`. -/
theorem sum_antidiag_dvd_right {p : ℕ} (hp : 0 < p) (m : ℕ) (f : ℕ × ℕ → ℂ) :
    ∑ x ∈ (p * m).divisorsAntidiagonal, (if p ∣ x.2 then f x else 0) =
      ∑ x ∈ m.divisorsAntidiagonal, f (x.1, p * x.2) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun x ↦ (x.1, p * x.2)) (fun y ↦ (y.1, y.2 / p)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    refine ⟨⟨?_, mul_ne_zero hp.ne' hx.2⟩, dvd_mul_right p x.2⟩
    rw [← hx.1]
    ring
  · intro y hy
    rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hy
    obtain ⟨⟨h1, h2⟩, ⟨e, he⟩⟩ := hy
    rw [Nat.mem_divisorsAntidiagonal]
    simp only [he, Nat.mul_div_cancel_left e hp]
    refine ⟨?_, fun h ↦ h2 (by rw [h, mul_zero])⟩
    rw [he] at h1
    exact Nat.eq_of_mul_eq_mul_left hp (by rw [← h1]; ring)
  · intro x _
    simp [Nat.mul_div_cancel_left _ hp]
  · intro y hy
    rw [Finset.mem_filter] at hy
    simp [Nat.mul_div_cancel' hy.2]
  · intro x _
    rfl

/-- The pairs `(d, e)` with `de = pm` and `p ∤ e` are the pairs `(pd, e)` with `de = m`, `p ∤ e`. -/
theorem sum_antidiag_not_dvd_right {p : ℕ} (hp : p.Prime) (m : ℕ) (f : ℕ × ℕ → ℂ) :
    ∑ x ∈ (p * m).divisorsAntidiagonal, (if p ∣ x.2 then 0 else f x) =
      ∑ x ∈ m.divisorsAntidiagonal, (if p ∣ x.2 then 0 else f (p * x.1, x.2)) := by
  have hp0 := hp.pos
  have e1 : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℂ), ∑ x ∈ s, (if p ∣ x.2 then 0 else g x) =
      ∑ x ∈ s.filter (fun x ↦ ¬ p ∣ x.2), g x := by
    intro s g
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : p ∣ x.2 <;> simp [h]
  rw [e1, e1]
  symm
  have hdvd : ∀ y : ℕ × ℕ, y.1 * y.2 = p * m → ¬ p ∣ y.2 → p ∣ y.1 := fun y h1 h2 ↦
    ((hp.dvd_mul).mp (h1 ▸ dvd_mul_right p m)).resolve_right h2
  refine Finset.sum_nbij' (fun x ↦ (p * x.1, x.2)) (fun y ↦ (y.1 / p, y.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    refine ⟨⟨?_, mul_ne_zero hp0.ne' hx.1.2⟩, hx.2⟩
    rw [← hx.1.1]
    ring
  · intro y hy
    rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hy
    obtain ⟨d, hd⟩ := hdvd y h1 h3
    rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    simp only [hd, Nat.mul_div_cancel_left d hp0]
    refine ⟨⟨?_, fun h ↦ h2 (by rw [h, mul_zero])⟩, h3⟩
    rw [hd] at h1
    exact Nat.eq_of_mul_eq_mul_left hp0 (by rw [← h1]; ring)
  · intro x _
    simp [Nat.mul_div_cancel_left _ hp0]
  · intro y hy
    rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hy
    simp [Nat.mul_div_cancel' (hdvd y hy.1.1 hy.2)]
  · intro x _
    rfl

/-- **Hecke's step on a Dirichlet convolution.** For `tw` with `tw(pd) = tw(p) tw(d)`, put
`R′(e) = R(pe) + [p ∤ e] tw(p) R(e) + [p ∣ e] q R(e/p)`. Then
`Σ_{de = m} tw(d) R′(e) = Σ_{de = pm} tw(d) R(e) + [p ∣ m] q Σ_{de = m/p} tw(d) R(e)`. -/
theorem conv_heckeStep {p : ℕ} (hp : p.Prime) {tw : ℕ → ℂ} (htw : ∀ d, tw (p * d) = tw p * tw d)
    (R : ℕ → ℂ) (q : ℂ) (m : ℕ) :
    ∑ x ∈ m.divisorsAntidiagonal, tw x.1 * (R (p * x.2) +
        (if p ∣ x.2 then 0 else tw p * R x.2) + (if p ∣ x.2 then q * R (x.2 / p) else 0)) =
      ∑ x ∈ (p * m).divisorsAntidiagonal, tw x.1 * R x.2 +
        (if p ∣ m then q * ∑ x ∈ (m / p).divisorsAntidiagonal, tw x.1 * R x.2 else 0) := by
  have hp0 := hp.pos
  have hsplit : ∑ x ∈ (p * m).divisorsAntidiagonal, tw x.1 * R x.2 =
      ∑ x ∈ (p * m).divisorsAntidiagonal, (if p ∣ x.2 then tw x.1 * R x.2 else 0) +
      ∑ x ∈ (p * m).divisorsAntidiagonal, (if p ∣ x.2 then 0 else tw x.1 * R x.2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  have hthird : ∑ x ∈ m.divisorsAntidiagonal,
      (if p ∣ x.2 then tw x.1 * (q * R (x.2 / p)) else 0) =
      if p ∣ m then q * ∑ x ∈ (m / p).divisorsAntidiagonal, tw x.1 * R x.2 else 0 := by
    split_ifs with hm
    · obtain ⟨m', rfl⟩ := hm
      rw [sum_antidiag_dvd_right hp0 m' (fun x ↦ tw x.1 * (q * R (x.2 / p))),
        Nat.mul_div_cancel_left m' hp0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Nat.mul_div_cancel_left _ hp0]
      ring
    · refine Finset.sum_eq_zero fun x hx ↦ ?_
      have : ¬ p ∣ x.2 := fun h ↦ hm (h.trans
        (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)))
      simp [this]
  rw [hsplit, sum_antidiag_dvd_right hp0 m (fun x ↦ tw x.1 * R x.2),
    sum_antidiag_not_dvd_right hp m (fun x ↦ tw x.1 * R x.2), ← hthird,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [htw]
  split_ifs <;> ring


/-! ## Kohnen's `T(p²)` along the square class of `4` -/

theorem chiTwistAF_mul (lam a b : ℕ) :
    chiTwistAF lam (a * b) = chiTwistAF lam a * chiTwistAF lam b := by
  simp only [chiTwistAF_apply, Nat.cast_mul, chiM4_mul, Int.cast_mul, mul_pow]
  ring

/-- `R(n) = c(4n²)`: the coefficients of `h` along the square class of `4`. -/
noncomputable def sqCoeff (c : ℤ → ℂ) (n : ℕ) : ℂ := c (4 * (n : ℤ) ^ 2)

/-- **Kohnen's `T(p²)` on the class of `4`**, at every prime `p` including `2`:
`(T(p²)c)(4n²) = c(4p²n²) + [p ∤ n] χ₋₄(p) p^{λ−1} c(4n²) + [p ∣ n] p^{2λ−1} c(4n²/p²)`. -/
theorem kohnenT_sqCoeff {lam : ℕ} (hlam : 1 ≤ lam) {p : ℕ} (hp : p.Prime) {c : ℤ → ℂ}
    (hc : ∀ N, c N ≠ 0 → N % 4 = 0 ∨ N % 4 = 3) (n : ℕ) :
    sqCoeff (kohnenT ((lam : ℤ) + 1) p c) n =
      sqCoeff c (p * n) + (if p ∣ n then 0 else chiTwistAF lam p * sqCoeff c n) +
      (if p ∣ n then (p : ℂ) ^ (2 * lam - 1) * sqCoeff c (n / p) else 0) := by
  have h4 : (4 * (n : ℤ) ^ 2) % 4 = 0 := Int.mul_emod_right 4 _
  simp only [sqCoeff]
  rw [kohnenT_of_disc _ _ _ (Or.inl h4), kohnenRaw]
  have e1 : c ((p : ℤ) ^ 2 * (4 * (n : ℤ) ^ 2)) = c (4 * ((p * n : ℕ) : ℤ) ^ 2) := by
    congr 1
    push_cast
    ring
  have e2 : (kronDisc (-(4 * (n : ℤ) ^ 2)) p : ℂ) * (p : ℂ) ^ ((lam : ℤ) + 1 - 2) *
      c (4 * (n : ℤ) ^ 2) = if p ∣ n then 0 else chiTwistAF lam p * c (4 * (n : ℤ) ^ 2) := by
    by_cases h : p ∣ n
    · have hd : (p : ℤ) ∣ -(4 * (n : ℤ) ^ 2) :=
        dvd_neg.mpr (Dvd.dvd.mul_left (dvd_pow (Int.natCast_dvd_natCast.mpr h) two_ne_zero) 4)
      rw [ite_eq_left h, kronDisc_of_dvd hp hd]
      simp
    · have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).mpr h
      rw [ite_eq_right h, show -(4 * (n : ℤ) ^ 2) = -4 * (n : ℤ) ^ 2 by ring,
        kronDisc_mul_sq hp _ hcop, kronDisc_neg_four hp, chiTwistAF_apply,
        show (lam : ℤ) + 1 - 2 = ((lam - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have e3 : (p : ℂ) ^ (2 * ((lam : ℤ) + 1) - 3) *
      (if (p : ℤ) ^ 2 ∣ 4 * (n : ℤ) ^ 2 then c (4 * (n : ℤ) ^ 2 / (p : ℤ) ^ 2) else 0) =
      if p ∣ n then (p : ℂ) ^ (2 * lam - 1) * c (4 * ((n / p : ℕ) : ℤ) ^ 2) else 0 := by
    rw [show 2 * ((lam : ℤ) + 1) - 3 = ((2 * lam - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    by_cases h : p ∣ n
    · obtain ⟨e, rfl⟩ := h
      have hd : (p : ℤ) ^ 2 ∣ 4 * ((p * e : ℕ) : ℤ) ^ 2 := ⟨4 * (e : ℤ) ^ 2, by push_cast; ring⟩
      rw [ite_eq_left hd, ite_eq_left (dvd_mul_right p e), Nat.mul_div_cancel_left e hp.pos]
      congr 2
      push_cast
      rw [show 4 * ((p : ℤ) * e) ^ 2 = 4 * (e : ℤ) ^ 2 * (p : ℤ) ^ 2 by ring,
        Int.mul_ediv_cancel _ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero))]
    · rw [ite_eq_right h]
      by_cases hd : (p : ℤ) ^ 2 ∣ 4 * (n : ℤ) ^ 2
      · rw [ite_eq_left hd]
        have hp2 : p = 2 := by
          by_contra hp2
          have h1 : (p : ℤ) ∣ 4 * (n : ℤ) ^ 2 := (dvd_pow_self (p : ℤ) two_ne_zero).trans hd
          have h2 : p ∣ 4 * n ^ 2 := by exact_mod_cast h1
          rcases (hp.dvd_mul).mp h2 with h3 | h3
          · have h5 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h3)
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h5)
          · exact h (hp.dvd_of_dvd_pow h3)
        subst hp2
        have hodd : Odd (n : ℤ) := by
          rw [Int.odd_iff]
          omega
        have hq : 4 * (n : ℤ) ^ 2 / ((2 : ℕ) : ℤ) ^ 2 = (n : ℤ) ^ 2 := by
          rw [show (((2 : ℕ) : ℤ) ^ 2) = 4 by norm_num, Int.mul_ediv_cancel_left _ four_ne_zero]
        rw [hq]
        by_contra hne
        have h1 := Int.sq_emod_four_eq_one_of_odd hodd
        rcases hc _ (fun h0 ↦ hne (by rw [h0, mul_zero])) with h2 | h2 <;> omega
      · rw [ite_eq_right hd, mul_zero]
  rw [e1, e2, e3]

/-- `S(n) = Σ_{de = n} χ₋₄(d) d^{λ−1} c(4e²)`: Shimura's lift of `c` at `t = 4`. -/
noncomputable def twSum (lam : ℕ) (c : ℤ → ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, chiTwistAF lam x.1 * sqCoeff c x.2

theorem twSum_smul (lam : ℕ) (a : ℂ) (c : ℤ → ℂ) (n : ℕ) :
    twSum lam (a • c) n = a * twSum lam c n := by
  simp only [twSum, sqCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Hecke equivariance on coefficients**: `S_{T(p²)c}(m) = S_c(pm) + [p ∣ m] p^{2λ−1} S_c(m/p)`,
the coefficient form of `T(p) ∘ Shimura = Shimura ∘ T(p²)`, at every prime. -/
theorem twSum_kohnenT {lam : ℕ} (hlam : 1 ≤ lam) {p : ℕ} (hp : p.Prime) {c : ℤ → ℂ}
    (hc : ∀ N, c N ≠ 0 → N % 4 = 0 ∨ N % 4 = 3) (m : ℕ) :
    twSum lam (kohnenT ((lam : ℤ) + 1) p c) m = twSum lam c (p * m) +
      (if p ∣ m then (p : ℂ) ^ (2 * lam - 1) * twSum lam c (m / p) else 0) := by
  simp only [twSum, kohnenT_sqCoeff hlam hp hc]
  exact conv_heckeStep hp (chiTwistAF_mul lam p) (sqCoeff c) _ m

/-! ## `T(p) ∘ Φ = Φ ∘ T(p²)` as operators -/

section Operator

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

theorem liftCoeff_eq_twSum (hk : Even ((lam : ℤ) + 1)) (n : ℕ) :
    liftCoeff H n = liftC lam * twSum lam H.coeff n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [liftCoeff, twSum]
  · have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    simp only [liftCoeff, hn', ↓reduceIte, Int.toNat_natCast]
    rw [shimuraLift_four_apply H hk hn.ne']
    rfl

/-- **`T(p)` on the coefficients of the lift**:
`A_{T(p²)h}(n) = A_h(pn) + [p ∣ n] p^{2λ−1} A_h(n/p)`. -/
theorem liftCoeff_plusHecke (hk : Even ((lam : ℤ) + 1)) {m : ℕ} (hkm : (lam : ℤ) + 1 = 2 * m)
    (hm : 2 ≤ m) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    liftCoeff (plusHecke hkm hm hp H) n = liftCoeff H (p * n : ℕ) +
      (if p ∣ n then (p : ℂ) ^ (2 * lam - 1) * liftCoeff H (n / p : ℕ) else 0) := by
  rw [liftCoeff_eq_twSum _ hk, liftCoeff_eq_twSum _ hk, liftCoeff_eq_twSum _ hk, plusHecke_coeff,
    twSum_kohnenT (one_le_of_even hk) hp H.coeff_plus]
  split_ifs <;> ring

/-- **Hecke equivariance of the lift**: `T(p) Φ(h) = Φ(T(p²) h)` in `S_{2λ}(SL₂(ℤ))` at every
prime `p`, with `T(p)` TauCeti's level-one Hecke operator and `T(p²)` Kohnen's operator on the plus
space (`plusHecke`). -/
theorem heckeT_shkCusp (hk : Even ((lam : ℤ) + 1)) {m : ℕ} (hkm : (lam : ℤ) + 1 = 2 * m)
    (hm : 2 ≤ m) {p : ℕ} [NeZero p] (hp : p.Prime) :
    TauCeti.heckeTCuspLevelOne ((2 * lam : ℕ) : ℤ) p (shkCusp H hk) =
      shkCusp (plusHecke hkm hm hp H) hk := by
  apply CuspForm.qExpansion_injective one_pos one_mem_strictPeriods_SL
  ext n
  beta_reduce
  rw [TauCeti.qExpansion_coeff_heckeTCuspLevelOne, qExpansion_coeff_shkCusp,
    liftCoeff_plusHecke H hk hkm hm hp]
  simp only [qExpansion_coeff_shkCusp]
  have hz : ((2 * lam : ℕ) : ℤ) - 1 = ((2 * lam - 1 : ℕ) : ℤ) := by
    have := one_le_of_even hk
    omega
  by_cases h : p ∣ n
  · obtain ⟨e, rfl⟩ := h
    have h1 : p * e * p / 1 ^ 2 = p * (p * e) := by
      rw [one_pow, Nat.div_one]
      ring
    have h2 : p * e * p / p ^ 2 = e := by
      rw [show p * e * p = e * p ^ 2 by ring]
      exact Nat.mul_div_cancel e (pow_pos hp.pos 2)
    rw [Nat.gcd_eq_right (dvd_mul_right p e), hp.divisors,
      Finset.sum_pair (Ne.symm hp.one_lt.ne'), ite_eq_left (dvd_mul_right p e),
      Nat.mul_div_cancel_left e hp.pos, h1, h2, hz, Nat.cast_one, one_zpow, one_mul, zpow_natCast]
  · have hg : n.gcd p = 1 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    rw [hg, Nat.divisors_one, Finset.sum_singleton, ite_eq_right h, Nat.cast_one, one_zpow,
      one_mul, one_pow, Nat.div_one, add_zero, mul_comm n p]

/-- The lift of a `T(p²)`-eigenform is a `T(p)`-eigenform with the same eigenvalue. -/
theorem heckeT_shkCusp_of_eigen (hk : Even ((lam : ℤ) + 1)) {m : ℕ} (hkm : (lam : ℤ) + 1 = 2 * m)
    (hm : 2 ≤ m) {p : ℕ} [NeZero p] (hp : p.Prime) {a : ℂ}
    (ha : kohnenT ((lam : ℤ) + 1) p H.coeff = a • H.coeff) :
    TauCeti.heckeTCuspLevelOne ((2 * lam : ℕ) : ℤ) p (shkCusp H hk) = a • shkCusp H hk := by
  rw [heckeT_shkCusp H hk hkm hm hp]
  have hc : ∀ j : ℕ, liftCoeff (plusHecke hkm hm hp H) j = a * liftCoeff H j := fun j ↦ by
    rw [liftCoeff_eq_twSum _ hk, liftCoeff_eq_twSum _ hk, plusHecke_coeff, ha, twSum_smul]
    ring
  ext z
  rw [smul_apply, smul_eq_mul]
  refine (hasSum_qParam_shkCusp _ hk z).unique ?_
  convert (hasSum_qParam_shkCusp H hk z).mul_left a using 1
  funext j
  rw [hc j, smul_eq_mul, smul_eq_mul, mul_assoc]

end Operator

/-! ## The witness: `ΔE₆` is a Hecke eigenform with Kohnen's eigenvalues -/

/-- **`T(p) Φ(h) = ev(p) Φ(h)`** for `h = φ_{10,1}`'s plus form, at every prime. -/
theorem heckeT_shkCusp_hTen {p : ℕ} [NeZero p] (hp : p.Prime) :
    TauCeti.heckeTCuspLevelOne ((2 * 9 : ℕ) : ℤ) p (shkCusp hTen even_nine_add_one) =
      evTen p • shkCusp hTen even_nine_add_one :=
  heckeT_shkCusp_of_eigen hTen even_nine_add_one (m := 5) (by norm_num) (by norm_num) hp
    (hev_ten p hp)

/-- **`T(p)(ΔE₆) = (c(3p²) + (−3/p) p⁸)·ΔE₆`** at every prime `p`, on functions. -/
theorem heckeSlash_discriminant_mul_E₆ {p : ℕ} [NeZero p] (hp : p.Prime) :
    TauCeti.heckeSlashLevelOne 18 p (fun z ↦ ModularForm.discriminant z * E₆ z) =
      evTen p • (fun z ↦ ModularForm.discriminant z * E₆ z) := by
  have hf : ⇑(shkCusp hTen even_nine_add_one) =
      (-4096 : ℂ) • (fun z ↦ ModularForm.discriminant z * E₆ z) := by
    funext z
    rw [shkCusp_hTen_apply, Pi.smul_apply, smul_eq_mul]
  have h := congrArg (⇑) (heckeT_shkCusp_hTen hp)
  rw [TauCeti.coe_heckeTCuspLevelOne, FunLike.coe_smul, hf,
    TauCeti.heckeSlashLevelOne_smul] at h
  have h4 : (-4096 : ℂ) ≠ 0 := by norm_num
  have h' := congrArg (fun F : ℍ → ℂ ↦ (-4096 : ℂ)⁻¹ • F) h
  simp only [smul_smul, inv_mul_cancel₀ h4, one_smul, mul_comm (-4096 : ℂ)⁻¹,
    mul_assoc, mul_inv_cancel₀ h4, mul_one] at h'
  exact h'

end TauTrack.ShimuraKohnen
