module

public import TauTrack.ShimuraKohnen.TwistGeneral

/-!
# Round 15, phase B: the twist datum at `D = −3`

The genus character `χ₋₃` on binary forms `[a, b, c]` with `3 | Δ`: `χ₋₃(Q) = (n/3)` for any `n`
represented by `Q` prime to `3` (`a` if `3 ∤ a`, else `c`), and `0` if `3 | (a, b, c)`. With the
plus-space component `μ ≡ −Δ/3 (mod 4)` it is a `TwistDatum` with `t = 3` (`twistM3`); its finite
identity (`sIdentity`) is proved in `ℤ[ω]`, `ω = e(1/3)`, by a `decide` table over `a, d mod 3`,
`μ ∈ {0, 1}` and `ρ mod 6`. So the `χ₋₃`-twisted generating theta has the `S`-law
(`twThetaM3_S`) and `T`-law (`twThetaM3_T`) of the `D = −4` theta of `TwistPoisson`.

**The finite identity in `ℤ[ω]`.** `e(n/3) = ev(e3 n)` (`cexp_third`) and `e(k/6) = (−1)^k e(2k/3)`
(`phase_sixth`), with `ev(p, q) = p + qω` and `ω = (−1 + √3 i)/2` (`om_eq`), so `ω² = −1 − ω`
and `2√3 i = 2(1 + 2ω)`. The identity
`2√3 Ŵ_μ(−d, ρ, a) = i Σ_{ν mod 6} e(ρν/6) (Ŵ_0 + (1 − 2μ)Ŵ_1)(a, ν, d)` becomes
`(2 + 4ω) Ŵ_μ(−d, ρ, a) + Σ_ν e(ρν/6) (Ŵ_0 + (1 − 2μ)Ŵ_1)(a, ν, d) = 0` in `ℤ[ω]` (`tableF`).

No named inputs. No novelty is claimed.

**Links reached.** The Gauss sum `Σ_{c mod 3} (c/3) e(c/3) = i√3` is the case `d = 1` of the table;
the table as a whole is the intertwining of Bruinier–Ono, Prop. 3.2, at `Δ = −3`.

Sources: Gross–Kohnen–Zagier, *Math. Ann.* 278 (1987), §I.2 (the genus character `χ_D` on forms
with `D | Δ`); Bruinier–Ono, *Adv. Math.* 246 (2013), Prop. 3.2 `[memory]`.
-/

@[expose] public section

open Complex
open scoped Real UpperHalfPlane

namespace TauTrack.ShimuraKohnen.MinusThree

open TauTrack.ShimuraKohnen
open TauTrack.Siegel.PlusSpace (phase4N)

/-! ## The genus character `χ₋₃` -/

/-- `χ₋₃(n) = (n/3)`. -/
def leg3 (n : ℤ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- **The weights at `D = −3`**: `χ₋₃(Q)` on the forms with `Δ = −3(μ + 4m)`. -/
def wM3 (μ a b c : ℤ) : ℤ :=
  if (b ^ 2 - 4 * a * c) % 3 = 0 ∧ (-((b ^ 2 - 4 * a * c) / 3)) % 4 = μ then
    (if a % 3 = 0 then leg3 c else leg3 a) else 0

theorem leg3_emod (n : ℤ) : leg3 (n % 3) = leg3 n := by
  unfold leg3
  rw [show n % 3 % 3 = n % 3 by omega]

theorem abs_wM3_le (μ a b c : ℤ) : |wM3 μ a b c| ≤ 1 := by
  unfold wM3 leg3
  split_ifs <;> simp

theorem cond_shift (D K μ : ℤ) :
    ((D + 12 * K) % 3 = 0 ∧ (-((D + 12 * K) / 3)) % 4 = μ) ↔
      (D % 3 = 0 ∧ (-(D / 3)) % 4 = μ) := by
  omega

/-- `W_μ(a, b, c)` depends on `a mod 3`, `b mod 6`, `c mod 3`. -/
theorem wM3_emod (μ a b c : ℤ) : wM3 μ a b c = wM3 μ (a % 3) (b % 6) (c % 3) := by
  have hb : 6 * (b / 6) + b % 6 = b := by omega
  have ha : 3 * (a / 3) + a % 3 = a := by omega
  have hc : 3 * (c / 3) + c % 3 = c := by omega
  have h : b ^ 2 - 4 * a * c = ((b % 6) ^ 2 - 4 * (a % 3) * (c % 3)) +
      12 * (3 * (b / 6) ^ 2 + (b / 6) * (b % 6) -
        (3 * (a / 3) * (c / 3) + (a / 3) * (c % 3) + (a % 3) * (c / 3))) := by
    linear_combination (-(b + 6 * (b / 6) + b % 6)) * hb + 4 * c * ha +
      4 * (3 * (a / 3) + a % 3) * hc
  unfold wM3
  rw [h]
  simp only [cond_shift]
  rw [leg3_emod, leg3_emod, show a % 3 % 3 = a % 3 by omega]

/-- **The twist datum at `D = −3`.** -/
def twistM3 : TwistDatum where
  t := 3
  t_pos := by norm_num
  W := wM3
  abs_le := abs_wM3_le
  add_c μ a b c m := by
    rw [wM3_emod, wM3_emod μ a b c]
    congr 1
    push_cast
    omega
  add_b μ a b c m := by
    rw [wM3_emod, wM3_emod μ a b c]
    congr 1
    push_cast
    omega
  supp μ a b c h := by
    by_cases hc : (b ^ 2 - 4 * a * c) % 3 = 0 ∧ (-((b ^ 2 - 4 * a * c) / 3)) % 4 = μ
    · obtain ⟨h1, h2⟩ := hc
      generalize b ^ 2 - 4 * a * c = D at h1 h2 ⊢
      exact ⟨(-(D / 3) - μ) / 4, by push_cast; omega⟩
    · exact (h (by show wM3 μ a b c = 0; unfold wM3; simp only [hc, ↓reduceIte])).elim

theorem twistM3_t : twistM3.t = 3 := rfl

theorem twistM3_W : twistM3.W = wM3 := rfl

/-! ## `ℤ[ω]` as pairs -/

/-- `ω = e(1/3)`. -/
noncomputable def om : ℂ := cexp (2 * π * I / 3)

theorem om_eq : om = (-1 + Real.sqrt 3 * I) / 2 := by
  unfold om
  have e : 2 * π * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I := by push_cast; ring
  have hc : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [e, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, hc, hs]
  push_cast
  ring

theorem sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

theorem om_sq : om ^ 2 = -1 - om := by
  rw [om_eq]
  linear_combination (-1 / 4 : ℂ) * sqrt3_sq + (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * I_sq

/-- Multiplication in `ℤ[ω]`, `ω² = −1 − ω`, on pairs `p + qω`. -/
def zmul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- The embedding `ℤ[ω] → ℂ`. -/
noncomputable def ev (x : ℤ × ℤ) : ℂ := x.1 + x.2 * om

theorem ev_add (x y : ℤ × ℤ) : ev (x + y) = ev x + ev y := by
  simp only [ev, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem ev_zero : ev 0 = 0 := by simp [ev]

theorem ev_neg (x : ℤ × ℤ) : ev (-x) = -ev x := by
  simp only [ev, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

theorem ev_smul (k : ℤ) (x : ℤ × ℤ) : ev (k • x) = k * ev x := by
  simp only [ev, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

theorem ev_zmul (x y : ℤ × ℤ) : ev (zmul x y) = ev x * ev y := by
  simp only [ev, zmul]
  push_cast
  linear_combination (-(x.2 : ℂ) * y.2) * om_sq

/-- `ev` as an additive map. -/
noncomputable def evHom : ℤ × ℤ →+ ℂ := AddMonoidHom.mk' ev ev_add

theorem ev_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) :
    ev (∑ i ∈ s, f i) = ∑ i ∈ s, ev (f i) :=
  map_sum evHom f s

/-- `e(n/3)` in `ℤ[ω]`. -/
def e3 (k : ℤ) : ℤ × ℤ := if k % 3 = 0 then (1, 0) else if k % 3 = 1 then (0, 1) else (-1, -1)

/-- `e(k/6) = (−1)^k e(2k/3)` in `ℤ[ω]`. -/
def e6 (k : ℤ) : ℤ × ℤ := if k % 2 = 0 then e3 (2 * k) else -e3 (2 * k)

theorem cexp_third (n : ℤ) : cexp (2 * π * I * n / 3) = ev (e3 n) := by
  have hn : 3 * (n / 3) + n % 3 = n := by omega
  have e : 2 * π * I * (n : ℂ) / 3 =
      ((n % 3 : ℤ) : ℂ) * (2 * π * I / 3) + ((n / 3 : ℤ) : ℂ) * (2 * π * I) := by
    have hnC : (n : ℂ) = 3 * ((n / 3 : ℤ) : ℂ) + ((n % 3 : ℤ) : ℂ) := by exact_mod_cast hn.symm
    rw [hnC]
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_intCast_mul]
  change om ^ (n % 3) = _
  unfold e3
  have h0 : 0 ≤ n % 3 := by omega
  have h3 : n % 3 < 3 := by omega
  generalize n % 3 = r at h0 h3 ⊢
  interval_cases r
  · simp [ev]
  · simp [ev]
  · simp [ev, om_sq]
    ring

theorem phase_sixth (k : ℤ) : cexp (2 * π * I * ((2 * k : ℤ) : ℂ) / (4 * 3)) = ev (e6 k) := by
  have e : 2 * π * I * ((2 * k : ℤ) : ℂ) / (4 * 3) = 2 * π * I * ((2 * k : ℤ) : ℂ) / 3 +
      (k : ℂ) * (π * I) + ((-k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    cexp_third, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  unfold e6
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · simp only [h, ↓reduceIte, (Int.even_iff.mpr h).neg_one_zpow, mul_one]
  · simp only [h, one_ne_zero, ↓reduceIte, (Int.odd_iff.mpr h).neg_one_zpow, ev_neg]
    ring

/-! ## The finite identity -/

/-- `Ŵ_μ(a, b, d)` in `ℤ[ω]`. -/
def whatV (μ a b d : ℤ) : ℤ × ℤ := ∑ r : Fin 3, wM3 μ a b ((r : ℕ) : ℤ) • e3 (((r : ℕ) : ℤ) * d)

theorem e3_congr {k k' : ℤ} (h : k % 3 = k' % 3) : e3 k = e3 k' := by
  unfold e3; rw [h]

theorem whatV_congr {μ a a' b d d' : ℤ} (ha : a % 3 = a' % 3) (hd : d % 3 = d' % 3) :
    whatV μ a b d = whatV μ a' b d' := by
  unfold whatV
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [wM3_emod μ a, wM3_emod μ a', ha,
    e3_congr (k := ((r : ℕ) : ℤ) * d) (k' := ((r : ℕ) : ℤ) * d')
      (by rw [Int.mul_emod, hd, ← Int.mul_emod])]

/-- **The table**: `(2 + 4ω) Ŵ_μ(−d, ρ, a) + Σ_{ν mod 6} e(ρν/6) (Ŵ_0 + (1 − 2μ)Ŵ_1)(a, ν, d)`. -/
def tableF (μ a d : ℤ) (ρ : ZMod (2 * twistM3.t)) : ℤ × ℤ :=
  zmul (2, 4) (whatV μ (-d) ρ.val a) +
    ∑ ν : ZMod (2 * twistM3.t),
      zmul (e6 ((ρ.val : ℤ) * (ν.val : ℤ))) (whatV 0 a ν.val d + (1 - 2 * μ) • whatV 1 a ν.val d)

theorem tableF_congr (μ a d : ℤ) (ρ : ZMod (2 * twistM3.t)) :
    tableF μ a d ρ = tableF μ (a % 3) (d % 3) ρ := by
  unfold tableF
  have h1 : ∀ μ' b, whatV μ' (-d) b a = whatV μ' (-(d % 3)) b (a % 3) :=
    fun _ _ ↦ whatV_congr (by omega) (by omega)
  have h2 : ∀ μ' b, whatV μ' a b d = whatV μ' (a % 3) b (d % 3) :=
    fun _ _ ↦ whatV_congr (by omega) (by omega)
  simp only [h1, h2]

/-- **The finite identity at `D = −3`, in `ℤ[ω]`**: a `decide` table over `a, d mod 3`,
`μ ∈ {0, 1}`, `ρ mod 6`. -/
theorem tableF_eq_zero (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (a d : ℤ) (ρ : ZMod (2 * twistM3.t)) :
    tableF μ a d ρ = 0 := by
  rw [tableF_congr]
  obtain ⟨A, hA, hA0, hA3⟩ : ∃ A, a % 3 = A ∧ 0 ≤ A ∧ A < 3 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨D, hD, hD0, hD3⟩ : ∃ D, d % 3 = D ∧ 0 ≤ D ∧ D < 3 := ⟨_, rfl, by omega, by omega⟩
  rw [hA, hD]
  revert ρ
  rcases hμ with rfl | rfl <;> interval_cases A <;> interval_cases D <;> decide

theorem what_eq (μ a b d : ℤ) : twistM3.what μ a b d = ev (whatV μ a b d) := by
  unfold TwistDatum.what whatV
  rw [ev_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ev_smul, twistM3_W, ← cexp_third]
  have h3 : (twistM3.t : ℂ) = 3 := by rw [twistM3_t]; norm_num
  congr 2
  rw [h3]
  push_cast
  ring

theorem phase_eq (x y : ℤ) : phase4N twistM3.t (2 * x * y) = ev (e6 (x * y)) := by
  rw [← phase_sixth]
  unfold phase4N
  rw [twistM3_t]
  push_cast
  ring_nf

theorem kap_eq : twistM3.kap = ((Real.sqrt 3 : ℝ) : ℂ) := by
  unfold TwistDatum.kap
  rw [twistM3_t]
  push_cast
  rfl

/-- **The finite identity of the `D = −3` datum** (the hypothesis of `TwistDatum.twThetaD_S`). -/
theorem sIdentity : twistM3.SIdentity := by
  intro μ hμ a d ρ
  have h := congrArg ev (tableF_eq_zero μ hμ a d ρ)
  simp only [tableF, ev_add, ev_zmul, ev_sum, ev_smul, ev_zero] at h
  simp only [what_eq, phase_eq, kap_eq]
  have h24 : ev (2, 4) = 2 * ((Real.sqrt 3 : ℝ) : ℂ) * I := by
    simp only [ev]
    rw [om_eq]
    push_cast
    ring
  rw [h24] at h
  push_cast at h
  linear_combination (-I) * h +
    (2 * ((Real.sqrt 3 : ℝ) : ℂ) * ev (whatV μ (-d) ρ.val a)) * I_sq

/-! ## The `S`- and `T`-laws of the `χ₋₃`-twisted theta -/

/-- **The `S`-law at `D = −3`**, for the `χ₋₃`-twisted generating theta:
`T_μ(−1/τ, z; s/τ) = |τ| i (−iτ/2)^{1/2} (T_0 + (1 − 2μ)T_1)(τ, z; s)`. -/
theorem twThetaM3_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    twistM3.twThetaD μ (-1 / τ) z (s / τ) =
      ‖τ‖ * (I * (-I * (τ / 2)) ^ (1 / 2 : ℂ)) *
        (twistM3.twThetaD 0 τ z s + (1 - 2 * (μ : ℂ)) * twistM3.twThetaD 1 τ z s) :=
  twistM3.twThetaD_S sIdentity hτ z s μ hμ

/-- **The `T`-law at `D = −3`**: `T_μ(τ + 1) = e(−μ/4) T_μ(τ)`. -/
theorem twThetaM3_T (τ : ℂ) (z : ℍ) (s : ℂ) (μ : ℤ) :
    twistM3.twThetaD μ (τ + 1) z s = cexp (-(π * I * μ / 2)) * twistM3.twThetaD μ τ z s :=
  twistM3.twThetaD_T τ z s μ

end TauTrack.ShimuraKohnen.MinusThree
