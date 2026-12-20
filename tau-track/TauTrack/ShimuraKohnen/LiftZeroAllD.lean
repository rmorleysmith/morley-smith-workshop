module

public import TauTrack.ShimuraKohnen.LiftZeroM3
public import TauTrack.ShimuraKohnen.GaussAllD

/-!
# Phase C.1: the `(0, n)`-terms of the uniform `D < 0` lift

Mirrors `LiftZeroM3.lean` uniformly for every negative fundamental discriminant `D < 0`
(`hD : Int.IsFundamentalDiscr D`, `hDneg : D < 0`), generic weight `lam : ℕ`, and plus-space cusp
form `H : PlusCuspForm ((lam : ℤ) + 1)`.

* **Arithmetic on `ZMod (2|D|)`** (`dvd_four_t_sq_iff_of_odd`, `dvd_four_t_sq_iff_of_even`,
  `not_dvd_four_t_sq_add_of_even`): classifies solutions of `4|D| ∣ ρ² + |D|μ` in `[0, 2|D|)`.
  - For **odd `D`** (`D % 4 = 1`), there is one solution per `μ`: `ρ = 0` (`μ = 0`, even `J = 2j`)
    and `ρ = |D|` (`μ = 1`, odd `J = 2j + 1`).
  - For **even `D`** (`D % 4 = 0`), `μ = 1` has no solutions (`twTermD_zero_n_even_one = 0`), while
    `μ = 0` has two solutions `ρ = 0` and `ρ = |D|`, combined via `hasSum_int_even_odd` into a
    single sum over all `J : ℤ`.
* **The `J`-terms and derivatives** (`tjFD`, `gJD`, `tjFD_eq`, **`iteratedDeriv_tjFD`**): lands in
  `VIntegral.dKer` at `w₀ = z.im * n / √|D|` and `J' = √|D| * J / 2`.
* **Uniform Cauchy decay bound** (`norm_tjFD_le`, **`norm_iteratedDeriv_tjFD_le`**) on the scaled
  circle `R = π * z.im ^ 2 / (4 * |D|)`, yielding
  `exp (−3πy²n²/(4|D|v)) · exp (πy²/(16|D|v)) · exp (−πJ²(|D|v/4))` (`3/4 − 1/16 = 11/16 > 0`).
* **Unified component pairing** (`hMuOfD`, **`hasSum_termDensity_zero_n_allD`**):
  `F_z(τ; 0, n) = Σ_{J ∈ ℤ} h_{(|D|·J) mod 2}(τ) \overline{∂_s^λ T_J|₀} v^{λ+½}`, valid uniformly
  for both odd and even fundamental `D < 0`.

No named inputs.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory TauCeti.Multiquadratic
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## Elementary helpers for `√|D|`, `χ_D`, and two-point `ZMod` sums -/

/-- `√|D|` in `ℂ`. -/
noncomputable abbrev rD (D : ℤ) : ℂ := ((Real.sqrt D.natAbs : ℝ) : ℂ)

theorem natAbs_pos_of_neg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    0 < D.natAbs := by
  have := three_le_natAbs_of_neg hD hDneg
  omega

theorem rD_ne_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) : rD D ≠ 0 := by
  have ht : (0 : ℝ) < D.natAbs := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have h : (0 : ℝ) < Real.sqrt D.natAbs := Real.sqrt_pos.mpr ht
  show ((Real.sqrt D.natAbs : ℝ) : ℂ) ≠ 0
  exact_mod_cast h.ne'

theorem rD_sq (D : ℤ) : rD D ^ 2 = (D.natAbs : ℂ) := by
  unfold rD
  rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), ofReal_natCast]

/-- A sum over `ZMod N` with two distinct nonzero terms at `r₁, r₂ < N`. -/
theorem sum_zmod_two {N : ℕ} [NeZero N] (f : ZMod N → ℂ) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < N) (hr₂ : r₂ < N) (hne : r₁ ≠ r₂)
    (hf : ∀ ρ : ZMod N, ρ.val ≠ r₁ → ρ.val ≠ r₂ → f ρ = 0) :
    ∑ ρ : ZMod N, f ρ = f (r₁ : ZMod N) + f (r₂ : ZMod N) := by
  set a₁ : ZMod N := (r₁ : ZMod N)
  set a₂ : ZMod N := (r₂ : ZMod N)
  have ha₁ : a₁.val = r₁ := ZMod.val_cast_of_lt hr₁
  have ha₂ : a₂.val = r₂ := ZMod.val_cast_of_lt hr₂
  have hne' : a₁ ≠ a₂ := fun h ↦ hne (by rw [← ha₁, ← ha₂, h])
  rw [← Finset.sum_subset (Finset.subset_univ ({a₁, a₂} : Finset (ZMod N))), Finset.sum_pair hne']
  intro ρ _ hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
  refine hf ρ (fun h ↦ hmem.1 ?_) (fun h ↦ hmem.2 ?_)
  · rw [← ZMod.natCast_zmod_val ρ, h]
  · rw [← ZMod.natCast_zmod_val ρ, h]

/-- If `m : ℕ` is squarefree and `m ∣ c ^ 2`, then `m ∣ c`. -/
private theorem squarefree_dvd_of_dvd_sq {m c : ℕ} (hm : Squarefree m) (hd : m ∣ c ^ 2) :
    m ∣ c := by
  set g := Nat.gcd m c
  have hm0 : m ≠ 0 := hm.ne_zero
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero hm0)
  have hcop : Nat.Coprime (m / g) (c / g) := Nat.coprime_div_gcd_div_gcd hg
  have hm_eq : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m c)
  have hc_eq : g * (c / g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right m c)
  have h1 : g * (m / g) ∣ g * (g * (c / g) ^ 2) := by
    have : g * (g * (c / g) ^ 2) = c ^ 2 := by
      calc g * (g * (c / g) ^ 2) = (g * (c / g)) ^ 2 := by ring
        _ = c ^ 2 := by rw [hc_eq]
    rwa [hm_eq, this]
  have h2 : m / g ∣ g * (c / g) ^ 2 := Nat.dvd_of_mul_dvd_mul_left hg h1
  have h3 : m / g ∣ g := (hcop.pow_right 2).dvd_of_dvd_mul_right h2
  have h4 : (m / g) * (m / g) ∣ m :=
    (mul_dvd_mul_right h3 (m / g)).trans (dvd_of_eq hm_eq)
  have hunit : m / g = 1 := Nat.isUnit_iff.mp (hm (m / g) h4)
  rw [← hm_eq, hunit, mul_one]
  exact Nat.gcd_dvd_right m c

private theorem squarefree_natAbs_of_squarefree_int {k : ℤ} (hk : Squarefree k) :
    Squarefree k.natAbs := by
  intro d hd
  have hdZ : ((d : ℤ) * (d : ℤ)) ∣ k := by
    have h1 : (d * d : ℕ) ∣ k.natAbs := hd
    have h2 : ((d * d : ℕ) : ℤ) ∣ (k.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr h1
    rw [Nat.cast_mul] at h2
    exact dvd_trans h2 (Int.natAbs_dvd.mpr dvd_rfl)
  have hu : IsUnit (d : ℤ) := hk (d : ℤ) hdZ
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · exact Nat.isUnit_iff.mpr (by omega)
  · omega

/-! ## Classification of solutions to `4|D| ∣ b² + |D|μ` in `[0, 2|D|)` -/

/-- For odd negative fundamental `D` (`D % 4 = 1`) and `μ ∈ {0, 1}`, the unique solution of
`4|D| ∣ b² + |D|μ` in `0 ≤ b < 2|D|` is `b = |D| · μ`. -/
theorem dvd_four_t_sq_iff_of_odd {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (h1 : D % 4 = 1) {μ : ℤ} (hμ : μ = 0 ∨ μ = 1) {b : ℤ}
    (hb0 : 0 ≤ b) (hb : b < 2 * (D.natAbs : ℤ)) :
    (((4 * D.natAbs : ℕ) : ℤ) ∣ b ^ 2 + (D.natAbs : ℤ) * μ) ↔ b = (D.natAbs : ℤ) * μ := by
  have ht_eq : (D.natAbs : ℤ) = -D := by
    have := Int.ofNat_natAbs_of_nonpos hDneg.le
    omega
  have ht4 : (D.natAbs : ℤ) % 4 = 3 := by omega
  have ht_pos : 0 < D.natAbs := natAbs_pos_of_neg hD hDneg
  have hsfD : Squarefree D := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨_, hsf⟩ | ⟨h0, _, _⟩
    · exact hsf
    · omega
  have hsf : Squarefree D.natAbs := squarefree_natAbs_of_squarefree_int hsfD
  constructor
  · intro hdvd
    have ht_b2 : (D.natAbs : ℤ) ∣ b ^ 2 := by
      have hsub : (D.natAbs : ℤ) ∣ b ^ 2 + (D.natAbs : ℤ) * μ :=
        dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hdvd
      have := dvd_sub hsub (dvd_mul_right (D.natAbs : ℤ) μ)
      rwa [add_sub_cancel_right] at this
    have ht_b2N : D.natAbs ∣ b.natAbs ^ 2 := by
      have : (D.natAbs : ℤ) ∣ (b.natAbs ^ 2 : ℕ) := by
        simpa [Nat.cast_pow, Int.natAbs_sq] using ht_b2
      exact Int.natCast_dvd_natCast.mp this
    have ht_bN : D.natAbs ∣ b.natAbs := squarefree_dvd_of_dvd_sq hsf ht_b2N
    have ht_b : (D.natAbs : ℤ) ∣ b := by
      have h1' : (D.natAbs : ℤ) ∣ (b.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr ht_bN
      rwa [Int.natAbs_of_nonneg hb0] at h1'
    obtain ⟨k, hk⟩ := ht_b
    have hk0 : 0 ≤ k := by nlinarith
    have hk1 : k < 2 := by nlinarith
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hμ with rfl | rfl
    · rcases hk_cases with rfl | rfl
      · simpa using hk
      · exfalso
        rw [hk, mul_one, mul_zero, add_zero] at hdvd
        have h4 : (4 : ℤ) ∣ (D.natAbs : ℤ) ^ 2 :=
          dvd_trans (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact dvd_mul_right _ _) hdvd
        have h4m : (D.natAbs : ℤ) ^ 2 % 4 = 0 := Int.emod_eq_zero_of_dvd h4
        rw [sq, Int.mul_emod, ht4] at h4m
        norm_num at h4m
    · rcases hk_cases with rfl | rfl
      · exfalso
        rw [hk, mul_zero, mul_one, sq, mul_zero, zero_add] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        push_cast at hq
        have hq0 : 4 * q = 1 := by nlinarith
        omega
      · exact hk
  · rintro rfl
    rcases hμ with rfl | rfl
    · simp
    · rw [mul_one, Nat.cast_mul, Nat.cast_ofNat]
      have h4 : (4 : ℤ) ∣ (D.natAbs : ℤ) + 1 := by omega
      obtain ⟨q, hq⟩ := h4
      refine ⟨q, ?_⟩
      linear_combination (D.natAbs : ℤ) * hq

/-- For even negative fundamental `D` (`D % 4 = 0`), `4|D| ∣ b² + |D|` has no solutions in `ℤ`. -/
theorem not_dvd_four_t_sq_add_of_even {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (h0 : D % 4 = 0) (b : ℤ) :
    ¬ (((4 * D.natAbs : ℕ) : ℤ) ∣ b ^ 2 + (D.natAbs : ℤ)) := by
  have hm_prop : (D / 4) % 4 = 2 ∨ (D / 4) % 4 = 3 := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h1, _⟩ | ⟨_, _, hm⟩
    · omega
    · exact hm
  have ht_eq : (D.natAbs : ℤ) = -D := by
    have := Int.ofNat_natAbs_of_nonpos hDneg.le
    omega
  set m : ℤ := -(D / 4)
  have ht_4m : (D.natAbs : ℤ) = 4 * m := by omega
  have hm_mod : m % 4 = 1 ∨ m % 4 = 2 := by omega
  intro hdvd
  rw [Nat.cast_mul, Nat.cast_ofNat, ht_4m] at hdvd
  have h4b2 : (4 : ℤ) ∣ b ^ 2 := by
    have h4sum : (4 : ℤ) ∣ b ^ 2 + 4 * m :=
      dvd_trans (⟨4 * m, by ring⟩ : (4 : ℤ) ∣ 4 * (4 * m)) hdvd
    have := dvd_sub h4sum (dvd_mul_right 4 m)
    rwa [add_sub_cancel_right] at this
  have h2b : (2 : ℤ) ∣ b := by
    have hb2m : b ^ 2 % 4 = 0 := Int.emod_eq_zero_of_dvd h4b2
    have : b % 2 = 0 := by
      have hmod : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hmod with h | h
      · exact h
      · exfalso
        have : (b ^ 2) % 4 = ((b % 4) * (b % 4)) % 4 := by rw [sq, Int.mul_emod]
        have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
        rcases hb4 with h' | h' <;> rw [h'] at this <;> norm_num at this <;> omega
    exact Int.dvd_of_emod_eq_zero this
  obtain ⟨c, rfl⟩ := h2b
  have h4c : (4 : ℤ) ∣ c ^ 2 + m := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨m * q, ?_⟩
    linarith
  have h4cm : (c ^ 2 + m) % 4 = 0 := Int.emod_eq_zero_of_dvd h4c
  have hc2m : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
    have hsq : c ^ 2 % 4 = ((c % 4) * (c % 4)) % 4 := by rw [sq, Int.mul_emod]
    have hc4 : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
    rcases hc4 with h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> omega
  omega

/-- For even negative fundamental `D` (`D % 4 = 0`), the solutions of `4|D| ∣ b²` in
`0 ≤ b < 2|D|` are precisely `b = 0` and `b = |D|`. -/
theorem dvd_four_t_sq_iff_of_even {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (h0 : D % 4 = 0) {b : ℤ} (hb0 : 0 ≤ b) (hb : b < 2 * (D.natAbs : ℤ)) :
    (((4 * D.natAbs : ℕ) : ℤ) ∣ b ^ 2) ↔ b = 0 ∨ b = (D.natAbs : ℤ) := by
  have hsf4 : Squarefree (D / 4) := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h1, _⟩ | ⟨_, hsf, _⟩
    · omega
    · exact hsf
  have hsfm : Squarefree (D / 4).natAbs := squarefree_natAbs_of_squarefree_int hsf4
  have ht_eq : (D.natAbs : ℤ) = -D := by
    have := Int.ofNat_natAbs_of_nonpos hDneg.le
    omega
  set m : ℕ := (D / 4).natAbs
  have hmZ : (m : ℤ) = -(D / 4) := by
    have hneg : D / 4 ≤ 0 := by omega
    have := Int.ofNat_natAbs_of_nonpos hneg
    omega
  have ht_4m : (D.natAbs : ℤ) = 4 * (m : ℤ) := by omega
  have ht_pos : 0 < D.natAbs := natAbs_pos_of_neg hD hDneg
  constructor
  · intro hdvd
    rw [Nat.cast_mul, Nat.cast_ofNat, ht_4m] at hdvd
    have h16 : (16 : ℤ) ∣ b ^ 2 :=
      dvd_trans (⟨m, by ring⟩ : (16 : ℤ) ∣ 4 * (4 * (m : ℤ))) hdvd
    have h4b : (4 : ℤ) ∣ b := by
      have hb16 : b ^ 2 % 16 = 0 := Int.emod_eq_zero_of_dvd h16
      have hsq : b ^ 2 % 16 = ((b % 16) * (b % 16)) % 16 := by rw [sq, Int.mul_emod]
      have hnn : 0 ≤ b % 16 := Int.emod_nonneg b (by norm_num)
      have hlt : b % 16 < 16 := Int.emod_lt_of_pos b (by norm_num)
      have hb4 : b % 4 = (b % 16) % 4 := by omega
      have h0' : b % 4 = 0 := by
        rw [hb4]
        generalize b % 16 = r at hnn hlt hsq hb16 ⊢
        interval_cases r <;> norm_num at hsq <;> omega
      exact Int.dvd_of_emod_eq_zero h0'
    obtain ⟨c, hc⟩ := h4b
    have hm_c2 : (m : ℤ) ∣ c ^ 2 := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      rw [hc] at hq
      linarith
    have hm_c2N : m ∣ c.natAbs ^ 2 := by
      have : (m : ℤ) ∣ (c.natAbs ^ 2 : ℕ) := by simpa [Nat.cast_pow, Int.natAbs_sq] using hm_c2
      exact Int.natCast_dvd_natCast.mp this
    have hm_cN : m ∣ c.natAbs := squarefree_dvd_of_dvd_sq hsfm hm_c2N
    have hm_c : (m : ℤ) ∣ c := by
      have hc0 : 0 ≤ c := by omega
      have h1' : (m : ℤ) ∣ (c.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hm_cN
      rwa [Int.natAbs_of_nonneg hc0] at h1'
    obtain ⟨k, rfl⟩ := hm_c
    have hb_eq : b = (D.natAbs : ℤ) * k := by rw [hc, ht_4m]; ring
    have hk0 : 0 ≤ k := by nlinarith
    have hk1 : k < 2 := by nlinarith
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · left; simpa using hb_eq
    · right; simpa using hb_eq
  · rintro (rfl | rfl)
    · simp
    · rw [Nat.cast_mul, Nat.cast_ofNat, ht_4m]
      exact ⟨m, by ring⟩

/-! ## Explicit `(0, n)`-terms of `kdD` for odd and even `D < 0` -/

/-- **The `(0, n)`-term for odd negative fundamental `D` (`D % 4 = 1`)**:
`T^μ_{(0,n)} = i√|D| χ_D(n) e^{−π(yn/√|D| + i√|D|s/(2πy))²/v} θ_{|D|, |D|μ}(τ, xn/|D| + s/(2πy))`.
-/
theorem twTermD_zero_n_odd {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (h1 : D % 4 = 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) {μ : ℤ} (hμ : μ = 0 ∨ μ = 1)
    (n : ℤ) :
    (kdD D hD hDneg).twTermD μ τ z s (0, n) =
      rD D * I * (fundamentalDiscriminantChar D hD n : ℂ) *
        cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
        thetaIndex D.natAbs ((D.natAbs : ℤ) * μ) τ
          (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)) := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_of_neg hD hDneg
  have : NeZero (2 * D.natAbs) := ⟨by omega⟩
  rw [(kdD D hD hDneg).twTermD_zero_n hτ z s μ n]
  change cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
      ∑ ρ : ZMod (2 * D.natAbs), (kdD D hD hDneg).what μ 0 ρ.val n *
        thetaIndex D.natAbs ρ.val τ (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)) = _
  have hr : D.natAbs * μ.toNat < 2 * D.natAbs := by
    rcases hμ with rfl | rfl <;> simp [ht_pos]
  have hμ' : ((D.natAbs * μ.toNat : ℕ) : ℤ) = (D.natAbs : ℤ) * μ := by
    rcases hμ with rfl | rfl <;> simp
  rw [sum_zmod_single _ (D.natAbs * μ.toNat)]
  · rw [ZMod.val_cast_of_lt hr, hμ', what_zero_allD hD hDneg hμ]
    have hdvd : ((4 * D.natAbs : ℕ) : ℤ) ∣ ((D.natAbs : ℤ) * μ) ^ 2 + (D.natAbs : ℤ) * μ :=
      (dvd_four_t_sq_iff_of_odd hD hDneg h1 hμ
        (by rcases hμ with rfl | rfl <;> positivity)
        (by rcases hμ with rfl | rfl <;> omega)).mpr rfl
    rw [ite_eq_left hdvd]
    ring
  · intro ρ hρ
    rw [what_zero_allD hD hDneg hμ, ite_eq_right ?_, zero_mul]
    intro hdvd
    have hlt : (ρ.val : ℤ) < 2 * (D.natAbs : ℤ) := by exact_mod_cast ZMod.val_lt ρ
    have heq := (dvd_four_t_sq_iff_of_odd hD hDneg h1 hμ (Nat.cast_nonneg _) hlt).mp hdvd
    apply hρ
    rw [← hμ'] at heq
    exact_mod_cast heq

/-- **The `(0, n)`-term for even negative fundamental `D` (`D % 4 = 0`) at `μ = 0`**: both
`ρ = 0` and `ρ = |D|` contribute. -/
theorem twTermD_zero_n_even_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (h0 : D % 4 = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (n : ℤ) :
    (kdD D hD hDneg).twTermD 0 τ z s (0, n) =
      rD D * I * (fundamentalDiscriminantChar D hD n : ℂ) *
        cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
        (thetaIndex D.natAbs 0 τ (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)) +
          thetaIndex D.natAbs (D.natAbs : ℤ) τ
            (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im))) := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_of_neg hD hDneg
  have : NeZero (2 * D.natAbs) := ⟨by omega⟩
  rw [(kdD D hD hDneg).twTermD_zero_n hτ z s 0 n]
  change cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
      ∑ ρ : ZMod (2 * D.natAbs), (kdD D hD hDneg).what 0 0 ρ.val n *
        thetaIndex D.natAbs ρ.val τ (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)) = _
  rw [sum_zmod_two _ (r₁ := 0) (r₂ := D.natAbs) (by omega) (by omega) (by omega)]
  · rw [ZMod.val_cast_of_lt (by omega : 0 < 2 * D.natAbs),
      ZMod.val_cast_of_lt (by omega : D.natAbs < 2 * D.natAbs),
      what_zero_allD hD hDneg (Or.inl rfl), what_zero_allD hD hDneg (Or.inl rfl)]
    have hd0 : ((4 * D.natAbs : ℕ) : ℤ) ∣ ((0 : ℕ) : ℤ) ^ 2 + (D.natAbs : ℤ) * 0 := by simp
    have hdt : ((4 * D.natAbs : ℕ) : ℤ) ∣ (D.natAbs : ℤ) ^ 2 + (D.natAbs : ℤ) * 0 := by
      rw [mul_zero, add_zero]
      exact (dvd_four_t_sq_iff_of_even hD hDneg h0 (Nat.cast_nonneg _) (by omega)).mpr (Or.inr rfl)
    rw [ite_eq_left hd0, ite_eq_left hdt, Nat.cast_zero]
    ring
  · intro ρ hρ0 hρt
    rw [what_zero_allD hD hDneg (Or.inl rfl), ite_eq_right ?_, zero_mul]
    intro hdvd
    rw [mul_zero, add_zero] at hdvd
    have hlt : (ρ.val : ℤ) < 2 * (D.natAbs : ℤ) := by exact_mod_cast ZMod.val_lt ρ
    rcases (dvd_four_t_sq_iff_of_even hD hDneg h0 (Nat.cast_nonneg _) hlt).mp hdvd with h | h
    · exact hρ0 (by omega)
    · exact hρt (by omega)

/-- **The `(0, n)`-term for even negative fundamental `D` (`D % 4 = 0`) at `μ = 1` vanishes.** -/
theorem twTermD_zero_n_even_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (h0 : D % 4 = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (n : ℤ) :
    (kdD D hD hDneg).twTermD 1 τ z s (0, n) = 0 := by
  rw [(kdD D hD hDneg).twTermD_zero_n hτ z s 1 n]
  suffices hsum : ∑ ρ : ZMod (2 * (kdD D hD hDneg).t),
      (kdD D hD hDneg).what 1 0 ρ.val n *
        thetaIndex (kdD D hD hDneg).t ρ.val τ
          (z.re * n / (kdD D hD hDneg).t + s / (2 * π * z.im)) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  rw [what_zero_allD hD hDneg (Or.inr rfl), mul_one,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_dvd_four_t_sq_add_of_even hD hDneg h0 ρ.val),
    zero_mul]

/-- The `μ = 1` kernel `(0, n)`-term vanishes identically for even negative fundamental `D`. -/
theorem twKerTerm_zero_n_even_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (h0 : D % 4 = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (n : ℤ) :
    (kdD D hD hDneg).twKerTerm lam 1 τ z (0, n) = 0 := by
  unfold KDatum.twKerTerm
  have hfun : (fun s ↦ (kdD D hD hDneg).twTermD 1 τ z s (0, n)) = fun _ ↦ (0 : ℂ) :=
    funext fun s ↦ twTermD_zero_n_even_one hD hDneg h0 hτ z s n
  rw [hfun]
  cases lam with
  | zero => simp
  | succ m => simp

/-! ## The `J`-terms for any negative fundamental discriminant `D < 0` -/

/-- The `J`-th term of the `(0, n)`-kernel for fundamental discriminant `D`:
`i√|D| χ_D(n) e^{−π(yn/√|D| + i√|D|s/(2πy))²/v} e(|D|J²τ/4 + |D|J(xn/|D| + s/(2πy)))`. -/
noncomputable def tjFD (D : ℤ) (hD : Int.IsFundamentalDiscr D) (τ : ℂ) (z : ℍ) (n J : ℤ)
    (s : ℂ) : ℂ :=
  rD D * I * (fundamentalDiscriminantChar D hD n : ℂ) *
    (cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
      thetaIndexTerm D.natAbs ((D.natAbs : ℤ) * J) τ
        (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)))

/-- The `s`-part of the `J`-th term at level `t = |D|`, in the shape of `VIntegral.dKer`. -/
noncomputable def gJD (t : ℕ) (z : ℍ) (v : ℝ) (n J : ℤ) (s : ℂ) : ℂ :=
  cexp (-(π * (((z.im * n / Real.sqrt t : ℝ) : ℂ) + I * s / (π * z.im)) ^ 2 / v) +
    4 * I * ((Real.sqrt t * J / 2 : ℝ) : ℂ) * s / z.im)

theorem tjFD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (τ : ℂ) (z : ℍ) (n J : ℤ) (s : ℂ) :
    tjFD D hD τ z n J s =
      rD D * I * (fundamentalDiscriminantChar D hD n : ℂ) *
        cexp (2 * π * I * J * (z.re * n)) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (J : ℂ) ^ 2 / 4) * τ) *
        gJD D.natAbs z τ.im n J (rD D / 2 * s) := by
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr : rD D ≠ 0 := rD_ne_zero hD hDneg
  have hsq : rD D ^ 2 = (D.natAbs : ℂ) := rD_sq D
  have hG : (z.im : ℂ) * n / rD D + I * rD D * s / (2 * π * z.im) =
      ((z.im * n / Real.sqrt D.natAbs : ℝ) : ℂ) + I * (rD D / 2 * s) / (π * z.im) := by
    push_cast
    field_simp
  have key : cexp (-(π * ((z.im : ℂ) * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
      cexp (2 * π * I * ((((D.natAbs : ℤ) * J : ℤ) : ℂ) ^ 2 * τ / (4 * (D.natAbs : ℂ)) +
        (((D.natAbs : ℤ) * J : ℤ) : ℂ) * (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)))) =
      cexp (2 * π * I * J * (z.re * n)) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (J : ℂ) ^ 2 / 4) * τ) *
        gJD D.natAbs z τ.im n J (rD D / 2 * s) := by
    unfold gJD
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hG]
    set G := -(π * (((z.im * n / Real.sqrt D.natAbs : ℝ) : ℂ) +
      I * (rD D / 2 * s) / (π * z.im)) ^ 2 / τ.im)
    have hsq_abs : ((|D| : ℤ) : ℂ) = rD D ^ 2 := by
      rw [← Int.natCast_natAbs, Int.cast_natCast, hsq]
    push_cast
    rw [← hsq, hsq_abs]
    field_simp
    ring
  unfold tjFD thetaIndexTerm
  rw [key]
  ring

theorem hasSum_tjFD_odd {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (h1 : D % 4 = 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) {μ : ℤ} (hμ : μ = 0 ∨ μ = 1)
    (n : ℤ) :
    HasSum (fun j : ℤ ↦ tjFD D hD τ z n (μ + 2 * j) s)
      ((kdD D hD hDneg).twTermD μ τ z s (0, n)) := by
  have : NeZero D.natAbs := ⟨(natAbs_pos_of_neg hD hDneg).ne'⟩
  rw [twTermD_zero_n_odd hD hDneg h1 hτ z s hμ n]
  have h := (hasSum_thetaIndex D.natAbs ((D.natAbs : ℤ) * μ) hτ
    (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im))).mul_left
    (rD D * I * (fundamentalDiscriminantChar D hD n : ℂ) *
      cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)))
  convert h using 1
  funext j
  unfold tjFD
  rw [show (D.natAbs : ℤ) * (μ + 2 * j) = (D.natAbs : ℤ) * μ + 2 * (D.natAbs : ℤ) * j by ring]
  ring

theorem hasSum_tjFD_even_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (h0 : D % 4 = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (n : ℤ) :
    HasSum (fun J : ℤ ↦ tjFD D hD τ z n J s) ((kdD D hD hDneg).twTermD 0 τ z s (0, n)) := by
  have : NeZero D.natAbs := ⟨(natAbs_pos_of_neg hD hDneg).ne'⟩
  set C := rD D * I * (fundamentalDiscriminantChar D hD n : ℂ) *
    cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im))
  set w := z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)
  have he : HasSum (fun k : ℤ ↦ tjFD D hD τ z n (2 * k) s) (C * thetaIndex D.natAbs 0 τ w) := by
    have h := (hasSum_thetaIndex D.natAbs 0 hτ w).mul_left C
    convert h using 1
    funext k
    unfold tjFD
    rw [show (D.natAbs : ℤ) * (2 * k) = 0 + 2 * (D.natAbs : ℤ) * k by ring]
    simp only [C, w]
    ring
  have ho : HasSum (fun k : ℤ ↦ tjFD D hD τ z n (2 * k + 1) s)
      (C * thetaIndex D.natAbs (D.natAbs : ℤ) τ w) := by
    have h := (hasSum_thetaIndex D.natAbs (D.natAbs : ℤ) hτ w).mul_left C
    convert h using 1
    funext k
    unfold tjFD
    rw [show (D.natAbs : ℤ) * (2 * k + 1) = (D.natAbs : ℤ) + 2 * (D.natAbs : ℤ) * k by ring]
    simp only [C, w]
    ring
  have hsum := hasSum_int_even_odd (f := fun J : ℤ ↦ tjFD D hD τ z n J s) he ho
  rw [twTermD_zero_n_even_zero hD hDneg h0 hτ z s n, mul_add]
  exact hsum

theorem differentiable_gJD (t : ℕ) (z : ℍ) (v : ℝ) (n J : ℤ) :
    Differentiable ℂ (gJD t z v n J) := by
  unfold gJD; fun_prop

theorem differentiable_tjFD (D : ℤ) (hD : Int.IsFundamentalDiscr D) (τ : ℂ) (z : ℍ)
    (n J : ℤ) : Differentiable ℂ (tjFD D hD τ z n J) := by
  unfold tjFD thetaIndexTerm; fun_prop

/-- **The `s^λ`-coefficient of the `J`-th term for any fundamental `D < 0`**:
`∂_s^λ T_J|₀ = i√|D| χ_D(n) e(Jxn) e(|D|J²τ/4) (√|D|/2)^λ D_λ(y, yn/√|D|, √|D|J/2; v)`. -/
theorem iteratedDeriv_tjFD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (τ : ℂ) (z : ℍ) (lam : ℕ) (n J : ℤ) :
    iteratedDeriv lam (tjFD D hD τ z n J) 0 =
      rD D * I * (fundamentalDiscriminantChar D hD n : ℂ) *
        cexp (2 * π * I * J * (z.re * n)) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (J : ℂ) ^ 2 / 4) * τ) *
        (rD D / 2) ^ lam *
        dKer lam z.im (z.im * n / Real.sqrt D.natAbs) (Real.sqrt D.natAbs * J / 2) τ.im := by
  have hfun : tjFD D hD τ z n J = fun s ↦
      (rD D * I * (fundamentalDiscriminantChar D hD n : ℂ) *
        cexp (2 * π * I * J * (z.re * n)) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (J : ℂ) ^ 2 / 4) * τ)) *
        gJD D.natAbs z τ.im n J (rD D / 2 * s) :=
    funext fun s ↦ tjFD_eq hD hDneg τ z n J s
  have hc : ContDiff ℂ lam (gJD D.natAbs z τ.im n J) :=
    (differentiable_gJD D.natAbs z τ.im n J).contDiff
  have h1 := congrFun (iteratedDeriv_comp_const_mul hc (rD D / 2)) 0
  rw [mul_zero] at h1
  have hd : dKer lam z.im (z.im * n / Real.sqrt D.natAbs) (Real.sqrt D.natAbs * J / 2) τ.im =
      iteratedDeriv lam (gJD D.natAbs z τ.im n J) 0 := rfl
  rw [hfun, iteratedDeriv_const_mul_field, h1, hd]
  ring

/-! ## Bounds, termwise differentiation, and scaled Cauchy estimate -/

theorem abs_fundamentalDiscriminantChar_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (n : ℤ) :
    |fundamentalDiscriminantChar D hD n| ≤ 1 := by
  rcases fundamentalDiscriminantChar_isQuadratic hD n with h | h | h <;> simp [h]

theorem norm_rD_I_chiD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (n : ℤ) :
    ‖rD D * I * (fundamentalDiscriminantChar D hD n : ℂ)‖ ≤ Real.sqrt D.natAbs := by
  rw [norm_mul, norm_mul, norm_I, Complex.norm_intCast, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h : |((fundamentalDiscriminantChar D hD n : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast abs_fundamentalDiscriminantChar_le hD n
  nlinarith [Real.sqrt_nonneg (D.natAbs : ℝ),
    abs_nonneg ((fundamentalDiscriminantChar D hD n : ℤ) : ℝ)]

theorem im_wD (t : ℕ) (x y : ℝ) (n : ℤ) (s : ℂ) :
    ((x : ℂ) * n / (t : ℂ) + s / (2 * π * y)).im = s.im / (2 * π * y) := by
  have e1 : (x : ℂ) * n / (t : ℂ) + s / (2 * π * y) =
      ((x * n / t : ℝ) : ℂ) + s * (((2 * π * y)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, add_im, ofReal_im, Complex.mul_im, ofReal_re, ofReal_im, div_eq_mul_inv]
  ring

theorem exp_thetaD {t : ℕ} (ht : 0 < t) (J : ℤ) (v : ℝ) :
    Real.exp (-(π * (((t : ℤ) * J : ℤ) : ℝ) ^ 2 * v / (4 * (t : ℝ)))) =
      Real.exp (-(π * (J : ℝ) ^ 2 * ((t : ℝ) * v / 4))) := by
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  congr 1
  push_cast
  field_simp

theorem summable_exp_thetaD {t : ℕ} (ht : 0 < t) {v : ℝ} (hv : 0 < v) :
    Summable fun J : ℤ ↦ Real.exp (-(π * (J : ℝ) ^ 2 * ((t : ℝ) * v / 4))) := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  exact summable_exp_sq_int (by positivity)

theorem re_gaussD_le {t : ℕ} (ht : 0 < t) (z : ℍ) (v : ℝ) (hv : 0 < v) (n : ℤ)
    {S : ℝ} {s : ℂ} (hs : ‖s‖ ≤ S) :
    (-(π * ((z.im : ℂ) * n / ((Real.sqrt t : ℝ) : ℂ) +
        I * ((Real.sqrt t : ℝ) : ℂ) * s / (2 * π * z.im)) ^ 2 / v)).re ≤
      π * (Real.sqrt t * S / (2 * π * z.im)) ^ 2 / v := by
  have hy := z.im_pos
  have hκ : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  rw [re_gaussD (Real.sqrt t) z.im v hκ.ne' hy.ne']
  have h1 : (Real.sqrt t * s.re / (2 * π * z.im)) ^ 2 ≤
      (Real.sqrt t * S / (2 * π * z.im)) ^ 2 := by
    rw [div_pow, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm s).trans hs) 2
  have h2 := sq_nonneg (z.im * n / Real.sqrt t - Real.sqrt t * s.im / (2 * π * z.im))
  rw [neg_le_iff_add_nonneg', ← add_div]
  refine div_nonneg ?_ hv.le
  have hpi := Real.pi_pos
  linarith [mul_nonneg hpi.le (sub_nonneg.mpr h1), mul_nonneg hpi.le h2]

theorem norm_thetaD_le {t : ℕ} (ht : 0 < t) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (n J : ℤ)
    {S : ℝ} {s : ℂ} (hs : ‖s‖ ≤ S) :
    ‖thetaIndexTerm t ((t : ℤ) * J) τ ((z.re : ℂ) * n / (t : ℂ) + s / (2 * π * z.im))‖ ≤
      Real.exp (4 * π * t * (S / (2 * π * z.im)) ^ 2 / τ.im) *
        Real.exp (-(π * (J : ℝ) ^ 2 * ((t : ℝ) * τ.im / 4))) := by
  have : NeZero t := ⟨ht.ne'⟩
  have hpy : 0 < 2 * π * z.im := by have := z.im_pos; positivity
  have hθ := norm_thetaIndexTerm_le t hτ
    (w := (z.re : ℂ) * n / (t : ℂ) + s / (2 * π * z.im))
    (ρ := S / (2 * π * z.im)) (by
      rw [im_wD, abs_div, abs_of_pos hpy]
      exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm s).trans hs) hpy.le)
    ((t : ℤ) * J)
  exact hθ.trans_eq (by rw [exp_thetaD ht])

/-- **The `J`-terms on a disc `‖s‖ ≤ S`**:
`|T_J(s)| ≤ √|D| e^{π(√|D| S / (2πy))²/v} (e^{4π|D|(S / (2πy))²/v} e^{−πJ²(|D|v/4)})`. -/
theorem norm_tjFD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (n J : ℤ) {S : ℝ} {s : ℂ} (hs : ‖s‖ ≤ S) :
    ‖tjFD D hD τ z n J s‖ ≤
      Real.sqrt D.natAbs *
        Real.exp (π * (Real.sqrt D.natAbs * S / (2 * π * z.im)) ^ 2 / τ.im) *
        (Real.exp (4 * π * D.natAbs * (S / (2 * π * z.im)) ^ 2 / τ.im) *
          Real.exp (-(π * (J : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4)))) := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_of_neg hD hDneg
  unfold tjFD
  rw [norm_mul, norm_mul (cexp _), Complex.norm_exp, mul_assoc (Real.sqrt D.natAbs)]
  exact mul_le_mul (norm_rD_I_chiD_le hD n)
    (mul_le_mul (Real.exp_le_exp.mpr (re_gaussD_le ht_pos z τ.im hτ n hs))
      (norm_thetaD_le ht_pos hτ z n J hs) (norm_nonneg _) (Real.exp_pos _).le)
    (by positivity) (Real.sqrt_nonneg _)

/-- **Termwise `s^λ`-coefficients of the `(0, n)`-kernel for odd `D` (`D % 4 = 1`)**:
`∂_s^λ T^μ_{(0,n)}|₀ = Σ_j ∂_s^λ T_{μ + 2j}|₀`. -/
theorem hasSum_iteratedDeriv_tjFD_odd {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (h1 : D % 4 = 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) {μ : ℤ} (hμ : μ = 0 ∨ μ = 1)
    (n : ℤ) :
    HasSum (fun j : ℤ ↦ iteratedDeriv lam (tjFD D hD τ z n (μ + 2 * j)) 0)
      ((kdD D hD hDneg).twKerTerm lam μ τ z (0, n)) := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_of_neg hD hDneg
  have hinj : Function.Injective (fun j : ℤ ↦ μ + 2 * j) := fun a b hab ↦ by
    dsimp only at hab
    omega
  have h := hasSum_iteratedDeriv_of_bound (F := fun j s ↦ tjFD D hD τ z n (μ + 2 * j) s)
    (fun j ↦ differentiable_tjFD D hD τ z n (μ + 2 * j))
    (fun S ↦ ⟨fun j ↦
      Real.sqrt D.natAbs *
        Real.exp (π * (Real.sqrt D.natAbs * S / (2 * π * z.im)) ^ 2 / τ.im) *
        (Real.exp (4 * π * D.natAbs * (S / (2 * π * z.im)) ^ 2 / τ.im) *
          Real.exp (-(π * ((μ + 2 * j : ℤ) : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4)))),
      (((summable_exp_thetaD ht_pos hτ).comp_injective hinj).mul_left _).mul_left _,
      fun j s hs ↦ norm_tjFD_le hD hDneg hτ z n (μ + 2 * j) hs⟩) lam 0
  unfold KDatum.twKerTerm
  have hfun : (fun s ↦ (kdD D hD hDneg).twTermD μ τ z s (0, n)) =
      fun s ↦ ∑' j : ℤ, tjFD D hD τ z n (μ + 2 * j) s :=
    funext fun s ↦ (hasSum_tjFD_odd hD hDneg h1 hτ z s hμ n).tsum_eq.symm
  rw [hfun]
  exact h

/-- **Termwise `s^λ`-coefficients of the `(0, n)`-kernel for even `D` (`D % 4 = 0`, `μ = 0`)**:
`∂_s^λ T^0_{(0,n)}|₀ = Σ_{J ∈ ℤ} ∂_s^λ T_J|₀`. -/
theorem hasSum_iteratedDeriv_tjFD_even_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) (h0 : D % 4 = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (n : ℤ) :
    HasSum (fun J : ℤ ↦ iteratedDeriv lam (tjFD D hD τ z n J) 0)
      ((kdD D hD hDneg).twKerTerm lam 0 τ z (0, n)) := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_of_neg hD hDneg
  have h := hasSum_iteratedDeriv_of_bound (F := fun J s ↦ tjFD D hD τ z n J s)
    (fun J ↦ differentiable_tjFD D hD τ z n J)
    (fun S ↦ ⟨fun J ↦
      Real.sqrt D.natAbs *
        Real.exp (π * (Real.sqrt D.natAbs * S / (2 * π * z.im)) ^ 2 / τ.im) *
        (Real.exp (4 * π * D.natAbs * (S / (2 * π * z.im)) ^ 2 / τ.im) *
          Real.exp (-(π * (J : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4)))),
      ((summable_exp_thetaD ht_pos hτ).mul_left _).mul_left _,
      fun J s hs ↦ norm_tjFD_le hD hDneg hτ z n J hs⟩) lam 0
  unfold KDatum.twKerTerm
  have hfun : (fun s ↦ (kdD D hD hDneg).twTermD 0 τ z s (0, n)) =
      fun s ↦ ∑' J : ℤ, tjFD D hD τ z n J s :=
    funext fun s ↦ (hasSum_tjFD_even_zero hD hDneg h0 hτ z s n).tsum_eq.symm
  rw [hfun]
  exact h

/-- **Uniform Cauchy bound on the `J`-terms at `s = 0`**, using the scaled radius
`R = π y² / (4 |D|)`:
`|∂_s^λ T_J|₀| ≤ λ! (4|D|/(πy²))^λ √|D| e^{−3πy²n²/(4|D|v)} e^{πy²/(16|D|v)} e^{−πJ²(|D|v/4)}`.
-/
theorem norm_iteratedDeriv_tjFD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) {n : ℤ} (hn : 1 ≤ n) (J : ℤ) :
    ‖iteratedDeriv lam (tjFD D hD τ z n J) 0‖ ≤ lam.factorial *
      (Real.sqrt D.natAbs *
        Real.exp (-(3 * π * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) *
        (Real.exp (π * z.im ^ 2 / (16 * (D.natAbs : ℝ) * τ.im)) *
          Real.exp (-(π * (J : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4))))) /
      (π * z.im ^ 2 / (4 * (D.natAbs : ℝ))) ^ lam := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_of_neg hD hDneg
  have htR : (0 : ℝ) < (D.natAbs : ℝ) := Nat.cast_pos.mpr ht_pos
  have hy := z.im_pos
  have hpi := Real.pi_pos
  have hκ : (0 : ℝ) < Real.sqrt D.natAbs := Real.sqrt_pos.mpr htR
  have hκsq : Real.sqrt D.natAbs ^ 2 = (D.natAbs : ℝ) := Real.sq_sqrt htR.le
  have hR : 0 < π * z.im ^ 2 / (4 * (D.natAbs : ℝ)) := by positivity
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le lam hR
    (differentiable_tjFD D hD τ z n J).diffContOnCl fun s hs ↦ ?_
  have hsR : ‖s‖ = π * z.im ^ 2 / (4 * (D.natAbs : ℝ)) := mem_sphere_zero_iff_norm.mp hs
  have ha : |s.re| ≤ π * z.im ^ 2 / (4 * (D.natAbs : ℝ)) := hsR ▸ Complex.abs_re_le_norm s
  have hb : |s.im| ≤ π * z.im ^ 2 / (4 * (D.natAbs : ℝ)) := hsR ▸ Complex.abs_im_le_norm s
  unfold tjFD
  rw [norm_mul, norm_mul (cexp _), Complex.norm_exp]
  have hre_eq : (-(π * ((z.im : ℂ) * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)).re =
      -(π * ((z.im * n / Real.sqrt D.natAbs - Real.sqrt D.natAbs * s.im / (2 * π * z.im)) ^ 2 -
        (Real.sqrt D.natAbs * s.re / (2 * π * z.im)) ^ 2) / τ.im) :=
    re_gaussD (Real.sqrt D.natAbs) z.im τ.im hκ.ne' hy.ne' n s
  rw [hre_eq]
  set X : ℝ := z.im * n / Real.sqrt D.natAbs - Real.sqrt D.natAbs * s.im / (2 * π * z.im) with hX
  set Y : ℝ := Real.sqrt D.natAbs * s.re / (2 * π * z.im) with hY
  have hXY : 3 * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * (D.natAbs : ℝ)) ≤ X ^ 2 - Y ^ 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2py : 0 < 2 * π * z.im := by positivity
    have hbound : Real.sqrt D.natAbs * (π * z.im ^ 2 / (4 * (D.natAbs : ℝ))) / (2 * π * z.im) =
        z.im / (8 * Real.sqrt D.natAbs) := by
      rw [div_eq_div_iff (by positivity) (by positivity),
        mul_div_assoc', div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination 8 * π * z.im ^ 2 * hκsq
    have hb' : |Real.sqrt D.natAbs * s.im / (2 * π * z.im)| ≤ z.im / (8 * Real.sqrt D.natAbs) := by
      rw [← hbound, abs_div, abs_mul, abs_of_pos hκ, abs_of_pos h2py]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hκ.le) h2py.le
    have ha' : |Real.sqrt D.natAbs * s.re / (2 * π * z.im)| ≤ z.im / (8 * Real.sqrt D.natAbs) := by
      rw [← hbound, abs_div, abs_mul, abs_of_pos hκ, abs_of_pos h2py]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hκ.le) h2py.le
    have hX1 : 7 * z.im * n / (8 * Real.sqrt D.natAbs) ≤ X := by
      have h2 : Real.sqrt D.natAbs * s.im / (2 * π * z.im) ≤ z.im / (8 * Real.sqrt D.natAbs) :=
        (le_abs_self _).trans hb'
      have hyn : z.im / (8 * Real.sqrt D.natAbs) ≤ z.im * n / (8 * Real.sqrt D.natAbs) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have eX : z.im * n / Real.sqrt D.natAbs - z.im * n / (8 * Real.sqrt D.natAbs) =
          7 * z.im * n / (8 * Real.sqrt D.natAbs) := by ring
      simp only [hX]
      linarith
    have hY1 : Y ^ 2 ≤ (z.im / (8 * Real.sqrt D.natAbs)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha' 2
    have hX2 : (7 * z.im * n / (8 * Real.sqrt D.natAbs)) ^ 2 ≤ X ^ 2 :=
      pow_le_pow_left₀ (by positivity) hX1 2
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hX2' : (7 * z.im * n / (8 * Real.sqrt D.natAbs)) ^ 2 =
        49 * (z.im ^ 2 * (n : ℝ) ^ 2) / (64 * (D.natAbs : ℝ)) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, hκsq]
      ring
    have hY2' : (z.im / (8 * Real.sqrt D.natAbs)) ^ 2 = z.im ^ 2 / (64 * (D.natAbs : ℝ)) := by
      rw [div_pow, mul_pow, hκsq]
      ring
    have hY2n : z.im ^ 2 / (64 * (D.natAbs : ℝ)) ≤
        z.im ^ 2 * (n : ℝ) ^ 2 / (64 * (D.natAbs : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left hn2 (sq_nonneg z.im)
      nlinarith
    have hdiff : 49 * (z.im ^ 2 * (n : ℝ) ^ 2) / (64 * (D.natAbs : ℝ)) -
        z.im ^ 2 * (n : ℝ) ^ 2 / (64 * (D.natAbs : ℝ)) =
        3 * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * (D.natAbs : ℝ)) := by ring
    linarith
  have hθ := norm_thetaD_le ht_pos hτ z n J hsR.le
  have hθ_eq : 4 * π * (D.natAbs : ℝ) *
        (π * z.im ^ 2 / (4 * (D.natAbs : ℝ)) / (2 * π * z.im)) ^ 2 / τ.im =
      π * z.im ^ 2 / (16 * (D.natAbs : ℝ) * τ.im) := by
    field_simp
    ring
  rw [hθ_eq] at hθ
  have hexp : Real.exp (-(π * (X ^ 2 - Y ^ 2) / τ.im)) ≤
      Real.exp (-(3 * π * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) := by
    rw [Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hXY hpi.le
    have h2 := div_le_div_of_nonneg_right h1 hτ.le
    have e : π * (3 * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * (D.natAbs : ℝ))) / τ.im =
        3 * π * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * (D.natAbs : ℝ) * τ.im) := by ring
    linarith
  calc ‖rD D * I * (fundamentalDiscriminantChar D hD n : ℂ)‖ *
        (Real.exp (-(π * (X ^ 2 - Y ^ 2) / τ.im)) *
          ‖thetaIndexTerm D.natAbs ((D.natAbs : ℤ) * J) τ
            ((z.re : ℂ) * n / (D.natAbs : ℂ) + s / (2 * π * z.im))‖)
      ≤ Real.sqrt D.natAbs *
        (Real.exp (-(3 * π * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) *
          (Real.exp (π * z.im ^ 2 / (16 * (D.natAbs : ℝ) * τ.im)) *
            Real.exp (-(π * (J : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4))))) := by
        have h1 := norm_rD_I_chiD_le hD n
        gcongr
    _ = _ := by ring

/-! ## Unified component selector `hMuOfD` and the `(0, n)`-term density -/

/-- Unified component selector `h_{(t · J) mod 2}(τ)` of a plus-space cusp form `H`:
for odd `t`, pairs even `J` with `h₀` and odd `J` with `h₁`; for even `t`, always selects `h₀`. -/
noncomputable def hMuOfD (t : ℕ) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (J : ℤ)
    (τ : ℍ) : ℂ :=
  if Even ((t : ℤ) * J) then H.hMu0 τ else H.hMu1 τ

@[simp]
theorem hMuOfD_two_mul (t : ℕ) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (k : ℤ) (τ : ℍ) :
    hMuOfD t H (2 * k) τ = H.hMu0 τ := by
  unfold hMuOfD
  exact ite_eq_left_iff.2 fun h ↦ absurd ⟨(t : ℤ) * k, by ring⟩ h

theorem hMuOfD_odd_two_mul_add_one {t : ℕ} (ht : Odd t) {lam : ℕ}
    (H : PlusCuspForm ((lam : ℤ) + 1)) (k : ℤ) (τ : ℍ) :
    hMuOfD t H (2 * k + 1) τ = H.hMu1 τ := by
  unfold hMuOfD
  refine ite_eq_right_iff.2 fun h ↦ ?_
  obtain ⟨r, rfl⟩ := ht
  obtain ⟨m, hm⟩ := h
  set q : ℤ := 2 * (r : ℤ) * k + (r : ℤ) + k
  have hodd : ((2 * r + 1 : ℕ) : ℤ) * (2 * k + 1) = 2 * q + 1 := by
    simp only [q]
    push_cast
    ring
  omega

theorem hMuOfD_of_even {t : ℕ} (ht : Even t) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))
    (J : ℤ) (τ : ℍ) : hMuOfD t H J τ = H.hMu0 τ := by
  unfold hMuOfD
  refine ite_eq_left_iff.2 fun h ↦ absurd ?_ h
  obtain ⟨r, rfl⟩ := ht
  exact ⟨(r : ℤ) * J, by push_cast; ring⟩

theorem norm_hMuOfD_le (t : ℕ) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (J : ℤ) (τ : ℍ) :
    ‖hMuOfD t H J τ‖ ≤ ‖H.hMu0 τ‖ + ‖H.hMu1 τ‖ := by
  unfold hMuOfD
  split_ifs
  · linarith [norm_nonneg (H.hMu1 τ)]
  · linarith [norm_nonneg (H.hMu0 τ)]

theorem measurable_hMuOfD (t : ℕ) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (J : ℤ) :
    Measurable (hMuOfD t H J) := by
  unfold hMuOfD
  split_ifs
  · exact (continuous_hMu0 H).measurable
  · exact (continuous_hMu1 H).measurable

/-- **The `(0, n)`-term density for every negative fundamental discriminant `D < 0` as a unified
sum over all `J ∈ ℤ`**:
`F_z(τ; 0, n) = Σ_{J ∈ ℤ} h_{(|D| · J) mod 2}(τ) \overline{∂_s^λ T_J|₀} v^{λ+½}`. -/
theorem hasSum_termDensity_zero_n_allD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (z τ : ℍ) (n : ℤ) :
    HasSum (fun J : ℤ ↦ hMuOfD D.natAbs H J τ *
        conj (iteratedDeriv lam (tjFD D hD τ z n J) 0) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
      ((kdD D hD hDneg).termDensity H z τ (0, n)) := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have ht_eq : (D.natAbs : ℤ) = -D := by
    have := Int.ofNat_natAbs_of_nonpos hDneg.le
    omega
  rcases hD.emod_four_eq_zero_or_one with h0 | h1
  · have hev : Even D.natAbs := Nat.even_iff.mpr (by omega)
    have hsum := ((Complex.hasSum_conj'.mpr
      (hasSum_iteratedDeriv_tjFD_even_zero hD hDneg h0 hτ z lam n)).mul_left
      (H.hMu0 τ)).mul_right ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
    have hker1 := twKerTerm_zero_n_even_one hD hDneg h0 hτ z lam n
    unfold KDatum.termDensity
    rw [hker1, map_zero, mul_zero, add_zero]
    exact hsum.congr_fun fun J ↦ by rw [hMuOfD_of_even hev]
  · have hodd : Odd D.natAbs := Nat.odd_iff.mpr (by omega)
    have h0 : HasSum (fun k : ℤ ↦ hMuOfD D.natAbs H (2 * k) τ *
        conj (iteratedDeriv lam (tjFD D hD τ z n (2 * k)) 0) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
        (H.hMu0 τ * conj ((kdD D hD hDneg).twKerTerm lam 0 τ z (0, n)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
      have h := ((Complex.hasSum_conj'.mpr
        (hasSum_iteratedDeriv_tjFD_odd hD hDneg h1 hτ z lam (Or.inl rfl) n)).mul_left
        (H.hMu0 τ)).mul_right ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
      exact h.congr_fun fun k ↦ by rw [hMuOfD_two_mul, zero_add]
    have h1' : HasSum (fun k : ℤ ↦ hMuOfD D.natAbs H (2 * k + 1) τ *
        conj (iteratedDeriv lam (tjFD D hD τ z n (2 * k + 1)) 0) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
        (H.hMu1 τ * conj ((kdD D hD hDneg).twKerTerm lam 1 τ z (0, n)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
      have h := ((Complex.hasSum_conj'.mpr
        (hasSum_iteratedDeriv_tjFD_odd hD hDneg h1 hτ z lam (Or.inr rfl) n)).mul_left
        (H.hMu1 τ)).mul_right ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
      exact h.congr_fun fun k ↦ by
        rw [hMuOfD_odd_two_mul_add_one hodd, add_comm 1 (2 * k)]
    have hsum := hasSum_int_even_odd
      (f := fun J : ℤ ↦ hMuOfD D.natAbs H J τ *
        conj (iteratedDeriv lam (tjFD D hD τ z n J) 0) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) h0 h1'
    unfold KDatum.termDensity
    rwa [← add_mul] at hsum

end TauTrack.ShimuraKohnen
