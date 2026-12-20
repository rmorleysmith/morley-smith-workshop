module

public import TauTrack.ShimuraKohnen.LiftDefsPosAllD
public import TauTrack.ShimuraKohnen.LiftZeroAllD
public import TauTrack.ShimuraKohnen.TwistPosAllD
public import TauTrack.ShimuraKohnen.HMuPosAllD

/-!
# Positive-discriminant lift: the `(0, n)`-terms for every fundamental `D > 0`

Positive twin of `LiftZeroAllD.lean` for `kdDPos D hD hDpos` (including `D = 1`).

* **Arithmetic** (`dvd_four_D_sq_iff_of_odd_pos`, `not_dvd_four_D_sq_sub_of_even_pos`,
  `dvd_four_D_sq_iff_of_even_pos`): solutions of `4D ∣ b² − Dμ` in `[0, 2D)`.
* **Explicit terms** (`twTermDPos_zero_n_odd`, `twTermDPos_zero_n_even_zero`,
  `twTermDPos_zero_n_even_one`, `twKerTermPos_zero_n_even_one`): no factor `I`.
* **`J`-terms** (`tjFPos`, `iteratedDeriv_tjFPos`, `norm_iteratedDeriv_tjFPos_le`).
* **`hasSum_termDensity_zero_n_pos`**: `F_z(τ; 0, n) = Σ_J h_{(D J) mod 2} conj(∂^λ T_J) v^{λ+½}`.

No named inputs.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory TauCeti.Multiquadratic
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace TauTrack.ShimuraKohnen.TwistPosAllD
  TauTrack.ShimuraKohnen.PosPlusSpace

/-! ## Elementary helpers -/

theorem natAbs_pos_posD {D : ℤ} (hDpos : 0 < D) : 0 < D.natAbs := by omega

theorem natAbs_cast_posD {D : ℤ} (hDpos : 0 < D) : (D.natAbs : ℤ) = D :=
  Int.natAbs_of_nonneg hDpos.le

theorem rD_ne_zero_posD {D : ℤ} (hDpos : 0 < D) : rD D ≠ 0 := by
  have ht : (0 : ℝ) < D.natAbs := by exact_mod_cast natAbs_pos_posD hDpos
  have h : (0 : ℝ) < Real.sqrt D.natAbs := Real.sqrt_pos.mpr ht
  show ((Real.sqrt D.natAbs : ℝ) : ℂ) ≠ 0
  exact_mod_cast h.ne'

theorem sqrt_cast_eq_rD {D : ℤ} (hDpos : 0 < D) : ((Real.sqrt (D : ℝ) : ℝ) : ℂ) = rD D := by
  have h : ((D.natAbs : ℕ) : ℝ) = (D : ℝ) := by
    rw [← Int.cast_natCast, natAbs_cast_posD hDpos]
  unfold rD
  rw [h]

private theorem squarefree_dvd_of_dvd_sq' {m c : ℕ} (hm : Squarefree m) (hd : m ∣ c ^ 2) :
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

private theorem squarefree_natAbs_of_squarefree_int' {k : ℤ} (hk : Squarefree k) :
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

/-! ## Classification of solutions to `4D ∣ b² − Dμ` in `[0, 2D)` -/

/-- For odd fundamental `D > 0` (`D % 4 = 1`) and `μ ∈ {0, 1}`, the unique solution of
`4D ∣ b² − Dμ` in `0 ≤ b < 2D` is `b = Dμ`. -/
theorem dvd_four_D_sq_iff_of_odd_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (h1 : D % 4 = 1) {μ : ℤ} (hμ : μ = 0 ∨ μ = 1) {b : ℤ} (hb0 : 0 ≤ b) (hb : b < 2 * D) :
    (4 * D ∣ b ^ 2 - D * μ) ↔ b = D * μ := by
  have hDn : (D.natAbs : ℤ) = D := natAbs_cast_posD hDpos
  have hsfD : Squarefree D := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨_, hsf⟩ | ⟨h0, _, _⟩
    · exact hsf
    · omega
  have hsf : Squarefree D.natAbs := squarefree_natAbs_of_squarefree_int' hsfD
  constructor
  · intro hdvd
    have ht_b2 : D ∣ b ^ 2 := by
      have hsub : D ∣ b ^ 2 - D * μ := dvd_trans (dvd_mul_left D 4) hdvd
      have := dvd_add hsub (dvd_mul_right D μ)
      rwa [sub_add_cancel] at this
    have ht_b2N : D.natAbs ∣ b.natAbs ^ 2 := by
      have h' : (D.natAbs : ℤ) ∣ b ^ 2 := by rw [hDn]; exact ht_b2
      have : (D.natAbs : ℤ) ∣ (b.natAbs ^ 2 : ℕ) := by
        simpa [Nat.cast_pow, Int.natAbs_sq] using h'
      exact Int.natCast_dvd_natCast.mp this
    have ht_bN : D.natAbs ∣ b.natAbs := squarefree_dvd_of_dvd_sq' hsf ht_b2N
    have ht_b : D ∣ b := by
      have h1' : (D.natAbs : ℤ) ∣ (b.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr ht_bN
      rwa [hDn, Int.natAbs_of_nonneg hb0] at h1'
    obtain ⟨k, hk⟩ := ht_b
    have hk0 : 0 ≤ k := by nlinarith
    have hk1 : k < 2 := by nlinarith
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hμ with rfl | rfl
    · rcases hk_cases with rfl | rfl
      · simpa using hk
      · exfalso
        rw [hk] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        have hq' : D * (D - 4 * q) = 0 := by linear_combination hq
        rcases mul_eq_zero.mp hq' with h | h
        · omega
        · omega
    · rcases hk_cases with rfl | rfl
      · exfalso
        rw [hk] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        have hq' : D * (4 * q + 1) = 0 := by linear_combination (-1 : ℤ) * hq
        rcases mul_eq_zero.mp hq' with h | h
        · omega
        · omega
      · exact hk
  · rintro rfl
    rcases hμ with rfl | rfl
    · simp
    · have h4 : (4 : ℤ) ∣ D - 1 := by omega
      obtain ⟨q, hq⟩ := h4
      exact ⟨q, by linear_combination D * hq⟩

/-- For even fundamental `D > 0` (`D % 4 = 0`), `4D ∣ b² − D` has no solutions in `ℤ`. -/
theorem not_dvd_four_D_sq_sub_of_even_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (_hDpos : 0 < D) (h0 : D % 4 = 0) (b : ℤ) : ¬ (4 * D ∣ b ^ 2 - D) := by
  have hm_prop : (D / 4) % 4 = 2 ∨ (D / 4) % 4 = 3 := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h1, _⟩ | ⟨_, _, hm⟩
    · omega
    · exact hm
  obtain ⟨m, hm⟩ : ∃ m : ℤ, D = 4 * m := ⟨D / 4, by omega⟩
  have hm_mod : m % 4 = 2 ∨ m % 4 = 3 := by omega
  intro hdvd
  rw [hm] at hdvd
  have h4b2 : (4 : ℤ) ∣ b ^ 2 := by
    have h4sum : (4 : ℤ) ∣ b ^ 2 - 4 * m :=
      dvd_trans (⟨4 * m, by ring⟩ : (4 : ℤ) ∣ 4 * (4 * m)) hdvd
    have := dvd_add h4sum (dvd_mul_right 4 m)
    rwa [sub_add_cancel] at this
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
  have h4c : (4 : ℤ) ∣ c ^ 2 - m := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨m * q, ?_⟩
    linarith
  have h4cm : (c ^ 2 - m) % 4 = 0 := Int.emod_eq_zero_of_dvd h4c
  have hc2m : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
    have hsq : c ^ 2 % 4 = ((c % 4) * (c % 4)) % 4 := by rw [sq, Int.mul_emod]
    have hc4 : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
    rcases hc4 with h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> omega
  omega

/-- For even fundamental `D > 0` (`D % 4 = 0`), the solutions of `4D ∣ b²` in `0 ≤ b < 2D` are
precisely `b = 0` and `b = D`. -/
theorem dvd_four_D_sq_iff_of_even_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) (h0 : D % 4 = 0) {b : ℤ} (hb0 : 0 ≤ b) (hb : b < 2 * D) :
    (4 * D ∣ b ^ 2) ↔ b = 0 ∨ b = D := by
  have hsf4 : Squarefree (D / 4) := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h1, _⟩ | ⟨_, hsf, _⟩
    · omega
    · exact hsf
  have hsfm : Squarefree (D / 4).natAbs := squarefree_natAbs_of_squarefree_int' hsf4
  obtain ⟨m, hmsf, hm4⟩ : ∃ m : ℕ, Squarefree m ∧ D = 4 * (m : ℤ) := by
    refine ⟨(D / 4).natAbs, hsfm, ?_⟩
    have hnn : 0 ≤ D / 4 := by omega
    have := Int.natAbs_of_nonneg hnn
    omega
  subst hm4
  have hm_pos : (0 : ℤ) < m := by omega
  constructor
  · intro hdvd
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
    have hm_cN : m ∣ c.natAbs := squarefree_dvd_of_dvd_sq' hmsf hm_c2N
    have hm_c : (m : ℤ) ∣ c := by
      have hc0 : 0 ≤ c := by omega
      have h1' : (m : ℤ) ∣ (c.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hm_cN
      rwa [Int.natAbs_of_nonneg hc0] at h1'
    obtain ⟨k, rfl⟩ := hm_c
    have hb_eq : b = 4 * (m : ℤ) * k := by rw [hc]; ring
    have hk0 : 0 ≤ k := by nlinarith
    have hk1 : k < 2 := by nlinarith
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · left; simpa using hb_eq
    · right; simpa using hb_eq
  · rintro (rfl | rfl)
    · simp
    · exact ⟨m, by ring⟩

/-! ## The `(0, n)`-terms of any positive datum -/

theorem TwistPosAllD.TwistDatumPos.pExpC_zero_n (T : TwistDatumPos) (u v x y : ℝ) (hv : v ≠ 0)
    (hy : y ≠ 0) (s : ℂ) (n : ℤ) :
    pExpC u v x y (T.kap * s) (((0 : ℤ) : ℂ) / T.kap) ((n : ℂ) / T.kap) =
      -(π * (y * n / T.kap + I * T.kap * s / (2 * π * y)) ^ 2 / v) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk := T.kap_ne_zero
  unfold pExpC
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem TwistPosAllD.TwistDatumPos.xiC_zero_n (T : TwistDatumPos) (u v x y : ℝ) (hy : y ≠ 0)
    (s : ℂ) (n : ℤ) :
    xiC u v x y (T.kap * s) (((0 : ℤ) : ℂ) / T.kap) ((n : ℂ) / T.kap) / T.kap =
      x * n / T.t + s / (2 * π * y) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk := T.kap_ne_zero
  have ht : (T.t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.t_pos.ne'
  rw [← T.kap_sq]
  unfold xiC
  push_cast
  field_simp
  ring

theorem TwistPosAllD.TwistDatumPos.twTermDPos_zero_n (T : TwistDatumPos) {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ n : ℤ) :
    T.twTermDPos μ τ z s (0, n) =
      cexp (-(π * (z.im * n / T.kap + I * T.kap * s / (2 * π * z.im)) ^ 2 / τ.im)) *
        ∑ ρ : ZMod (2 * T.t), T.what μ 0 ρ.val n *
          thetaIndex T.t ρ.val τ (z.re * n / T.t + s / (2 * π * z.im)) := by
  unfold TwistDatumPos.twTermDPos
  dsimp only
  rw [T.pExpC_zero_n _ _ _ _ hτ.ne' z.im_pos.ne', T.xiC_zero_n _ _ _ _ z.im_pos.ne']

/-! ## Explicit `(0, n)`-terms of `kdDPos` for odd and even `D > 0` -/

/-- **The `(0, n)`-term for odd `D > 0` (`D % 4 = 1`)**. -/
theorem twTermDPos_zero_n_odd {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (h1 : D % 4 = 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) {μ : ℤ} (hμ : μ = 0 ∨ μ = 1)
    (n : ℤ) :
    (kdDPos D hD hDpos).twTermDPos μ τ z s (0, n) =
      rD D * (fundamentalDiscriminantChar D hD n : ℂ) *
        cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
        thetaIndex D.natAbs ((D.natAbs : ℤ) * μ) τ
          (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)) := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_posD hDpos
  have hDn : (D.natAbs : ℤ) = D := natAbs_cast_posD hDpos
  have : NeZero (2 * D.natAbs) := ⟨by omega⟩
  rw [(kdDPos D hD hDpos).twTermDPos_zero_n hτ z s μ n]
  change cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
      ∑ ρ : ZMod (2 * D.natAbs), (kdDPos D hD hDpos).what μ 0 ρ.val n *
        thetaIndex D.natAbs ρ.val τ (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)) = _
  have hr : D.natAbs * μ.toNat < 2 * D.natAbs := by
    rcases hμ with rfl | rfl <;> simp [ht_pos]
  have hμ' : ((D.natAbs * μ.toNat : ℕ) : ℤ) = (D.natAbs : ℤ) * μ := by
    rcases hμ with rfl | rfl <;> simp
  rw [sum_zmod_single _ (D.natAbs * μ.toNat)]
  · rw [ZMod.val_cast_of_lt hr, hμ', what_zero_pos hD hDpos hμ, ← sqrt_cast_eq_rD hDpos]
    have hdvd : 4 * D ∣ ((D.natAbs : ℤ) * μ) ^ 2 - D * μ := by
      rw [hDn]
      exact (dvd_four_D_sq_iff_of_odd_pos hD hDpos h1 hμ
        (by rcases hμ with rfl | rfl <;> positivity)
        (by rcases hμ with rfl | rfl <;> omega)).mpr rfl
    rw [ite_eq_left hdvd, sqrt_cast_eq_rD hDpos]
    ring
  · intro ρ hρ
    rw [what_zero_pos hD hDpos hμ, ite_eq_right ?_, zero_mul]
    intro hdvd
    have hlt : (ρ.val : ℤ) < 2 * D := by
      have := ZMod.val_lt ρ
      omega
    have heq := (dvd_four_D_sq_iff_of_odd_pos hD hDpos h1 hμ (Nat.cast_nonneg _) hlt).mp hdvd
    apply hρ
    have heq' : (ρ.val : ℤ) = ((D.natAbs * μ.toNat : ℕ) : ℤ) := by
      rw [hμ', hDn]; exact heq
    exact_mod_cast heq'

/-- **The `(0, n)`-term for even `D > 0` (`D % 4 = 0`) at `μ = 0`**. -/
theorem twTermDPos_zero_n_even_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (h0 : D % 4 = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (n : ℤ) :
    (kdDPos D hD hDpos).twTermDPos 0 τ z s (0, n) =
      rD D * (fundamentalDiscriminantChar D hD n : ℂ) *
        cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
        (thetaIndex D.natAbs 0 τ (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)) +
          thetaIndex D.natAbs (D.natAbs : ℤ) τ
            (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im))) := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_posD hDpos
  have hDn : (D.natAbs : ℤ) = D := natAbs_cast_posD hDpos
  have : NeZero (2 * D.natAbs) := ⟨by omega⟩
  rw [(kdDPos D hD hDpos).twTermDPos_zero_n hτ z s 0 n]
  change cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
      ∑ ρ : ZMod (2 * D.natAbs), (kdDPos D hD hDpos).what 0 0 ρ.val n *
        thetaIndex D.natAbs ρ.val τ (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)) = _
  rw [sum_zmod_two _ (r₁ := 0) (r₂ := D.natAbs) (by omega) (by omega) (by omega)]
  · rw [ZMod.val_cast_of_lt (by omega : 0 < 2 * D.natAbs),
      ZMod.val_cast_of_lt (by omega : D.natAbs < 2 * D.natAbs),
      what_zero_pos hD hDpos (Or.inl rfl), what_zero_pos hD hDpos (Or.inl rfl),
      sqrt_cast_eq_rD hDpos]
    have hd0 : 4 * D ∣ ((0 : ℕ) : ℤ) ^ 2 - D * 0 := by simp
    have hdt : 4 * D ∣ ((D.natAbs : ℕ) : ℤ) ^ 2 - D * 0 := by
      rw [mul_zero, sub_zero, hDn]
      exact (dvd_four_D_sq_iff_of_even_pos hD hDpos h0 hDpos.le (by omega)).mpr (Or.inr rfl)
    rw [ite_eq_left hd0, ite_eq_left hdt, Nat.cast_zero]
    ring
  · intro ρ hρ0 hρt
    rw [what_zero_pos hD hDpos (Or.inl rfl), ite_eq_right ?_, zero_mul]
    intro hdvd
    rw [mul_zero, sub_zero] at hdvd
    have hlt : (ρ.val : ℤ) < 2 * D := by
      have := ZMod.val_lt ρ
      omega
    rcases (dvd_four_D_sq_iff_of_even_pos hD hDpos h0 (Nat.cast_nonneg _) hlt).mp hdvd with h | h
    · exact hρ0 (by omega)
    · exact hρt (by omega)

/-- **The `(0, n)`-term for even `D > 0` at `μ = 1` vanishes.** -/
theorem twTermDPos_zero_n_even_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (h0 : D % 4 = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (n : ℤ) :
    (kdDPos D hD hDpos).twTermDPos 1 τ z s (0, n) = 0 := by
  rw [(kdDPos D hD hDpos).twTermDPos_zero_n hτ z s 1 n]
  suffices hsum : ∑ ρ : ZMod (2 * (kdDPos D hD hDpos).t),
      (kdDPos D hD hDpos).what 1 0 ρ.val n *
        thetaIndex (kdDPos D hD hDpos).t ρ.val τ
          (z.re * n / (kdDPos D hD hDpos).t + s / (2 * π * z.im)) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  rw [what_zero_pos hD hDpos (Or.inr rfl),
    ite_eq_right (by rw [mul_one]; exact not_dvd_four_D_sq_sub_of_even_pos hD hDpos h0 ρ.val),
    zero_mul]

/-- The `μ = 1` kernel `(0, n)`-term vanishes identically for even `D > 0`. -/
theorem twKerTermPos_zero_n_even_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (h0 : D % 4 = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (n : ℤ) :
    (kdDPos D hD hDpos).twKerTermPos lam 1 τ z (0, n) = 0 := by
  unfold TwistPosAllD.KDatumPos.twKerTermPos
  have hfun : (fun s ↦ (kdDPos D hD hDpos).twTermDPos 1 τ z s (0, n)) = fun _ ↦ (0 : ℂ) :=
    funext fun s ↦ twTermDPos_zero_n_even_one hD hDpos h0 hτ z s n
  rw [hfun]
  cases lam with
  | zero => simp
  | succ m => simp

/-! ## The `J`-terms for any fundamental discriminant `D > 0` -/

/-- The `J`-th term of the `(0, n)`-kernel for fundamental discriminant `D > 0`:
`√D χ_D(n) e^{−π(yn/√D + i√D s/(2πy))²/v} e(DJ²τ/4 + DJ(xn/D + s/(2πy)))`. -/
noncomputable def tjFPos (D : ℤ) (hD : Int.IsFundamentalDiscr D) (τ : ℂ) (z : ℍ) (n J : ℤ)
    (s : ℂ) : ℂ :=
  rD D * (fundamentalDiscriminantChar D hD n : ℂ) *
    (cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)) *
      thetaIndexTerm D.natAbs ((D.natAbs : ℤ) * J) τ
        (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)))

theorem tjFPos_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (τ : ℂ) (z : ℍ) (n J : ℤ) (s : ℂ) :
    tjFPos D hD τ z n J s =
      rD D * (fundamentalDiscriminantChar D hD n : ℂ) *
        cexp (2 * π * I * J * (z.re * n)) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (J : ℂ) ^ 2 / 4) * τ) *
        gJD D.natAbs z τ.im n J (rD D / 2 * s) := by
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr : rD D ≠ 0 := rD_ne_zero_posD hDpos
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
  unfold tjFPos thetaIndexTerm
  rw [key]
  ring

theorem hasSum_tjFPos_odd {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (h1 : D % 4 = 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) {μ : ℤ} (hμ : μ = 0 ∨ μ = 1)
    (n : ℤ) :
    HasSum (fun j : ℤ ↦ tjFPos D hD τ z n (μ + 2 * j) s)
      ((kdDPos D hD hDpos).twTermDPos μ τ z s (0, n)) := by
  have : NeZero D.natAbs := ⟨(natAbs_pos_posD hDpos).ne'⟩
  rw [twTermDPos_zero_n_odd hD hDpos h1 hτ z s hμ n]
  have h := (hasSum_thetaIndex D.natAbs ((D.natAbs : ℤ) * μ) hτ
    (z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im))).mul_left
    (rD D * (fundamentalDiscriminantChar D hD n : ℂ) *
      cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im)))
  convert h using 1
  funext j
  unfold tjFPos
  rw [show (D.natAbs : ℤ) * (μ + 2 * j) = (D.natAbs : ℤ) * μ + 2 * (D.natAbs : ℤ) * j by ring]
  ring

theorem hasSum_tjFPos_even_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (h0 : D % 4 = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (n : ℤ) :
    HasSum (fun J : ℤ ↦ tjFPos D hD τ z n J s) ((kdDPos D hD hDpos).twTermDPos 0 τ z s (0, n)) := by
  have : NeZero D.natAbs := ⟨(natAbs_pos_posD hDpos).ne'⟩
  set C := rD D * (fundamentalDiscriminantChar D hD n : ℂ) *
    cexp (-(π * (z.im * n / rD D + I * rD D * s / (2 * π * z.im)) ^ 2 / τ.im))
  set w := z.re * n / (D.natAbs : ℂ) + s / (2 * π * z.im)
  have he : HasSum (fun k : ℤ ↦ tjFPos D hD τ z n (2 * k) s) (C * thetaIndex D.natAbs 0 τ w) := by
    have h := (hasSum_thetaIndex D.natAbs 0 hτ w).mul_left C
    convert h using 1
    funext k
    unfold tjFPos
    rw [show (D.natAbs : ℤ) * (2 * k) = 0 + 2 * (D.natAbs : ℤ) * k by ring]
    simp only [C, w]
    ring
  have ho : HasSum (fun k : ℤ ↦ tjFPos D hD τ z n (2 * k + 1) s)
      (C * thetaIndex D.natAbs (D.natAbs : ℤ) τ w) := by
    have h := (hasSum_thetaIndex D.natAbs (D.natAbs : ℤ) hτ w).mul_left C
    convert h using 1
    funext k
    unfold tjFPos
    rw [show (D.natAbs : ℤ) * (2 * k + 1) = (D.natAbs : ℤ) + 2 * (D.natAbs : ℤ) * k by ring]
    simp only [C, w]
    ring
  have hsum := hasSum_int_even_odd (f := fun J : ℤ ↦ tjFPos D hD τ z n J s) he ho
  rw [twTermDPos_zero_n_even_zero hD hDpos h0 hτ z s n, mul_add]
  exact hsum

theorem differentiable_tjFPos (D : ℤ) (hD : Int.IsFundamentalDiscr D) (τ : ℂ) (z : ℍ)
    (n J : ℤ) : Differentiable ℂ (tjFPos D hD τ z n J) := by
  unfold tjFPos thetaIndexTerm; fun_prop

/-- **The `s^λ`-coefficient of the `J`-th term for any fundamental `D < 0`**:
`∂_s^λ T_J|₀ = i√|D| χ_D(n) e(Jxn) e(|D|J²τ/4) (√|D|/2)^λ D_λ(y, yn/√|D|, √|D|J/2; v)`. -/
theorem iteratedDeriv_tjFPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (τ : ℂ) (z : ℍ) (lam : ℕ) (n J : ℤ) :
    iteratedDeriv lam (tjFPos D hD τ z n J) 0 =
      rD D * (fundamentalDiscriminantChar D hD n : ℂ) *
        cexp (2 * π * I * J * (z.re * n)) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (J : ℂ) ^ 2 / 4) * τ) *
        (rD D / 2) ^ lam *
        dKer lam z.im (z.im * n / Real.sqrt D.natAbs) (Real.sqrt D.natAbs * J / 2) τ.im := by
  have hfun : tjFPos D hD τ z n J = fun s ↦
      (rD D * (fundamentalDiscriminantChar D hD n : ℂ) *
        cexp (2 * π * I * J * (z.re * n)) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (J : ℂ) ^ 2 / 4) * τ)) *
        gJD D.natAbs z τ.im n J (rD D / 2 * s) :=
    funext fun s ↦ tjFPos_eq hD hDpos τ z n J s
  have hc : ContDiff ℂ lam (gJD D.natAbs z τ.im n J) :=
    (differentiable_gJD D.natAbs z τ.im n J).contDiff
  have h1 := congrFun (iteratedDeriv_comp_const_mul hc (rD D / 2)) 0
  rw [mul_zero] at h1
  have hd : dKer lam z.im (z.im * n / Real.sqrt D.natAbs) (Real.sqrt D.natAbs * J / 2) τ.im =
      iteratedDeriv lam (gJD D.natAbs z τ.im n J) 0 := rfl
  rw [hfun, iteratedDeriv_const_mul_field, h1, hd]
  ring

/-! ## Bounds, termwise differentiation, and scaled Cauchy estimate -/

theorem norm_rD_chiD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (n : ℤ) :
    ‖rD D * (fundamentalDiscriminantChar D hD n : ℂ)‖ ≤ Real.sqrt D.natAbs := by
  rw [norm_mul, Complex.norm_intCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h : |((fundamentalDiscriminantChar D hD n : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast abs_fundamentalDiscriminantChar_le hD n
  nlinarith [Real.sqrt_nonneg (D.natAbs : ℝ),
    abs_nonneg ((fundamentalDiscriminantChar D hD n : ℤ) : ℝ)]

/-- **The `J`-terms on a disc `‖s‖ ≤ S`**:
`|T_J(s)| ≤ √|D| e^{π(√|D| S / (2πy))²/v} (e^{4π|D|(S / (2πy))²/v} e^{−πJ²(|D|v/4)})`. -/
theorem norm_tjFPos_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (n J : ℤ) {S : ℝ} {s : ℂ} (hs : ‖s‖ ≤ S) :
    ‖tjFPos D hD τ z n J s‖ ≤
      Real.sqrt D.natAbs *
        Real.exp (π * (Real.sqrt D.natAbs * S / (2 * π * z.im)) ^ 2 / τ.im) *
        (Real.exp (4 * π * D.natAbs * (S / (2 * π * z.im)) ^ 2 / τ.im) *
          Real.exp (-(π * (J : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4)))) := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_posD hDpos
  unfold tjFPos
  rw [norm_mul, norm_mul (cexp _), Complex.norm_exp, mul_assoc (Real.sqrt D.natAbs)]
  exact mul_le_mul (norm_rD_chiD_le hD n)
    (mul_le_mul (Real.exp_le_exp.mpr (re_gaussD_le ht_pos z τ.im hτ n hs))
      (norm_thetaD_le ht_pos hτ z n J hs) (norm_nonneg _) (Real.exp_pos _).le)
    (by positivity) (Real.sqrt_nonneg _)

/-- **Termwise `s^λ`-coefficients of the `(0, n)`-kernel for odd `D` (`D % 4 = 1`)**:
`∂_s^λ T^μ_{(0,n)}|₀ = Σ_j ∂_s^λ T_{μ + 2j}|₀`. -/
theorem hasSum_iteratedDeriv_tjFPos_odd {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (h1 : D % 4 = 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) {μ : ℤ} (hμ : μ = 0 ∨ μ = 1)
    (n : ℤ) :
    HasSum (fun j : ℤ ↦ iteratedDeriv lam (tjFPos D hD τ z n (μ + 2 * j)) 0)
      ((kdDPos D hD hDpos).twKerTermPos lam μ τ z (0, n)) := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_posD hDpos
  have hinj : Function.Injective (fun j : ℤ ↦ μ + 2 * j) := fun a b hab ↦ by
    dsimp only at hab
    omega
  have h := hasSum_iteratedDeriv_of_bound (F := fun j s ↦ tjFPos D hD τ z n (μ + 2 * j) s)
    (fun j ↦ differentiable_tjFPos D hD τ z n (μ + 2 * j))
    (fun S ↦ ⟨fun j ↦
      Real.sqrt D.natAbs *
        Real.exp (π * (Real.sqrt D.natAbs * S / (2 * π * z.im)) ^ 2 / τ.im) *
        (Real.exp (4 * π * D.natAbs * (S / (2 * π * z.im)) ^ 2 / τ.im) *
          Real.exp (-(π * ((μ + 2 * j : ℤ) : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4)))),
      (((summable_exp_thetaD ht_pos hτ).comp_injective hinj).mul_left _).mul_left _,
      fun j s hs ↦ norm_tjFPos_le hD hDpos hτ z n (μ + 2 * j) hs⟩) lam 0
  unfold TwistPosAllD.KDatumPos.twKerTermPos
  have hfun : (fun s ↦ (kdDPos D hD hDpos).twTermDPos μ τ z s (0, n)) =
      fun s ↦ ∑' j : ℤ, tjFPos D hD τ z n (μ + 2 * j) s :=
    funext fun s ↦ (hasSum_tjFPos_odd hD hDpos h1 hτ z s hμ n).tsum_eq.symm
  rw [hfun]
  exact h

/-- **Termwise `s^λ`-coefficients of the `(0, n)`-kernel for even `D` (`D % 4 = 0`, `μ = 0`)**:
`∂_s^λ T^0_{(0,n)}|₀ = Σ_{J ∈ ℤ} ∂_s^λ T_J|₀`. -/
theorem hasSum_iteratedDeriv_tjFPos_even_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) (h0 : D % 4 = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (n : ℤ) :
    HasSum (fun J : ℤ ↦ iteratedDeriv lam (tjFPos D hD τ z n J) 0)
      ((kdDPos D hD hDpos).twKerTermPos lam 0 τ z (0, n)) := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_posD hDpos
  have h := hasSum_iteratedDeriv_of_bound (F := fun J s ↦ tjFPos D hD τ z n J s)
    (fun J ↦ differentiable_tjFPos D hD τ z n J)
    (fun S ↦ ⟨fun J ↦
      Real.sqrt D.natAbs *
        Real.exp (π * (Real.sqrt D.natAbs * S / (2 * π * z.im)) ^ 2 / τ.im) *
        (Real.exp (4 * π * D.natAbs * (S / (2 * π * z.im)) ^ 2 / τ.im) *
          Real.exp (-(π * (J : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4)))),
      ((summable_exp_thetaD ht_pos hτ).mul_left _).mul_left _,
      fun J s hs ↦ norm_tjFPos_le hD hDpos hτ z n J hs⟩) lam 0
  unfold TwistPosAllD.KDatumPos.twKerTermPos
  have hfun : (fun s ↦ (kdDPos D hD hDpos).twTermDPos 0 τ z s (0, n)) =
      fun s ↦ ∑' J : ℤ, tjFPos D hD τ z n J s :=
    funext fun s ↦ (hasSum_tjFPos_even_zero hD hDpos h0 hτ z s n).tsum_eq.symm
  rw [hfun]
  exact h

/-- **Uniform Cauchy bound on the `J`-terms at `s = 0`**, using the scaled radius
`R = π y² / (4 |D|)`:
`|∂_s^λ T_J|₀| ≤ λ! (4|D|/(πy²))^λ √|D| e^{−3πy²n²/(4|D|v)} e^{πy²/(16|D|v)} e^{−πJ²(|D|v/4)}`.
-/
theorem norm_iteratedDeriv_tjFPos_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) {n : ℤ} (hn : 1 ≤ n) (J : ℤ) :
    ‖iteratedDeriv lam (tjFPos D hD τ z n J) 0‖ ≤ lam.factorial *
      (Real.sqrt D.natAbs *
        Real.exp (-(3 * π * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) *
        (Real.exp (π * z.im ^ 2 / (16 * (D.natAbs : ℝ) * τ.im)) *
          Real.exp (-(π * (J : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4))))) /
      (π * z.im ^ 2 / (4 * (D.natAbs : ℝ))) ^ lam := by
  have ht_pos : 0 < D.natAbs := natAbs_pos_posD hDpos
  have htR : (0 : ℝ) < (D.natAbs : ℝ) := Nat.cast_pos.mpr ht_pos
  have hy := z.im_pos
  have hpi := Real.pi_pos
  have hκ : (0 : ℝ) < Real.sqrt D.natAbs := Real.sqrt_pos.mpr htR
  have hκsq : Real.sqrt D.natAbs ^ 2 = (D.natAbs : ℝ) := Real.sq_sqrt htR.le
  have hR : 0 < π * z.im ^ 2 / (4 * (D.natAbs : ℝ)) := by positivity
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le lam hR
    (differentiable_tjFPos D hD τ z n J).diffContOnCl fun s hs ↦ ?_
  have hsR : ‖s‖ = π * z.im ^ 2 / (4 * (D.natAbs : ℝ)) := mem_sphere_zero_iff_norm.mp hs
  have ha : |s.re| ≤ π * z.im ^ 2 / (4 * (D.natAbs : ℝ)) := hsR ▸ Complex.abs_re_le_norm s
  have hb : |s.im| ≤ π * z.im ^ 2 / (4 * (D.natAbs : ℝ)) := hsR ▸ Complex.abs_im_le_norm s
  unfold tjFPos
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
  calc ‖rD D * (fundamentalDiscriminantChar D hD n : ℂ)‖ *
        (Real.exp (-(π * (X ^ 2 - Y ^ 2) / τ.im)) *
          ‖thetaIndexTerm D.natAbs ((D.natAbs : ℤ) * J) τ
            ((z.re : ℂ) * n / (D.natAbs : ℂ) + s / (2 * π * z.im))‖)
      ≤ Real.sqrt D.natAbs *
        (Real.exp (-(3 * π * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) *
          (Real.exp (π * z.im ^ 2 / (16 * (D.natAbs : ℝ) * τ.im)) *
            Real.exp (-(π * (J : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4))))) := by
        have h1 := norm_rD_chiD_le hD n
        gcongr
    _ = _ := by ring

/-! ## The `(0, n)`-term density -/

/-- **The `(0, n)`-term density for every fundamental discriminant `D > 0` as a unified sum over
all `J ∈ ℤ`**:
`F_z(τ; 0, n) = Σ_{J ∈ ℤ} h_{(D · J) mod 2}(τ) \overline{∂_s^λ T_J|₀} v^{λ+½}`. -/
theorem hasSum_termDensity_zero_n_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z τ : ℍ) (n : ℤ) :
    HasSum (fun J : ℤ ↦ hMuOfDPos D.natAbs H J τ *
        conj (iteratedDeriv lam (tjFPos D hD τ z n J) 0) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
      ((kdDPos D hD hDpos).termDensityPos H z τ (0, n)) := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  rcases hD.emod_four_eq_zero_or_one with h0 | h1
  · have hev : Even D.natAbs := Nat.even_iff.mpr (by omega)
    have hsum := ((Complex.hasSum_conj'.mpr
      (hasSum_iteratedDeriv_tjFPos_even_zero hD hDpos h0 hτ z lam n)).mul_left
      (H.hMu0 τ)).mul_right ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
    have hker1 := twKerTermPos_zero_n_even_one hD hDpos h0 hτ z lam n
    unfold TwistPosAllD.KDatumPos.termDensityPos
    rw [hker1, map_zero, mul_zero, add_zero]
    exact hsum.congr_fun fun J ↦ by rw [hMuOfDPos_of_even hev]
  · have hodd : Odd D.natAbs := Nat.odd_iff.mpr (by omega)
    have h0 : HasSum (fun k : ℤ ↦ hMuOfDPos D.natAbs H (2 * k) τ *
        conj (iteratedDeriv lam (tjFPos D hD τ z n (2 * k)) 0) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
        (H.hMu0 τ * conj ((kdDPos D hD hDpos).twKerTermPos lam 0 τ z (0, n)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
      have h := ((Complex.hasSum_conj'.mpr
        (hasSum_iteratedDeriv_tjFPos_odd hD hDpos h1 hτ z lam (Or.inl rfl) n)).mul_left
        (H.hMu0 τ)).mul_right ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
      exact h.congr_fun fun k ↦ by rw [hMuOfDPos_two_mul, zero_add]
    have h1' : HasSum (fun k : ℤ ↦ hMuOfDPos D.natAbs H (2 * k + 1) τ *
        conj (iteratedDeriv lam (tjFPos D hD τ z n (2 * k + 1)) 0) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
        (H.hMu1 τ * conj ((kdDPos D hD hDpos).twKerTermPos lam 1 τ z (0, n)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
      have h := ((Complex.hasSum_conj'.mpr
        (hasSum_iteratedDeriv_tjFPos_odd hD hDpos h1 hτ z lam (Or.inr rfl) n)).mul_left
        (H.hMu1 τ)).mul_right ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
      exact h.congr_fun fun k ↦ by
        rw [hMuOfDPos_odd_two_mul_add_one hodd, add_comm 1 (2 * k)]
    have hsum := hasSum_int_even_odd
      (f := fun J : ℤ ↦ hMuOfDPos D.natAbs H J τ *
        conj (iteratedDeriv lam (tjFPos D hD τ z n J) 0) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) h0 h1'
    unfold TwistPosAllD.KDatumPos.termDensityPos
    rwa [← add_mul] at hsum

end TauTrack.ShimuraKohnen
