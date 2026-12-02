import TauTrack.S69.DualEtaIds

/-!
# The orbit of `0`: the dual series at `−1/u` and the unfolding

S69 stage 5(c), Lean piece (e) (`docs/S69-RANKIN-SELBERG-P.md`), for the orbit of the cusp `0`.

**The series.** Under `z = W₁₄₄u` the point `144z` is `−1/u`, and `E_{φ₀}(−1/u) = ū^{−1} E_Ψ(u)`
with `Ψ(c, d) = φ₀(−d, c)` (`wSeries_smul` at `S`). The pairs of `Ψ` are `12 · (c, d)` with
`48 ∣ c`, `c/(36d) ∈ ℤ₍₃₎`, and weight `3456 i χ₋₄(−d)(1 − 3[3 ∣ d])` (`psi0'_eq`). Write `x = 3^{1−2s}`.
The weight `ψ` at `12v` satisfies `ψ(3w) = −ψ(w) + 3ψ_A(w)`, `ψ_A` its part with `3 ∤ d`
(`psi0'_three_mul`), and `ψ_A = −3456 i [144 ∣ c] η(d)` (`psi0'_A`). Sorting the pairs by whether
`3 ∣ d` (`tsum_recursion_three`):

  `(1 + 3^{1−2s}) E_Ψ(u, s) = −3456 i · 12^{1−2s} (1 + 3^{2−2s}) · Σ_{144 ∣ c} η(d) (c ū + d) Q^{−s}`

(`wSeries_psi0_eq`), with the Shimura series of level 144 and character `η` on the right. So
`E_Ψ` is `L(2s − 1, χ₋₄)(1 + 3^{2−2s})` times the primitive series, as in the plan, without
dividing by an `L`-value.
-/

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup TauCeti TauCeti.ModularForm
open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.S69.DualUnfold

open TauTrack TauTrack.S69 TwistTheta TwistFE ShimuraLink ShimuraUnfold PairingWeight
  ShimuraInputs ShimuraContinuation DualWeight DualSeries NormalizerSubst F1Form F1Shifts
  Eta26Form DualDropH ShimuraKernel DualOrbits PrimitiveSplit EisensteinDual

/-! ### `ℤ₍₃₎`-ratios -/

theorem inZ3_mul_iff {k : ℤ} (hk : k ≠ 0) (x y : ℤ) : InZ3 (k * x) (k * y) ↔ InZ3 x y := by
  constructor
  · rintro ⟨m, n, hn, h⟩
    exact ⟨m, n, hn, mul_left_cancel₀ hk (by linear_combination h)⟩
  · rintro ⟨m, n, hn, h⟩
    exact ⟨m, n, hn, by linear_combination k * h⟩

theorem inZ3_neg_iff (x y : ℤ) : InZ3 x (-y) ↔ InZ3 x y := by
  constructor
  · rintro ⟨m, n, hn, h⟩
    exact ⟨-m, n, hn, by linear_combination h⟩
  · rintro ⟨m, n, hn, h⟩
    exact ⟨-m, n, hn, by linear_combination h⟩

/-- If `x/(9y) ∈ ℤ₍₃₎` and `y ≠ 0` then `9 ∣ x`; more precisely `3^{v₃(y)+2} ∣ x`. -/
theorem pow_dvd_of_inZ3 {x d : ℤ} (hd : d ≠ 0) (h : InZ3 x (36 * d)) :
    ∃ a : ℕ, (3 : ℤ) ^ (a + 2) ∣ x ∧ ∃ d' : ℤ, ¬ (3 : ℤ) ∣ d' ∧ d = 3 ^ a * d' := by
  obtain ⟨a, d', hd', rfl⟩ := exists_three_pow_mul hd
  have h4 : ¬ (3 : ℤ) ∣ 4 * d' := by
    intro h3
    rcases Int.prime_three.dvd_or_dvd h3 with h | h
    · norm_num at h
    · exact hd' h
  have e : 36 * (3 ^ a * d') = 3 ^ (a + 2) * (4 * d') := by ring
  rw [e, inZ3_pow_mul_iff h4] at h
  exact ⟨a, h, d', hd', rfl⟩

/-! ### The Gauss sum at an integer multiple of `12` -/

/-- **`G(12K) = 24 i χ₋₄(K)(1 − 3[3 ∣ K])`** for every integer `K`. -/
theorem gaussEta_twelve_int (K : ℤ) :
    gaussEta ((12 * K : ℤ) : ZMod 144) =
      24 * I * (chiFour (K : ZMod 4) * (if (3 : ℤ) ∣ K then -2 else 1)) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg K (by norm_num : (12 : ℤ) ≠ 0))
  have hm12 : m < 12 := by omega
  have hcast : ((12 * K : ℤ) : ZMod 144) = ((12 * m : ℕ) : ZMod 144) := by
    have : (12 * K : ℤ) = ((12 * m : ℕ) : ℤ) + 144 * (K / 12) := by push_cast; omega
    rw [this]
    push_cast
    rw [show (144 : ZMod 144) = 0 from rfl]
    ring
  rw [hcast, gaussEta_twelve_mul, gaussTab, Nat.mod_eq_of_lt hm12, chiFour_natCast_eq,
    chiFour_intCast_eq]
  have h2 : (K % 2 = 0) ↔ m % 2 = 0 := by omega
  have h4 : (K % 4 = 1) ↔ m % 4 = 1 := by omega
  have h3 : ((3 : ℤ) ∣ K) ↔ 3 ∣ m := by omega
  simp only [h2, h4, h3]

/-! ### The weight at `−1/u` -/

/-- **`Ψ(c, d) = φ₀(−d, c)`**, the weight of the orbit of `0` after `Z ↦ −1/Z`. -/
noncomputable def psi0 (p : ℤ × ℤ) : ℂ := phi0 (-p.2, p.1)

/-- `Ψ` at `12v`. -/
noncomputable def psi0' (v : ℤ × ℤ) : ℂ := psi0 (12 * v.1, 12 * v.2)

theorem norm_psi0_le (p : ℤ × ℤ) : ‖psi0 p‖ ≤ dualBound := norm_phi0_le _

theorem norm_psi0'_le (v : ℤ × ℤ) : ‖psi0' v‖ ≤ dualBound := norm_phi0_le _

theorem twelve_mul_ediv_twelve (c : ℤ) : (12 * c) / 144 = c / 12 := by
  rw [show (144 : ℤ) = 12 * 12 by norm_num, Int.mul_ediv_mul_of_pos _ _ (by norm_num)]

open Classical in
/-- **The weight in closed form**: `ψ(c, d) = 3456 i χ₋₄(−d)(1 − 3[3 ∣ d])` on `48 ∣ c`,
`c/(36d) ∈ ℤ₍₃₎`, and `0` elsewhere. -/
theorem psi0'_eq (c d : ℤ) :
    psi0' (c, d) = if (48 : ℤ) ∣ c ∧ InZ3 c (36 * d) then
      3456 * I * (chiFour ((-d : ℤ) : ZMod 4) * (if (3 : ℤ) ∣ d then -2 else 1)) else 0 := by
  have e1 : (-(12 * d)) / 12 = -d := by
    rw [show -(12 * d) = 12 * (-d) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
  have eG : gaussEta ((-(12 * d) : ℤ) : ZMod 144) =
      24 * I * (chiFour ((-d : ℤ) : ZMod 4) * (if (3 : ℤ) ∣ d then -2 else 1)) := by
    rw [show -(12 * d) = 12 * (-d) by ring, gaussEta_twelve_int]
    simp only [Int.dvd_neg]
  simp only [psi0', psi0, phi0, Z0, e1, twelve_mul_ediv_twelve]
  rw [dualPhi_eq]
  simp only [eG]
  by_cases h12 : (12 : ℤ) ∣ c
  · obtain ⟨e, rfl⟩ := h12
    have he : (12 * e) / 12 = e := Int.mul_ediv_cancel_left _ (by norm_num)
    have hz : ((12 * (12 * e) : ℤ) : ZMod 144) = 0 := by
      rw [show 12 * (12 * e) = 144 * e by ring]
      push_cast
      rw [show (144 : ZMod 144) = 0 from rfl, zero_mul]
    have hiff : ((4 : ℤ) ∣ e ∧ InZ3 e (3 * -d)) ↔ ((48 : ℤ) ∣ 12 * e ∧ InZ3 (12 * e) (36 * d)) := by
      rw [show (36 : ℤ) * d = 12 * (3 * d) by ring, inZ3_mul_iff (by norm_num),
        show (3 : ℤ) * -d = -(3 * d) by ring, inZ3_neg_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    simp only [he, hz, ↓reduceIte, hiff]
    split_ifs <;> ring
  · have h48 : ¬ ((48 : ℤ) ∣ c ∧ InZ3 c (36 * d)) := fun h ↦ h12 (by omega)
    have hz : ((12 * c : ℤ) : ZMod 144) ≠ 0 := by
      intro h
      apply h12
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 144).mp h
      exact ⟨t, by omega⟩
    simp only [h48, hz, ↓reduceIte]
    split_ifs <;> ring

open Classical in
/-- **The part with `3 ∤ d`** is `−3456 i [144 ∣ c] η(d)`. -/
theorem psi0'_A (c d : ℤ) :
    (if (3 : ℤ) ∣ d then 0 else psi0' (c, d)) =
      -3456 * I * (if (144 : ℤ) ∣ c then etaShimura (d : ZMod 144) else 0) := by
  rw [psi0'_eq, etaShimura_intCast]
  by_cases h3 : (3 : ℤ) ∣ d
  · simp [h3]
  have hiff : ((48 : ℤ) ∣ c ∧ InZ3 c (36 * d)) ↔ (144 : ℤ) ∣ c := by
    have h4 : ¬ (3 : ℤ) ∣ 4 * d := by
      intro h
      rcases Int.prime_three.dvd_or_dvd h with h | h
      · norm_num at h
      · exact h3 h
    rw [show (36 : ℤ) * d = 3 ^ 2 * (4 * d) by ring, inZ3_pow_mul_iff h4]
    constructor
    · rintro ⟨h1, h2⟩; norm_num at h2; omega
    · intro h; exact ⟨by omega, by norm_num; omega⟩
  have hneg : chiFour ((-d : ℤ) : ZMod 4) = -chiFour (d : ZMod 4) := by
    rw [Int.cast_neg, show -(d : ZMod 4) = (-1) * (d : ZMod 4) by ring, map_mul]
    rw [show ((-1 : ZMod 4)) = ((3 : ℤ) : ZMod 4) by decide, chiFour_intCast_eq]
    norm_num
  simp only [h3, ↓reduceIte, hiff, hneg]
  split_ifs <;> ring

/-- **The recursion under `v ↦ 3v`**: `ψ(3w) = −ψ(w) + 3ψ_A(w)`. -/
theorem psi0'_three_mul (c d : ℤ) :
    psi0' (3 * c, 3 * d) = -psi0' (c, d) + 3 * (if (3 : ℤ) ∣ d then 0 else psi0' (c, d)) := by
  rw [psi0'_eq, psi0'_eq]
  by_cases hd2 : (2 : ℤ) ∣ d
  · have h0 : ∀ e : ℤ, (2 : ℤ) ∣ e → chiFour (e : ZMod 4) = 0 := fun e he ↦ by
      rw [chiFour_intCast_eq]; simp [show e % 2 = 0 by omega]
    rw [h0 (-(3 * d)) (by omega), h0 (-d) (by omega)]
    simp
  have hd : d ≠ 0 := by rintro rfl; exact hd2 (dvd_zero _)
  have hchi : chiFour ((-(3 * d) : ℤ) : ZMod 4) = -chiFour ((-d : ℤ) : ZMod 4) := by
    rw [show (-(3 * d) : ℤ) = 3 * (-d) by ring, Int.cast_mul, map_mul]
    rw [show ((3 : ℤ) : ZMod 4) = ((3 : ℤ) : ZMod 4) from rfl, chiFour_intCast_eq]
    norm_num
  have hiff : ((48 : ℤ) ∣ 3 * c ∧ InZ3 (3 * c) (36 * (3 * d))) ↔
      ((48 : ℤ) ∣ c ∧ InZ3 c (36 * d)) := by
    rw [show (36 : ℤ) * (3 * d) = 3 * (36 * d) by ring, inZ3_mul_iff (by norm_num)]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha, -⟩ := pow_dvd_of_inZ3 hd h2
      have h9 : (9 : ℤ) ∣ c := by
        have := (pow_dvd_pow (3 : ℤ) (by omega : 2 ≤ a + 2)).trans ha
        norm_num at this
        exact this
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  have h33 : (3 : ℤ) ∣ 3 * d := dvd_mul_right 3 d
  by_cases hC : (48 : ℤ) ∣ c ∧ InZ3 c (36 * d)
  · have hC' := hiff.mpr hC
    simp only [hC.1, hC.2, hC'.1, hC'.2, and_self, h33, ↓reduceIte, hchi]
    split_ifs <;> ring
  · have hC' := mt hiff.mp hC
    simp only [hC, hC', ↓reduceIte]
    split_ifs <;> ring

/-- **A nonzero pair with `3 ∣ d` has `3 ∣ c`.** -/
theorem three_dvd_of_psi0' {c d : ℤ} (h3 : (3 : ℤ) ∣ d) (h : psi0' (c, d) ≠ 0) : (3 : ℤ) ∣ c := by
  rw [psi0'_eq] at h
  by_cases hd : d = 0
  · subst hd
    have h0 : chiFour ((0 : ℤ) : ZMod 4) = 0 := by rw [chiFour_intCast_eq]; simp
    simp only [neg_zero, h0] at h
    simp at h
  by_cases hc : (48 : ℤ) ∣ c ∧ InZ3 c (36 * d)
  · obtain ⟨a, ha, -⟩ := pow_dvd_of_inZ3 hd hc.2
    exact (dvd_pow_self 3 (by omega : a + 2 ≠ 0)).trans ha
  · simp [hc] at h

/-- **The support of `Ψ`**: `Ψ(p) ≠ 0` only at `p = 12v`. -/
theorem psi0_support {p : ℤ × ℤ} (h : psi0 p ≠ 0) : ∃ v : ℤ × ℤ, p = (12 * v.1, 12 * v.2) := by
  have h' : dualPhi (-p.2, p.1) ≠ 0 := by
    intro h0
    apply h
    simp only [psi0, phi0, h0, ite_self]
  obtain ⟨c₁, D, -, hcd⟩ := dualPhi_support h'
  have h1 : p.2 = 12 * (-c₁) := by have := congrArg Prod.fst hcd; simp at this; linarith
  have h2 : p.1 = 12 * (12 * D) := by have := congrArg Prod.snd hcd; simp at this; linarith
  exact ⟨(12 * D, -c₁), Prod.ext h2 h1⟩

/-! ### The series -/

/-- One term `(c ū + d) Q_u(c, d)^{−s}`. -/
noncomputable def tT (u : ℍ) (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  pf u p.1 p.2 / ((qf u p.1 p.2 : ℝ) : ℂ) ^ s

/-- The scaling factor `m (m²)^{−s} = m^{1−2s}`. -/
noncomputable def scl (m : ℕ) (s : ℂ) : ℂ := (m : ℂ) / ((((m : ℝ) ^ 2 : ℝ) : ℂ) ^ s)

theorem tT_scale (m : ℕ) (u : ℍ) (s : ℂ) (p : ℤ × ℤ) :
    tT u s ((m : ℤ) * p.1, (m : ℤ) * p.2) = scl m s * tT u s p := by
  unfold tT scl
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [pf_mul, qf_mul, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by positivity)]
  push_cast
  rw [mul_div_mul_comm]

theorem wSeries_eq_tsum (Φ : ℤ × ℤ → ℂ) (u : ℍ) (s : ℂ) :
    wSeries Φ u s = ∑' p, Φ p * tT u s p := by
  unfold wSeries tT
  exact tsum_congr fun p ↦ mul_div_assoc _ _ _

/-- The point `u/144`. -/
noncomputable def divPt (u : ℍ) : ℍ :=
  ⟨(u : ℂ) / 144, by
    rw [Complex.div_ofNat_im]
    exact div_pos u.im_pos (by norm_num)⟩

theorem scalePt_divPt (u : ℍ) : scalePt 144 (divPt u) = u := by
  apply UpperHalfPlane.ext
  change ((144 : ℕ) : ℂ) * ((u : ℂ) / 144) = u
  push_cast
  field_simp

theorem summable_tT {Φ : ℤ × ℤ → ℂ} {B : ℝ} (hΦ : ∀ p, ‖Φ p‖ ≤ B) {s : ℂ}
    (hs : 3 / 2 < s.re) (u : ℍ) : Summable fun p ↦ Φ p * tT u s p := by
  have h := summable_wTerm hΦ hs (divPt u)
  rw [scalePt_divPt] at h
  simpa only [tT, mul_div_assoc] using h

/-- The map `v ↦ mv`. -/
def scaleVec (m : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (m * v.1, m * v.2)

theorem scaleVec_injective {m : ℤ} (hm : m ≠ 0) : Function.Injective (scaleVec m) := by
  intro v w h
  simp only [scaleVec, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hm h.1) (mul_left_cancel₀ hm h.2)

open Classical in
/-- **Sorting by `3 ∣ d`.** If `ψ(3w) = −ψ(w) + 3ψ_A(w)` and every nonzero pair with `3 ∣ d` has
`3 ∣ c`, then `(1 + 3^{1−2s}) Σ ψ T = (1 + 3 · 3^{1−2s}) Σ ψ_A T`. -/
theorem tsum_recursion_three {ψ : ℤ × ℤ → ℂ} {B : ℝ} (hb : ∀ v, ‖ψ v‖ ≤ B)
    (h2 : ∀ c d : ℤ, (3 : ℤ) ∣ d → ψ (c, d) ≠ 0 → (3 : ℤ) ∣ c)
    (h3 : ∀ c d : ℤ, ψ (3 * c, 3 * d) = -ψ (c, d) + 3 * (if (3 : ℤ) ∣ d then 0 else ψ (c, d)))
    {s : ℂ} (hs : 3 / 2 < s.re) (u : ℍ) :
    (1 + scl 3 s) * ∑' v, ψ v * tT u s v =
      (1 + 3 * scl 3 s) * ∑' v, (if (3 : ℤ) ∣ v.2 then 0 else ψ v) * tT u s v := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  set A : ℤ × ℤ → ℂ := fun v ↦ if (3 : ℤ) ∣ v.2 then 0 else ψ v with hA
  set Bv : ℤ × ℤ → ℂ := fun v ↦ if (3 : ℤ) ∣ v.2 then ψ v else 0 with hBv
  have hbA : ∀ v, ‖A v‖ ≤ B := fun v ↦ by
    simp only [hA]; split_ifs
    · rw [norm_zero]; exact hB0
    · exact hb v
  have hbB : ∀ v, ‖Bv v‖ ≤ B := fun v ↦ by
    simp only [hBv]; split_ifs
    · exact hb v
    · rw [norm_zero]; exact hB0
  have sψ := summable_tT hb hs u
  have sA := summable_tT hbA hs u
  have sB := summable_tT hbB hs u
  have hsplit : ∑' v, ψ v * tT u s v = ∑' v, A v * tT u s v + ∑' v, Bv v * tT u s v := by
    rw [← sA.tsum_add sB]
    refine tsum_congr fun v ↦ ?_
    simp only [hA, hBv]
    split_ifs <;> ring
  have hsupp : Function.support (fun v ↦ Bv v * tT u s v) ⊆ Set.range (scaleVec 3) := by
    intro v hv
    have hv' : Bv v ≠ 0 := left_ne_zero_of_mul hv
    simp only [hBv] at hv'
    split_ifs at hv' with hd
    swap
    · exact absurd rfl hv'
    obtain ⟨c', hc'⟩ := h2 v.1 v.2 hd hv'
    obtain ⟨d', hd'⟩ := hd
    exact ⟨(c', d'), by simp only [scaleVec]; exact Prod.ext hc'.symm hd'.symm⟩
  have hre := (scaleVec_injective (by norm_num : (3 : ℤ) ≠ 0)).tsum_eq hsupp
  have hterm : ∀ w : ℤ × ℤ, Bv (scaleVec 3 w) * tT u s (scaleVec 3 w) =
      scl 3 s * (-(ψ w * tT u s w) + 3 * (A w * tT u s w)) := by
    intro w
    have h33 : (3 : ℤ) ∣ 3 * w.2 := dvd_mul_right 3 w.2
    have e3 := tT_scale 3 u s w
    simp only [Nat.cast_ofNat] at e3
    simp only [hBv, hA, scaleVec, h33, ↓reduceIte, e3, h3]
    ring
  have hB : ∑' v, Bv v * tT u s v =
      scl 3 s * (-(∑' v, ψ v * tT u s v) + 3 * ∑' v, A v * tT u s v) := by
    rw [← hre, tsum_congr hterm, tsum_mul_left, sψ.neg.tsum_add (sA.mul_left 3), tsum_neg,
      tsum_mul_left]
  have hE : ∑' v, ψ v * tT u s v = ∑' v, A v * tT u s v +
      scl 3 s * (-(∑' v, ψ v * tT u s v) + 3 * ∑' v, A v * tT u s v) := by
    rw [← hB]; exact hsplit
  change (1 + scl 3 s) * _ = (1 + 3 * scl 3 s) * ∑' v, A v * tT u s v
  linear_combination hE

/-- **The Shimura series as a sum over `ℤ²`.** -/
theorem tsum_shimuraTerm_prod (u : ℍ) (s : ℂ) :
    ∑' v, shimuraTerm u etaShimura s v =
      ∑' p : ℤ × ℤ, (if (144 : ℤ) ∣ p.1 then etaShimura (p.2 : ZMod 144) else 0) * tT u s p := by
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [finTwoArrowEquiv_symm_apply, shimuraTerm, tT, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat]
  split_ifs <;> simp [mul_div_assoc]

/-- **The series of the orbit of `0` at `u`**:
`(1 + 3^{1−2s}) E_Ψ(u, s) = 12^{1−2s}(1 + 3^{2−2s}) (−3456 i) Σ_{144 ∣ c} η(d)(cū + d) Q^{−s}`. -/
theorem wSeries_psi0_eq {s : ℂ} (hs : 3 / 2 < s.re) (u : ℍ) :
    (1 + scl 3 s) * wSeries psi0 u s =
      scl 12 s * (1 + 3 * scl 3 s) * (-3456 * I) * ∑' v, shimuraTerm u etaShimura s v := by
  have hsupp : Function.support (fun p ↦ psi0 p * tT u s p) ⊆ Set.range (scaleVec 12) := by
    intro p hp
    obtain ⟨v, hv⟩ := psi0_support (left_ne_zero_of_mul hp)
    exact ⟨v, hv.symm⟩
  have hre := (scaleVec_injective (by norm_num : (12 : ℤ) ≠ 0)).tsum_eq hsupp
  have h12 : wSeries psi0 u s = scl 12 s * ∑' v, psi0' v * tT u s v := by
    rw [wSeries_eq_tsum, ← hre, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    have e := tT_scale 12 u s v
    simp only [Nat.cast_ofNat] at e
    simp only [scaleVec, e, psi0']
    ring
  have hrec := tsum_recursion_three norm_psi0'_le
    (fun c d h3 h ↦ three_dvd_of_psi0' h3 h) psi0'_three_mul hs u
  have hA : ∑' v, (if (3 : ℤ) ∣ v.2 then 0 else psi0' v) * tT u s v =
      -3456 * I * ∑' v, shimuraTerm u etaShimura s v := by
    rw [tsum_shimuraTerm_prod, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    obtain ⟨c, d⟩ := v
    rw [psi0'_A]
    ring
  rw [h12, show (1 + scl 3 s) * (scl 12 s * ∑' v, psi0' v * tT u s v) =
    scl 12 s * ((1 + scl 3 s) * ∑' v, psi0' v * tT u s v) by ring, hrec, hA]
  ring

/-! ### Invariance of the orbit-`0` integrand -/

theorem vadd_smul_Gamma0 (k : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 144) (z : ℍ) :
    ((k : ℝ) / 12) +ᵥ (γ • z) = shiftConj (-k) γ hγ • (((k : ℝ) / 12) +ᵥ z) := by
  rw [← upperRightHom_smul_GL, ← upperRightHom_smul_GL, sl_moeb, sl_moeb, ← mul_smul, ← mul_smul]
  change (upperRightHom ((k : ℝ) / 12) * mapGL ℝ γ) • z = (mapGL ℝ (shiftConj (-k) γ hγ) * _) • z
  rw [upperRightHom_mul_mapGL k hγ]

/-- **A translate by `k/12` of a `Γ₀(144)`-invariant function is `Γ₀(144)`-invariant.** -/
theorem invariant_comp_vadd (k : ℤ) {F : ℍ → ℂ}
    (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ, F (γ • z) = F z) :
    ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ,
      F (((k : ℝ) / 12) +ᵥ (γ • z)) = F (((k : ℝ) / 12) +ᵥ z) := fun γ hγ z ↦ by
  rw [vadd_smul_Gamma0 k hγ, hF _ (shiftConj_mem (-k) hγ)]

/-- **The averaged integrand as a sum of translates** (the pointwise identity of piece (c)). -/
theorem dualIntegrand_shiftAvg_eq (Φ : ℤ × ℤ → ℂ) (m n : ℕ) (s : ℂ) (z : ℍ) :
    dualIntegrand f1G (shiftAvg m n eta26Form) Φ s z =
      ∑ j ∈ Finset.range n, dualIntegrand f1G eta26Form (fun u ↦ Φ (shear ((m * j : ℕ) : ℤ) u)) s
        ((((-((m * j : ℕ) : ℤ) : ℤ) : ℝ) / 12) +ᵥ z) := by
  simp only [dualIntegrand_vadd, shear_shear_neg, pairing, UpperHalfPlane.vadd_im, f1G_vadd_neg]
  rw [dualIntegrand, pairing, shiftAvg, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, conj_exp_twelve]
  ring

/-- **The orbit-`0` integrand is `Γ₀(144)`-invariant.** -/
theorem dualIntegrand_shiftAvg_invariant {Φ : ℤ × ℤ → ℂ}
    (he : ∀ (t : ℤ) (γ : Gamma0 144) (u : ℤ × ℤ),
      chiAt chiF γ * conj (chiAt psi144 γ) * Φ (shear t (rowMul u (levelConj γ)⁻¹)) =
        Φ (shear t u)) (m n : ℕ) (s : ℂ) :
    ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ,
      dualIntegrand f1G (shiftAvg m n eta26Form) Φ s (γ • z) =
        dualIntegrand f1G (shiftAvg m n eta26Form) Φ s z := fun γ hγ z ↦ by
  rw [dualIntegrand_shiftAvg_eq, dualIntegrand_shiftAvg_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact invariant_comp_vadd _ (dualIntegrand_g_invariant
    (Φ := fun u ↦ Φ (shear ((m * j : ℕ) : ℤ) u)) (he ((m * j : ℕ) : ℤ)) s) γ hγ z

/-! ### The orbit-`0` integrand at `W₁₄₄ u` -/

open DualEtaIds in
/-- **The Fricke dual of `A₀f₂`**, up to `24√3 i u³`:
`F′ = 10368 f₂(12u) + 1296 Q(3u) + 1152 f₂(4u) − 144 Q(u)` (`shiftAvg_one_twelve_frickePt`). -/
noncomputable def fDual (u : ℍ) : ℂ :=
  10368 * f2C (12 * u) + 1296 * qEta (3 * u) + 1152 * f2C (4 * u) - 144 * qEta u

/-- `g + h`, the Fricke dual of `g` (`f1G_frickePt`). -/
noncomputable def ghSum (u : ℍ) : ℂ := f1G u + f1H u

theorem scalePt_frickePt (u : ℍ) :
    scalePt 144 (EisensteinDual.negInvPt (scalePt 144 u)) = ModularGroup.S • u := by
  apply UpperHalfPlane.ext
  rw [modular_S_smul]
  change ((144 : ℕ) : ℂ) * ((EisensteinDual.negInvPt (scalePt 144 u) : ℍ) : ℂ) = (-(u : ℂ))⁻¹
  rw [EtaFricke.coe_frickePt]
  have hu : (u : ℂ) ≠ 0 := DualEtaIds.ne_zero_of_im_pos u.im_pos
  push_cast
  field_simp

theorem rowMul_S_inv (p : ℤ × ℤ) : rowMul p ModularGroup.S⁻¹ = (-p.2, p.1) := by
  simp [rowMul, ModularGroup.S]

theorem im_frickePt (u : ℍ) :
    (EisensteinDual.negInvPt (scalePt 144 u)).im = u.im / (144 * Complex.normSq u) := by
  change ((EisensteinDual.negInvPt (scalePt 144 u) : ℍ) : ℂ).im = _
  rw [EtaFricke.coe_frickePt]
  have hn : 0 < Complex.normSq (u : ℂ) := Complex.normSq_pos.mpr (DualEtaIds.ne_zero_of_im_pos u.im_pos)
  simp only [Complex.div_im, Complex.normSq_mul, Complex.mul_im, Complex.mul_re]
  simp only [Complex.neg_im, Complex.neg_re, Complex.one_im, Complex.one_re, Complex.natCast_re,
    Complex.natCast_im, Complex.normSq_natCast, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  field_simp
  ring

/-- **The orbit-`0` integrand at `W₁₄₄ u`**: the powers of `u` cancel,
`D₀(Wu) = (i/6) (g + h)(u) \overline{F′(u)} y² E_Ψ(u, s)`. -/
theorem dualIntegrand_orbit0_frickePt (s : ℂ) (u : ℍ) :
    dualIntegrand f1G (shiftAvg 1 12 eta26Form) phi0 s
        (EisensteinDual.negInvPt (scalePt 144 u)) =
      I / 6 * (pairing 2 ghSum fDual u * ((u.im : ℂ))⁻¹ * wSeries psi0 u s) := by
  have hrow : (fun p ↦ phi0 (rowMul p ModularGroup.S⁻¹)) = psi0 := by
    funext p; rw [rowMul_S_inv]; rfl
  unfold dualIntegrand pairing
  rw [scalePt_frickePt, wSeries_smul, denom_S, hrow, DualEtaIds.f1G_frickePt, DualEtaIds.shiftAvg_one_twelve_frickePt,
    im_frickePt]
  have hu : (u : ℂ) ≠ 0 := DualEtaIds.ne_zero_of_im_pos u.im_pos
  have hy : (u.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u.im_pos.ne'
  have hn : ((Complex.normSq (u : ℂ) : ℝ) : ℂ) = (u : ℂ) * conj (u : ℂ) := (Complex.mul_conj _).symm
  have hcu : conj (u : ℂ) ≠ 0 := (map_ne_zero _).mpr hu
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, ghSum, fDual]
  push_cast
  rw [hn]
  field_simp
  rw [h3]
  ring

/-- **The orbit-`0` integral after `W₁₄₄`**: for `Re s > 3/2`,
`(1 + 3^{1−2s}) J₀ = 576 · 12^{1−2s}(1 + 3^{2−2s}) ∫_{D₁₄₄} (g + h) \overline{F′} y³ · y^{−1} E(u, s)`,
`E` the Shimura series of level 144 with character `η`. -/
theorem integral_orbit0_eq {s : ℂ} (hs : 3 / 2 < s.re) :
    (1 + scl 3 s) * ∫ z in domainN 144, dualIntegrand f1G (shiftAvg 1 12 eta26Form) phi0 s z =
      576 * scl 12 s * (1 + 3 * scl 3 s) *
        ∫ u in domainN 144, pairing 2 ghSum fDual u * ((u.im : ℂ))⁻¹ *
          ∑' v, shimuraTerm u etaShimura s v := by
  rw [← setIntegral_domainN_comp_frickePt (dualIntegrand_shiftAvg_invariant phi0_shear_eigen 1 12 s),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only
  rw [dualIntegrand_orbit0_frickePt]
  have h := wSeries_psi0_eq hs u
  linear_combination (I / 6 * (pairing 2 ghSum fDual u * ((u.im : ℂ))⁻¹)) * h -
    576 * scl 12 s * (1 + 3 * scl 3 s) * (pairing 2 ghSum fDual u * ((u.im : ℂ))⁻¹) *
      (∑' v, shimuraTerm u etaShimura s v) * I_sq

end TauTrack.S69.DualUnfold
