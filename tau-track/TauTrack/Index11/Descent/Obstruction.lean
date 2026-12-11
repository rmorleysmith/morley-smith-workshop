import TauTrack.Index11.Descent.Model
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Local and rational obstructions excluding `η`, `κ`, `ηκ` for `E^{(−7)}`

Let `β³ − 2β² + 2 = 0`, `η = 1 − β`, `κ = (3 − β)(3 − β²) = 7 − 3β − β²`, and
`ηκ = 5 − 10β + 4β²`. For `s = u + vβ + wβ²` and `c` one of `η`, `κ`, `ηκ`, write
`c·s² = A₀ + A₁β + A₂β²`; the nine forms `A₀`, `A₁`, `A₂` are `etaForm0`, …, `etaKappaForm2`.
With `T = 98β − 56β²`,

* "`x − T = c·s²` for `x`" says `A₁ = −98` and `A₂ = 56` (the *point system*);
* "`1 = c·s²`" says `A₁ = 0`, `A₂ = 0` and `A₀ = 1` (the *one system*);
* at a `2`-torsion root `x` of `f` (relevant over `ℚ₇`), `x − T + fCofactor x = c·s²` says
  `A₁ = 98x − 3626` and `A₂ = −56x − 1316`, with `7 ∣ x` in `ℤ₇`.

We prove both the six rational infinite descents (`no_rat_eta_point`, …, `no_rat_etaKappa_point`)
and the local-field valuation-clearing obstructions (`no_local_of_mod_pow`) that exclude:

* `[η]` and `[κ]` from `W7.toAffine.localCondition` at any field with a valuation ring reducing
  modulo `4` (in particular `ℚ₂`), and hence from `W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc`;
* `[ηκ]` from `W7.toAffine.localCondition` at any field with a valuation ring reducing modulo `49`
  (in particular `ℚ₇`), and hence from `W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc`.

S79 stage K3, lane A (`docs/CS-K3-INDEX-11.md` §6; numerics
`scripts/numerics/descent_11a1_twist_neg7.py`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped NumberField

namespace TauTrack.Index11.Descent

section Forms

variable {R : Type*} [CommRing R]

/-! ### The nine quadratic forms -/

/-- `A₀` for `η = 1 − β`. -/
def etaForm0 (u v w : R) : R := u ^ 2 + 4 * u * w + 2 * v ^ 2 + 4 * v * w + 4 * w ^ 2
/-- `A₁` for `η = 1 − β`. -/
def etaForm1 (u v w : R) : R := -u ^ 2 + 2 * u * v + 4 * v * w + 2 * w ^ 2
/-- `A₂` for `η = 1 − β`. -/
def etaForm2 (u v w : R) : R := -2 * u * v - 2 * u * w - v ^ 2 - 4 * v * w - 2 * w ^ 2

/-- `A₀` for `κ = (3 − β)(3 − β²) = 7 − 3β − β²`. -/
def kappaForm0 (u v w : R) : R :=
  7 * u ^ 2 + 4 * u * v + 20 * u * w + 10 * v ^ 2 + 12 * v * w + 8 * w ^ 2
/-- `A₁` for `κ = (3 − β)(3 − β²) = 7 − 3β − β²`. -/
def kappaForm1 (u v w : R) : R :=
  -3 * u ^ 2 + 14 * u * v + 4 * u * w + 2 * v ^ 2 + 20 * v * w + 6 * w ^ 2
/-- `A₂` for `κ = (3 − β)(3 − β²) = 7 − 3β − β²`. -/
def kappaForm2 (u v w : R) : R :=
  -u ^ 2 - 10 * u * v - 6 * u * w - 3 * v ^ 2 - 8 * v * w + 2 * w ^ 2

/-- `A₀` for `ηκ = 5 − 10β + 4β²`. -/
def etaKappaForm0 (u v w : R) : R :=
  5 * u ^ 2 - 16 * u * v + 8 * u * w + 4 * v ^ 2 - 4 * v * w + 12 * w ^ 2
/-- `A₁` for `ηκ = 5 − 10β + 4β²`. -/
def etaKappaForm1 (u v w : R) : R :=
  -10 * u ^ 2 + 10 * u * v - 16 * u * w - 8 * v ^ 2 + 8 * v * w - 2 * w ^ 2
/-- `A₂` for `ηκ = 5 − 10β + 4β²`. -/
def etaKappaForm2 (u v w : R) : R :=
  4 * u ^ 2 - 4 * u * v + 2 * u * w + v ^ 2 - 12 * v * w - 8 * w ^ 2

end Forms

/-! ### The common integer descent -/

/-- **Infinite descent.** If every solution of `P` is divisible by `p > 1`, and dividing a
solution by `p` gives a solution, then every solution has `d = 0`. -/
theorem descent_of_dvd {p : ℤ} (hp : 1 < p) (P : ℤ → ℤ → ℤ → ℤ → Prop)
    (hdvd : ∀ a b c d, P a b c d → p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ d)
    (hdiv : ∀ a b c d, P (p * a) (p * b) (p * c) (p * d) → P a b c d) :
    ∀ a b c d, P a b c d → d = 0 := by
  suffices h : ∀ n : ℕ, ∀ a b c d, d.natAbs = n → P a b c d → d = 0 from
    fun a b c d hP ↦ h _ a b c d rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn hP
    by_contra hd
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩, ⟨d', rfl⟩⟩ := hdvd a b c d hP
    have hd' : d' ≠ 0 := fun h0 ↦ hd (by rw [h0, mul_zero])
    have hlt : d'.natAbs < n := by
      rw [← hn, Int.natAbs_mul]
      have h1 : 1 < p.natAbs := by omega
      have h2 : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'
      nlinarith
    exact hd' (ih _ hlt a' b' c' d' rfl (hdiv _ _ _ _ hP))

/-- From integers to rationals (three equations): if `F₁ = r₁d²`, `F₂ = r₂d²`, `F₀ = r₀d²` forces
`d = 0` in integers, then `G₁ = r₁`, `G₂ = r₂`, `G₀ = r₀` has no rational solution. -/
theorem no_rat_of_int {F₀ F₁ F₂ : ℤ → ℤ → ℤ → ℤ} {G₀ G₁ G₂ : ℚ → ℚ → ℚ → ℚ} (r₀ r₁ r₂ : ℤ)
    (hF₀ : ∀ a b c : ℤ, (F₀ a b c : ℚ) = G₀ a b c)
    (hF₁ : ∀ a b c : ℤ, (F₁ a b c : ℚ) = G₁ a b c)
    (hF₂ : ∀ a b c : ℤ, (F₂ a b c : ℚ) = G₂ a b c)
    (hG₀ : ∀ U V W d : ℚ, G₀ (U * d) (V * d) (W * d) = d ^ 2 * G₀ U V W)
    (hG₁ : ∀ U V W d : ℚ, G₁ (U * d) (V * d) (W * d) = d ^ 2 * G₁ U V W)
    (hG₂ : ∀ U V W d : ℚ, G₂ (U * d) (V * d) (W * d) = d ^ 2 * G₂ U V W)
    (hint : ∀ a b c d : ℤ, F₁ a b c = r₁ * d ^ 2 → F₂ a b c = r₂ * d ^ 2 →
      F₀ a b c = r₀ * d ^ 2 → d = 0)
    {U V W : ℚ} (h₁ : G₁ U V W = r₁) (h₂ : G₂ U V W = r₂) (h₀ : G₀ U V W = r₀) : False := by
  obtain ⟨a, b, c, d, hd, ha, hb, hc⟩ := S52.exists_common_denominator U V W
  refine hd (hint a b c d ?_ ?_ ?_)
  · have h : ((F₁ a b c : ℤ) : ℚ) = ((r₁ * d ^ 2 : ℤ) : ℚ) := by
      rw [hF₁, ha, hb, hc, hG₁, h₁]; push_cast; ring
    exact_mod_cast h
  · have h : ((F₂ a b c : ℤ) : ℚ) = ((r₂ * d ^ 2 : ℤ) : ℚ) := by
      rw [hF₂, ha, hb, hc, hG₂, h₂]; push_cast; ring
    exact_mod_cast h
  · have h : ((F₀ a b c : ℤ) : ℚ) = ((r₀ * d ^ 2 : ℤ) : ℚ) := by
      rw [hF₀, ha, hb, hc, hG₀, h₀]; push_cast; ring
    exact_mod_cast h

/-- From integers to rationals (two equations): if `F₁ = r₁d²`, `F₂ = r₂d²` forces `d = 0` in
integers, then `G₁ = r₁`, `G₂ = r₂` has no rational solution. -/
theorem no_rat_of_int₂ {F₁ F₂ : ℤ → ℤ → ℤ → ℤ} {G₁ G₂ : ℚ → ℚ → ℚ → ℚ} (r₁ r₂ : ℤ)
    (hF₁ : ∀ a b c : ℤ, (F₁ a b c : ℚ) = G₁ a b c)
    (hF₂ : ∀ a b c : ℤ, (F₂ a b c : ℚ) = G₂ a b c)
    (hG₁ : ∀ U V W d : ℚ, G₁ (U * d) (V * d) (W * d) = d ^ 2 * G₁ U V W)
    (hG₂ : ∀ U V W d : ℚ, G₂ (U * d) (V * d) (W * d) = d ^ 2 * G₂ U V W)
    (hint : ∀ a b c d : ℤ, F₁ a b c = r₁ * d ^ 2 → F₂ a b c = r₂ * d ^ 2 → d = 0)
    {U V W : ℚ} (h₁ : G₁ U V W = r₁) (h₂ : G₂ U V W = r₂) : False := by
  obtain ⟨a, b, c, d, hd, ha, hb, hc⟩ := S52.exists_common_denominator U V W
  refine hd (hint a b c d ?_ ?_)
  · have h : ((F₁ a b c : ℤ) : ℚ) = ((r₁ * d ^ 2 : ℤ) : ℚ) := by
      rw [hF₁, ha, hb, hc, hG₁, h₁]; push_cast; ring
    exact_mod_cast h
  · have h : ((F₂ a b c : ℤ) : ℚ) = ((r₂ * d ^ 2 : ℤ) : ℚ) := by
      rw [hF₂, ha, hb, hc, hG₂, h₂]; push_cast; ring
    exact_mod_cast h

/-- `2a ≡ 0 (mod 4)` means `a` is even. -/
theorem two_dvd_of_two_mul_zmod_four {a : ℤ} (h : (2 : ZMod 4) * (a : ZMod 4) = 0) :
    (2 : ℤ) ∣ a := by
  have h4 : ((2 * a : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) 4).mp h4
  exact ⟨k, by omega⟩

/-! ### Finite-ring certificates modulo 4 and modulo 7 -/

theorem eta_point_mod_four : ∀ a b c d : ZMod 4,
    etaForm1 a b c = -98 * d ^ 2 → etaForm2 a b c = 56 * d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  unfold etaForm1 etaForm2
  decide

theorem eta_one_mod_four : ∀ a b c d : ZMod 4,
    etaForm1 a b c = 0 → etaForm2 a b c = 0 → etaForm0 a b c = d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  unfold etaForm0 etaForm1 etaForm2
  decide

theorem kappa_point_mod_four : ∀ a b c d : ZMod 4,
    kappaForm1 a b c = -98 * d ^ 2 → kappaForm2 a b c = 56 * d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  unfold kappaForm1 kappaForm2
  decide

theorem kappa_one_mod_four : ∀ a b c d : ZMod 4,
    kappaForm1 a b c = 0 → kappaForm2 a b c = 0 → kappaForm0 a b c = d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  unfold kappaForm0 kappaForm1 kappaForm2
  decide

theorem etaKappa_one_mod_four : ∀ a b c d : ZMod 4,
    etaKappaForm1 a b c = 0 → etaKappaForm2 a b c = 0 → etaKappaForm0 a b c = d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  unfold etaKappaForm0 etaKappaForm1 etaKappaForm2
  decide

theorem etaKappa_point_mod_seven : ∀ a b c : ZMod 7,
    etaKappaForm1 a b c = 0 → etaKappaForm2 a b c = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 := by
  unfold etaKappaForm1 etaKappaForm2
  decide

/-! ### The six integer descents and rational exclusions -/

theorem int_eta_point (a b c d : ℤ)
    (h1 : etaForm1 a b c = -98 * d ^ 2) (h2 : etaForm2 a b c = 56 * d ^ 2) : d = 0 := by
  refine descent_of_dvd (p := 2) (by norm_num)
    (fun a b c d ↦ etaForm1 a b c = -98 * d ^ 2 ∧ etaForm2 a b c = 56 * d ^ 2) ?_ ?_ a b c d
    ⟨h1, h2⟩
  · rintro a b c d ⟨e1, e2⟩
    have m1 := congrArg (Int.cast : ℤ → ZMod 4) e1
    have m2 := congrArg (Int.cast : ℤ → ZMod 4) e2
    simp only [etaForm1, etaForm2] at m1 m2
    push_cast at m1 m2
    obtain ⟨ha, hb, hc, hd⟩ := eta_point_mod_four a b c d m1 m2
    exact ⟨two_dvd_of_two_mul_zmod_four ha, two_dvd_of_two_mul_zmod_four hb,
      two_dvd_of_two_mul_zmod_four hc, two_dvd_of_two_mul_zmod_four hd⟩
  · rintro a b c d ⟨e1, e2⟩
    simp only [etaForm1, etaForm2] at e1 e2 ⊢
    exact ⟨by linarith, by linarith⟩

theorem no_rat_eta_point {U V W : ℚ}
    (h1 : etaForm1 U V W = -98) (h2 : etaForm2 U V W = 56) : False :=
  no_rat_of_int₂ (G₁ := etaForm1) (G₂ := etaForm2) (-98) 56
    (fun a b c ↦ by simp [etaForm1]) (fun a b c ↦ by simp [etaForm2])
    (fun U V W d ↦ by simp [etaForm1]; ring) (fun U V W d ↦ by simp [etaForm2]; ring)
    int_eta_point (by simpa using h1) (by simpa using h2)

theorem int_eta_one (a b c d : ℤ) (h1 : etaForm1 a b c = 0) (h2 : etaForm2 a b c = 0)
    (h0 : etaForm0 a b c = d ^ 2) : d = 0 := by
  refine descent_of_dvd (p := 2) (by norm_num)
    (fun a b c d ↦ etaForm1 a b c = 0 ∧ etaForm2 a b c = 0 ∧ etaForm0 a b c = d ^ 2) ?_ ?_ a b c d
    ⟨h1, h2, h0⟩
  · rintro a b c d ⟨e1, e2, e0⟩
    have m1 := congrArg (Int.cast : ℤ → ZMod 4) e1
    have m2 := congrArg (Int.cast : ℤ → ZMod 4) e2
    have m0 := congrArg (Int.cast : ℤ → ZMod 4) e0
    simp only [etaForm0, etaForm1, etaForm2] at m0 m1 m2
    push_cast at m0 m1 m2
    obtain ⟨ha, hb, hc, hd⟩ := eta_one_mod_four a b c d m1 m2 m0
    exact ⟨two_dvd_of_two_mul_zmod_four ha, two_dvd_of_two_mul_zmod_four hb,
      two_dvd_of_two_mul_zmod_four hc, two_dvd_of_two_mul_zmod_four hd⟩
  · rintro a b c d ⟨e1, e2, e0⟩
    simp only [etaForm0, etaForm1, etaForm2] at e0 e1 e2 ⊢
    exact ⟨by linarith, by linarith, by linarith⟩

theorem no_rat_eta_one {U V W : ℚ} (h1 : etaForm1 U V W = 0) (h2 : etaForm2 U V W = 0)
    (h0 : etaForm0 U V W = 1) : False :=
  no_rat_of_int (F₀ := etaForm0) (F₁ := etaForm1) (F₂ := etaForm2)
    (G₀ := etaForm0) (G₁ := etaForm1) (G₂ := etaForm2) 1 0 0
    (fun a b c ↦ by simp [etaForm0]) (fun a b c ↦ by simp [etaForm1])
    (fun a b c ↦ by simp [etaForm2]) (fun U V W d ↦ by simp [etaForm0]; ring)
    (fun U V W d ↦ by simp [etaForm1]; ring) (fun U V W d ↦ by simp [etaForm2]; ring)
    (fun a b c d e1 e2 e0 ↦ int_eta_one a b c d (by simpa using e1) (by simpa using e2)
      (by simpa using e0))
    (by simpa using h1) (by simpa using h2) (by simpa using h0)

theorem int_kappa_point (a b c d : ℤ)
    (h1 : kappaForm1 a b c = -98 * d ^ 2) (h2 : kappaForm2 a b c = 56 * d ^ 2) : d = 0 := by
  refine descent_of_dvd (p := 2) (by norm_num)
    (fun a b c d ↦ kappaForm1 a b c = -98 * d ^ 2 ∧ kappaForm2 a b c = 56 * d ^ 2) ?_ ?_ a b c d
    ⟨h1, h2⟩
  · rintro a b c d ⟨e1, e2⟩
    have m1 := congrArg (Int.cast : ℤ → ZMod 4) e1
    have m2 := congrArg (Int.cast : ℤ → ZMod 4) e2
    simp only [kappaForm1, kappaForm2] at m1 m2
    push_cast at m1 m2
    obtain ⟨ha, hb, hc, hd⟩ := kappa_point_mod_four a b c d m1 m2
    exact ⟨two_dvd_of_two_mul_zmod_four ha, two_dvd_of_two_mul_zmod_four hb,
      two_dvd_of_two_mul_zmod_four hc, two_dvd_of_two_mul_zmod_four hd⟩
  · rintro a b c d ⟨e1, e2⟩
    simp only [kappaForm1, kappaForm2] at e1 e2 ⊢
    exact ⟨by linarith, by linarith⟩

theorem no_rat_kappa_point {U V W : ℚ}
    (h1 : kappaForm1 U V W = -98) (h2 : kappaForm2 U V W = 56) : False :=
  no_rat_of_int₂ (G₁ := kappaForm1) (G₂ := kappaForm2) (-98) 56
    (fun a b c ↦ by simp [kappaForm1]) (fun a b c ↦ by simp [kappaForm2])
    (fun U V W d ↦ by simp [kappaForm1]; ring) (fun U V W d ↦ by simp [kappaForm2]; ring)
    int_kappa_point (by simpa using h1) (by simpa using h2)

theorem int_kappa_one (a b c d : ℤ) (h1 : kappaForm1 a b c = 0) (h2 : kappaForm2 a b c = 0)
    (h0 : kappaForm0 a b c = d ^ 2) : d = 0 := by
  refine descent_of_dvd (p := 2) (by norm_num)
    (fun a b c d ↦ kappaForm1 a b c = 0 ∧ kappaForm2 a b c = 0 ∧ kappaForm0 a b c = d ^ 2)
    ?_ ?_ a b c d ⟨h1, h2, h0⟩
  · rintro a b c d ⟨e1, e2, e0⟩
    have m1 := congrArg (Int.cast : ℤ → ZMod 4) e1
    have m2 := congrArg (Int.cast : ℤ → ZMod 4) e2
    have m0 := congrArg (Int.cast : ℤ → ZMod 4) e0
    simp only [kappaForm0, kappaForm1, kappaForm2] at m0 m1 m2
    push_cast at m0 m1 m2
    obtain ⟨ha, hb, hc, hd⟩ := kappa_one_mod_four a b c d m1 m2 m0
    exact ⟨two_dvd_of_two_mul_zmod_four ha, two_dvd_of_two_mul_zmod_four hb,
      two_dvd_of_two_mul_zmod_four hc, two_dvd_of_two_mul_zmod_four hd⟩
  · rintro a b c d ⟨e1, e2, e0⟩
    simp only [kappaForm0, kappaForm1, kappaForm2] at e0 e1 e2 ⊢
    exact ⟨by linarith, by linarith, by linarith⟩

theorem no_rat_kappa_one {U V W : ℚ} (h1 : kappaForm1 U V W = 0) (h2 : kappaForm2 U V W = 0)
    (h0 : kappaForm0 U V W = 1) : False :=
  no_rat_of_int (F₀ := kappaForm0) (F₁ := kappaForm1) (F₂ := kappaForm2)
    (G₀ := kappaForm0) (G₁ := kappaForm1) (G₂ := kappaForm2) 1 0 0
    (fun a b c ↦ by simp [kappaForm0]) (fun a b c ↦ by simp [kappaForm1])
    (fun a b c ↦ by simp [kappaForm2]) (fun U V W d ↦ by simp [kappaForm0]; ring)
    (fun U V W d ↦ by simp [kappaForm1]; ring) (fun U V W d ↦ by simp [kappaForm2]; ring)
    (fun a b c d e1 e2 e0 ↦ int_kappa_one a b c d (by simpa using e1) (by simpa using e2)
      (by simpa using e0))
    (by simpa using h1) (by simpa using h2) (by simpa using h0)

theorem int_etaKappa_one (a b c d : ℤ) (h1 : etaKappaForm1 a b c = 0)
    (h2 : etaKappaForm2 a b c = 0) (h0 : etaKappaForm0 a b c = d ^ 2) : d = 0 := by
  refine descent_of_dvd (p := 2) (by norm_num)
    (fun a b c d ↦ etaKappaForm1 a b c = 0 ∧ etaKappaForm2 a b c = 0 ∧ etaKappaForm0 a b c = d ^ 2)
    ?_ ?_ a b c d ⟨h1, h2, h0⟩
  · rintro a b c d ⟨e1, e2, e0⟩
    have m1 := congrArg (Int.cast : ℤ → ZMod 4) e1
    have m2 := congrArg (Int.cast : ℤ → ZMod 4) e2
    have m0 := congrArg (Int.cast : ℤ → ZMod 4) e0
    simp only [etaKappaForm0, etaKappaForm1, etaKappaForm2] at m0 m1 m2
    push_cast at m0 m1 m2
    obtain ⟨ha, hb, hc, hd⟩ := etaKappa_one_mod_four a b c d m1 m2 m0
    exact ⟨two_dvd_of_two_mul_zmod_four ha, two_dvd_of_two_mul_zmod_four hb,
      two_dvd_of_two_mul_zmod_four hc, two_dvd_of_two_mul_zmod_four hd⟩
  · rintro a b c d ⟨e1, e2, e0⟩
    simp only [etaKappaForm0, etaKappaForm1, etaKappaForm2] at e0 e1 e2 ⊢
    exact ⟨by linarith, by linarith, by linarith⟩

theorem no_rat_etaKappa_one {U V W : ℚ} (h1 : etaKappaForm1 U V W = 0)
    (h2 : etaKappaForm2 U V W = 0) (h0 : etaKappaForm0 U V W = 1) : False :=
  no_rat_of_int (F₀ := etaKappaForm0) (F₁ := etaKappaForm1) (F₂ := etaKappaForm2)
    (G₀ := etaKappaForm0) (G₁ := etaKappaForm1) (G₂ := etaKappaForm2) 1 0 0
    (fun a b c ↦ by simp [etaKappaForm0]) (fun a b c ↦ by simp [etaKappaForm1])
    (fun a b c ↦ by simp [etaKappaForm2]) (fun U V W d ↦ by simp [etaKappaForm0]; ring)
    (fun U V W d ↦ by simp [etaKappaForm1]; ring) (fun U V W d ↦ by simp [etaKappaForm2]; ring)
    (fun a b c d e1 e2 e0 ↦ int_etaKappa_one a b c d (by simpa using e1) (by simpa using e2)
      (by simpa using e0))
    (by simpa using h1) (by simpa using h2) (by simpa using h0)

theorem int_etaKappa_point (a b c d : ℤ)
    (h1 : etaKappaForm1 a b c = -98 * d ^ 2) (h2 : etaKappaForm2 a b c = 56 * d ^ 2) : d = 0 := by
  refine descent_of_dvd (p := 7) (by norm_num)
    (fun a b c d ↦ etaKappaForm1 a b c = -98 * d ^ 2 ∧ etaKappaForm2 a b c = 56 * d ^ 2) ?_ ?_
    a b c d ⟨h1, h2⟩
  · rintro a b c d ⟨e1, e2⟩
    have m1 := congrArg (Int.cast : ℤ → ZMod 7) e1
    have m2 := congrArg (Int.cast : ℤ → ZMod 7) e2
    simp only [etaKappaForm1, etaKappaForm2] at m1 m2
    push_cast at m1 m2
    have z98 : ((-98 : ZMod 7) * (d : ZMod 7) ^ 2) = 0 := by
      rw [show (-98 : ZMod 7) = 0 by decide, zero_mul]
    have z56 : ((56 : ZMod 7) * (d : ZMod 7) ^ 2) = 0 := by
      rw [show (56 : ZMod 7) = 0 by decide, zero_mul]
    rw [z98] at m1
    rw [z56] at m2
    obtain ⟨ha, hb, hc⟩ := etaKappa_point_mod_seven a b c m1 m2
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp ha
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mp hb
    obtain ⟨c', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 7).mp hc
    have h7d2 : (7 : ℤ) ∣ d ^ 2 := by
      refine ⟨etaKappaForm2 a' b' c' - d ^ 2, ?_⟩
      simp only [etaKappaForm2, Nat.cast_ofNat] at e2 ⊢
      linarith
    have h7d : (7 : ℤ) ∣ d := by
      have hp : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
      exact hp.dvd_of_dvd_pow h7d2
    exact ⟨dvd_mul_right 7 a', dvd_mul_right 7 b', dvd_mul_right 7 c', h7d⟩
  · rintro a b c d ⟨e1, e2⟩
    simp only [etaKappaForm1, etaKappaForm2] at e1 e2 ⊢
    exact ⟨by linarith, by linarith⟩

theorem no_rat_etaKappa_point {U V W : ℚ}
    (h1 : etaKappaForm1 U V W = -98) (h2 : etaKappaForm2 U V W = 56) : False :=
  no_rat_of_int₂ (G₁ := etaKappaForm1) (G₂ := etaKappaForm2) (-98) 56
    (fun a b c ↦ by simp [etaKappaForm1]) (fun a b c ↦ by simp [etaKappaForm2])
    (fun U V W d ↦ by simp [etaKappaForm1]; ring) (fun U V W d ↦ by simp [etaKappaForm2]; ring)
    int_etaKappa_point (by simpa using h1) (by simpa using h2)

/-! ### Valuation-clearing local obstruction (`no_local_of_mod_pow`) -/

section LocalObstruction

/-- **Valuation-clearing local obstruction**: scaling `(U, V, W, D)` with `D ≠ 0` by the coordinate
of largest valuation (`S52.exists_scaling`) yields integral coordinates in `O` with one equal to
`1`; if reducing modulo `m` via `ρ : O →+* ZMod m` forces `q * ρ a = q * ρ b = q * ρ c = q * ρ d
= 0` for some `q ≠ 0`, then no solution exists in `L`. -/
theorem no_local_of_mod_pow {L : Type*} [Field L] (O : ValuationSubring L) {m : ℕ}
    (ρ : O →+* ZMod m) (q : ZMod m) (hq : q ≠ 0) {U V W D : L} (hD : D ≠ 0)
    (P : O → O → O → O → Prop)
    (hscale : ∀ t : L, ∀ ha : U * t ∈ O, ∀ hb : V * t ∈ O, ∀ hc : W * t ∈ O, ∀ hd : D * t ∈ O,
      P ⟨U * t, ha⟩ ⟨V * t, hb⟩ ⟨W * t, hc⟩ ⟨D * t, hd⟩)
    (hmod : ∀ a b c d : O, P a b c d →
      q * ρ a = 0 ∧ q * ρ b = 0 ∧ q * ρ c = 0 ∧ q * ρ d = 0) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := S52.exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  obtain ⟨Ha, Hb, Hc, Hd⟩ := hmod a b c d (hscale t ha hb hc hd)
  rcases hone with h | h | h | h
  · exact hq (by rw [← mul_one q, ← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact hq (by rw [← mul_one q, ← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact hq (by rw [← mul_one q, ← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact hq (by rw [← mul_one q, ← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

/-- Projection `ZMod 49 →+* ZMod 7`. -/
def zmod49To7 : ZMod 49 →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7)

private theorem seven_mul_eq_zero_of_zmod49To7 :
    ∀ x : ZMod 49, zmod49To7 x = 0 → 7 * x = 0 := by
  decide

private theorem mul_eq_zero_of_seven_mul_zmod49 (x y : ZMod 49)
    (hx : 7 * x = 0) (hy : 7 * y = 0) : x * y = 0 := by
  have hx' : ∃ k : ZMod 49, x = 7 * k := by
    revert x hx; decide
  have hy' : ∃ l : ZMod 49, y = 7 * l := by
    revert y hy; decide
  obtain ⟨k, rfl⟩ := hx'
  obtain ⟨l, rfl⟩ := hy'
  have h49 : (7 : ZMod 49) * 7 = 0 := by decide
  calc (7 * k) * (7 * l) = (7 * 7) * (k * l) := by ring
    _ = 0 := by rw [h49, zero_mul]

private theorem seven_mul_of_seven_mul_sq_zmod49 :
    ∀ d : ZMod 49, 7 * d ^ 2 = 0 → 7 * d = 0 := by
  decide

private theorem eq_zero_of_sq_zmod7 : ∀ x : ZMod 7, x ^ 2 = 0 → x = 0 := by
  decide

/-- Local obstruction for `η`, point system, over a field with a valuation ring reducing mod `4`. -/
theorem no_local_eta_point {L : Type*} [Field L] (O : ValuationSubring L) (ρ : O →+* ZMod 4)
    {U V W D : L} (hD : D ≠ 0)
    (h1 : etaForm1 U V W = -98 * D ^ 2) (h2 : etaForm2 U V W = 56 * D ^ 2) : False := by
  refine no_local_of_mod_pow O ρ 2 (by decide) hD
    (fun a b c d ↦ etaForm1 a b c = -98 * d ^ 2 ∧ etaForm2 a b c = 56 * d ^ 2)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext (by
        simp only [etaForm1]; push_cast
        change -(U * t) ^ 2 + 2 * (U * t) * (V * t) + 4 * (V * t) * (W * t) + 2 * (W * t) ^ 2 =
          -98 * (D * t) ^ 2
        simp only [etaForm1] at h1; linear_combination t ^ 2 * h1),
      Subtype.ext (by
        simp only [etaForm2]; push_cast
        change -2 * (U * t) * (V * t) - 2 * (U * t) * (W * t) - (V * t) ^ 2 -
          4 * (V * t) * (W * t) - 2 * (W * t) ^ 2 = 56 * (D * t) ^ 2
        simp only [etaForm2] at h2; linear_combination t ^ 2 * h2)⟩) ?_
  rintro a b c d ⟨e1, e2⟩
  have m1 := congrArg ρ e1
  have m2 := congrArg ρ e2
  simp only [etaForm1, etaForm2, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at m1 m2
  exact eta_point_mod_four _ _ _ _ m1 m2

/-- Local obstruction for `η`, one system, over a field with a valuation ring reducing mod `4`. -/
theorem no_local_eta_one {L : Type*} [Field L] (O : ValuationSubring L) (ρ : O →+* ZMod 4)
    {U V W D : L} (hD : D ≠ 0)
    (h1 : etaForm1 U V W = 0) (h2 : etaForm2 U V W = 0) (h0 : etaForm0 U V W = D ^ 2) : False := by
  refine no_local_of_mod_pow O ρ 2 (by decide) hD
    (fun a b c d ↦ etaForm1 a b c = 0 ∧ etaForm2 a b c = 0 ∧ etaForm0 a b c = d ^ 2)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext (by
        simp only [etaForm1]; push_cast
        change -(U * t) ^ 2 + 2 * (U * t) * (V * t) + 4 * (V * t) * (W * t) + 2 * (W * t) ^ 2 = 0
        simp only [etaForm1] at h1; linear_combination t ^ 2 * h1),
      Subtype.ext (by
        simp only [etaForm2]; push_cast
        change -2 * (U * t) * (V * t) - 2 * (U * t) * (W * t) - (V * t) ^ 2 -
          4 * (V * t) * (W * t) - 2 * (W * t) ^ 2 = 0
        simp only [etaForm2] at h2; linear_combination t ^ 2 * h2),
      Subtype.ext (by
        simp only [etaForm0]; push_cast
        change (U * t) ^ 2 + 4 * (U * t) * (W * t) + 2 * (V * t) ^ 2 +
          4 * (V * t) * (W * t) + 4 * (W * t) ^ 2 = (D * t) ^ 2
        simp only [etaForm0] at h0; linear_combination t ^ 2 * h0)⟩) ?_
  rintro a b c d ⟨e1, e2, e0⟩
  have m1 := congrArg ρ e1
  have m2 := congrArg ρ e2
  have m0 := congrArg ρ e0
  simp only [etaForm0, etaForm1, etaForm2, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat, map_zero] at m0 m1 m2
  exact eta_one_mod_four _ _ _ _ m1 m2 m0

/-- Local obstruction for `κ`, point system, over a field with a valuation ring reducing mod `4`. -/
theorem no_local_kappa_point {L : Type*} [Field L] (O : ValuationSubring L) (ρ : O →+* ZMod 4)
    {U V W D : L} (hD : D ≠ 0)
    (h1 : kappaForm1 U V W = -98 * D ^ 2) (h2 : kappaForm2 U V W = 56 * D ^ 2) : False := by
  refine no_local_of_mod_pow O ρ 2 (by decide) hD
    (fun a b c d ↦ kappaForm1 a b c = -98 * d ^ 2 ∧ kappaForm2 a b c = 56 * d ^ 2)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext (by
        simp only [kappaForm1]; push_cast
        change -3 * (U * t) ^ 2 + 14 * (U * t) * (V * t) + 4 * (U * t) * (W * t) +
          2 * (V * t) ^ 2 + 20 * (V * t) * (W * t) + 6 * (W * t) ^ 2 = -98 * (D * t) ^ 2
        simp only [kappaForm1] at h1; linear_combination t ^ 2 * h1),
      Subtype.ext (by
        simp only [kappaForm2]; push_cast
        change -(U * t) ^ 2 - 10 * (U * t) * (V * t) - 6 * (U * t) * (W * t) -
          3 * (V * t) ^ 2 - 8 * (V * t) * (W * t) + 2 * (W * t) ^ 2 = 56 * (D * t) ^ 2
        simp only [kappaForm2] at h2; linear_combination t ^ 2 * h2)⟩) ?_
  rintro a b c d ⟨e1, e2⟩
  have m1 := congrArg ρ e1
  have m2 := congrArg ρ e2
  simp only [kappaForm1, kappaForm2, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat] at m1 m2
  exact kappa_point_mod_four _ _ _ _ m1 m2

/-- Local obstruction for `κ`, one system, over a field with a valuation ring reducing mod `4`. -/
theorem no_local_kappa_one {L : Type*} [Field L] (O : ValuationSubring L) (ρ : O →+* ZMod 4)
    {U V W D : L} (hD : D ≠ 0)
    (h1 : kappaForm1 U V W = 0) (h2 : kappaForm2 U V W = 0)
    (h0 : kappaForm0 U V W = D ^ 2) : False := by
  refine no_local_of_mod_pow O ρ 2 (by decide) hD
    (fun a b c d ↦ kappaForm1 a b c = 0 ∧ kappaForm2 a b c = 0 ∧ kappaForm0 a b c = d ^ 2)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext (by
        simp only [kappaForm1]; push_cast
        change -3 * (U * t) ^ 2 + 14 * (U * t) * (V * t) + 4 * (U * t) * (W * t) +
          2 * (V * t) ^ 2 + 20 * (V * t) * (W * t) + 6 * (W * t) ^ 2 = 0
        simp only [kappaForm1] at h1; linear_combination t ^ 2 * h1),
      Subtype.ext (by
        simp only [kappaForm2]; push_cast
        change -(U * t) ^ 2 - 10 * (U * t) * (V * t) - 6 * (U * t) * (W * t) -
          3 * (V * t) ^ 2 - 8 * (V * t) * (W * t) + 2 * (W * t) ^ 2 = 0
        simp only [kappaForm2] at h2; linear_combination t ^ 2 * h2),
      Subtype.ext (by
        simp only [kappaForm0]; push_cast
        change 7 * (U * t) ^ 2 + 4 * (U * t) * (V * t) + 20 * (U * t) * (W * t) +
          10 * (V * t) ^ 2 + 12 * (V * t) * (W * t) + 8 * (W * t) ^ 2 = (D * t) ^ 2
        simp only [kappaForm0] at h0; linear_combination t ^ 2 * h0)⟩) ?_
  rintro a b c d ⟨e1, e2, e0⟩
  have m1 := congrArg ρ e1
  have m2 := congrArg ρ e2
  have m0 := congrArg ρ e0
  simp only [kappaForm0, kappaForm1, kappaForm2, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat, map_zero] at m0 m1 m2
  exact kappa_one_mod_four _ _ _ _ m1 m2 m0

/-- Local obstruction for `ηκ`, one system, over a field with a valuation ring reducing mod `49`
(already fails modulo `7`). -/
theorem no_local_etaKappa_one_mod_seven {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 49) {U V W D : L} (hD : D ≠ 0)
    (h1 : etaKappaForm1 U V W = 0) (h2 : etaKappaForm2 U V W = 0)
    (h0 : etaKappaForm0 U V W = D ^ 2) : False := by
  let ρ7 : O →+* ZMod 7 := zmod49To7.comp ρ
  refine no_local_of_mod_pow O ρ7 1 (by decide) hD
    (fun a b c d ↦ etaKappaForm1 a b c = 0 ∧ etaKappaForm2 a b c = 0 ∧ etaKappaForm0 a b c = d ^ 2)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext (by
        simp only [etaKappaForm1]; push_cast
        change -10 * (U * t) ^ 2 + 10 * (U * t) * (V * t) - 16 * (U * t) * (W * t) -
          8 * (V * t) ^ 2 + 8 * (V * t) * (W * t) - 2 * (W * t) ^ 2 = 0
        simp only [etaKappaForm1] at h1; linear_combination t ^ 2 * h1),
      Subtype.ext (by
        simp only [etaKappaForm2]; push_cast
        change 4 * (U * t) ^ 2 - 4 * (U * t) * (V * t) + 2 * (U * t) * (W * t) + (V * t) ^ 2 -
          12 * (V * t) * (W * t) - 8 * (W * t) ^ 2 = 0
        simp only [etaKappaForm2] at h2; linear_combination t ^ 2 * h2),
      Subtype.ext (by
        simp only [etaKappaForm0]; push_cast
        change 5 * (U * t) ^ 2 - 16 * (U * t) * (V * t) + 8 * (U * t) * (W * t) +
          4 * (V * t) ^ 2 - 4 * (V * t) * (W * t) + 12 * (W * t) ^ 2 = (D * t) ^ 2
        simp only [etaKappaForm0] at h0; linear_combination t ^ 2 * h0)⟩) ?_
  rintro a b c d ⟨e1, e2, e0⟩
  have m1 := congrArg ρ7 e1
  have m2 := congrArg ρ7 e2
  have m0 := congrArg ρ7 e0
  simp only [etaKappaForm0, etaKappaForm1, etaKappaForm2, map_add, map_sub, map_mul, map_pow,
    map_neg, map_ofNat, map_zero] at m0 m1 m2
  obtain ⟨ha, hb, hc⟩ := etaKappa_point_mod_seven _ _ _ m1 m2
  rw [ha, hb, hc] at m0
  have hd2 : ρ7 d ^ 2 = 0 := by linear_combination -m0
  have hd := eq_zero_of_sq_zmod7 _ hd2
  simp [ha, hb, hc, hd]

/-- Local obstruction for `ηκ`, unified for both the point system (`r₁ = −98, r₂ = 56`) and the
`2`-torsion branch (`r₁ = 98x − 3626, r₂ = −56x − 1316` with `7 ∣ x`), over any field with a
valuation ring reducing modulo `49`. -/
theorem no_local_etaKappa_of_mod_49 {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 49) {r₁ r₂ : O} (hr₁ : zmod49To7 (ρ r₁) = 0) (hr₂ : ρ r₂ = 7)
    {U V W D : L} (hD : D ≠ 0)
    (h1 : etaKappaForm1 U V W = (r₁ : L) * D ^ 2)
    (h2 : etaKappaForm2 U V W = (r₂ : L) * D ^ 2) : False := by
  refine no_local_of_mod_pow O ρ 7 (by decide) hD
    (fun a b c d ↦ etaKappaForm1 a b c = r₁ * d ^ 2 ∧ etaKappaForm2 a b c = r₂ * d ^ 2)
    (fun t ha hb hc hd ↦ ⟨Subtype.ext (by
        simp only [etaKappaForm1]; push_cast
        change -10 * (U * t) ^ 2 + 10 * (U * t) * (V * t) - 16 * (U * t) * (W * t) -
          8 * (V * t) ^ 2 + 8 * (V * t) * (W * t) - 2 * (W * t) ^ 2 = (r₁ : L) * (D * t) ^ 2
        simp only [etaKappaForm1] at h1; linear_combination t ^ 2 * h1),
      Subtype.ext (by
        simp only [etaKappaForm2]; push_cast
        change 4 * (U * t) ^ 2 - 4 * (U * t) * (V * t) + 2 * (U * t) * (W * t) + (V * t) ^ 2 -
          12 * (V * t) * (W * t) - 8 * (W * t) ^ 2 = (r₂ : L) * (D * t) ^ 2
        simp only [etaKappaForm2] at h2; linear_combination t ^ 2 * h2)⟩) ?_
  rintro a b c d ⟨e1, e2⟩
  have m1 := congrArg (zmod49To7.comp ρ) e1
  have m2 := congrArg (zmod49To7.comp ρ) e2
  have hr₂7 : zmod49To7 (ρ r₂) = 0 := by rw [hr₂]; decide
  simp only [etaKappaForm1, etaKappaForm2, RingHom.comp_apply, map_add, map_sub, map_mul, map_pow,
    map_neg, map_ofNat, hr₁, hr₂7, zero_mul] at m1 m2
  obtain ⟨ha7, hb7, hc7⟩ := etaKappa_point_mod_seven _ _ _ m1 m2
  have ha := seven_mul_eq_zero_of_zmod49To7 _ ha7
  have hb := seven_mul_eq_zero_of_zmod49To7 _ hb7
  have hc := seven_mul_eq_zero_of_zmod49To7 _ hc7
  have e2' := congrArg ρ e2
  simp only [etaKappaForm2, map_add, map_sub, map_mul, map_pow, map_ofNat, hr₂] at e2'
  have hzero : 4 * ρ a ^ 2 - 4 * ρ a * ρ b + 2 * ρ a * ρ c + ρ b ^ 2 -
      12 * ρ b * ρ c - 8 * ρ c ^ 2 = 0 := by
    have hmul := mul_eq_zero_of_seven_mul_zmod49
    simp only [sq, mul_assoc, hmul _ _ ha ha, hmul _ _ ha hb, hmul _ _ ha hc, hmul _ _ hb hb,
      hmul _ _ hb hc, hmul _ _ hc hc]
    ring
  rw [hzero] at e2'
  exact ⟨ha, hb, hc, seven_mul_of_seven_mul_sq_zmod49 _ e2'.symm⟩

end LocalObstruction

/-! ### Base change of `W7` to an extension field `L/ℚ` -/

section BaseChange

variable (L : Type*) [Field L] [Algebra ℚ L]

set_option quotPrecheck false in
local notation "𝐀" => (W7.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (W7.baseChange L).toAffine.f

/-- `β = q(T)` in `(W7⁄L).A`. -/
noncomputable def betaL : 𝐀 :=
  algebraMap L 𝐀 (algebraMap ℚ L (1 / 11858)) * (-2 * 𝐓 ^ 2 - 7 * 𝐓 + 18816)

theorem mapA_root_W7 : W7.toAffine.mapA L (AdjoinRoot.root W7.toAffine.f) = 𝐓 := by
  rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]

theorem mapA_algebraMap_W7 (q : ℚ) :
    W7.toAffine.mapA L (algebraMap ℚ W7.toAffine.A q) = algebraMap L 𝐀 (algebraMap ℚ L q) := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, mapA_mk, Polynomial.map_C, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

theorem mapA_betaA : W7.toAffine.mapA L betaA = betaL L := by
  unfold betaA cA betaL
  simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat, mapA_algebraMap_W7,
    mapA_root_W7]

theorem betaL_eq : betaL L ^ 3 - 2 * betaL L ^ 2 + 2 = 0 := by
  have h := congrArg (W7.toAffine.mapA L) betaA_eq
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, mapA_betaA] using h

theorem T_eq_betaL : 𝐓 = 98 * betaL L - 56 * betaL L ^ 2 := by
  have h := congrArg (W7.toAffine.mapA L) T_eq_betaA
  simpa only [map_sub, map_mul, map_pow, map_ofNat, mapA_root_W7, mapA_betaA] using h

theorem T_sq_eq_betaL : 𝐓 ^ 2 = 9408 - 6272 * betaL L + 196 * betaL L ^ 2 := by
  rw [T_eq_betaL]
  linear_combination (3136 * betaL L - 4704) * betaL_eq L

/-- Every element of `(W7⁄L).A` has coordinates `U + Vβ + Wβ²` over `L`. -/
theorem exists_coords_W7_baseChange (s : 𝐀) : ∃ U V W : L,
    s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * betaL L + algebraMap L 𝐀 W * betaL L ^ 2 := by
  have hmonic := (W7.baseChange L).toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk (W7.baseChange L).toAffine.f (p %ₘ (W7.baseChange L).toAffine.f) =
      AdjoinRoot.mk (W7.baseChange L).toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic (AdjoinRoot.mk (W7.baseChange L).toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ (W7.baseChange L).toAffine.f).degree ≤ 2 := by
    have h1 : (W7.baseChange L).toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f (W7.baseChange L).toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ (W7.baseChange L).toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L,
      p %ₘ (W7.baseChange L).toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨c0 + 9408 * c2, 98 * c1 - 6272 * c2, -56 * c1 + 196 * c2, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  rw [T_sq_eq_betaL, T_eq_betaL]
  ring

private theorem T_coords_eq_zero_baseChange (a0 a1 a2 : L)
    (h : algebraMap L 𝐀 a0 + algebraMap L 𝐀 a1 * 𝐓 + algebraMap L 𝐀 a2 * 𝐓 ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  have hpoly : AdjoinRoot.mk (W7.baseChange L).toAffine.f
      (C a2 * X ^ 2 + C a1 * X + C a0) = 0 := by
    rw [← h]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have h0 := congrArg (fun q : L[X] ↦ q.coeff 0) hz
  have h1 := congrArg (fun q : L[X] ↦ q.coeff 1) hz
  have h2 := congrArg (fun q : L[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- `1`, `β`, `β²` are linearly independent over `L` in `(W7⁄L).A`. -/
theorem coords_eq_zero_W7_baseChange (c0 c1 c2 : L)
    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * betaL L +
      algebraMap L 𝐀 c2 * betaL L ^ 2 = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  have hb1 : (332024 : 𝐀) * betaL L = 526848 - 196 * 𝐓 - 56 * 𝐓 ^ 2 := by
    linear_combination 196 * T_eq_betaL L + 56 * T_sq_eq_betaL L
  have hb2 : (332024 : 𝐀) * betaL L ^ 2 = 921984 - 6272 * 𝐓 - 98 * 𝐓 ^ 2 := by
    linear_combination 6272 * T_eq_betaL L + 98 * T_sq_eq_betaL L
  have hT : algebraMap L 𝐀 (332024 * c0 + 526848 * c1 + 921984 * c2) +
      algebraMap L 𝐀 (-196 * c1 - 6272 * c2) * 𝐓 +
      algebraMap L 𝐀 (-56 * c1 - 98 * c2) * 𝐓 ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
    linear_combination 332024 * h - algebraMap L 𝐀 c1 * hb1 - algebraMap L 𝐀 c2 * hb2
  obtain ⟨h0, h1, h2⟩ := T_coords_eq_zero_baseChange L _ _ _ hT
  have hc2 : c2 = 0 := by
    have hmul : (332024 : L) * c2 = 0 := by linear_combination 196 * h2 - 56 * h1
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hc1 : c1 = 0 := by
    rw [hc2] at h2
    have hmul : (56 : L) * c1 = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hc0 : c0 = 0 := by
    rw [hc1, hc2] at h0
    have hmul : (332024 : L) * c0 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact ⟨hc0, hc1, hc2⟩

/-! ### Expansion of `c · s²` in the basis `1, β, β²` -/

theorem eta_mul_sq_coords_baseChange (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * betaL L + algebraMap L 𝐀 W * betaL L ^ 2) :
    (1 - betaL L) * s ^ 2 =
      algebraMap L 𝐀 (etaForm0 U V W) + algebraMap L 𝐀 (etaForm1 U V W) * betaL L +
      algebraMap L 𝐀 (etaForm2 U V W) * betaL L ^ 2 := by
  rw [hs]
  simp only [etaForm0, etaForm1, etaForm2, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  linear_combination ((-2 * u * w - v ^ 2 - 2 * v * w - 2 * w ^ 2) +
    (-2 * v * w - w ^ 2) * betaL L + (-w ^ 2) * betaL L ^ 2) * betaL_eq L

theorem kappa_mul_sq_coords_baseChange (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * betaL L + algebraMap L 𝐀 W * betaL L ^ 2) :
    (7 - 3 * betaL L - betaL L ^ 2) * s ^ 2 =
      algebraMap L 𝐀 (kappaForm0 U V W) + algebraMap L 𝐀 (kappaForm1 U V W) * betaL L +
      algebraMap L 𝐀 (kappaForm2 U V W) * betaL L ^ 2 := by
  rw [hs]
  simp only [kappaForm0, kappaForm1, kappaForm2, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  linear_combination ((-2 * u * v - 10 * u * w - 5 * v ^ 2 - 6 * v * w - 4 * w ^ 2) +
    (-2 * u * w - v ^ 2 - 10 * v * w - 3 * w ^ 2) * betaL L +
    (-2 * v * w - 5 * w ^ 2) * betaL L ^ 2 + (-w ^ 2) * betaL L ^ 3) * betaL_eq L

theorem etaKappa_mul_sq_coords_baseChange (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * betaL L + algebraMap L 𝐀 W * betaL L ^ 2) :
    (5 - 10 * betaL L + 4 * betaL L ^ 2) * s ^ 2 =
      algebraMap L 𝐀 (etaKappaForm0 U V W) + algebraMap L 𝐀 (etaKappaForm1 U V W) * betaL L +
      algebraMap L 𝐀 (etaKappaForm2 U V W) * betaL L ^ 2 := by
  rw [hs]
  simp only [etaKappaForm0, etaKappaForm1, etaKappaForm2, map_add, map_sub, map_mul, map_pow,
    map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  linear_combination ((8 * u * v - 4 * u * w - 2 * v ^ 2 + 2 * v * w - 6 * w ^ 2) +
    (8 * u * w + 4 * v ^ 2 - 4 * v * w + w ^ 2) * betaL L +
    (8 * v * w - 2 * w ^ 2) * betaL L ^ 2 + (4 * w ^ 2) * betaL L ^ 3) * betaL_eq L

theorem eval_f_W7_baseChange (x : L) :
    (W7.baseChange L).toAffine.f.eval x = x ^ 3 + 28 * x ^ 2 - 7840 * x + 433552 := by
  rw [eval_f]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
    map_neg, map_ofNat]
  ring

/-! ### Local exclusions modulo 4 (`η` and `κ`) -/

section ModFour

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 4)

include ρ

/-- Over a field with a valuation ring reducing mod `4`, `f` has no root. -/
theorem eval_f_W7_baseChange_ne_zero (x : L) :
    (W7.baseChange L).toAffine.f.eval x ≠ 0 := by
  have : CharZero L := algebraRat.charZero L
  rw [eval_f_W7_baseChange]
  intro hx
  exact S52.cubic44_ne_zero_of_valuationSubring O ρ two_ne_zero (qPoly x) (qPoly_spec hx).1

theorem eta_mul_sq_ne_point_baseChange (s : 𝐀) (x : L) :
    (1 - betaL L) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_W7_baseChange L s
  have hk := eta_mul_sq_coords_baseChange L U V W s hs
  rw [h, T_eq_betaL] at hk
  have hz : algebraMap L 𝐀 (etaForm0 U V W - x) +
      algebraMap L 𝐀 (etaForm1 U V W + 98) * betaL L +
      algebraMap L 𝐀 (etaForm2 U V W - 56) * betaL L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_ofNat]
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_W7_baseChange L _ _ _ hz
  exact no_local_eta_point O ρ one_ne_zero (by linear_combination h1) (by linear_combination h2)

theorem eta_mul_sq_ne_one_baseChange (s : 𝐀) : (1 - betaL L) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_W7_baseChange L s
  have hk := eta_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (etaForm0 U V W - 1) +
      algebraMap L 𝐀 (etaForm1 U V W) * betaL L +
      algebraMap L 𝐀 (etaForm2 U V W) * betaL L ^ 2 = 0 := by
    simp only [map_sub, map_one]
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_W7_baseChange L _ _ _ hz
  exact no_local_eta_one O ρ one_ne_zero h1 h2 (by linear_combination h0)

theorem kappa_mul_sq_ne_point_baseChange (s : 𝐀) (x : L) :
    (7 - 3 * betaL L - betaL L ^ 2) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_W7_baseChange L s
  have hk := kappa_mul_sq_coords_baseChange L U V W s hs
  rw [h, T_eq_betaL] at hk
  have hz : algebraMap L 𝐀 (kappaForm0 U V W - x) +
      algebraMap L 𝐀 (kappaForm1 U V W + 98) * betaL L +
      algebraMap L 𝐀 (kappaForm2 U V W - 56) * betaL L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_ofNat]
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_W7_baseChange L _ _ _ hz
  exact no_local_kappa_point O ρ one_ne_zero (by linear_combination h1) (by linear_combination h2)

theorem kappa_mul_sq_ne_one_baseChange (s : 𝐀) :
    (7 - 3 * betaL L - betaL L ^ 2) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_W7_baseChange L s
  have hk := kappa_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (kappaForm0 U V W - 1) +
      algebraMap L 𝐀 (kappaForm1 U V W) * betaL L +
      algebraMap L 𝐀 (kappaForm2 U V W) * betaL L ^ 2 = 0 := by
    simp only [map_sub, map_one]
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_W7_baseChange L _ _ _ hz
  exact no_local_kappa_one O ρ one_ne_zero h1 h2 (by linear_combination h0)

open scoped Classical in
private theorem notMem_localCondition_of_ne_one_and_point {u : W7.toAffine.Aˣ} {cL : 𝐀}
    (hcL : W7.toAffine.mapA L (u : W7.toAffine.A) = cL)
    (hne1 : ∀ s : 𝐀, cL * s ^ 2 ≠ 1)
    (hneP : ∀ (s : 𝐀) (x : L), cL * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓) :
    (u : W7.toAffine.M) ∉ W7.toAffine.localCondition L := by
  rw [mem_localCondition_iff, localRes_mk]
  set uL : 𝐀ˣ := Units.map (W7.toAffine.mapA L).toMonoidHom u with huL
  have hval : (uL : 𝐀) = cL := hcL
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (W7.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (W7.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt] at hP'
    have h1 : ((uL : 𝐀ˣ) : (W7.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have key : (uL : 𝐀) * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [mul_pow, hz]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    rw [hval] at key
    exact hne1 _ key
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f_W7_baseChange_ne_zero O ρ x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : uL =
        (isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_W7_baseChange_ne_zero O ρ x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_W7_baseChange_ne_zero O ρ x)).unit)⁻¹ *
            uL := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
    refine hneP ((z⁻¹ : 𝐀ˣ) : 𝐀) x ?_
    rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]

open scoped Classical in
/-- **`[η]` fails the local condition at `L`**, whenever `L` has a valuation ring reducing mod `4`.
-/
theorem notMem_localCondition_of_eq_eta {u : W7.toAffine.Aˣ}
    (hu : (u : W7.toAffine.A) = 1 - betaA) :
    (u : W7.toAffine.M) ∉ W7.toAffine.localCondition L := by
  refine notMem_localCondition_of_ne_one_and_point O ρ (cL := 1 - betaL L) ?_
    (eta_mul_sq_ne_one_baseChange O ρ) (eta_mul_sq_ne_point_baseChange O ρ)
  rw [hu, map_sub, map_one, mapA_betaA]

open scoped Classical in
/-- **`[κ]` fails the local condition at `L`**, whenever `L` has a valuation ring reducing mod `4`.
-/
theorem notMem_localCondition_of_eq_kappa {u : W7.toAffine.Aˣ}
    (hu : (u : W7.toAffine.A) = 7 - 3 * betaA - betaA ^ 2) :
    (u : W7.toAffine.M) ∉ W7.toAffine.localCondition L := by
  refine notMem_localCondition_of_ne_one_and_point O ρ (cL := 7 - 3 * betaL L - betaL L ^ 2) ?_
    (kappa_mul_sq_ne_one_baseChange O ρ) (kappa_mul_sq_ne_point_baseChange O ρ)
  rw [hu, map_sub, map_sub, map_mul, map_pow, map_ofNat, map_ofNat, mapA_betaA]

end ModFour

/-! ### Local exclusion modulo 49 (`ηκ`, including the 2-torsion branch) -/

section ModFortyNine

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 49)

include ρ

/-- Every root of `f` in `L` is integral in `O` and vanishes modulo `7`. -/
theorem root_f_W7_mem_and_mod_seven {x : L}
    (hx : (W7.baseChange L).toAffine.f.eval x = 0) :
    ∃ xO : O, (xO : L) = x ∧ zmod49To7 (ρ xO) = 0 := by
  rw [eval_f_W7_baseChange] at hx
  let ρ7 : O →+* ZMod 7 := zmod49To7.comp ρ
  have hxO : x ∈ O := by
    rcases O.mem_or_inv_mem x with h | h
    · exact h
    · exfalso
      have hx0 : x ≠ 0 := by
        rintro rfl
        have h433 : (433552 : L) = 0 := by linear_combination hx
        have : CharZero L := algebraRat.charZero L
        norm_num at h433
      let g : O := ⟨x⁻¹, h⟩
      have eg : 1 + 28 * g - 7840 * g ^ 2 + 433552 * g ^ 3 = 0 := by
        apply Subtype.ext
        push_cast
        change 1 + 28 * x⁻¹ - 7840 * x⁻¹ ^ 2 + 433552 * x⁻¹ ^ 3 = 0
        field_simp
        linear_combination hx
      have E := congrArg ρ7 eg
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] at E
      have h1 : (1 : ZMod 7) = 0 := by
        rw [show (28 : ZMod 7) = 0 by decide, show (7840 : ZMod 7) = 0 by decide,
          show (433552 : ZMod 7) = 0 by decide] at E
        simp at E
      exact absurd h1 (by decide)
  let xO : O := ⟨x, hxO⟩
  have ex : xO ^ 3 + 28 * xO ^ 2 - 7840 * xO + 433552 = 0 := Subtype.ext (by push_cast; exact hx)
  have E := congrArg ρ7 ex
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at E
  rw [show (28 : ZMod 7) = 0 by decide, show (7840 : ZMod 7) = 0 by decide,
    show (433552 : ZMod 7) = 0 by decide] at E
  simp at E
  exact ⟨xO, rfl, E⟩

theorem etaKappa_mul_sq_ne_one_baseChange (s : 𝐀) :
    (5 - 10 * betaL L + 4 * betaL L ^ 2) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_W7_baseChange L s
  have hk := etaKappa_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (etaKappaForm0 U V W - 1) +
      algebraMap L 𝐀 (etaKappaForm1 U V W) * betaL L +
      algebraMap L 𝐀 (etaKappaForm2 U V W) * betaL L ^ 2 = 0 := by
    simp only [map_sub, map_one]
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_W7_baseChange L _ _ _ hz
  exact no_local_etaKappa_one_mod_seven O ρ one_ne_zero h1 h2 (by linear_combination h0)

theorem etaKappa_mul_sq_ne_point_baseChange (s : 𝐀) (x : L) :
    (5 - 10 * betaL L + 4 * betaL L ^ 2) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_W7_baseChange L s
  have hk := etaKappa_mul_sq_coords_baseChange L U V W s hs
  rw [h, T_eq_betaL] at hk
  have hz : algebraMap L 𝐀 (etaKappaForm0 U V W - x) +
      algebraMap L 𝐀 (etaKappaForm1 U V W + 98) * betaL L +
      algebraMap L 𝐀 (etaKappaForm2 U V W - 56) * betaL L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_ofNat]
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_W7_baseChange L _ _ _ hz
  refine no_local_etaKappa_of_mod_49 O ρ (r₁ := -98) (r₂ := 56) (U := U) (V := V) (W := W)
    ?_ ?_ one_ne_zero ?_ ?_
  · simp only [map_neg, map_ofNat]; decide
  · simp only [map_ofNat]; decide
  · change etaKappaForm1 U V W = (-98 : L) * 1 ^ 2; linear_combination h1
  · change etaKappaForm2 U V W = (56 : L) * 1 ^ 2; linear_combination h2

theorem etaKappa_mul_sq_ne_torsion_baseChange (s : 𝐀) {x : L}
    (hx : (W7.baseChange L).toAffine.f.eval x = 0) :
    (5 - 10 * betaL L + 4 * betaL L ^ 2) * s ^ 2 ≠
      algebraMap L 𝐀 x - 𝐓 +
        AdjoinRoot.mk (W7.baseChange L).toAffine.f ((W7.baseChange L).toAffine.fCofactor x) := by
  intro h
  obtain ⟨xO, hxO, hx7⟩ := root_f_W7_mem_and_mod_seven O ρ hx
  obtain ⟨U, V, W, hs⟩ := exists_coords_W7_baseChange L s
  have hk := etaKappa_mul_sq_coords_baseChange L U V W s hs
  have ha₂ : (W7.baseChange L).toAffine.a₂ = 28 := by simp [WeierstrassCurve.baseChange, W7]
  have ha₄ : (W7.baseChange L).toAffine.a₄ = -7840 := by simp [WeierstrassCurve.baseChange, W7]
  have hcof : algebraMap L 𝐀 x - 𝐓 +
      AdjoinRoot.mk (W7.baseChange L).toAffine.f ((W7.baseChange L).toAffine.fCofactor x) =
      algebraMap L 𝐀 (x ^ 2 + 29 * x + 1568) + algebraMap L 𝐀 (98 * x - 3626) * betaL L +
      algebraMap L 𝐀 (-56 * x - 1316) * betaL L ^ 2 := by
    rw [fCofactor, ha₂, ha₄]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
    rw [T_sq_eq_betaL, T_eq_betaL]
    ring
  rw [h, hcof] at hk
  have hz : algebraMap L 𝐀 (etaKappaForm0 U V W - (x ^ 2 + 29 * x + 1568)) +
      algebraMap L 𝐀 (etaKappaForm1 U V W - (98 * x - 3626)) * betaL L +
      algebraMap L 𝐀 (etaKappaForm2 U V W - (-56 * x - 1316)) * betaL L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_W7_baseChange L _ _ _ hz
  have h7x : 7 * ρ xO = 0 := seven_mul_eq_zero_of_zmod49To7 _ hx7
  refine no_local_etaKappa_of_mod_49 O ρ (r₁ := 98 * xO - 3626) (r₂ := -56 * xO - 1316)
    (U := U) (V := V) (W := W) ?_ ?_ one_ne_zero ?_ ?_
  · simp only [map_sub, map_mul, map_ofNat, hx7, mul_zero]; decide
  · simp only [map_sub, map_mul, map_neg, map_ofNat]
    have h56 : (-56 : ZMod 49) * ρ xO = 0 := by
      calc (-56 : ZMod 49) * ρ xO = (-8) * (7 * ρ xO) := by ring
        _ = 0 := by rw [h7x, mul_zero]
    rw [h56]
    decide
  · change etaKappaForm1 U V W = (98 * (xO : L) - 3626) * 1 ^ 2
    rw [hxO]; linear_combination h1
  · change etaKappaForm2 U V W = (-56 * (xO : L) - 1316) * 1 ^ 2
    rw [hxO]; linear_combination h2

open scoped Classical in
/-- **`[ηκ]` fails the local condition at `L`**, whenever `L` has a valuation ring reducing
modulo `49`. -/
theorem notMem_localCondition_of_eq_etaKappa {u : W7.toAffine.Aˣ}
    (hu : (u : W7.toAffine.A) = 5 - 10 * betaA + 4 * betaA ^ 2) :
    (u : W7.toAffine.M) ∉ W7.toAffine.localCondition L := by
  rw [mem_localCondition_iff, localRes_mk]
  set uL : 𝐀ˣ := Units.map (W7.toAffine.mapA L).toMonoidHom u with huL
  have hval : (uL : 𝐀) = 5 - 10 * betaL L + 4 * betaL L ^ 2 := by
    simp only [uL, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, hu, map_add,
      map_sub, map_mul, map_pow, map_ofNat, mapA_betaA]
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (W7.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (W7.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt] at hP'
    have h1 : ((uL : 𝐀ˣ) : (W7.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have key : (uL : 𝐀) * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [mul_pow, hz]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    rw [hval] at key
    exact etaKappa_mul_sq_ne_one_baseChange O ρ _ key
  · rw [hPt, μ₀_some] at hP'
    by_cases hx : (W7.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hx] at hP'
      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
      have hu' : uL = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit * z ^ 2 := by
        have hz' : z ^ 2 =
            ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit)⁻¹ * uL := hz
        rw [hz', mul_inv_cancel_left]
      have hv := congrArg Units.val hu'
      rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_add, map_sub,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
      refine etaKappa_mul_sq_ne_torsion_baseChange O ρ ((z⁻¹ : 𝐀ˣ) : 𝐀) hx ?_
      rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]
    · rw [μX_of_eval_f_ne_zero hx] at hP'
      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
      have hu' : uL = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit * z ^ 2 := by
        have hz' : z ^ 2 = ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit)⁻¹ * uL := hz
        rw [hz', mul_inv_cancel_left]
      have hv := congrArg Units.val hu'
      rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
      refine etaKappa_mul_sq_ne_point_baseChange O ρ ((z⁻¹ : 𝐀ˣ) : 𝐀) x ?_
      rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]

end ModFortyNine

end BaseChange

/-! ### Completions at `2` and `7`, and exclusion from `Sel₂(W7/ℚ)` -/

/-- The place `2` of `ℚ`. -/
noncomputable def placeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

private theorem prime_seven : Nat.Prime 7 := by norm_num

/-- The place `7` of `ℚ`. -/
noncomputable def placeSeven : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨7, prime_seven⟩

/-- Reduction modulo `4` on `ℤ₂ = placeTwo.adicCompletionIntegers ℚ`. -/
noncomputable def reductionModFour : placeTwo.adicCompletionIntegers ℚ →+* ZMod 4 :=
  ((ZMod.ringEquivCongr (by norm_num : 2 ^ 2 = 4)).toRingHom.comp
    (PadicInt.toZModPow (p := ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)) 2)).comp
    (RingHomClass.toRingHom (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm)

/-- Reduction modulo `49` on `ℤ₇ = placeSeven.adicCompletionIntegers ℚ`. -/
noncomputable def reductionModFortyNine : placeSeven.adicCompletionIntegers ℚ →+* ZMod 49 :=
  haveI : Fact (Nat.Prime ((⟨7, prime_seven⟩ : Nat.Primes) : ℕ)) := ⟨prime_seven⟩
  ((ZMod.ringEquivCongr (by norm_num : 7 ^ 2 = 49)).toRingHom.comp
    (PadicInt.toZModPow (p := ((⟨7, prime_seven⟩ : Nat.Primes) : ℕ)) 2)).comp
    (RingHomClass.toRingHom (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨7, prime_seven⟩).symm)

open scoped Classical in
/-- **`[η]` is not in `W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc`**, for any auxiliary family `Loc`. -/
theorem notMem_selmerGroup₂_of_eq_eta {u : W7.toAffine.Aˣ}
    (hu : (u : W7.toAffine.A) = 1 - betaA) {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    (u : W7.toAffine.M) ∉ W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc := fun hm ↦
  @notMem_localCondition_of_eq_eta (placeTwo.adicCompletion ℚ) _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo)
    (placeTwo.adicCompletionIntegers ℚ) reductionModFour u hu
    (((W7.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1 placeTwo)

open scoped Classical in
/-- **`[κ]` is not in `W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc`**, for any auxiliary family `Loc`. -/
theorem notMem_selmerGroup₂_of_eq_kappa {u : W7.toAffine.Aˣ}
    (hu : (u : W7.toAffine.A) = 7 - 3 * betaA - betaA ^ 2) {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    (u : W7.toAffine.M) ∉ W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc := fun hm ↦
  @notMem_localCondition_of_eq_kappa (placeTwo.adicCompletion ℚ) _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo)
    (placeTwo.adicCompletionIntegers ℚ) reductionModFour u hu
    (((W7.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1 placeTwo)

open scoped Classical in
/-- **`[ηκ]` is not in `W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc`**, for any auxiliary family `Loc`. -/
theorem notMem_selmerGroup₂_of_eq_etaKappa {u : W7.toAffine.Aˣ}
    (hu : (u : W7.toAffine.A) = 5 - 10 * betaA + 4 * betaA ^ 2) {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    (u : W7.toAffine.M) ∉ W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc := fun hm ↦
  @notMem_localCondition_of_eq_etaKappa (placeSeven.adicCompletion ℚ) _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeSeven)
    (placeSeven.adicCompletionIntegers ℚ) reductionModFortyNine u hu
    (((W7.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1 placeSeven)

end TauTrack.Index11.Descent
