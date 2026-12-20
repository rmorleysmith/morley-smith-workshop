module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Root
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.Fricke.Operator
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Heegner forms and Heegner points on `X₀(N)`

Let `N ≥ 1` and `D > 0`. A **Heegner form** of level `N` and discriminant `−D` is a positive
definite integral form `f = [a, b, c]`, `b² − 4ac = −D`, with `N ∣ a` (`IsHeegner N f`); its root
`τ_f = (−b + √−D)/(2a)` in `ℍ` (TauCeti's `BinaryQuadraticForm.root`) is a **Heegner point** of
`X₀(N)`. The forms are those of TauCeti's `posDef D`, with the `SL₂(ℤ)` action `γ • f = f ∘ γ⁻¹`,
for which `τ_{γ•f} = γτ_f`.

## Main results

* `IsHeegner.smul`: `Γ₀(N)` preserves Heegner forms, and `b mod 2N` is an invariant of the
  `Γ₀(N)`-orbit (`smul_b_modEq`).
* `IsHeegner.dvd_b_sq_add`: `b² ≡ −D (mod 4N)`, so `−D` is a square modulo `4N`.
* `lower`, `root_lower`: for a Heegner form, `[a/N, b, cN]` is again a form of discriminant `−D`,
  with root `Nτ_f`. So **`τ_f` and `Nτ_f` are CM points of the same discriminant**, and
  `ℂ/⟨1, τ_f⟩ → ℂ/⟨1, Nτ_f⟩` is a cyclic `N`-isogeny between curves with CM by the order of
  discriminant `−D` when both forms are primitive.
* `fricke`, `root_fricke`, `fricke_fricke`: the Atkin–Lehner (Fricke) involution
  `[a, b, c] ↦ [Nc, −b, a/N]` on Heegner forms, with `τ ↦ −1/(Nτ)` on roots.

## Classical links

* Heegner points of `X₀(N)` as in Birch (1975) and Gross–Zagier, *Heegner points and derivatives
  of L-series*, Invent. Math. 84 (1986), §II.1, and Gross–Kohnen–Zagier (1987), §I.1: the
  points `(ℂ/𝔞 → ℂ/𝔞𝔫⁻¹)` with `O/𝔫 ≅ ℤ/N` correspond to the forms `[a, b, c]` with `N ∣ a`
  and `b ≡ β (mod 2N)`, `β² ≡ −D (mod 4N)`; `𝔫 = (N, (−β + √−D)/2)`.
* These are the lattice points of the ternary quadratic space of binary forms on the level set
  of the discriminant, read at level `N`; `w_N` is the reflection `b ↦ −b` composed with
  `a ↔ Nc`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.BinaryQuadraticForm CongruenceSubgroup
open scoped MatrixGroups

namespace TauTrack.Heegner

variable {D : ℕ} [NeZero D] (N : ℕ)

/-- `f = [a, b, c]` is a **Heegner form of level `N`**: `N ∣ a`. -/
def IsHeegner (f : posDef D) : Prop := (N : ℤ) ∣ f.val.a

variable {N}

theorem val_smul (γ : SL(2, ℤ)) (f : posDef D) : (γ • f).val = γ • f.val := rfl

/-- **`Γ₀(N)` preserves Heegner forms.** -/
theorem IsHeegner.smul {f : posDef D} (hf : IsHeegner N f) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) : IsHeegner N (γ • f) := by
  have hr := mem_Gamma0_iff_dvd.mp hγ
  unfold IsHeegner at hf ⊢
  rw [val_smul, smul_a]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right hr _) _)) (dvd_mul_of_dvd_right (dvd_pow hr two_ne_zero) _)

/-- **`b mod 2N` is a `Γ₀(N)`-invariant** of Heegner forms. -/
theorem smul_b_modEq {f : posDef D} (hf : IsHeegner N f) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ • f).val.b ≡ f.val.b [ZMOD 2 * N] := by
  obtain ⟨r, hr⟩ := mem_Gamma0_iff_dvd.mp hγ
  obtain ⟨a, ha⟩ : (N : ℤ) ∣ f.val.a := hf
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.det_coe
    rwa [Matrix.det_fin_two] at h
  rw [val_smul, smul_b, Int.modEq_iff_dvd]
  refine ⟨-(f.val.b * γ 0 1 * r - a * γ 0 1 * γ 1 1 - f.val.c * γ 0 0 * r), ?_⟩
  rw [ha, hr]
  rw [hr] at hdet
  linear_combination (-f.val.b) * hdet

/-- **`b² ≡ −D (mod 4N)`**: `−D` is a square modulo `4N`. -/
theorem IsHeegner.dvd_b_sq_add {f : posDef D} (hf : IsHeegner N f) :
    (4 * N : ℤ) ∣ f.val.b ^ 2 + D := by
  obtain ⟨a, ha⟩ := hf
  have hD := (mem_posDef.1 f.property).1
  rw [discrim_def, discrim, ha] at hD
  exact ⟨a * f.val.c, by linear_combination hD⟩

theorem c_pos (f : posDef D) : 0 < f.val.c := by
  obtain ⟨hD, ha⟩ := mem_posDef.1 f.property
  rw [discrim_def, discrim] at hD
  have hD0 : (0 : ℤ) < D := by exact_mod_cast NeZero.pos D
  have h : 0 < 4 * f.val.a * f.val.c := by nlinarith [sq_nonneg f.val.b]
  exact pos_of_mul_pos_right h (by positivity)

variable [NeZero N]

/-- The form `[a/N, b, cN]` of a Heegner form `[a, b, c]`: its root is `Nτ`. -/
def lower (f : posDef D) (hf : IsHeegner N f) : posDef D :=
  ⟨⟨f.val.a / N, f.val.b, f.val.c * N⟩, by
    obtain ⟨hD, ha⟩ := mem_posDef.1 f.property
    obtain ⟨a', ha'⟩ := hf
    have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
    have hN0 : (N : ℤ) ≠ 0 := hN.ne'
    refine mem_posDef.2 ⟨?_, ?_⟩
    · rw [discrim_def, discrim] at hD ⊢
      rw [ha', Int.mul_ediv_cancel_left _ hN0]
      rw [ha'] at hD
      linear_combination hD
    · rw [ha', Int.mul_ediv_cancel_left _ hN0]
      rw [ha'] at ha
      exact pos_of_mul_pos_right ha hN.le⟩

theorem lower_val (f : posDef D) (hf : IsHeegner N f) :
    (lower f hf).val = ⟨f.val.a / N, f.val.b, f.val.c * N⟩ := rfl

/-- **The root of `[a/N, b, cN]` is `Nτ`**: `τ_f` and `Nτ_f` are CM points of the same
discriminant. -/
theorem root_lower (f : posDef D) (hf : IsHeegner N f) :
    root (lower f hf) = scaleGL N • root f := by
  apply UpperHalfPlane.ext
  obtain ⟨a', ha'⟩ := id hf
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have ha := (mem_posDef.1 f.property).2
  rw [ha'] at ha
  have ha0 : (a' : ℂ) ≠ 0 := by
    have : a' ≠ 0 := by rintro rfl; simp at ha
    exact_mod_cast this
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [coe_scaleGL_smul, coe_root, coe_root, lower_val]
  simp only [ha', Int.mul_ediv_cancel_left _ hN0]
  push_cast
  field_simp

/-- The **Fricke involution** on Heegner forms: `[a, b, c] ↦ [Nc, −b, a/N]`. -/
def fricke (f : posDef D) (hf : IsHeegner N f) : posDef D :=
  ⟨⟨N * f.val.c, -f.val.b, f.val.a / N⟩, by
    obtain ⟨hD, -⟩ := mem_posDef.1 f.property
    obtain ⟨a', ha'⟩ := hf
    have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
    refine mem_posDef.2 ⟨?_, mul_pos hN (c_pos f)⟩
    rw [discrim_def, discrim] at hD ⊢
    rw [ha', Int.mul_ediv_cancel_left _ hN.ne']
    rw [ha'] at hD
    linear_combination hD⟩

theorem fricke_val (f : posDef D) (hf : IsHeegner N f) :
    (fricke f hf).val = ⟨N * f.val.c, -f.val.b, f.val.a / N⟩ := rfl

theorem isHeegner_fricke (f : posDef D) (hf : IsHeegner N f) : IsHeegner N (fricke f hf) :=
  ⟨f.val.c, rfl⟩

/-- `w_N` is an involution on Heegner forms. -/
theorem fricke_fricke (f : posDef D) (hf : IsHeegner N f) :
    fricke (fricke f hf) (isHeegner_fricke f hf) = f := by
  obtain ⟨a', ha'⟩ := id hf
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  apply Subtype.ext
  rw [fricke_val, fricke_val]
  ext <;> simp [ha', Int.mul_ediv_cancel_left _ hN0]

theorem coe_frickeGL_smul (τ : ℍ) : ((frickeGL ℝ N • τ : ℍ) : ℂ) = -1 / (N * τ) := by
  rw [frickeGL_smul_eq_S_smul, UpperHalfPlane.modular_S_smul]
  simp only [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  push_cast
  rw [inv_neg, neg_div, one_div]

/-- **The Fricke involution on roots**: `τ_{w_N f} = W_N τ_f = −1/(Nτ_f)`. -/
theorem root_fricke (f : posDef D) (hf : IsHeegner N f) :
    root (fricke f hf) = frickeGL ℝ N • root f := by
  symm
  obtain ⟨a', ha'⟩ := id hf
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hτ : (root f : ℂ) ≠ 0 := UpperHalfPlane.ne_zero _
  have hroot := (eq_root_iff f (root f)).mp rfl
  rw [eq_root_iff, coe_frickeGL_smul, fricke_val]
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  rw [ha'] at hroot ⊢
  rw [Int.mul_ediv_cancel_left _ hN0]
  push_cast at hroot ⊢
  field_simp
  linear_combination hroot

theorem coe_root_fricke (f : posDef D) (hf : IsHeegner N f) :
    (root (fricke f hf) : ℂ) = -1 / (N * root f) := by
  rw [root_fricke, coe_frickeGL_smul]

end TauTrack.Heegner
