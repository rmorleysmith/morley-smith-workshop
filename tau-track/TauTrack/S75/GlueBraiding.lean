import TauTrack.S48.GlueIndex
import TauTrack.Braiding.RankOne

/-!
# S48's glue group carries S76's braiding `⟨2N⟩ ⊕ ⟨2N⟩`

S48 (`S48/GlueIndex.lean`) cuts `Λ²ℤ⁴ = H²(E_i × E_{Ni}, ℤ)` into the Néron–Severi lattice `NS` and
the transcendental lattice `T = ℤt₁ ⊕ ℤt₂`, `t₁ = e₃₄ − N e₁₂`, `t₂ = e₁₄ − N e₂₃`, and finds the
glue group `Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²` (`glueEquiv`), of order `4N²` (`index_ns_sup_tr`; `64` at
`N = 4`, S43's gap). S76 (`Braiding/RankOne.lean`, imported and not edited) reads the discriminant
form of the rank-one lattice `⟨2N⟩` as a braiding on `ℤ/2N` with self-braiding `e(μ²/4N)` and
Gauss sum `(1 + i)√N` (`rankOneModule_gaussSum_eq_sum`, `rankOneModule_gaussSum_eq`). This file
joins the two: the glue group is the discriminant group, and its form is `⟨2N⟩ ⊕ ⟨2N⟩`.

All pairings are S43's `wedgeZ` (the coefficient of `e₁ ∧ e₂ ∧ e₃ ∧ e₄`), under which `T` has Gram
matrix `diag(−2N, −2N)` (`wedgeZ_tN`). The intersection form of the surface is `−wedgeZ` (S51's
`inter`), under which `T = ⟨2N⟩ ⊕ ⟨2N⟩` is positive definite.

* `glue_eq_wedgeZ`: **the glue map is the pairing with `T`**: `glue x = (⟨x, t₁⟩, ⟨x, t₂⟩) mod 2N`.
  This is the projection `Λ²ℤ⁴ → T^∨/T`, `T^∨ = ℤ t₁/2N ⊕ ℤ t₂/2N`.
* `nsProj`, `nsProj_perp`: the `NS`-component `π(x) = x + (⟨x, t₁⟩/2N) t₁ + (⟨x, t₂⟩/2N) t₂`, a
  rational class orthogonal to `T`, so in `NS ⊗ ℚ`.
* `nsProj_halfNorm`: **`π(x)²/2 = x²/2 + (⟨x, t₁⟩² + ⟨x, t₂⟩²)/4N`**, and `x²/2 ∈ ℤ`
  (`wedgeZ_self_eq`: `Λ²ℤ⁴` is even).
* `exp_nsProj_halfNorm`: **`e(π(x)²/2) = e(μ²/4N) e(ν²/4N)` for `(μ, ν) = glue x`**: the
  discriminant form of `NS`, read through the glue, is S76's `⟨2N⟩ ⊕ ⟨2N⟩` (`glueForm`). Under the
  intersection form, `NS` carries the inverse of the braiding of `T`.
* `sum_glueForm`, `sum_glueForm_eq`: **the Gauss sum of the glue group is
  `((1 + i)√N)² = 2N·i = √(4N²) · e(2/8)`**: central charge `2`, the signature of `NS` under
  `wedgeZ` (`(3, 1)`), equally of `T` under the intersection form (`(2, 0)`).
* `glue_braiding`, `glue_braiding_four`: the index, the form and the Gauss sum together; at `N = 4`
  the glue group of order `64` has Gauss sum `8i`.

Classical: for a primitive sublattice of an even unimodular lattice, the projections of the glue
group are isomorphisms `A_NS ≅ A_T` with `q_NS = −q_T` (Nikulin 1979); the transcendental lattice
of a singular abelian surface as a binary form (Shioda–Mitani 1974), here `2N(x² + y²)` by S43's
`wedgeZ_tN`; Milgram's formula for the Gauss sum. At `N = 1`, `T = ⟨2⟩ ⊕ ⟨2⟩` has the Gram matrix of
`A₁ ⊕ A₁`, B4's lattice `√2 · 𝓞_{ℚ(i)}` (account §7.13).
-/

open Sum Complex

namespace TauTrack.S75

open TauTrack.S43 TauTrack.S48 TauTrack.Braiding

/-! ### The glue map is the pairing with `T` -/

/-- `⟨x, t₁⟩ = x₁₂ − N x₃₄`. -/
theorem wedgeZ_tN₁ (N : ℕ) (x : L6) : wedgeZ x (tN₁ N) = x (inl 0) - N * x (inr 0) := by
  simp [wedgeZ, tN₁, Fin.sum_univ_three]
  ring

/-- `⟨x, t₂⟩ = x₂₃ − N x₁₄`. -/
theorem wedgeZ_tN₂ (N : ℕ) (x : L6) : wedgeZ x (tN₂ N) = x (inr 2) - N * x (inl 2) := by
  simp [wedgeZ, tN₂, Fin.sum_univ_three]
  ring

/-- **S48's glue map is the pairing with `T`, modulo `2N`.** -/
theorem glue_eq_wedgeZ (N : ℕ) (x : L6) :
    glue N x = (((wedgeZ x (tN₁ N) : ℤ) : ZMod (2 * N)),
      ((wedgeZ x (tN₂ N) : ℤ) : ZMod (2 * N))) := by
  rw [glue_apply, wedgeZ_tN₁, wedgeZ_tN₂]
  have h : ((2 * N : ℕ) : ZMod (2 * N)) = 0 := ZMod.natCast_self _
  push_cast at h ⊢
  refine Prod.ext ?_ ?_
  · linear_combination (x (inr 0) : ZMod (2 * N)) * h
  · linear_combination (x (inl 2) : ZMod (2 * N)) * h

/-- `x² = 2(x₁₂x₃₄ − x₁₃x₂₄ + x₁₄x₂₃)`: `Λ²ℤ⁴` is even. -/
theorem wedgeZ_self_eq (x : L6) :
    wedgeZ x x = 2 * (x (inl 0) * x (inr 0) - x (inl 1) * x (inr 1) + x (inl 2) * x (inr 2)) := by
  simp [wedgeZ, Fin.sum_univ_three]
  ring

/-! ### The `NS`-component -/

/-- S43's wedge pairing on rational classes. -/
def wedgeQ (x y : Fin 3 ⊕ Fin 3 → ℚ) : ℚ :=
  ∑ j : Fin 3, (![1, -1, 1] : Fin 3 → ℚ) j * (x (inl j) * y (inr j) + x (inr j) * y (inl j))

/-- **The `NS`-component of a class**: `π(x) = x + (⟨x, t₁⟩/2N) t₁ + (⟨x, t₂⟩/2N) t₂`. -/
noncomputable def nsProj (N : ℕ) (x : L6) : Fin 3 ⊕ Fin 3 → ℚ := fun i ↦
  x i + (wedgeZ x (tN₁ N) : ℚ) / (2 * N) * tN₁ N i + (wedgeZ x (tN₂ N) : ℚ) / (2 * N) * tN₂ N i

/-- **`π(x)` is orthogonal to `T`**, so it lies in `NS ⊗ ℚ`. -/
theorem nsProj_perp (N : ℕ) [NeZero N] (x : L6) :
    wedgeQ (nsProj N x) (fun i ↦ (tN₁ N i : ℚ)) = 0 ∧
      wedgeQ (nsProj N x) (fun i ↦ (tN₂ N i : ℚ)) = 0 := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor <;>
  · simp [wedgeQ, nsProj, wedgeZ, tN₁, tN₂, Fin.sum_univ_three]
    field_simp
    ring

/-- **`π(x)²/2 = x²/2 + (⟨x, t₁⟩² + ⟨x, t₂⟩²)/4N`.** -/
theorem nsProj_halfNorm (N : ℕ) [NeZero N] (x : L6) :
    wedgeQ (nsProj N x) (nsProj N x) / 2 =
      (wedgeZ x x : ℚ) / 2 +
        ((wedgeZ x (tN₁ N) : ℚ) ^ 2 + (wedgeZ x (tN₂ N) : ℚ) ^ 2) / (4 * N) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [wedgeQ, nsProj, wedgeZ, tN₁, tN₂, Fin.sum_univ_three]
  field_simp
  ring

/-! ### The form on the glue group -/

/-- **The form of `⟨2N⟩ ⊕ ⟨2N⟩`**: `e(μ²/4N) e(ν²/4N)`, the product of two of S76's rank-one
self-braidings. -/
noncomputable def glueForm (N : ℕ) (g : ZMod (2 * N) × ZMod (2 * N)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((g.1.val : ℂ) ^ 2 / (4 * N))) *
    Complex.exp (2 * Real.pi * Complex.I * ((g.2.val : ℂ) ^ 2 / (4 * N)))

/-- `(a² − a′²)/4N ∈ ℤ` when `a′ = a mod 2N`. -/
theorem sq_sub_sq_val_div (N : ℕ) [NeZero N] (a : ℤ) :
    ∃ m : ℤ, (a : ℚ) ^ 2 / (4 * N) =
      ((((a : ZMod (2 * N)).val : ℕ) : ℚ)) ^ 2 / (4 * N) + m := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hv : (((a : ZMod (2 * N)).val : ℕ) : ℤ) = a % ((2 * N : ℕ) : ℤ) := ZMod.val_intCast a
  set k := a / ((2 * N : ℕ) : ℤ)
  have ha : a = a % ((2 * N : ℕ) : ℤ) + ((2 * N : ℕ) : ℤ) * k := (Int.emod_add_mul_ediv a _).symm
  refine ⟨k * (a % ((2 * N : ℕ) : ℤ)) + N * k ^ 2, ?_⟩
  have hv' : (((a : ZMod (2 * N)).val : ℕ) : ℚ) = ((a % ((2 * N : ℕ) : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast hv
  rw [hv']
  conv_lhs => rw [ha]
  push_cast
  field_simp
  ring

/-- **The discriminant form of `NS`, read through the glue, is `⟨2N⟩ ⊕ ⟨2N⟩`**:
`e(π(x)²/2) = e(μ²/4N) e(ν²/4N)` for `(μ, ν) = glue x`. -/
theorem exp_nsProj_halfNorm (N : ℕ) [NeZero N] (x : L6) :
    Complex.exp (2 * Real.pi * Complex.I * ((wedgeQ (nsProj N x) (nsProj N x) / 2 : ℚ) : ℂ)) =
      glueForm N (glue N x) := by
  obtain ⟨m₁, h₁⟩ := sq_sub_sq_val_div N (wedgeZ x (tN₁ N))
  obtain ⟨m₂, h₂⟩ := sq_sub_sq_val_div N (wedgeZ x (tN₂ N))
  set w : ℤ := x (inl 0) * x (inr 0) - x (inl 1) * x (inr 1) + x (inl 2) * x (inr 2) with hw
  have hq : wedgeQ (nsProj N x) (nsProj N x) / 2 =
      ((((wedgeZ x (tN₁ N) : ZMod (2 * N)).val : ℕ) : ℚ) ^ 2 / (4 * N) +
        (((wedgeZ x (tN₂ N) : ZMod (2 * N)).val : ℕ) : ℚ) ^ 2 / (4 * N)) + (w + m₁ + m₂ : ℤ) := by
    rw [nsProj_halfNorm, wedgeZ_self_eq, add_div, h₁, h₂, hw]
    push_cast
    ring
  rw [glueForm, glue_eq_wedgeZ, ← Complex.exp_add, hq]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I *
        ((((wedgeZ x (tN₁ N) : ZMod (2 * N)).val : ℂ) ^ 2 / (4 * N) +
          (((wedgeZ x (tN₂ N) : ZMod (2 * N)).val : ℂ) ^ 2 / (4 * N))) + ((w : ℂ) + m₁ + m₂)) =
      (2 * Real.pi * Complex.I * ((((wedgeZ x (tN₁ N) : ZMod (2 * N)).val : ℂ) ^ 2 / (4 * N))) +
        2 * Real.pi * Complex.I *
          ((((wedgeZ x (tN₂ N) : ZMod (2 * N)).val : ℂ) ^ 2 / (4 * N)))) +
        ((w + m₁ + m₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The Gauss sum of the glue group is the square of that of `⟨2N⟩`.** -/
theorem sum_glueForm (N : ℕ) [NeZero N] :
    ∑ g : ZMod (2 * N) × ZMod (2 * N), glueForm N g = (rankOneModule N).gaussSum ^ 2 := by
  rw [rankOneModule_gaussSum_eq_sum, sq, Finset.sum_mul_sum, ← Finset.univ_product_univ,
    Finset.sum_product]
  rfl

/-- **`Σ e(q) = 2N·i = √(4N²) · e(2/8)`**: central charge `2`. -/
theorem sum_glueForm_eq (N : ℕ) [NeZero N] :
    ∑ g : ZMod (2 * N) × ZMod (2 * N), glueForm N g = 2 * N * Complex.I := by
  rw [sum_glueForm, rankOneModule_gaussSum_eq, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **S48's glue group with S76's braiding**: `[Λ²ℤ⁴ : NS ⊕ T] = 4N²`, the glue map is onto
`(ℤ/2N)²` with kernel `NS ⊕ T`, the `NS`-form read through it is `⟨2N⟩ ⊕ ⟨2N⟩`, and its Gauss sum is
`2N·i`. -/
theorem glue_braiding (N : ℕ) [NeZero N] :
    (nsLattice N ⊔ trLattice N).index = 4 * N ^ 2 ∧
      Nat.card (ZMod (2 * N) × ZMod (2 * N)) = 4 * N ^ 2 ∧
      (∀ x : L6, Complex.exp (2 * Real.pi * Complex.I *
          ((wedgeQ (nsProj N x) (nsProj N x) / 2 : ℚ) : ℂ)) = glueForm N (glue N x)) ∧
      ∑ g : ZMod (2 * N) × ZMod (2 * N), glueForm N g = 2 * N * Complex.I := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨index_ns_sup_tr N hN, ?_, exp_nsProj_halfNorm N, sum_glueForm_eq N⟩
  rw [Nat.card_prod, Nat.card_zmod]
  ring

/-- **At `N = 4`, S43's gap**: the glue group of `E_i × E_{4i}` has order `64` and Gauss sum
`8i = √64 · e(2/8)`. -/
theorem glue_braiding_four :
    (nsLattice 4 ⊔ trLattice 4).index = 64 ∧
      ∑ g : ZMod (2 * 4) × ZMod (2 * 4), glueForm 4 g = 8 * Complex.I := by
  refine ⟨gap_sixty_four_index, ?_⟩
  rw [sum_glueForm_eq]
  push_cast
  ring

end TauTrack.S75
