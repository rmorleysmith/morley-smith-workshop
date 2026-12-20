module

public import TauTrack.TernarySplit.BrandtEigenline

/-!
# Gross's height form at a prime level

Let `N` be prime, `B = B_{N,∞}` the definite quaternion algebra ramified at `N` and `∞`, and
`I_1, …, I_h` the left ideal classes of a maximal order, with right orders `O_i` and weights
`w_i = #O_i^× / 2`. For `L_ij = I_i⁻¹ I_j` with the form `2 nrd / n` (an `EvenQuatGram N`), put
`θ_ij = Σ_m r_ij(2m) qᵐ ∈ M₂(Γ₀(N))`. Gross's height pairing on `ℚ^h` is
`⟨u, v⟩ = Σ_i w_i u_i v_i` (`wpair`), and his height form is
`heightForm L u v = Σ_{i,j} (u_i v_j / 2) θ_ij`, whose `m`-th coefficient is `⟨u, t_m v⟩` with
`t_m` the Hecke correspondence (B. Gross, *Heights and the special values of L-series*, 1987,
§§1–4; the Brandt matrices are Brandt's and Eichler's).

* `coeff_heightForm`: the coefficients `Σ_{i,j} u_i v_j r_ij(2m) / 2`.
* `heightForm_add_right`, `heightForm_smul_right`, `heightForm_sub_right`, `heightForm_sum_right`:
  linearity in the second argument.
* `heightForm_right_of_eichler`: **if `Σ_j (ψ_j / 2) θ_ij = w_i ψ_i F` for every row `i`**
  (Eichler's identity for the eigenline `ψ`, with `F` the newform), **then
  `heightForm L u ψ = ⟨ψ, u⟩ F`**.
* `heightForm_split`: **`heightForm L c c = (⟨ψ, c⟩² / ⟨ψ, ψ⟩) F + heightForm L c c'`** with
  `c' = c − (⟨ψ, c⟩ / ⟨ψ, ψ⟩) ψ` orthogonal to `ψ`. This is the spectral split behind
  `Brandt11.grossTheta11_eq` and `Brandt37.grossTheta_eq`, now at every level.

## The map (Stage A of the prime-level programme)

At `N = 11` (`GrossZagier/GrossHeight11*`, `GrossHeightPrime`) and `N = 37`
(`GrossHeight37*`) Gross's Proposition 6.4,
`Σ_m ⟨c_D, t_m c_D⟩ qᵐ = tr_{N|D| → N}(Θ_K · V_N Θ_K)`, is proved coefficient by coefficient
against `GrossTraceLocal.grossTraceRHS N hD m`. Its parts sort as follows.

*Generic in `N`* (already uniform): the trace side `grossTraceRHS` and its evaluation
(`GrossTraceAllD.qExpansion_traceMF_thetaKProd_coeff`); genus theory (`GrossGenus`,
`GrossGenusTheory.grossTraceInterior_eq_sum_classPairs`); the analytic class number formula
`classNumber_div_card_units_eq_rK_zero`; `card_units_O_D`; Hasse–Minkowski for quaternary forms
(`HasseMinkowskiQuat`); conjugation in `K` (`QuadFieldConj`); the Rankin–Selberg identity at
`s = 1` (`RankinSelbergOne.petersson_trace_eq_central_L_product`, any `N`).

*Level-dependent* (proved separately at 11 and at 37): (1) the class list is complete
(`h(B_{11}) = 2` via Minkowski's bound and `leftIdeal_O1_two_classes`); (2) matrix
representations `O/pO ≅ M₂(𝔽_p)` at every `p ≠ N`, and modulo 16 at `p = 2`; (3) the
Atkin–Lehner element; (4) `Cl(K)` acts freely and transitively on optimal embeddings up to the
canonical involution (`eichler_count_11_allD`); (5) the orthogonal splitting of the bimodules
`I_i⁻¹ I_j = O_D·b ⊕ O_D^⊥`; (6) boundary sums; (7) local gluing at `p ∣ D` (CRT); (8) the genus
character of the class pairs.

*This directory* (`GrossPrime/`) makes everything after Prop 6.4 uniform:
`heightForm` and the split (this file); the Hecke operator `T_ℓ` on `M₂(Γ₀(N))`, its Petersson
self-adjointness against an eigenform, and the theta relation `T_ℓ θ_ij = Σ_k B(ℓ)_jk θ_ik` from
a Sturm check (`HeckeTheta`); orthogonality of `f` to `heightForm L u x` for `⟨ψ, x⟩ = 0` from the
generated line certificates (`Orthogonality`); Gross's formula
`√|D| L(f, 1) L(f ⊗ χ_D, 1) = 8π² ⟨f, f⟩ ⟨ψ, c_D⟩² / ⟨ψ, ψ⟩` with Prop 6.4 as the one level-dependent
input (`Formula`). At 11 and 37 it agrees with `GrossDefiniteFormula`; at new levels Prop 6.4 is
a Sturm check for each discriminant. The uniform constant is `c_N = 8π²`: the level enters only
through `⟨ψ, ψ⟩`.

Classical links (recalled): B. Gross (1987), Prop. 6.4 and Prop. 11.2; M. Eichler (1955);
B. Gross and D. Zagier (1986); J.-L. Waldspurger (1981); A. Pizer (1980). No novelty is claimed.
-/

@[expose] public section

open ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.GrossPrime

open TauTrack.Siegel TauTrack.TernarySplit.ThetaBrandt

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]

/-- **Gross's height pairing** `⟨u, v⟩ = Σ_i w_i u_i v_i` on `ℚ^ι`. -/
def wpair (w : ι → ℕ) (u v : ι → ℚ) : ℚ := ∑ i, (w i : ℚ) * u i * v i

theorem wpair_comm (w : ι → ℕ) (u v : ι → ℚ) : wpair w u v = wpair w v u := by
  simp only [wpair]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem wpair_sub_right (w : ι → ℕ) (u v v' : ι → ℚ) :
    wpair w u (v - v') = wpair w u v - wpair w u v' := by
  simp only [wpair, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem wpair_smul_right (w : ι → ℕ) (a : ℚ) (u v : ι → ℚ) :
    wpair w u (a • v) = a * wpair w u v := by
  simp only [wpair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `⟨ψ, ψ⟩ ≠ 0` for `ψ ≠ 0` and positive weights. -/
theorem wpair_self_ne_zero {w : ι → ℕ} (hw : ∀ i, 0 < w i) {ψ : ι → ℚ} {i₀ : ι}
    (hψ : ψ i₀ ≠ 0) : wpair w ψ ψ ≠ 0 := by
  have hpos : 0 < wpair w ψ ψ := by
    have hle : (w i₀ : ℚ) * ψ i₀ * ψ i₀ ≤ wpair w ψ ψ :=
      Finset.single_le_sum (f := fun i ↦ (w i : ℚ) * ψ i * ψ i)
        (fun i _ ↦ by
          have : (0 : ℚ) ≤ w i := by exact_mod_cast (hw i).le
          nlinarith [mul_self_nonneg (ψ i)]) (Finset.mem_univ i₀)
    have hlt : 0 < (w i₀ : ℚ) * ψ i₀ * ψ i₀ := by
      have h1 : (0 : ℚ) < w i₀ := by exact_mod_cast hw i₀
      have h2 : 0 < ψ i₀ * ψ i₀ := mul_self_pos.mpr hψ
      nlinarith
    linarith
  exact hpos.ne'

/-- **Gross's height form** `Σ_{i,j} (u_i v_j / 2) θ_{L_ij}`: its `m`-th coefficient is
`⟨u, t_m v⟩` (Gross 1987, §4). -/
noncomputable def heightForm (L : ι → ι → EvenQuatGram N) (u v : ι → ℚ) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
  ∑ i, ∑ j, ((u i * v j / 2 : ℚ) : ℂ) • (L i j).thetaForm

/-- The coefficients of the height form. -/
theorem coeff_heightForm (L : ι → ι → EvenQuatGram N) (u v : ι → ℚ) (m : ℕ) :
    (qExpansion 1 (heightForm L u v)).coeff m =
      ((∑ i, ∑ j, u i * v j * (r2 (L i j) m : ℚ) / 2 : ℚ) : ℂ) := by
  rw [← coeffN_apply, heightForm, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, coeffN_apply, EvenQuatGram.qExpansion_thetaForm_coeff, smul_eq_mul, r2]
  ring

/-- Two forms in `M₂(Γ₀(N))` with the same `q`-expansion are equal. -/
theorem modularForm_eq_of_coeff
    {F G : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2}
    (h : ∀ m : ℕ, (qExpansion 1 F).coeff m = (qExpansion 1 G).coeff m) : F = G := by
  ext z
  have hper := TauCeti.one_mem_strictPeriods_Gamma0_map N
  have hF := ModularForm.hasSum_qExpansion (f := F) one_pos hper z
  have hG := ModularForm.hasSum_qExpansion (f := G) one_pos hper z
  simp only [h] at hF
  exact hF.unique hG

theorem heightForm_add_right (L : ι → ι → EvenQuatGram N) (u v v' : ι → ℚ) :
    heightForm L u (v + v') = heightForm L u v + heightForm L u v' := by
  simp only [heightForm, ← Finset.sum_add_distrib, ← add_smul, Pi.add_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  push_cast
  ring

theorem heightForm_smul_right (L : ι → ι → EvenQuatGram N) (a : ℚ) (u v : ι → ℚ) :
    heightForm L u (a • v) = (a : ℂ) • heightForm L u v := by
  simp only [heightForm, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  push_cast
  ring

theorem heightForm_sub_right (L : ι → ι → EvenQuatGram N) (u v v' : ι → ℚ) :
    heightForm L u (v - v') = heightForm L u v - heightForm L u v' := by
  simp only [heightForm, ← Finset.sum_sub_distrib, ← sub_smul, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  push_cast
  ring

theorem heightForm_zero_right (L : ι → ι → EvenQuatGram N) (u : ι → ℚ) :
    heightForm L u 0 = 0 := by
  simp [heightForm]

theorem heightForm_sum_right {κ : Type*} (L : ι → ι → EvenQuatGram N) (u : ι → ℚ)
    (s : Finset κ) (v : κ → ι → ℚ) :
    heightForm L u (∑ k ∈ s, v k) = ∑ k ∈ s, heightForm L u (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [heightForm_zero_right]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, heightForm_add_right, ih]

/-- **Eichler's identity in the second slot**: if `Σ_j (ψ_j / 2) θ_ij = w_i ψ_i F` for every
row `i`, then `heightForm L u ψ = ⟨ψ, u⟩ F`. -/
theorem heightForm_right_of_eichler (L : ι → ι → EvenQuatGram N) (w : ι → ℕ) (ψ : ι → ℚ)
    (F : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hE : ∀ i, ∑ j, ((ψ j / 2 : ℚ) : ℂ) • (L i j).thetaForm = ((w i * ψ i : ℚ) : ℂ) • F)
    (u : ι → ℚ) :
    heightForm L u ψ = ((wpair w ψ u : ℚ) : ℂ) • F := by
  have hrow : ∀ i, ∑ j, ((u i * ψ j / 2 : ℚ) : ℂ) • (L i j).thetaForm =
      ((u i * (w i * ψ i) : ℚ) : ℂ) • F := by
    intro i
    have h := congrArg (fun G ↦ ((u i : ℚ) : ℂ) • G) (hE i)
    simp only [Finset.smul_sum, smul_smul] at h
    rw [show ((u i * (w i * ψ i) : ℚ) : ℂ) = ((u i : ℚ) : ℂ) * ((w i * ψ i : ℚ) : ℂ) by
      push_cast; ring, ← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [heightForm, Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.sum_smul, wpair]
  congr 1
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The spectral split of the height form at a Gross point.** With Eichler's identity for `ψ`,
`heightForm L c c = (⟨ψ, c⟩² / ⟨ψ, ψ⟩) F + heightForm L c c'`, where
`c' = c − (⟨ψ, c⟩ / ⟨ψ, ψ⟩) ψ` satisfies `⟨ψ, c'⟩ = 0`. -/
theorem heightForm_split (L : ι → ι → EvenQuatGram N) (w : ι → ℕ) (ψ : ι → ℚ)
    (F : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hE : ∀ i, ∑ j, ((ψ j / 2 : ℚ) : ℂ) • (L i j).thetaForm = ((w i * ψ i : ℚ) : ℂ) • F)
    (hψ : wpair w ψ ψ ≠ 0) (c : ι → ℚ) :
    heightForm L c c =
        ((wpair w ψ c ^ 2 / wpair w ψ ψ : ℚ) : ℂ) • F +
          heightForm L c (c - (wpair w ψ c / wpair w ψ ψ) • ψ) ∧
      wpair w ψ (c - (wpair w ψ c / wpair w ψ ψ) • ψ) = 0 := by
  constructor
  · rw [heightForm_sub_right, heightForm_smul_right, heightForm_right_of_eichler L w ψ F hE,
      smul_smul]
    have : ((wpair w ψ c ^ 2 / wpair w ψ ψ : ℚ) : ℂ) =
        ((wpair w ψ c / wpair w ψ ψ : ℚ) : ℂ) * ((wpair w ψ c : ℚ) : ℂ) := by
      push_cast; ring
    rw [this]
    abel
  · rw [wpair_sub_right, wpair_smul_right]
    field_simp
    ring

end TauTrack.GrossPrime
