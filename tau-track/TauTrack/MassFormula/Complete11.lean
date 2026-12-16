import TauTrack.MassFormula.LocalCount
import TauTrack.MassFormula.Level11

/-!
# Level 11: completeness of the class list, unconditionally

For the maximal order `O_0 = ⟨1, i, (1 + j)/2, (i + k)/2⟩` of `B_{11,∞} = (−1, −11)_ℚ`:

* Minkowski (`Minkowski.lean`): every left ideal class has a co-integral representative `K ⊇ O_0`
  with `[K : O_0] ≤ 88/π² < 9`;
* the commutator `i · (1 + j)/2 − (1 + j)/2 · i = k` has `nrd k = 11`, so (`LocalCount.lean`)
  there is no `O_0`-stable over-lattice of index `2, 3, 5, 6, 7, 8`, the only one of index `1` is
  `O_0`, and those of index `4` lie in `½ O_0` and correspond to the left ideals of
  `O_0/2O_0 ≅ M₂(𝔽₂)` of dimension 2 — three of them (`residueData11`, finite checks);
* these are the local counts `σ₁⁽¹¹⁾(√T)` used in `Completeness.lean`.

Hence `complete11_unconditional`: `#Cls_L O_0 = 2` and `∑ 1/#O_R(I)^× = (11 − 1)/24`, with no
hypothesis.

Classical (recalled): Eichler (1955); Pizer (1980); Gross (1987, §1); Voight, *Quaternion
Algebras*, ch. 17 and ch. 25. No novelty is claimed.
-/

open Quaternion

namespace TauTrack.MassFormula.Level11

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.TernarySplit.Q11 TauTrack.TernarySplit.ThetaBrandt

/-- The structure constants of `O_0`: `b_i b_r = ∑_s m_{irs} b_s`. -/
def m11 : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, 0, 1, 0], ![0, 1, 0, -1], ![-3, 0, 1, 0], ![0, 3, 0, 0]],
    ![![0, 0, 0, 1], ![-1, 0, 1, 0], ![0, -3, 0, 1], ![-3, 0, 0, 0]]]

theorem mul_ordB11 (i r : Fin 4) : ordB11 0 i * ordB11 0 r = ofCoord (ordB11 0) (m11 i r) := by
  fin_cases i <;> fin_cases r <;>
    ext <;> simp [ordB11, qv, OM11, OM11_0, dO11, ofCoord, Fin.sum_univ_four, m11] <;> norm_num

/-- The three planes of `O_0/2O_0`. -/
def W11 : Fin 3 → Finset (Fin 4 → ZMod 2) :=
  ![{![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]},
    {![0, 0, 0, 0], ![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 0]},
    {![0, 0, 0, 0], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 1]}]

theorem W11_zero_mem : ∀ k, (0 : Fin 4 → ZMod 2) ∈ W11 k := by
  decide +kernel

theorem W11_gen : ∀ u : Fin 4 → ZMod 2, u ≠ 0 →
    (∃ k, u ∈ W11 k ∧ ∀ w ∈ W11 k, ∃ e : Fin 4 → ZMod 2, w = esum m11 e u) ∨
      ∀ w : Fin 4 → ZMod 2, ∃ e : Fin 4 → ZMod 2, w = esum m11 e u := by
  decide +kernel

theorem W11_span : ∀ k k', k ≠ k' → ∀ w : Fin 4 → ZMod 2, ∃ a ∈ W11 k, ∃ b ∈ W11 k', w = a + b := by
  decide +kernel

/-- **The left ideals of `O_0/2O_0`.** -/
def residueData11 : ResidueData m11 where
  W := W11
  zero_mem := W11_zero_mem
  gen := W11_gen
  span := W11_span

theorem ordB11_mem (r : Fin 4) : ordB11 0 r ∈ order11 0 := by
  have := basis_mem_latt (ordB11 0) r
  rwa [← toAddSubgroup_order11] at this

/-- **The commutator `k = i · (1 + j)/2 − (1 + j)/2 · i`, of reduced norm `11`.** -/
def commutator11 : Commutator (order11 0) 11 where
  a := ordB11 0 1
  b := ordB11 0 2
  ha := ordB11_mem 1
  hb := ordB11_mem 2
  star_mem := star_mem_order11 0 ((order11 0).sub_mem ((order11 0).mul_mem (ordB11_mem 1)
    (ordB11_mem 2)) ((order11 0).mul_mem (ordB11_mem 2) (ordB11_mem 1)))
  nrd_eq := by
    simp [ordB11, qv, OM11, OM11_0, dO11, qnrd]
    norm_num

theorem coprime11 (ℓ : ℕ) (hℓ : ℓ ∈ ({2, 3, 5, 7} : Finset ℕ)) : IsCoprime (11 : ℤ) ℓ := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl <;> rfl

theorem localBound11_one : localBound 11 1 = 1 := by
  decide +kernel

theorem localBound11_four : localBound 11 4 = 3 := by
  decide +kernel

/-- **The local counts at level 11, for `T ≤ 88/π²`.** -/
theorem hloc11 (T : ℕ) (hT : 0 < T) (hTM : (T : ℝ) ≤ 8 * (11 : ℕ) / Real.pi ^ 2) :
    (overModules (order11 0) T).encard ≤ localBound 11 T := by
  have hT9 : T < 9 := by
    have hπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hπ2 : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
    have h : (T : ℝ) < 9 := by
      calc (T : ℝ) ≤ 8 * (11 : ℕ) / Real.pi ^ 2 := hTM
        _ < 9 := by
          rw [div_lt_iff₀ (by positivity)]
          push_cast
          nlinarith
    exact_mod_cast h
  have hQ : latt (classList11.glue 0 0).b = (order11 0).toAddSubgroup :=
    classList11.latt_glue_diag 0
  have empty : ∀ ℓ, ℓ ∈ ({2, 3, 5, 7} : Finset ℕ) → ℓ.Prime → ℓ ∣ T → ¬ ℓ ^ 2 ∣ T →
      (overModules (order11 0) T).encard ≤ localBound 11 T := fun ℓ hℓ hp hd hnd ↦ by
    rw [overModules_eq_empty commutator11 hp (coprime11 ℓ hℓ) hd hnd, Set.encard_empty]
    exact zero_le
  interval_cases T
  · refine (Set.encard_le_encard overModules_one).trans ?_
    rw [Set.encard_singleton, localBound11_one]
    rfl
  · exact empty 2 (by decide) Nat.prime_two (by norm_num) (by norm_num)
  · exact empty 3 (by decide) Nat.prime_three (by norm_num) (by norm_num)
  · refine (encard_overModules_four commutator11 (coprime11 2 (by decide)) (by norm_num)
      (by norm_num) (classList11.glue 0 0) hQ (ordB11 0) (toAddSubgroup_order11 0).symm m11
      mul_ordB11 residueData11).trans ?_
    rw [localBound11_four]
    rfl
  · exact empty 5 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact empty 2 (by decide) Nat.prime_two (by norm_num) (by norm_num)
  · exact empty 7 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · rw [overModules_eight commutator11 (coprime11 2 (by decide)) (by norm_num) (by norm_num)
      (classList11.glue 0 0) hQ, Set.encard_empty]
    exact zero_le

/-- **The listed classes are all the left ideal classes of `O_0`.** -/
theorem classOf_surjective11 : Function.Surjective classList11.classOf :=
  classList11.classOf_surjective_minkowski hloc11

/-- **Eichler's mass formula and the class number at level 11, unconditionally**:
`#Cls_L O_0 = 2` and `∑ᶠ_{[I] ∈ Cls_L O_0} 1/#O_R(I)^× = (11 − 1)/24`. -/
theorem complete11_unconditional :
    Nat.card (LeftClass (order11 0)) = 2 ∧
      ∑ᶠ c : LeftClass (order11 0), (1 : ℚ) / c.unitCount = ((11 : ℕ) - 1 : ℚ) / 24 :=
  ⟨classList11.natCard_leftClass classOf_surjective11,
    classList11.mass_all classOf_surjective11⟩

end TauTrack.MassFormula.Level11
