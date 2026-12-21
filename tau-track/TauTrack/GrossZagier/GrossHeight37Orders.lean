module

public import TauTrack.GrossZagier.Orders37
public import TauTrack.GrossZagier.HasseMinkowskiQuat
public import TauTrack.GrossZagier.QuadFieldConj
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Module.ZLattice.Basic
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.GrossZagier.GrossHeight11Orders

/-!
# Maximal Orders, Mod-`p` Matrix Representations, and `h(B₃₇) = 3`

Part 1 of the level-37 Gross Proposition 6.4 proof (`GrossHeight37`):
re-exports the Hasse–Minkowski embedding `exists_pure_im_nrd_eq_B37`, specializes definite
quaternion arithmetic and `Orders37` connecting ideals to `B₃₇ = (-2, -37)`, builds the
`R₁ / p R₁ ≃ M₂(ZMod p)` representations for `p ≠ 37`, proves Minkowski's covolume bound,
and classifies all left `R₁`-ideals into the three classes `R₁, I₁₂, I₁₃`
(`leftIdeal_R1_three_classes`, i.e., `h(B₃₇) = 3`).
-/

@[expose] public section

namespace TauTrack.GrossZagier.GrossHeight37

open TauCeti
open TauTrack.GrossZagier (B37 nrd ofCoord basisR1 basisR2 R1 R2 ofCoord_R1 ofCoord_R2
  ofCoord_mul_R1 ofCoord_mul_R2 two_mul_nrd_R1 two_mul_nrd_R2 mulR1 mulR2)
open TauTrack.GrossZagier.Orders37
open TauTrack.GrossZagier.QuadFieldConj (fundamentalDomain_sublattice_measure
  mat2_submodule_finrank mat2_left_ideal_dim2_exists_vec)
open TauTrack.S52 (gramA gramB gramC gramD qf)
open scoped Matrix

/-! ## Section 1: Embedding `ℚ(√D)` into `B₃₇` via Hasse–Minkowski -/

/-- For any `D < 0` fundamental with `χ_D(37) = -1`, there exists pure imaginary `δ : B37`
with `δ.re = 0` and `nrd δ = -D`. -/
theorem exists_pure_im_nrd_eq_B37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    (hchi : TauTrack.S75.TwistFricke.chiD hD_fund 37 = -1) :
    ∃ δ : B37, δ.re = 0 ∧ nrd δ = -D :=
  HasseMinkowskiQuat.exists_pure_im_nrd_eq_B37 hD_neg hD_fund hchi

/-! ## Section 2: Maximal Orders, Connecting Ideals, and `h(B₃₇) = 3` -/

section Lattices37

lemma nrd_B37 (q : B37) :
    nrd q = q.re ^ 2 + 2 * q.imI ^ 2 + 37 * q.imJ ^ 2 + 74 * q.imK ^ 2 := by
  simp only [nrd]; ring

lemma nrd_pos_B37 {q : B37} (hq : q ≠ 0) : 0 < nrd q :=
  QuadFieldConj.nrd_pos (by norm_num) (by norm_num) hq

lemma nrd_nonneg_B37 (q : B37) : 0 ≤ nrd q := by
  rw [nrd_B37]; positivity

lemma nrd_eq_zero_iff_B37 {q : B37} : nrd q = 0 ↔ q = 0 :=
  ⟨fun h ↦ by_contra fun hq ↦ (nrd_pos_B37 hq).ne' h, fun h ↦ by subst h; simp [nrd]⟩

lemma nrd_mul_B37 (a b : B37) : nrd (a * b) = nrd a * nrd b :=
  QuadFieldConj.nrd_mul a b

lemma nrd_star_B37 (a : B37) : nrd (star a) = nrd a := by
  simp [nrd_B37]

lemma star_mul_self_B37 (a : B37) : star a * a = ⟨nrd a, 0, 0, 0⟩ := by
  ext <;> simp [nrd_B37] <;> ring

lemma self_mul_star_B37 (a : B37) : a * star a = ⟨nrd a, 0, 0, 0⟩ := by
  ext <;> simp [nrd_B37] <;> ring

abbrev invB37 (x : B37) : B37 := QuadFieldConj.invQuat x

lemma mul_invB37 {x : B37} (hx : x ≠ 0) : x * invB37 x = 1 :=
  QuadFieldConj.mul_invQuat (by norm_num) (by norm_num) hx

lemma invB37_mul {x : B37} (hx : x ≠ 0) : invB37 x * x = 1 :=
  QuadFieldConj.invQuat_mul (by norm_num) (by norm_num) hx

lemma nrd_invB37 {x : B37} (hx : x ≠ 0) : nrd (invB37 x) = (nrd x)⁻¹ :=
  QuadFieldConj.nrd_invQuat (by norm_num) (by norm_num) hx

lemma mul_eq_zero_B37 {a b : B37} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hn : nrd a * nrd b = 0 := by rw [← nrd_mul_B37, h, nrd_eq_zero_iff_B37.mpr rfl]
  rcases mul_eq_zero.mp hn with ha | hb
  · exact Or.inl (nrd_eq_zero_iff_B37.mp ha)
  · exact Or.inr (nrd_eq_zero_iff_B37.mp hb)

abbrev conjB37 {g : B37} (hg : g ≠ 0) : B37 ≃ₐ[ℚ] B37 :=
  QuadFieldConj.conjQuat (by norm_num) (by norm_num) hg

lemma j37_sq : j37 * j37 = ⟨-37, 0, 0, 0⟩ := by
  ext <;> simp [j37]

lemma nrd_j37 : nrd j37 = 37 := by
  simp [j37, nrd]

lemma j37_ne_zero : j37 ≠ 0 := fun h ↦ by
  have := congrArg QuaternionAlgebra.imJ h
  simp [j37] at this

lemma j37Conj_eq (q : B37) : j37Conj q = j37 * q * invB37 j37 := by
  rw [invB37, QuadFieldConj.invQuat, nrd_j37]
  ext <;> simp [j37Conj, j37] <;> ring

lemma j37Conj_mul (a b : B37) : j37Conj (a * b) = j37Conj a * j37Conj b :=
  map_mul j37Conj a b

lemma j37Conj_add (a b : B37) : j37Conj (a + b) = j37Conj a + j37Conj b :=
  map_add j37Conj a b

lemma j37Conj_neg (a : B37) : j37Conj (-a) = -j37Conj a :=
  map_neg j37Conj a

lemma j37Conj_zsmul (n : ℤ) (a : B37) : j37Conj (n • a) = n • j37Conj a :=
  map_zsmul j37Conj n a

lemma j37Conj_mul_j37 (a : B37) : j37Conj a * j37 = j37 * a := by
  ext <;> simp [j37Conj, j37]

lemma I13_mul_star_I23 {x y : B37} (hx : x ∈ I13) (hy : y ∈ I23) : x * star y ∈ I12 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨![
    -u 0 * v 0 - u 0 * v 2 + u 1 * v 0 - u 1 * v 1 - 2 * u 1 * v 2 + 2 * u 2 * v 1 + u 2 * v 2 +
      u 3 * v 0 + u 3 * v 1 - u 3 * v 2 + 5 * u 3 * v 3,
    u 0 * v 0 - u 0 * v 2 + 2 * u 0 * v 3 + u 1 * v 0 + u 1 * v 1 + u 1 * v 2 - u 1 * v 3 -
      u 2 * v 0 + u 2 * v 2 + 3 * u 2 * v 3 + u 3 * v 0 - u 3 * v 1 + 2 * u 3 * v 2,
    u 0 * v 1 + 2 * u 0 * v 3 + u 1 * v 1 - 2 * u 1 * v 3 + 2 * u 2 * v 2 + 2 * u 3 * v 0 +
      u 3 * v 2 - 2 * u 3 * v 3,
    -2 * u 0 * v 3 - u 1 * v 1 - u 1 * v 3 + u 2 * v 0 - u 2 * v 2 + u 2 * v 3 - u 3 * v 1 -
      2 * u 3 * v 2 + u 3 * v 3], ?_⟩
  rw [ofCoord_I13_37, ofCoord_I12_37, ofCoord_I23_37, ofCoord_I12_37]
  ext <;> simp [j37Conj] <;> ring

/-! ### Indexed families `L37`, `O37` and unit groups -/

def L37 : Fin 3 → AddSubgroup B37 := ![R1.toAddSubgroup, I12, I13]
def basisL37 : Fin 3 → Fin 4 → B37 := ![basisR1, basisI12_37, basisI13_37]

lemma L37_le_R1 (i : Fin 3) : L37 i ≤ R1.toAddSubgroup := by
  fin_cases i
  · exact le_rfl
  · exact I12_37_le_R1
  · exact I13_37_le_R1

lemma L37_mul_left_R1 (i : Fin 3) {r x : B37} (hr : r ∈ R1) (hx : x ∈ L37 i) :
    r * x ∈ L37 i := by
  fin_cases i
  · exact R1.mul_mem hr hx
  · exact R1_mul_mem_I12_37 hr hx
  · exact R1_mul_mem_I13_37 hr hx

lemma mul_mem_L37_iff (i : Fin 3) (y : B37) :
    (∀ a ∈ L37 i, a * y ∈ L37 i) ↔ y ∈ O37 i := by
  fin_cases i
  · simp only [L37, O37]
    exact ⟨fun h ↦ by simpa using h 1 R1.one_mem, fun hy a ha ↦ R1.mul_mem ha hy⟩
  · exact mul_mem_I12_37_iff_mem_R2 y
  · exact mul_mem_I13_37_iff_mem_R3 y

lemma star_mem_O37 (i : Fin 3) {q : B37} (hq : q ∈ O37 i) : star q ∈ O37 i := by
  fin_cases i
  · exact star_mem_R1_37 hq
  · exact star_mem_R2_37 hq
  · exact star_mem_R3_37 hq

lemma ofCoord_L37_injective (i : Fin 3) : Function.Injective (ofCoord (basisL37 i)) := by
  fin_cases i
  · exact ofCoord_R1_37_injective
  · exact ofCoord_I12_37_injective
  · exact ofCoord_I13_37_injective

lemma ofCoord_O37_injective (i : Fin 3) : Function.Injective (ofCoord (basisO37 i)) := by
  fin_cases i
  · exact ofCoord_R1_37_injective
  · exact ofCoord_R2_37_injective
  · exact ofCoord_R3_37_injective

lemma mem_L37_iff_range (i : Fin 3) (q : B37) :
    q ∈ L37 i ↔ q ∈ Set.range (ofCoord (basisL37 i)) := by
  fin_cases i <;> rfl

lemma mem_O37_iff_range (i : Fin 3) (q : B37) :
    q ∈ O37 i ↔ q ∈ Set.range (ofCoord (basisO37 i)) := by
  fin_cases i <;> rfl

noncomputable def coordL37Equiv (i : Fin 3) : (Fin 4 → ℤ) ≃+ L37 i :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨ofCoord (basisL37 i) x, (mem_L37_iff_range i _).mpr ⟨x, rfl⟩⟩
       map_zero' := Subtype.ext (TauTrack.GrossZagier.ofCoord_zero _)
       map_add' := fun a b ↦ Subtype.ext (TauTrack.GrossZagier.ofCoord_add _ a b) } :
      (Fin 4 → ℤ) →+ L37 i)
    ⟨fun _ _ h ↦ ofCoord_L37_injective i (congrArg Subtype.val h),
     fun ⟨q, hq⟩ ↦ by
       obtain ⟨x, rfl⟩ := (mem_L37_iff_range i q).mp hq
       exact ⟨x, rfl⟩⟩

noncomputable def coordR1Equiv : (Fin 4 → ℤ) ≃+ R1.toAddSubgroup :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨ofCoord basisR1 x, ⟨x, rfl⟩⟩
       map_zero' := Subtype.ext (TauTrack.GrossZagier.ofCoord_zero _)
       map_add' := fun a b ↦ Subtype.ext (TauTrack.GrossZagier.ofCoord_add _ a b) } :
      (Fin 4 → ℤ) →+ R1.toAddSubgroup)
    ⟨fun _ _ h ↦ ofCoord_R1_37_injective (congrArg Subtype.val h),
     fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩

lemma nrd_eq_one_iff_R1 {q : B37} (hq : q ∈ R1) :
    nrd q = 1 ↔ q = 1 ∨ q = -1 := by
  refine ⟨fun hn ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp [nrd]⟩
  obtain ⟨x, rfl⟩ := hq
  have hqA := two_mul_nrd_R1 x
  rw [hn] at hqA
  have hsq : (2 : ℚ) * (x 0 + x 2 / 2 + x 3 / 2) ^ 2 +
      4 * (x 1 - x 2 / 4 - x 3 / 2) ^ 2 +
      37 / 4 * (x 2 : ℚ) ^ 2 + 37 / 2 * (x 3 : ℚ) ^ 2 = 2 := by
    have hqA' : (qf gramA.G (x 0) (x 1) (x 2) (x 3) : ℚ) = 2 := by linarith
    simp [qf, gramA] at hqA'
    linarith
  have hx2 : x 2 = 0 := by
    have : ((x 2 : ℚ) ^ 2) < 1 := by
      nlinarith [sq_nonneg ((x 0 : ℚ) + x 2 / 2 + x 3 / 2),
        sq_nonneg ((x 1 : ℚ) - x 2 / 4 - x 3 / 2), sq_nonneg (x 3 : ℚ)]
    have hz : x 2 ^ 2 < 1 := by exact_mod_cast this
    nlinarith
  have hx3 : x 3 = 0 := by
    have : ((x 3 : ℚ) ^ 2) < 1 := by
      nlinarith [sq_nonneg ((x 0 : ℚ) + x 2 / 2 + x 3 / 2),
        sq_nonneg ((x 1 : ℚ) - x 2 / 4 - x 3 / 2), sq_nonneg (x 2 : ℚ)]
    have hz : x 3 ^ 2 < 1 := by exact_mod_cast this
    nlinarith
  rw [hx2, hx3] at hsq
  have hx1 : x 1 = 0 := by
    have : ((x 1 : ℚ) ^ 2) < 1 := by nlinarith [sq_nonneg (x 0 : ℚ)]
    have hz : x 1 ^ 2 < 1 := by exact_mod_cast this
    nlinarith
  rw [hx1] at hsq
  have hx0 : x 0 ^ 2 = 1 := by
    have : ((x 0 : ℚ) ^ 2) = 1 := by linarith
    exact_mod_cast this
  rcases sq_eq_one_iff.mp hx0 with h0 | h0
  · left; rw [ofCoord_R1, h0, hx1, hx2, hx3]; ext <;> simp
  · right; rw [ofCoord_R1, h0, hx1, hx2, hx3]; ext <;> simp

lemma nrd_eq_one_iff_R2 {q : B37} (hq : q ∈ R2) :
    nrd q = 1 ↔ q = 1 ∨ q = -1 := by
  refine ⟨fun hn ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp [nrd]⟩
  obtain ⟨x, rfl⟩ := hq
  have hqC := two_mul_nrd_R2 x
  rw [hn] at hqC
  have hsq : (2 : ℚ) * (x 0 + x 1 / 2 + x 3 / 2) ^ 2 +
      15 / 2 * (x 1 + 2 / 15 * x 2 + 7 / 15 * x 3) ^ 2 +
      148 / 15 * (x 2 - 1 / 4 * x 3) ^ 2 + 37 / 4 * (x 3 : ℚ) ^ 2 = 2 := by
    have hqC' : (qf gramC.G (x 0) (x 1) (x 2) (x 3) : ℚ) = 2 := by linarith
    simp [qf, gramC] at hqC'
    linarith
  have hx3 : x 3 = 0 := by
    have : ((x 3 : ℚ) ^ 2) < 1 := by
      nlinarith [sq_nonneg ((x 0 : ℚ) + x 1 / 2 + x 3 / 2),
        sq_nonneg ((x 1 : ℚ) + 2 / 15 * x 2 + 7 / 15 * x 3),
        sq_nonneg ((x 2 : ℚ) - 1 / 4 * x 3)]
    have hz : x 3 ^ 2 < 1 := by exact_mod_cast this
    nlinarith
  rw [hx3] at hsq
  have hx2 : x 2 = 0 := by
    have : ((x 2 : ℚ) ^ 2) < 1 := by
      nlinarith [sq_nonneg ((x 0 : ℚ) + x 1 / 2),
        sq_nonneg ((x 1 : ℚ) + 2 / 15 * x 2)]
    have hz : x 2 ^ 2 < 1 := by exact_mod_cast this
    nlinarith
  rw [hx2] at hsq
  have hx1 : x 1 = 0 := by
    have : ((x 1 : ℚ) ^ 2) < 1 := by nlinarith [sq_nonneg ((x 0 : ℚ) + x 1 / 2)]
    have hz : x 1 ^ 2 < 1 := by exact_mod_cast this
    nlinarith
  rw [hx1] at hsq
  have hx0 : x 0 ^ 2 = 1 := by
    have : ((x 0 : ℚ) ^ 2) = 1 := by linarith
    exact_mod_cast this
  rcases sq_eq_one_iff.mp hx0 with h0 | h0
  · left; rw [ofCoord_R2, h0, hx1, hx2, hx3]; ext <;> simp
  · right; rw [ofCoord_R2, h0, hx1, hx2, hx3]; ext <;> simp

lemma nrd_eq_one_iff_O37 (i : Fin 3) {q : B37} (hq : q ∈ O37 i) :
    nrd q = 1 ↔ q = 1 ∨ q = -1 := by
  fin_cases i
  · exact nrd_eq_one_iff_R1 hq
  · exact nrd_eq_one_iff_R2 hq
  · rw [← nrd_j37Conj, nrd_eq_one_iff_R2 (j37Conj_mem_R2_iff.mpr hq)]
    constructor
    · rintro (h | h)
      · left; have := congrArg j37Conj h; rw [j37Conj_invol] at this; rw [this]; ext <;> simp [j37Conj]
      · right; have := congrArg j37Conj h; rw [j37Conj_invol] at this; rw [this]; ext <;> simp [j37Conj]
    · rintro (rfl | rfl)
      · left; ext <;> simp [j37Conj]
      · right; ext <;> simp [j37Conj]

lemma nrd_mem_O37_int (i : Fin 3) {q : B37} (hq : q ∈ O37 i) :
    ∃ n : ℤ, nrd q = n := by
  fin_cases i
  · obtain ⟨x, rfl⟩ := hq
    refine ⟨x 0 ^ 2 + 2 * x 1 ^ 2 + 5 * x 2 ^ 2 + 10 * x 3 ^ 2 + x 0 * x 2 + x 0 * x 3 -
      x 1 * x 2 - 2 * x 1 * x 3 + x 2 * x 3, ?_⟩
    have h := two_mul_nrd_R1 x
    simp [qf, gramA] at h
    push_cast
    linarith
  · obtain ⟨x, rfl⟩ := hq
    refine ⟨x 0 ^ 2 + 4 * x 1 ^ 2 + 5 * x 2 ^ 2 + 6 * x 3 ^ 2 + x 0 * x 1 + x 0 * x 3 +
      x 1 * x 2 + 4 * x 1 * x 3 - 2 * x 2 * x 3, ?_⟩
    have h := two_mul_nrd_R2 x
    simp [qf, gramC] at h
    push_cast
    linarith
  · obtain ⟨x, rfl⟩ := hq
    refine ⟨x 0 ^ 2 + 4 * x 1 ^ 2 + 5 * x 2 ^ 2 + 6 * x 3 ^ 2 + x 0 * x 1 + x 0 * x 3 +
      x 1 * x 2 + 4 * x 1 * x 3 - 2 * x 2 * x 3, ?_⟩
    have h := two_mul_nrd_R3 x
    simp [qf, gramC] at h
    push_cast
    linarith

lemma unit_O37_eq_one_or_neg_one (i : Fin 3) (u : (O37 i)ˣ) :
    (u : B37) = 1 ∨ (u : B37) = -1 := by
  have hmul : (u : B37) * ((u⁻¹ : (O37 i)ˣ) : B37) = 1 := by
    exact_mod_cast u.mul_inv
  have hn : nrd (u : B37) * nrd ((u⁻¹ : (O37 i)ˣ) : B37) = 1 := by
    rw [← nrd_mul_B37, hmul]; simp [nrd]
  obtain ⟨a, ha⟩ := nrd_mem_O37_int i u.1.2
  obtain ⟨b, hb⟩ := nrd_mem_O37_int i (u⁻¹ : (O37 i)ˣ).1.2
  rw [ha, hb] at hn
  have hab : a * b = 1 := by exact_mod_cast hn
  have ha_pos : 0 < a := by
    have : 0 < nrd (u : B37) := nrd_pos_B37 (fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul)
    rw [ha] at this; exact_mod_cast this
  have ha1 : a = 1 := by
    have hdvd : a ∣ 1 := ⟨b, hab.symm⟩
    have := Int.le_of_dvd (by norm_num) hdvd
    omega
  exact (nrd_eq_one_iff_O37 i u.1.2).mp (by rw [ha, ha1]; norm_num)

/-! ### Matrix representation `R₁ / p R₁ ≃ M₂(ZMod p)` for all primes `p ≠ 37` -/

private lemma exists_sq_add_two_sq_eq_neg_37 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ a b : ZMod p, a ^ 2 + 2 * b ^ 2 = -37 := by
  have hp_prime : Nat.Prime p := Fact.out
  let S₁ : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p ↦ x ^ 2)
  let S₂ : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p ↦ -37 - 2 * y ^ 2)
  have hcard_sq : p < 2 * S₁.card := by
    have h2 : ∀ z ∈ S₁, (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card ≤ 2 := by
      intro z _
      let f : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C z
      have hdeg : f.natDegree = 2 := by
        simp [f]
      have hf0 : f ≠ 0 := by intro h0; rw [h0] at hdeg; simp at hdeg
      have hsub : Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z) ⊆ f.roots.toFinset := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
        simp [f, hx.2]
      calc (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card
          ≤ f.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
        _ = 2 := hdeg
    have h0_card : (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = (0 : ZMod p))).card = 1 := by
      have heq : Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = (0 : ZMod p)) = {0} := by
        ext x; simp
      rw [heq, Finset.card_singleton]
    have h0_mem : (0 : ZMod p) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hsum : (Finset.univ : Finset (ZMod p)).card =
        ∑ z ∈ S₁, (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [S₁]
      · intro z₁ _ z₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_filter] at hx1 hx2
        exact hne (hx1.2.symm.trans hx2.2)
    have hle : ∑ z ∈ S₁, (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card ≤
        1 + 2 * (S₁.card - 1) := by
      rw [← Finset.add_sum_erase _ _ h0_mem, h0_card]
      have hrest : ∑ z ∈ S₁.erase 0, (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card ≤
          ∑ _z ∈ S₁.erase 0, 2 := Finset.sum_le_sum fun z hz ↦ h2 z (Finset.mem_of_mem_erase hz)
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0_mem] at hrest
      omega
    have hcard_univ : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
    have hS1_pos : 1 ≤ S₁.card := Finset.one_le_card.mpr ⟨0, h0_mem⟩
    omega
  have hcard_S2 : S₂.card = S₁.card := by
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hdvd
      have := hp_prime.two_le
      omega
    let g : ZMod p → ZMod p := fun u ↦ -37 - 2 * u
    have hg_inj : Function.Injective g := fun u₁ u₂ h ↦ by
      have : (2 : ZMod p) * (u₁ - u₂) = 0 := by linear_combination -h
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
    have hS2_eq : S₂ = S₁.image g := by
      ext z; simp [S₁, S₂, g]
    rw [hS2_eq, Finset.card_image_of_injective _ hg_inj]
  have hnotdisj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hle : (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, hcard_S2, Finset.card_univ, ZMod.card] at hle
    omega
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnotdisj
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz1
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hz2
  exact ⟨a, b, by linear_combination ha - hb⟩

private def fR1Mod2 (x : Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![((x 0 + x 3 : ℤ) : ZMod 2), ((x 2 : ℤ) : ZMod 2);
     ((x 1 + x 2 : ℤ) : ZMod 2), ((x 0 + x 2 : ℤ) : ZMod 2)]

private noncomputable def rhoR1Mod2 : R1 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun r := fR1Mod2 (coordR1Equiv.symm ⟨r.1, r.2⟩)
  map_one' := by
    have h1 : coordR1Equiv.symm ⟨(1 : R1).1, (1 : R1).2⟩ = ![1, 0, 0, 0] := by
      apply coordR1Equiv.injective
      rw [coordR1Equiv.apply_symm_apply]
      ext1; exact TauTrack.GrossZagier.ofCoord_one_R1.symm
    rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [fR1Mod2]
  map_mul' r₁ r₂ := by
    set x := coordR1Equiv.symm ⟨r₁.1, r₁.2⟩
    set y := coordR1Equiv.symm ⟨r₂.1, r₂.2⟩
    have hr1 : ofCoord basisR1 x = r₁.1 := congrArg Subtype.val (coordR1Equiv.apply_symm_apply _)
    have hr2 : ofCoord basisR1 y = r₂.1 := congrArg Subtype.val (coordR1Equiv.apply_symm_apply _)
    have hxy : coordR1Equiv.symm ⟨(r₁ * r₂).1, (r₁ * r₂).2⟩ = mulR1 x y := by
      apply coordR1Equiv.injective
      rw [coordR1Equiv.apply_symm_apply]
      ext1; change (r₁.1 * r₂.1) = ofCoord basisR1 (mulR1 x y)
      rw [← hr1, ← hr2, ofCoord_mul_R1]
    rw [hxy]
    have hmul2 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 2,
        !![a0 + a3, a2; a1 + a2, a0 + a2] * !![b0 + b3, b2; b1 + b2, b0 + b2] =
        !![(a0 * b0 - 2 * a1 * b1 + a1 * b2 - 5 * a2 * b2 + 2 * a3 * b1 - a3 * b2 -
              10 * a3 * b3) +
            (a0 * b3 - a1 * b2 + a2 * b1 + a3 * b0 + a3 * b2 + a3 * b3),
           a0 * b2 + 2 * a1 * b3 + a2 * b0 + a2 * b2 - 2 * a3 * b1 + a3 * b2;
           (a0 * b1 + a1 * b0 + a1 * b3 + a2 * b1 - 5 * a2 * b3 + 5 * a3 * b2) +
            (a0 * b2 + 2 * a1 * b3 + a2 * b0 + a2 * b2 - 2 * a3 * b1 + a3 * b2),
           (a0 * b0 - 2 * a1 * b1 + a1 * b2 - 5 * a2 * b2 + 2 * a3 * b1 - a3 * b2 -
              10 * a3 * b3) +
            (a0 * b2 + 2 * a1 * b3 + a2 * b0 + a2 * b2 - 2 * a3 * b1 + a3 * b2)] := by
      decide
    simpa [fR1Mod2, mulR1] using (hmul2 (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)).symm
  map_zero' := by
    have h0 : coordR1Equiv.symm ⟨(0 : R1).1, (0 : R1).2⟩ = 0 := map_zero coordR1Equiv.symm
    rw [h0]; ext i j; fin_cases i <;> fin_cases j <;> simp [fR1Mod2]
  map_add' r₁ r₂ := by
    have hadd : coordR1Equiv.symm ⟨(r₁ + r₂).1, (r₁ + r₂).2⟩ =
        coordR1Equiv.symm ⟨r₁.1, r₁.2⟩ + coordR1Equiv.symm ⟨r₂.1, r₂.2⟩ :=
      map_add coordR1Equiv.symm ⟨r₁.1, r₁.2⟩ ⟨r₂.1, r₂.2⟩
    rw [hadd]; ext i j; fin_cases i <;> fin_cases j <;> simp [fR1Mod2] <;> ring

private lemma rhoR1Mod2_apply_ofCoord (x : Fin 4 → ℤ) :
    rhoR1Mod2 ⟨ofCoord basisR1 x, ⟨x, rfl⟩⟩ = fR1Mod2 x := by
  change fR1Mod2 (coordR1Equiv.symm (coordR1Equiv x)) = fR1Mod2 x
  rw [coordR1Equiv.symm_apply_apply]

private lemma rhoR1Mod2_spec :
    Function.Surjective rhoR1Mod2 ∧
    ∀ x : R1, rhoR1Mod2 x = 0 ↔ ∃ y : R1, x = (2 : ℤ) • y := by
  refine ⟨?_, ?_⟩
  · intro M
    let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
    let x : Fin 4 → ℤ := ![(d + b).val, (c + b).val, b.val, (a + d + b).val]
    refine ⟨⟨ofCoord basisR1 x, ⟨x, rfl⟩⟩, ?_⟩
    rw [rhoR1Mod2_apply_ofCoord]
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fR1Mod2, x, a, b, c, d]
    · calc M 1 1 + M 0 1 + (M 0 0 + M 1 1 + M 0 1)
          = M 0 0 + ((M 1 1 + M 0 1) + (M 1 1 + M 0 1)) := by ring
        _ = M 0 0 := by rw [h2, add_zero]
    · rw [add_assoc, h2, add_zero]
    · rw [add_assoc, h2, add_zero]
  · intro r
    set x := coordR1Equiv.symm ⟨r.1, r.2⟩
    constructor
    · intro h0
      have h00 : ((x 0 + x 3 : ℤ) : ZMod 2) = 0 := congrFun (congrFun h0 0) 0
      have h01 : ((x 2 : ℤ) : ZMod 2) = 0 := congrFun (congrFun h0 0) 1
      have h10 : ((x 1 + x 2 : ℤ) : ZMod 2) = 0 := congrFun (congrFun h0 1) 0
      have h11 : ((x 0 + x 2 : ℤ) : ZMod 2) = 0 := congrFun (congrFun h0 1) 1
      have hdvd : ∀ k : Fin 4, (2 : ℤ) ∣ x k := by
        intro k
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        fin_cases k
        · change (x 0 : ZMod 2) = 0; push_cast at h11; linear_combination h11 - h01
        · change (x 1 : ZMod 2) = 0; push_cast at h10; linear_combination h10 - h01
        · exact h01
        · change (x 3 : ZMod 2) = 0; push_cast at h00 h11; linear_combination h00 - h11 + h01
      let y : Fin 4 → ℤ := fun k ↦ x k / 2
      refine ⟨⟨ofCoord basisR1 y, ⟨y, rfl⟩⟩, ?_⟩
      ext1
      have hxy : x = (2 : ℤ) • y := by
        ext k; simp [y, Int.mul_ediv_cancel' (hdvd k)]
      have hr : r.1 = ofCoord basisR1 x := (congrArg Subtype.val (coordR1Equiv.apply_symm_apply _)).symm
      rw [hr, hxy]
      change ofCoord basisR1 ((2 : ℤ) • y) = (2 : ℤ) • ofCoord basisR1 y
      ext <;> simp [ofCoord_R1] <;> ring
    · rintro ⟨y, rfl⟩
      rw [map_zsmul]
      ext i j
      change (2 : ℤ) • (rhoR1Mod2 y i j) = 0
      rw [zsmul_eq_mul]
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]

private lemma exists_mat2_rep_R1_mod_2 :
    ∃ ρ : R1 →+* Matrix (Fin 2) (Fin 2) (ZMod 2),
      Function.Surjective ρ ∧
      ∀ x : R1, ρ x = 0 ↔ ∃ y : R1, x = (2 : ℤ) • y :=
  ⟨rhoR1Mod2, rhoR1Mod2_spec⟩

private def fR1ModOdd (p : ℕ) (a b : ZMod p) (x : Fin 4 → ℤ) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  let inv2 : ZMod p := (((p + 1) / 2 : ℕ) : ZMod p)
  let inv4 : ZMod p := inv2 * inv2
  let t : ZMod p := (x 0 : ZMod p) + inv2 * (x 2 : ZMod p) + inv2 * (x 3 : ZMod p)
  let u : ZMod p := (x 1 : ZMod p) - inv4 * (x 2 : ZMod p) - inv2 * (x 3 : ZMod p)
  let v : ZMod p := inv2 * (x 3 : ZMod p)
  let w : ZMod p := inv4 * (x 2 : ZMod p)
  !![t + a * v - 2 * b * w, -2 * u + 2 * b * v + 2 * a * w;
     u + b * v + a * w, t - a * v + 2 * b * w]

private lemma exists_mat2_rep_R1_mod_odd_of {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp37 : p ≠ 37)
    (a b : ZMod p) (hab : a ^ 2 + 2 * b ^ 2 = -37) :
    ∃ ρ : R1 →+* Matrix (Fin 2) (Fin 2) (ZMod p),
      (∀ x : Fin 4 → ℤ, ρ ⟨ofCoord basisR1 x, ⟨x, rfl⟩⟩ = fR1ModOdd p a b x) ∧
      Function.Surjective ρ ∧
      ∀ x : R1, ρ x = 0 ↔ ∃ y : R1, x = (p : ℤ) • y := by
  have hp_prime : Nat.Prime p := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := hp_prime.two_le; omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have h37ne : (-37 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((37 : ℕ) : ZMod p) = 0 := by linear_combination -h0
    have hdvd : p ∣ 37 := (ZMod.natCast_eq_zero_iff 37 p).mp h0'
    have h37p : Nat.Prime 37 := by decide
    exact hp37 ((Nat.prime_dvd_prime_iff_eq hp_prime h37p).mp hdvd)
  let inv2 : ZMod p := (((p + 1) / 2 : ℕ) : ZMod p)
  let inv4 : ZMod p := inv2 * inv2
  have h2inv : (2 : ZMod p) * inv2 = 1 := by
    have hodd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp_prime |>.resolve_left hp2
    have hnat : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hcast : ((2 * ((p + 1) / 2) : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := congrArg Nat.cast hnat
    push_cast at hcast
    rw [ZMod.natCast_self, zero_add] at hcast
    exact hcast
  have h4inv : (4 : ZMod p) * inv4 = 1 := by
    calc (4 : ZMod p) * (inv2 * inv2) = ((2 : ZMod p) * inv2) * ((2 : ZMod p) * inv2) := by ring
      _ = 1 * 1 := by rw [h2inv]
      _ = 1 := one_mul 1
  let tF (x : Fin 4 → ℤ) : ZMod p := (x 0 : ZMod p) + inv2 * (x 2 : ZMod p) + inv2 * (x 3 : ZMod p)
  let uF (x : Fin 4 → ℤ) : ZMod p := (x 1 : ZMod p) - inv4 * (x 2 : ZMod p) - inv2 * (x 3 : ZMod p)
  let vF (x : Fin 4 → ℤ) : ZMod p := inv2 * (x 3 : ZMod p)
  let wF (x : Fin 4 → ℤ) : ZMod p := inv4 * (x 2 : ZMod p)
  let f : (Fin 4 → ℤ) → Matrix (Fin 2) (Fin 2) (ZMod p) := fun x ↦
    !![tF x + a * vF x - 2 * b * wF x, -2 * uF x + 2 * b * vF x + 2 * a * wF x;
       uF x + b * vF x + a * wF x, tF x - a * vF x + 2 * b * wF x]
  have hinv2_eq : inv2 = 2 * inv4 := by
    have : (4 : ZMod p) * inv2 = 4 * (2 * inv4) := by
      calc (4 : ZMod p) * inv2 = 2 * (2 * inv2) := by ring
        _ = 2 := by rw [h2inv, mul_one]
        _ = 2 * (4 * inv4) := by rw [h4inv, mul_one]
        _ = 4 * (2 * inv4) := by ring
    exact mul_left_cancel₀ h4ne this
  have hinv2_val : inv2 = (2 : ZMod p)⁻¹ := eq_inv_of_mul_eq_one_right h2inv
  have hinv4_val : inv4 = (4 : ZMod p)⁻¹ := eq_inv_of_mul_eq_one_right h4inv
  have hmul_t : ∀ x y, tF (mulR1 x y) =
      tF x * tF y - 2 * uF x * uF y - 37 * vF x * vF y - 74 * wF x * wF y := fun x y ↦ by
    simp only [tF, uF, vF, wF, hinv2_val, hinv4_val, mulR1]
    push_cast
    field_simp [h2ne, h4ne]
    ring
  have hmul_u : ∀ x y, uF (mulR1 x y) =
      tF x * uF y + uF x * tF y + 37 * vF x * wF y - 37 * wF x * vF y := fun x y ↦ by
    simp only [tF, uF, vF, wF, hinv2_val, hinv4_val, mulR1]
    push_cast
    field_simp [h2ne, h4ne]
    ring
  have hmul_v : ∀ x y, vF (mulR1 x y) =
      tF x * vF y + vF x * tF y - 2 * uF x * wF y + 2 * wF x * uF y := fun x y ↦ by
    simp only [tF, uF, vF, wF, hinv2_val, hinv4_val, mulR1]
    push_cast
    field_simp [h2ne, h4ne]
    ring
  have hmul_w : ∀ x y, wF (mulR1 x y) =
      tF x * wF y + wF x * tF y + uF x * vF y - vF x * uF y := fun x y ↦ by
    simp only [tF, uF, vF, wF, hinv2_val, hinv4_val, mulR1]
    push_cast
    field_simp [h2ne, h4ne]
    ring
  have hf_zero : f 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [f, tF, uF, vF, wF]
  have hf_add : ∀ x y, f (x + y) = f x + f y := fun x y ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, tF, uF, vF, wF] <;> ring
  have hf_one : f ![1, 0, 0, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, tF, uF, vF, wF]
  have hf_mul : ∀ x y, f (mulR1 x y) = f x * f y := fun x y ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, Matrix.mul_apply, Fin.sum_univ_two, hmul_t, hmul_u, hmul_v, hmul_w]
    · linear_combination (-vF x * vF y - 2 * wF x * wF y) * hab
    · linear_combination (-2 * vF x * wF y + 2 * wF x * vF y) * hab
    · linear_combination (vF x * wF y - wF x * vF y) * hab
    · linear_combination (-vF x * vF y - 2 * wF x * wF y) * hab
  let ρ : R1 →+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun := fun r ↦ f (coordR1Equiv.symm ⟨r.1, r.2⟩)
      map_one' := by
        have h1 : coordR1Equiv.symm ⟨(1 : R1).1, (1 : R1).2⟩ = ![1, 0, 0, 0] := by
          apply coordR1Equiv.injective
          rw [coordR1Equiv.apply_symm_apply]
          ext1; exact TauTrack.GrossZagier.ofCoord_one_R1.symm
        rw [h1, hf_one]
      map_mul' := fun r₁ r₂ ↦ by
        set x := coordR1Equiv.symm ⟨r₁.1, r₁.2⟩
        set y := coordR1Equiv.symm ⟨r₂.1, r₂.2⟩
        have hr1 : ofCoord basisR1 x = r₁.1 := congrArg Subtype.val (coordR1Equiv.apply_symm_apply _)
        have hr2 : ofCoord basisR1 y = r₂.1 := congrArg Subtype.val (coordR1Equiv.apply_symm_apply _)
        have hxy : coordR1Equiv.symm ⟨(r₁ * r₂).1, (r₁ * r₂).2⟩ = mulR1 x y := by
          apply coordR1Equiv.injective
          rw [coordR1Equiv.apply_symm_apply]
          ext1; change (r₁.1 * r₂.1) = ofCoord basisR1 (mulR1 x y)
          rw [← hr1, ← hr2, ofCoord_mul_R1]
        rw [hxy, hf_mul]
      map_zero' := by
        have h0 : coordR1Equiv.symm ⟨(0 : R1).1, (0 : R1).2⟩ = 0 := map_zero coordR1Equiv.symm
        rw [h0, hf_zero]
      map_add' := fun r₁ r₂ ↦ by
        have hadd : coordR1Equiv.symm ⟨(r₁ + r₂).1, (r₁ + r₂).2⟩ =
            coordR1Equiv.symm ⟨r₁.1, r₁.2⟩ + coordR1Equiv.symm ⟨r₂.1, r₂.2⟩ :=
          map_add coordR1Equiv.symm ⟨r₁.1, r₁.2⟩ ⟨r₂.1, r₂.2⟩
        rw [hadd, hf_add] }
  refine ⟨ρ, fun x ↦ ?_, ?_, ?_⟩
  · change f (coordR1Equiv.symm (coordR1Equiv x)) = fR1ModOdd p a b x
    rw [coordR1Equiv.symm_apply_apply]; rfl
  · intro M
    let t := inv2 * (M 0 0 + M 1 1)
    let r := inv2 * (M 0 0 - M 1 1)
    let s := inv4 * (M 0 1 + 2 * M 1 0)
    let inv37 := (-37 : ZMod p)⁻¹
    have h37inv : (-37 : ZMod p) * inv37 = 1 := mul_inv_cancel₀ h37ne
    let v := inv37 * (a * r + 2 * b * s)
    let w := inv37 * (-b * r + a * s)
    let u := M 1 0 - b * v - a * w
    let x : Fin 4 → ℤ := ![(t - 2 * w - v).val, (u + w + v).val, (4 * w).val, (2 * v).val]
    refine ⟨⟨ofCoord basisR1 x, ⟨x, rfl⟩⟩, ?_⟩
    have hx : coordR1Equiv.symm ⟨ofCoord basisR1 x, ⟨x, rfl⟩⟩ = x :=
      coordR1Equiv.symm_apply_apply x
    change f (coordR1Equiv.symm ⟨ofCoord basisR1 x, ⟨x, rfl⟩⟩) = M
    rw [hx]
    have ht : tF x = t := by
      simp [tF, hinv2_val, x]
      field_simp [h2ne]; ring
    have hu : uF x = u := by
      simp [uF, hinv2_val, hinv4_val, x]
      field_simp [h2ne, h4ne]; ring
    have hv : vF x = v := by
      simp [vF, hinv2_val, x]
      field_simp [h2ne]
    have hw : wF x = w := by
      simp [wF, hinv4_val, x]
      field_simp [h4ne]
    have hrv : a * v - 2 * b * w = r := by
      simp only [v, w]
      linear_combination r * inv37 * hab + r * h37inv
    have hsw : b * v + a * w = s := by
      simp only [v, w]
      linear_combination s * inv37 * hab + s * h37inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, ht, hu, hv, hw]
    · rw [show t + a * v - 2 * b * w = t + (a * v - 2 * b * w) by ring, hrv]
      simp only [t, r, hinv2_val]; field_simp [h2ne]; ring
    · simp only [u]; linear_combination 4 * hsw + (M 0 1 + 2 * M 1 0) * h4inv
    · simp only [u]; ring
    · rw [show t - a * v + 2 * b * w = t - (a * v - 2 * b * w) by ring, hrv]
      simp only [t, r, hinv2_val]; field_simp [h2ne]; ring
  · intro r
    set x := coordR1Equiv.symm ⟨r.1, r.2⟩
    constructor
    · intro h0
      have h00 : tF x + a * vF x - 2 * b * wF x = 0 := congrFun (congrFun h0 0) 0
      have h01 : -2 * uF x + 2 * b * vF x + 2 * a * wF x = 0 := congrFun (congrFun h0 0) 1
      have h10 : uF x + b * vF x + a * wF x = 0 := congrFun (congrFun h0 1) 0
      have h11 : tF x - a * vF x + 2 * b * wF x = 0 := congrFun (congrFun h0 1) 1
      have ht0 : tF x = 0 := by
        have : (2 : ZMod p) * tF x = 0 := by linear_combination h00 + h11
        exact (mul_eq_zero.mp this).resolve_left h2ne
      have hr0 : a * vF x - 2 * b * wF x = 0 := by linear_combination h00 - ht0
      have hs0 : b * vF x + a * wF x = 0 := by
        have : (4 : ZMod p) * (b * vF x + a * wF x) = 0 := by linear_combination h01 + 2 * h10
        exact (mul_eq_zero.mp this).resolve_left h4ne
      have hv0 : vF x = 0 := by
        have : (-37 : ZMod p) * vF x = 0 := by
          linear_combination a * hr0 + 2 * b * hs0 - vF x * hab
        exact (mul_eq_zero.mp this).resolve_left h37ne
      have hw0 : wF x = 0 := by
        have : (-37 : ZMod p) * wF x = 0 := by
          linear_combination -b * hr0 + a * hs0 - wF x * hab
        exact (mul_eq_zero.mp this).resolve_left h37ne
      have hu0 : uF x = 0 := by linear_combination h10 - b * hv0 - a * hw0
      have hdvd : ∀ k : Fin 4, (p : ℤ) ∣ x k := by
        intro k
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [tF, uF, vF, wF, hinv2_val, hinv4_val] at ht0 hu0 hv0 hw0
        have hx2 : (x 2 : ZMod p) = 0 := by
          have : (4 : ZMod p) * ((4 : ZMod p)⁻¹ * (x 2 : ZMod p)) = 0 := by rw [hw0, mul_zero]
          rwa [← mul_assoc, mul_inv_cancel₀ h4ne, one_mul] at this
        have hx3 : (x 3 : ZMod p) = 0 := by
          have : (2 : ZMod p) * ((2 : ZMod p)⁻¹ * (x 3 : ZMod p)) = 0 := by rw [hv0, mul_zero]
          rwa [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul] at this
        fin_cases k
        · simpa [hx2, hx3] using ht0
        · simpa [hx2, hx3] using hu0
        · exact hx2
        · exact hx3
      let y : Fin 4 → ℤ := fun k ↦ x k / p
      refine ⟨⟨ofCoord basisR1 y, ⟨y, rfl⟩⟩, ?_⟩
      ext1
      have hxy : x = (p : ℤ) • y := by
        ext k; simp [y, Int.mul_ediv_cancel' (hdvd k)]
      have hr : r.1 = ofCoord basisR1 x := (congrArg Subtype.val (coordR1Equiv.apply_symm_apply _)).symm
      rw [hr, hxy]
      change ofCoord basisR1 ((p : ℤ) • y) = (p : ℤ) • ofCoord basisR1 y
      ext <;> simp [ofCoord_R1] <;> ring
    · rintro ⟨y, rfl⟩
      rw [map_zsmul]
      ext i j; simp

private lemma exists_mat2_rep_R1_mod_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp37 : p ≠ 37) :
    ∃ ρ : R1 →+* Matrix (Fin 2) (Fin 2) (ZMod p),
      Function.Surjective ρ ∧
      ∀ x : R1, ρ x = 0 ↔ ∃ y : R1, x = (p : ℤ) • y := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_two_sq_eq_neg_37 (p := p) hp2
  obtain ⟨ρ, _, hsurj, hker⟩ := exists_mat2_rep_R1_mod_odd_of hp2 hp37 a b hab
  exact ⟨ρ, hsurj, hker⟩

lemma exists_mat2_rep_R1_mod_p {p : ℕ} [Fact p.Prime] (hp37 : p ≠ 37) :
    ∃ ρ : R1 →+* Matrix (Fin 2) (Fin 2) (ZMod p),
      Function.Surjective ρ ∧
      ∀ x : R1, ρ x = 0 ↔ ∃ y : R1, x = (p : ℤ) • y := by
  by_cases hp2 : p = 2
  · subst hp2; exact exists_mat2_rep_R1_mod_2
  · exact exists_mat2_rep_R1_mod_odd hp2 hp37


/-! ### Minkowski's bound for left `R₁`-ideals -/

private noncomputable def T37 (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 + x 2 / 2 + x 3 / 2,
    Real.sqrt 2 * (x 1 - x 2 / 4 - x 3 / 2),
    Real.sqrt 37 * (x 3 / 2),
    Real.sqrt 74 * (x 2 / 4)]

private lemma sum_sq_T37 (x : Fin 4 → ℤ) :
    ∑ i : Fin 4, (T37 (fun j ↦ (x j : ℝ)) i) ^ 2 = (nrd (ofCoord basisR1 x) : ℝ) := by
  have h : nrd (ofCoord basisR1 x) =
      ((x 0 : ℚ) + x 2 / 2 + x 3 / 2) ^ 2 +
      2 * ((x 1 : ℚ) - x 2 / 4 - x 3 / 2) ^ 2 +
      37 * ((x 3 : ℚ) / 2) ^ 2 +
      74 * ((x 2 : ℚ) / 4) ^ 2 := by
    rw [nrd_B37, ofCoord_R1]
  rw [h]; push_cast
  simp [Fin.sum_univ_four, T37, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 74)]

private lemma det_T37_basis :
    |(Matrix.of (fun i : Fin 4 ↦ T37 (Pi.single i 1))).det| = 37 / 4 := by
  have hdet : (Matrix.of (fun i : Fin 4 ↦ T37 (Pi.single i 1))).det = -(37 / 4) := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove, T37,
      Pi.single_apply, Fin.isValue]
    norm_num
    have h74 : Real.sqrt 2 * (Real.sqrt 37 * Real.sqrt 74) = 74 := by
      calc Real.sqrt 2 * (Real.sqrt 37 * Real.sqrt 74)
          = (Real.sqrt 2 * Real.sqrt 37) * Real.sqrt 74 := by ring
        _ = Real.sqrt (2 * 37) * Real.sqrt 74 := by rw [← Real.sqrt_mul (by norm_num)]
        _ = Real.sqrt 74 * Real.sqrt 74 := by norm_num
        _ = 74 := Real.mul_self_sqrt (by norm_num)
    linarith
  rw [hdet, abs_neg, abs_of_pos (by norm_num)]

private noncomputable def T37Lin : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.ofBijective
    { toFun := T37
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [T37] <;> ring
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp [T37] <;> ring }
    (by
      have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hne37 : Real.sqrt 37 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hne74 : Real.sqrt 74 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      constructor
      · intro a b h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        have h3 := congrFun h 3
        simp only [LinearMap.coe_mk, AddHom.coe_mk, T37, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3
        have ha3 : a 3 = b 3 := by
          have := mul_left_cancel₀ hne37 h2; linarith
        have ha2 : a 2 = b 2 := by
          have := mul_left_cancel₀ hne74 h3; linarith
        have ha1 : a 1 = b 1 := by
          have := mul_left_cancel₀ hne2 h1; linarith
        have ha0 : a 0 = b 0 := by linarith
        ext i; fin_cases i <;> assumption
      · intro y
        let x2 := 4 * y 3 / Real.sqrt 74
        let x3 := 2 * y 2 / Real.sqrt 37
        let x1 := y 1 / Real.sqrt 2 + x2 / 4 + x3 / 2
        let x0 := y 0 - x2 / 2 - x3 / 2
        refine ⟨![x0, x1, x2, x3], ?_⟩
        ext i
        fin_cases i
        · simp [T37, x0, x1, x2, x3]; ring
        · simp [T37, x0, x1, x2, x3]; field_simp [hne2]; ring
        · simp [T37, x0, x1, x2, x3]; field_simp [hne37]
        · simp [T37, x0, x1, x2, x3]; field_simp [hne74])

private lemma det_mulR1_left (v : Fin 4 → ℤ) :
    (Matrix.of (fun i j : Fin 4 ↦ ((mulR1 (Pi.single i 1) v j : ℤ) : ℝ))).det =
      (nrd (ofCoord basisR1 v) : ℝ) ^ 2 := by
  have hq : nrd (ofCoord basisR1 v) =
      ((v 0 : ℚ) + v 2 / 2 + v 3 / 2) ^ 2 +
      2 * ((v 1 : ℚ) - v 2 / 4 - v 3 / 2) ^ 2 +
      37 * ((v 3 : ℚ) / 2) ^ 2 +
      74 * ((v 2 : ℚ) / 4) ^ 2 := by
    rw [nrd_B37, ofCoord_R1]
  rw [hq]; push_cast
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.sum_univ_one, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove, mulR1,
    Pi.single_apply, Fin.isValue]
  norm_num
  ring


private def leftMulR1Hom (v : Fin 4 → ℤ) : (Fin 4 → ℤ) →+ (Fin 4 → ℤ) where
  toFun u := mulR1 u v
  map_zero' := by ext i; fin_cases i <;> simp [mulR1]
  map_add' a b := by ext i; fin_cases i <;> simp [mulR1] <;> ring

private lemma leftMulR1Hom_eq (u v : Fin 4 → ℤ) :
    ofCoord basisR1 (leftMulR1Hom v u) = ofCoord basisR1 u * ofCoord basisR1 v :=
  (ofCoord_mul_R1 u v).symm

private lemma leftMulR1Hom_injective {v : Fin 4 → ℤ} (hv : v ≠ 0) :
    Function.Injective (leftMulR1Hom v) := by
  intro a b h
  have h1 : (ofCoord basisR1 a - ofCoord basisR1 b) * ofCoord basisR1 v = 0 := by
    rw [sub_mul, ← leftMulR1Hom_eq, ← leftMulR1Hom_eq, h, sub_self]
  have hv' : ofCoord basisR1 v ≠ 0 := fun h0 ↦
    hv (ofCoord_R1_37_injective (by simpa [ofCoord_R1] using h0))
  have hab : ofCoord basisR1 a = ofCoord basisR1 b :=
    sub_eq_zero.mp ((mul_eq_zero_B37 h1).resolve_right hv')
  exact ofCoord_R1_37_injective hab

private lemma minkowski_R1 (I : AddSubgroup B37) (hI_le : I ≤ R1.toAddSubgroup)
    (hI_mul : ∀ r ∈ R1, ∀ x ∈ I, r * x ∈ I) (hI_ne : I ≠ ⊥) :
    let I_coord : AddSubgroup (Fin 4 → ℤ) :=
      (I.addSubgroupOf R1.toAddSubgroup).map coordR1Equiv.symm.toAddMonoidHom
    ∃ v : Fin 4 → ℤ, v ≠ 0 ∧ ofCoord basisR1 v ∈ I ∧
      (leftMulR1Hom v).range.relIndex I_coord < 36 := by
  intro I_coord
  have hI_ne' : ∃ x ∈ I, x ≠ 0 := by
    by_contra h; push Not at h
    apply hI_ne; ext x
    simp only [AddSubgroup.mem_bot]
    exact ⟨fun hx ↦ h x hx, fun h0 ↦ h0 ▸ I.zero_mem⟩
  obtain ⟨x₀, hx₀I, hx₀0⟩ := hI_ne'
  obtain ⟨v₀, hv₀_eq⟩ := (show x₀ ∈ R1 from hI_le hx₀I)
  have hv₀0 : v₀ ≠ 0 := fun h0 ↦ hx₀0 (by
    rw [← hv₀_eq, h0]; ext <;> simp [ofCoord_R1])
  have hv₀_mem : v₀ ∈ I_coord := by
    refine ⟨⟨x₀, hI_le hx₀I⟩, hx₀I, ?_⟩
    apply coordR1Equiv.injective
    change coordR1Equiv (coordR1Equiv.symm ⟨x₀, hI_le hx₀I⟩) = coordR1Equiv v₀
    rw [coordR1Equiv.apply_symm_apply]
    ext1; exact hv₀_eq.symm
  let intToReal : (Fin 4 → ℤ) →+ (Fin 4 → ℝ) :=
    { toFun := fun v i ↦ (v i : ℝ)
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp }
  let embed : (Fin 4 → ℤ) →+ (Fin 4 → ℝ) := T37Lin.toAddMonoidHom.comp intToReal
  have hembed_inj : Function.Injective embed := by
    intro a b h
    have h1 : intToReal a = intToReal b := T37Lin.injective h
    ext i
    have hi : (a i : ℝ) = (b i : ℝ) := congrFun h1 i
    exact_mod_cast hi
  let L₀ : AddSubgroup (Fin 4 → ℝ) := AddSubgroup.map embed ⊤
  let b₀ : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := (Pi.basisFun ℝ (Fin 4)).map T37Lin
  have hb₀_apply : ∀ i, b₀ i = T37 (Pi.single i 1) := fun i ↦ by
    simp [b₀, Pi.basisFun_apply]; rfl
  have hL₀_span : L₀ = Submodule.toAddSubgroup (Submodule.span ℤ (Set.range b₀)) := by
    ext y
    simp only [L₀, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and,
      Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun, hb₀_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      have hv : intToReal v = ∑ i : Fin 4, v i • (Pi.single i 1 : Fin 4 → ℝ) := by
        ext k; simp [intToReal, Pi.single_apply, Finset.sum_apply]
      simp only [embed, AddMonoidHom.coe_comp, Function.comp_apply, hv, map_sum, map_zsmul]
      rfl
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      have hc : intToReal c = ∑ i : Fin 4, c i • (Pi.single i 1 : Fin 4 → ℝ) := by
        ext k; simp [intToReal, Pi.single_apply, Finset.sum_apply]
      simp only [embed, AddMonoidHom.coe_comp, Function.comp_apply, hc, map_sum, map_zsmul]
      rfl
  let F₀ := ZSpan.fundamentalDomain b₀
  have : Countable L₀ := by
    have : Countable (⊤ : AddSubgroup (Fin 4 → ℤ)) := inferInstance
    exact Function.Surjective.countable (f := fun u : (⊤ : AddSubgroup (Fin 4 → ℤ)) ↦
      (⟨embed u.1, ⟨u.1, u.2, rfl⟩⟩ : L₀)) (fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩)
  have hF₀ : MeasureTheory.IsAddFundamentalDomain L₀ F₀ := by
    rw [hL₀_span]; exact ZSpan.isAddFundamentalDomain b₀ MeasureTheory.volume
  have hvol₀ : MeasureTheory.volume F₀ = ENNReal.ofReal (37 / 4) := by
    rw [ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of b₀ = Matrix.of (fun i : Fin 4 ↦ T37 (Pi.single i 1)) := by
      ext i j; simp [hb₀_apply]
    rw [hmat, det_T37_basis]
  have hsub_le : ∀ v ∈ I_coord, (leftMulR1Hom v).range ≤ I_coord := by
    intro v hv y hy
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨⟨x, hxR1⟩, hxI, hxv⟩ := hv
    have hxv' : ofCoord basisR1 v = x := by
      have h1 : coordR1Equiv (coordR1Equiv.symm ⟨x, hxR1⟩) = coordR1Equiv v := congrArg coordR1Equiv hxv
      rw [coordR1Equiv.apply_symm_apply] at h1
      exact (congrArg Subtype.val h1).symm
    refine ⟨⟨ofCoord basisR1 (leftMulR1Hom v u), ⟨leftMulR1Hom v u, rfl⟩⟩, ?_, ?_⟩
    · change ofCoord basisR1 (leftMulR1Hom v u) ∈ I
      rw [leftMulR1Hom_eq, hxv']
      exact hI_mul (ofCoord basisR1 u) ⟨u, rfl⟩ x hxI
    · exact coordR1Equiv.symm_apply_apply (leftMulR1Hom v u)
  have hfinite_of_le_nsmul : ∀ (L : AddSubgroup (Fin 4 → ℤ)) (d : ℕ), 0 < d →
      (∀ u : Fin 4 → ℤ, d • u ∈ L) → L.FiniteIndex := by
    intro L d hd hdu
    have : NeZero d := ⟨hd.ne'⟩
    let f : (Fin 4 → ZMod d) → ((Fin 4 → ℤ) ⧸ L) := fun r ↦
      QuotientAddGroup.mk' L (fun i ↦ (r i).val)
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective L q
      refine ⟨fun i ↦ (u i : ZMod d), ?_⟩
      dsimp only [f]
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      have hdiff : (-(fun i ↦ ((u i : ZMod d).val : ℤ)) + u) =
          d • (fun i ↦ (u i - ((u i : ZMod d).val : ℤ)) / (d : ℤ)) := by
        ext i
        have hdvd : (d : ℤ) ∣ u i - ((u i : ZMod d).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, sub_self]
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
        rw [Int.mul_ediv_cancel' hdvd]; ring
      rw [hdiff]; exact hdu _
    have : Finite ((Fin 4 → ℤ) ⧸ L) := Finite.of_surjective f hsurj
    exact ⟨Nat.card_pos.ne'⟩
  have hrange_fin : ∀ v : Fin 4 → ℤ, v ≠ 0 → (leftMulR1Hom v).range.FiniteIndex := by
    intro v hv
    have hx0 : ofCoord basisR1 v ≠ 0 := fun h0 ↦
      hv (ofCoord_R1_37_injective (by simpa [ofCoord_R1] using h0))
    have hn_pos : 0 < nrd (ofCoord basisR1 v) := nrd_pos_B37 hx0
    obtain ⟨m, hm⟩ := nrd_mem_O37_int 0 ⟨v, rfl⟩
    have hm_pos : 0 < m := by exact_mod_cast hm ▸ hn_pos
    let d : ℕ := m.toNat
    have hd : 0 < d := Int.lt_toNat.mpr hm_pos
    have hnd : (nrd (ofCoord basisR1 v) : ℚ) = d := by
      rw [hm]; exact_mod_cast (Int.toNat_of_nonneg hm_pos.le).symm
    refine hfinite_of_le_nsmul _ d hd fun u ↦ ?_
    obtain ⟨vs, hvs⟩ := star_mem_R1_37 ⟨v, rfl⟩
    refine ⟨mulR1 u vs, ?_⟩
    apply ofCoord_R1_37_injective
    rw [leftMulR1Hom_eq, ← ofCoord_mul_R1, hvs, mul_assoc, star_mul_self_B37, hnd]
    ext <;> simp [ofCoord_R1] <;> ring
  have hcard_map_embed : ∀ K : AddSubgroup (Fin 4 → ℤ),
      let K_real : AddSubgroup (Fin 4 → ℝ) := K.map embed
      Nat.card (L₀ ⧸ K_real.addSubgroupOf L₀) = Nat.card ((Fin 4 → ℤ) ⧸ K) := by
    intro K K_real
    let φ : (Fin 4 → ℤ) →+ (L₀ ⧸ K_real.addSubgroupOf L₀) :=
      (QuotientAddGroup.mk' (K_real.addSubgroupOf L₀)).comp
        ({ toFun := fun u ↦ ⟨embed u, ⟨u, AddSubgroup.mem_top _, rfl⟩⟩
           map_zero' := Subtype.ext embed.map_zero
           map_add' := fun a b ↦ Subtype.ext (embed.map_add a b) } : (Fin 4 → ℤ) →+ L₀)
    have hφ_surj : Function.Surjective φ := by
      intro q
      obtain ⟨⟨y, ⟨u, _, rfl⟩⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (K_real.addSubgroupOf L₀) q
      exact ⟨u, rfl⟩
    have hφ_ker : φ.ker = K := by
      ext u
      simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, K_real, AddSubgroup.mem_map]
      exact ⟨fun ⟨w, hw, hwe⟩ ↦ hembed_inj hwe ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
    rw [← hφ_ker]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv).symm
  have hrange_index : ∀ v : Fin 4 → ℤ, v ≠ 0 →
      (leftMulR1Hom v).range.FiniteIndex ∧
      ((leftMulR1Hom v).range.index : ℝ) = (nrd (ofCoord basisR1 v) : ℝ) ^ 2 := by
    intro v hv
    have hfin := hrange_fin v hv
    refine ⟨hfin, ?_⟩
    let Mv : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of (fun i j : Fin 4 ↦ ((mulR1 (Pi.single i 1) v j : ℤ) : ℝ))
    have hdet_Mv : Mv.det = (nrd (ofCoord basisR1 v) : ℝ) ^ 2 := det_mulR1_left v
    have hdet_ne : Mv.det ≠ 0 := by
      rw [hdet_Mv]
      have hx : ofCoord basisR1 v ≠ 0 := fun h0 ↦
        hv (ofCoord_R1_37_injective (by simpa [ofCoord_R1] using h0))
      exact pow_ne_zero 2 (by exact_mod_cast ne_of_gt (nrd_pos_B37 hx))
    let Mv_equiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
      (Matrix.toLin' (Matrix.transpose Mv)).equivOfDetNeZero
        (by rw [LinearMap.det_toLin', Matrix.det_transpose]; exact hdet_ne)
    let bv : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := (Pi.basisFun ℝ (Fin 4)).map (Mv_equiv.trans T37Lin)
    have hbv_apply : ∀ i : Fin 4, bv i = embed (leftMulR1Hom v (Pi.single i 1)) := fun i ↦ by
      simp only [bv, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply, Mv_equiv,
        embed, AddMonoidHom.coe_comp, Function.comp_apply, leftMulR1Hom]
      change T37Lin (Matrix.mulVec (Matrix.transpose Mv) (Pi.single i 1)) =
        T37Lin (intToReal (mulR1 (Pi.single i 1) v))
      congr 1; ext j; simp [Mv, Matrix.mulVec_single, intToReal]
    let Lv_real : AddSubgroup (Fin 4 → ℝ) := (leftMulR1Hom v).range.map embed
    have : Countable Lv_real :=
      Function.Surjective.countable (f := fun u : (leftMulR1Hom v).range ↦
        (⟨embed u.1, ⟨u.1, u.2, rfl⟩⟩ : Lv_real)) (fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hLv_span : Lv_real = Submodule.toAddSubgroup (Submodule.span ℤ (Set.range bv)) := by
      ext y
      simp only [Lv_real, AddSubgroup.mem_map, AddMonoidHom.mem_range,
        Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun, hbv_apply]
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨u, ?_⟩
        have hu : u = ∑ i : Fin 4, u i • (Pi.single i 1 : Fin 4 → ℤ) := by
          ext k; simp [Pi.single_apply, Finset.sum_apply]
        conv_rhs => rw [hu]
        simp only [map_sum, map_zsmul]
      · rintro ⟨u, rfl⟩
        refine ⟨leftMulR1Hom v u, ⟨u, rfl⟩, ?_⟩
        have hu : u = ∑ i : Fin 4, u i • (Pi.single i 1 : Fin 4 → ℤ) := by
          ext k; simp [Pi.single_apply, Finset.sum_apply]
        conv_lhs => rw [hu]
        simp only [map_sum, map_zsmul]
    have hFv : MeasureTheory.IsAddFundamentalDomain Lv_real (ZSpan.fundamentalDomain bv) := by
      rw [hLv_span]; exact ZSpan.isAddFundamentalDomain bv MeasureTheory.volume
    have hLv_le : Lv_real ≤ L₀ := fun _ ⟨u, _, h⟩ ↦ ⟨u, AddSubgroup.mem_top _, h⟩
    have hfin_q : Finite (L₀ ⧸ Lv_real.addSubgroupOf L₀) := by
      have hcard := hcard_map_embed (leftMulR1Hom v).range
      have hpos : 0 < Nat.card ((Fin 4 → ℤ) ⧸ (leftMulR1Hom v).range) :=
        Nat.pos_of_ne_zero hfin.index_ne_zero
      exact Nat.finite_of_card_ne_zero (hcard ▸ hpos.ne')
    have hvol_eq := fundamentalDomain_sublattice_measure hFv hF₀ hLv_le
    rw [hcard_map_embed, hvol₀, ZSpan.volume_fundamentalDomain] at hvol_eq
    have hmat_bv : Matrix.of bv = Mv * Matrix.of (fun i : Fin 4 ↦ T37 (Pi.single i 1)) := by
      ext i j
      simp only [Matrix.of_apply, hbv_apply, embed, AddMonoidHom.coe_comp, Function.comp_apply,
        leftMulR1Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mul_apply, Mv]
      have hlin : intToReal (mulR1 (Pi.single i 1) v) =
          ∑ k : Fin 4, ((mulR1 (Pi.single i 1) v k : ℤ) : ℝ) • (Pi.single k 1 : Fin 4 → ℝ) := by
        ext l; simp [intToReal, Pi.single_apply, Finset.sum_apply]
      rw [hlin, map_sum]
      simp only [Finset.sum_apply, LinearMap.toAddMonoidHom_coe, map_smul, Pi.smul_apply,
        smul_eq_mul]
      rfl
    have hvol_v : MeasureTheory.volume (ZSpan.fundamentalDomain bv) =
        ENNReal.ofReal ((nrd (ofCoord basisR1 v) : ℝ) ^ 2 * (37 / 4)) := by
      rw [ZSpan.volume_fundamentalDomain, hmat_bv, Matrix.det_mul, abs_mul, hdet_Mv,
        abs_of_nonneg (sq_nonneg _), det_T37_basis]
    have hvol_eq' := fundamentalDomain_sublattice_measure hFv hF₀ hLv_le
    rw [hcard_map_embed, hvol₀, hvol_v] at hvol_eq'
    have hcard_idx : Nat.card ((Fin 4 → ℤ) ⧸ (leftMulR1Hom v).range) =
        (leftMulR1Hom v).range.index := rfl
    rw [hcard_idx] at hvol_eq'
    have hvol_real : (nrd (ofCoord basisR1 v) : ℝ) ^ 2 * (37 / 4) =
        ((leftMulR1Hom v).range.index : ℝ) * (37 / 4) := by
      have h1 : ENNReal.ofReal ((nrd (ofCoord basisR1 v) : ℝ) ^ 2 * (37 / 4)) =
          ENNReal.ofReal (((leftMulR1Hom v).range.index : ℝ) * (37 / 4)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        exact hvol_eq'
      exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp h1
    linarith
  have : (leftMulR1Hom v₀).range.FiniteIndex := (hrange_index v₀ hv₀0).1
  have hLv₀_le : (leftMulR1Hom v₀).range ≤ I_coord := hsub_le v₀ hv₀_mem
  have : I_coord.FiniteIndex := AddSubgroup.finiteIndex_of_le hLv₀_le
  let k : ℕ := I_coord.index
  have hk_pos : 0 < k := Nat.card_pos
  have hfinrank : Module.finrank ℤ I_coord.toIntSubmodule = 4 := by
    have hle : Module.finrank ℤ I_coord.toIntSubmodule ≤ 4 := by
      simpa using Submodule.finrank_le I_coord.toIntSubmodule
    have hge : 4 ≤ Module.finrank ℤ I_coord.toIntSubmodule := by
      let f : (Fin 4 → ℤ) →ₗ[ℤ] I_coord.toIntSubmodule :=
        { toFun := fun u ↦ ⟨leftMulR1Hom v₀ u, hLv₀_le ⟨u, rfl⟩⟩
          map_add' := fun a b ↦ Subtype.ext ((leftMulR1Hom v₀).map_add a b)
          map_smul' := fun c a ↦ Subtype.ext (by
            change leftMulR1Hom v₀ (c • a) = c • leftMulR1Hom v₀ a
            ext i; fin_cases i <;> simp [leftMulR1Hom, mulR1] <;> ring) }
      have hfinj : Function.Injective f := fun a b h ↦
        leftMulR1Hom_injective hv₀0 (congrArg Subtype.val h)
      simpa using LinearMap.finrank_le_finrank_of_injective hfinj
    omega
  let bI : Module.Basis (Fin 4) ℤ I_coord.toIntSubmodule :=
    (Module.Free.chooseBasis ℤ I_coord.toIntSubmodule).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_chooseBasisIndex, hfinrank]))
  let bI_real : Fin 4 → (Fin 4 → ℝ) := fun i ↦ embed (bI i : Fin 4 → ℤ)
  have hbI_top : ⊤ ≤ Submodule.span ℝ (Set.range bI_real) := by
    intro y _
    have hy_span : y ∈ Submodule.span ℝ (Set.range b₀) := by simp [b₀.span_eq]
    refine Submodule.span_le.mpr ?_ hy_span
    rintro _ ⟨i, rfl⟩
    have hki : k • (Pi.single i 1 : Fin 4 → ℤ) ∈ I_coord :=
      I_coord.nsmul_index_mem (Pi.single i 1)
    have hki_sub : (⟨k • (Pi.single i 1 : Fin 4 → ℤ), hki⟩ : I_coord.toIntSubmodule) ∈
        Submodule.span ℤ (Set.range bI) := bI.mem_span _
    rw [Submodule.mem_span_range_iff_exists_fun] at hki_sub
    obtain ⟨c, hc⟩ := hki_sub
    have hc_val : k • (Pi.single i 1 : Fin 4 → ℤ) = ∑ j : Fin 4, c j • (bI j : Fin 4 → ℤ) := by
      have := congrArg Subtype.val hc; simpa using this.symm
    have hlin (a : ℤ) (w : Fin 4 → ℤ) : embed (a • w) = (a : ℝ) • embed w := by
      have h1 : intToReal (a • w) = (a : ℝ) • intToReal w := by ext t; simp [intToReal]
      change T37Lin (intToReal (a • w)) = (a : ℝ) • T37Lin (intToReal w)
      rw [h1, map_smul]
    have hem_val : (k : ℝ) • b₀ i = ∑ j : Fin 4, (c j : ℝ) • bI_real j := by
      have h1 := congrArg embed hc_val
      have h2 : embed (k • (Pi.single i 1 : Fin 4 → ℤ)) = (k : ℝ) • b₀ i := by
        have h3 : intToReal (k • (Pi.single i 1 : Fin 4 → ℤ)) = (k : ℝ) • (Pi.single i 1 : Fin 4 → ℝ) := by
          ext t; by_cases ht : t = i <;> simp [intToReal, ht]
        change T37Lin (intToReal (k • (Pi.single i 1 : Fin 4 → ℤ))) = (k : ℝ) • b₀ i
        rw [h3, map_smul, hb₀_apply]; rfl
      rw [h2, map_sum] at h1; simp_rw [hlin] at h1; exact h1
    have hmem_sum : ∑ j : Fin 4, (c j : ℝ) • bI_real j ∈ Submodule.span ℝ (Set.range bI_real) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hem_val] at hmem_sum
    exact (Submodule.smul_mem_iff _ (by positivity : (k : ℝ) ≠ 0)).mp hmem_sum
  let b_real : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
    Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hbI_top (by simp)) hbI_top
  let LI : AddSubgroup (Fin 4 → ℝ) := I_coord.map embed
  have : Countable LI :=
    Function.Surjective.countable (f := fun u : I_coord ↦ (⟨embed u.1, ⟨u.1, u.2, rfl⟩⟩ : LI))
      (fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩)
  have hLI_le : LI ≤ L₀ := fun _ ⟨u, _, h⟩ ↦ ⟨u, AddSubgroup.mem_top _, h⟩
  have hLI_fin_q : Finite (L₀ ⧸ LI.addSubgroupOf L₀) := by
    have hcard := hcard_map_embed I_coord
    have hpos : 0 < Nat.card ((Fin 4 → ℤ) ⧸ I_coord) := Nat.card_pos
    exact Nat.finite_of_card_ne_zero (hcard ▸ hpos.ne')
  have hLI_eq_span : LI = Submodule.toAddSubgroup (Submodule.span ℤ (Set.range b_real)) := by
    ext y
    simp only [LI, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun]
    have hlin (a : ℤ) (w : Fin 4 → ℤ) : embed (a • w) = (a : ℝ) • embed w := by
      have h1 : intToReal (a • w) = (a : ℝ) • intToReal w := by ext i; simp [intToReal]
      change T37Lin (intToReal (a • w)) = (a : ℝ) • T37Lin (intToReal w)
      rw [h1, map_smul]
    constructor
    · rintro ⟨u, huI, rfl⟩
      have hu_span : (⟨u, huI⟩ : I_coord.toIntSubmodule) ∈ Submodule.span ℤ (Set.range bI) :=
        bI.mem_span _
      rw [Submodule.mem_span_range_iff_exists_fun] at hu_span
      obtain ⟨c, hc⟩ := hu_span
      have hc_val : u = ∑ j : Fin 4, c j • (bI j : Fin 4 → ℤ) := by
        simpa using (congrArg Subtype.val hc).symm
      refine ⟨c, ?_⟩
      rw [hc_val, map_sum]; simp_rw [hlin]
      simp only [b_real, Module.Basis.coe_mk, bI_real]
      exact Finset.sum_congr rfl fun j _ ↦ (Int.cast_smul_eq_zsmul ℝ (c j) _).symm
    · rintro ⟨c, rfl⟩
      refine ⟨∑ j : Fin 4, c j • (bI j : Fin 4 → ℤ),
        I_coord.sum_mem fun j _ ↦ I_coord.zsmul_mem (bI j).2 _, ?_⟩
      rw [map_sum]; simp_rw [hlin]
      simp only [b_real, Module.Basis.coe_mk, bI_real]
      exact Finset.sum_congr rfl fun j _ ↦ Int.cast_smul_eq_zsmul ℝ (c j) _
  let FI := ZSpan.fundamentalDomain b_real
  have hFI : MeasureTheory.IsAddFundamentalDomain LI FI := by
    rw [hLI_eq_span]; exact ZSpan.isAddFundamentalDomain b_real MeasureTheory.volume
  have hvol_I : MeasureTheory.volume FI = ENNReal.ofReal ((k : ℝ) * (37 / 4)) := by
    have h := fundamentalDomain_sublattice_measure hFI hF₀ hLI_le
    rw [hcard_map_embed, hvol₀] at h
    have hk_eq : Nat.card ((Fin 4 → ℤ) ⧸ I_coord) = k := rfl
    rw [hk_eq] at h
    rw [h, ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  let R : ℝ := Real.sqrt (Real.sqrt (297 * (k : ℝ) / Real.pi ^ 2))
  have hR_pos : 0 < R := by positivity
  let s : Set (Fin 4 → ℝ) := (WithLp.equiv 2 (Fin 4 → ℝ)) '' Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, by simpa [Metric.mem_ball] using hy, rfl⟩
  have hs_conv : Convex ℝ s :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 4)) R).linear_image
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap
  have hs_vol : MeasureTheory.volume s = ENNReal.ofReal (R ^ 4 * Real.pi ^ 2 / 2) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 4)
    have hs_eq : s = (WithLp.toLp 2 (V := Fin 4 → ℝ)) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R := by
      ext x
      simp only [s, Set.mem_image, Metric.mem_ball, dist_zero_right, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩⟩
    rw [hs_eq, hmp.measure_preimage (measurableSet_ball.nullMeasurableSet), EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hG : Real.Gamma ((4 : ℕ) / 2 + 1) = 2 := by norm_num [Real.Gamma_nat_eq_factorial]
    rw [hG, ← ENNReal.ofReal_pow hR_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
      calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hpi]; ring
  have hR4 : R ^ 4 = 297 * (k : ℝ) / Real.pi ^ 2 := by
    have h1 : R ^ 2 = Real.sqrt (297 * (k : ℝ) / Real.pi ^ 2) := Real.sq_sqrt (by positivity)
    calc R ^ 4 = (R ^ 2) ^ 2 := by ring
      _ = 297 * (k : ℝ) / Real.pi ^ 2 := by rw [h1, Real.sq_sqrt (by positivity)]
  have hmink_ineq : MeasureTheory.volume FI * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) < MeasureTheory.volume s := by
    rw [hvol_I, hs_vol, hR4, Module.finrank_fin_fun]
    have h1 : (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 := by norm_num
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hpi0 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    calc (k : ℝ) * (37 / 4) * 16 = 148 * k := by ring
      _ < 148.5 * k := by nlinarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk_pos]
      _ = 297 * k / Real.pi ^ 2 * Real.pi ^ 2 / 2 := by field_simp [hpi0]; ring
  obtain ⟨y, hy0, hys⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hFI hs_symm hs_conv hmink_ineq
  obtain ⟨v, hvI, hvy⟩ := y.2
  have hv0 : v ≠ 0 := by
    intro h0; apply hy0; ext1
    rw [← hvy, h0, map_zero]; rfl
  obtain ⟨z, hz_ball, hz_eq⟩ := hys
  have hz_norm : ∑ i : Fin 4, (z i) ^ 2 < R ^ 2 := by
    have hlt : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    have hsq : ‖z‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z]) hlt
    simpa [EuclideanSpace.norm_sq_eq] using hsq
  have hvy_eq : embed v = WithLp.equiv 2 (Fin 4 → ℝ) z := hvy.trans hz_eq.symm
  have hnrd_lt : (nrd (ofCoord basisR1 v) : ℝ) ^ 2 < 36 * (k : ℝ) := by
    have hsum_eq : (nrd (ofCoord basisR1 v) : ℝ) = ∑ i : Fin 4, (z i) ^ 2 := by
      rw [← sum_sq_T37 v]
      congr 1; ext i
      have hi : T37 (fun j ↦ (v j : ℝ)) i = z.ofLp i := congrFun hvy_eq i
      rw [hi]
    have hnrd_lt_R2 : (nrd (ofCoord basisR1 v) : ℝ) < R ^ 2 := hsum_eq ▸ hz_norm
    have hnrd_nonneg : 0 ≤ (nrd (ofCoord basisR1 v) : ℝ) := by
      exact_mod_cast (nrd_nonneg_B37 (ofCoord basisR1 v))
    have hsq : (nrd (ofCoord basisR1 v) : ℝ) ^ 2 < R ^ 4 := by
      calc (nrd (ofCoord basisR1 v) : ℝ) ^ 2 < (R ^ 2) ^ 2 := sq_lt_sq' (by linarith) hnrd_lt_R2
        _ = R ^ 4 := by ring
    rw [hR4] at hsq
    have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h36 : 297 * (k : ℝ) / Real.pi ^ 2 < 36 * (k : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk_pos]
    exact lt_trans hsq h36
  have hrel : (leftMulR1Hom v).range.relIndex I_coord < 36 := by
    have hmul : (leftMulR1Hom v).range.relIndex I_coord * k = (leftMulR1Hom v).range.index :=
      AddSubgroup.relIndex_mul_index (hsub_le v hvI)
    have hmul_real : ((leftMulR1Hom v).range.relIndex I_coord : ℝ) * k =
        (nrd (ofCoord basisR1 v) : ℝ) ^ 2 := by
      rw [← (hrange_index v hv0).2, ← hmul, Nat.cast_mul]
    have hlt_real : ((leftMulR1Hom v).range.relIndex I_coord : ℝ) * k < 36 * k :=
      hmul_real.symm ▸ hnrd_lt
    have hlt_rel : ((leftMulR1Hom v).range.relIndex I_coord : ℝ) < 36 :=
      lt_of_mul_lt_mul_right hlt_real (Nat.cast_nonneg k)
    exact_mod_cast hlt_rel
  obtain ⟨⟨x, hxR1⟩, hxI, hxv⟩ := hvI
  have hxv' : ofCoord basisR1 v = x := by
    have h1 : coordR1Equiv (coordR1Equiv.symm ⟨x, hxR1⟩) = coordR1Equiv v := congrArg coordR1Equiv hxv
    rw [coordR1Equiv.apply_symm_apply] at h1
    exact (congrArg Subtype.val h1).symm
  exact ⟨v, hv0, hxv'.symm ▸ hxI, hrel⟩

/-! ### Index-is-a-square and `h(B₃₇) = 3` (`leftIdeal_R1_three_classes`) -/

private lemma mem_sup_addSubgroup {A : Type*} [AddCommGroup A] {K M : AddSubgroup A} {x : A}
    (hx : x ∈ K ⊔ M) : ∃ k ∈ K, ∃ m ∈ M, k + m = x := by
  have hle : K ⊔ M ≤
      ({ carrier := {y | ∃ k ∈ K, ∃ m ∈ M, k + m = y}
         zero_mem' := ⟨0, K.zero_mem, 0, M.zero_mem, add_zero 0⟩
         add_mem' := by
           rintro _ _ ⟨k₁, hk₁, m₁, hm₁, rfl⟩ ⟨k₂, hk₂, m₂, hm₂, rfl⟩
           exact ⟨k₁ + k₂, K.add_mem hk₁ hk₂, m₁ + m₂, M.add_mem hm₁ hm₂, by abel⟩
         neg_mem' := by
           rintro _ ⟨k, hk, m, hm, rfl⟩
           exact ⟨-k, K.neg_mem hk, -m, M.neg_mem hm, by abel⟩ } : AddSubgroup A) :=
    sup_le (fun y hy ↦ ⟨y, hy, 0, M.zero_mem, add_zero y⟩)
      (fun y hy ↦ ⟨0, K.zero_mem, y, hy, zero_add y⟩)
  exact hle hx

private lemma quot_mod_p_card_isSquare {I K : AddSubgroup B37} (hKI : K ≤ I)
    (hI_mul : ∀ r ∈ R1, ∀ x ∈ I, r * x ∈ I)
    (hK_mul : ∀ r ∈ R1, ∀ x ∈ K, r * x ∈ K)
    {p : ℕ} [Fact p.Prime] (hp37 : p ≠ 37)
    (hfin : Finite (I ⧸ K.addSubgroupOf I)) :
    let J : AddSubgroup B37 := K ⊔ I.map (zsmulAddGroupHom (p : ℤ))
    K ≤ J ∧ J ≤ I ∧ (∀ r ∈ R1, ∀ x ∈ J, r * x ∈ J) ∧
      ∃ r : ℕ, J.relIndex I = (p ^ r) ^ 2 := by
  intro J
  have hKJ : K ≤ J := le_sup_left
  have hJI : J ≤ I := sup_le hKI (by
    rintro _ ⟨x, hxI, rfl⟩; exact I.zsmul_mem hxI (p : ℤ))
  have hJ_mul : ∀ r ∈ R1, ∀ x ∈ J, r * x ∈ J := by
    intro r hr x hx
    obtain ⟨k, hk, y, hy, rfl⟩ := mem_sup_addSubgroup hx
    obtain ⟨a, haI, rfl⟩ := hy
    rw [mul_add]
    refine J.add_mem (hKJ (hK_mul r hr k hk)) ((le_sup_right : _ ≤ J) ⟨r * a, hI_mul r hr a haI, ?_⟩)
    change (p : ℤ) • (r * a) = r * ((p : ℤ) • a)
    rw [mul_smul_comm]
  refine ⟨hKJ, hJI, hJ_mul, ?_⟩
  let V := I ⧸ J.addSubgroupOf I
  have hV_fin : Finite V := by
    let π : (I ⧸ K.addSubgroupOf I) →+ V :=
      QuotientAddGroup.map (K.addSubgroupOf I) (J.addSubgroupOf I) (AddMonoidHom.id I)
        (fun x hx ↦ hKJ hx)
    have hπ_surj : Function.Surjective π := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      exact ⟨QuotientAddGroup.mk' _ x, rfl⟩
    exact Finite.of_surjective π hπ_surj
  have hpV : ∀ v : V, p • v = 0 := by
    intro v
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    change (p • x : I).1 ∈ J
    have hp_eq : (p • x : I).1 = (p : ℤ) • x.1 := by
      change p • x.1 = (p : ℤ) • x.1; rw [natCast_zsmul]
    rw [hp_eq]
    exact (le_sup_right : _ ≤ J) ⟨x.1, x.2, rfl⟩
  let instM : Module (ZMod p) V := AddCommGroup.zmodModule hpV
  clear_value instM
  have : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  obtain ⟨ρ, hρ_surj, hρ_ker⟩ := exists_mat2_rep_R1_mod_p (p := p) hp37
  let actR1 : R1 → V → V := fun r v ↦
    QuotientAddGroup.lift (J.addSubgroupOf I)
      ({ toFun := fun x ↦ QuotientAddGroup.mk' (J.addSubgroupOf I) ⟨r.1 * x.1, hI_mul r.1 r.2 x.1 x.2⟩
         map_zero' := by
           change QuotientAddGroup.mk' (J.addSubgroupOf I) ⟨r.1 * (0 : B37), hI_mul r.1 r.2 0 I.zero_mem⟩ = 0
           have : (⟨r.1 * (0 : B37), hI_mul r.1 r.2 0 I.zero_mem⟩ : I) = 0 := by ext1; simp
           rw [this, map_zero]
         map_add' := fun a b ↦ by
           rw [← map_add]; congr 1; ext1; exact mul_add r.1 a.1 b.1 } : I →+ V)
      (fun x hx ↦ by
        change QuotientAddGroup.mk' (J.addSubgroupOf I) ⟨r.1 * x.1, hI_mul r.1 r.2 x.1 x.2⟩ = 0
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact hJ_mul r.1 r.2 x.1 hx) v
  have hactR1_mk : ∀ (r : R1) (x : I),
      actR1 r (QuotientAddGroup.mk' (J.addSubgroupOf I) x) =
        QuotientAddGroup.mk' (J.addSubgroupOf I) ⟨r.1 * x.1, hI_mul r.1 r.2 x.1 x.2⟩ :=
    fun r x ↦ rfl
  have hactR1_ker : ∀ (r : R1), ρ r = 0 → ∀ v : V, actR1 r v = 0 := by
    intro r hr v
    obtain ⟨y, rfl⟩ := (hρ_ker r).mp hr
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    rw [hactR1_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    change ((p : ℤ) • y.1) * x.1 ∈ J
    rw [smul_mul_assoc]
    exact (le_sup_right : _ ≤ J) ⟨y.1 * x.1, hI_mul y.1 y.2 x.1 x.2, rfl⟩
  let actFun : Matrix (Fin 2) (Fin 2) (ZMod p) → V → V := fun M v ↦
    actR1 (Classical.choose (hρ_surj M)) v
  have hactFun_eq : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (r : R1), ρ r = M →
      ∀ v : V, actFun M v = actR1 r v := by
    intro M r hr v
    dsimp only [actFun]
    set r₀ := Classical.choose (hρ_surj M)
    have hr₀ : ρ r₀ = M := Classical.choose_spec (hρ_surj M)
    have hdiff : ρ (r₀ - r) = 0 := by rw [map_sub, hr₀, hr, sub_self]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    apply sub_eq_zero.mp
    rw [hactR1_mk, hactR1_mk, ← map_sub]
    have hsub : (⟨r₀.1 * x.1, hI_mul r₀.1 r₀.2 x.1 x.2⟩ : I) -
        ⟨r.1 * x.1, hI_mul r.1 r.2 x.1 x.2⟩ =
        ⟨(r₀ - r).1 * x.1, hI_mul (r₀ - r).1 (r₀ - r).2 x.1 x.2⟩ := by
      ext1; exact (sub_mul r₀.1 r.1 x.1).symm
    rw [hsub, ← hactR1_mk]
    exact hactR1_ker (r₀ - r) hdiff _
  let actLin : Matrix (Fin 2) (Fin 2) (ZMod p) → Module.End (ZMod p) V := fun M ↦
    { toFun := actFun M
      map_add' := fun u v ↦ by
        obtain ⟨r, hr⟩ := hρ_surj M
        rw [hactFun_eq M r hr, hactFun_eq M r hr, hactFun_eq M r hr]
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
        rw [← map_add, hactR1_mk, hactR1_mk, hactR1_mk, ← map_add]
        congr 1; ext1; exact mul_add r.1 x.1 y.1
      map_smul' := fun c u ↦ by
        obtain ⟨r, hr⟩ := hρ_surj M
        rw [RingHom.id_apply, hactFun_eq M r hr, hactFun_eq M r hr]
        have hsmul : ∀ (w : V), c • w = c.val • w := fun w ↦ by
          have hc : ((c.val : ℕ) : ZMod p) = c := ZMod.natCast_zmod_val c
          conv_lhs => rw [← hc]
          exact Nat.cast_smul_eq_nsmul (ZMod p) c.val w
        rw [hsmul, hsmul]
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
        rw [← map_nsmul, hactR1_mk, hactR1_mk, ← map_nsmul]
        congr 1; ext1; change r.1 * (c.val • x.1) = c.val • (r.1 * x.1)
        rw [mul_smul_comm] }
  let act : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) V :=
    { toFun := actLin
      map_one' := by
        ext v
        have h1 : ρ 1 = 1 := map_one ρ
        change actFun 1 v = v
        rw [hactFun_eq 1 1 h1]
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
        have hx1 : (⟨(1 : R1).1 * x.1, hI_mul (1 : R1).1 (1 : R1).2 x.1 x.2⟩ : I) = x :=
          Subtype.ext (one_mul x.1)
        rw [hactR1_mk, hx1]
      map_mul' := fun M₁ M₂ ↦ by
        ext v
        obtain ⟨r₁, hr₁⟩ := hρ_surj M₁
        obtain ⟨r₂, hr₂⟩ := hρ_surj M₂
        have hr12 : ρ (r₁ * r₂) = M₁ * M₂ := by rw [map_mul, hr₁, hr₂]
        change actFun (M₁ * M₂) v = actFun M₁ (actFun M₂ v)
        rw [hactFun_eq (M₁ * M₂) (r₁ * r₂) hr12, hactFun_eq M₂ r₂ hr₂, hactFun_eq M₁ r₁ hr₁]
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
        rw [hactR1_mk, hactR1_mk, hactR1_mk]; congr 1; ext1; exact mul_assoc r₁.1 r₂.1 x.1
      map_zero' := by
        ext v
        have h0 : ρ 0 = 0 := map_zero ρ
        change actFun 0 v = 0
        rw [hactFun_eq 0 0 h0]
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
        rw [hactR1_mk]
        have : (⟨(0 : R1).1 * x.1, hI_mul (0 : R1).1 (0 : R1).2 x.1 x.2⟩ : I) = 0 := by
          ext1; exact zero_mul x.1
        rw [this, map_zero]
      map_add' := fun M₁ M₂ ↦ by
        ext v
        obtain ⟨r₁, hr₁⟩ := hρ_surj M₁
        obtain ⟨r₂, hr₂⟩ := hρ_surj M₂
        have hr12 : ρ (r₁ + r₂) = M₁ + M₂ := by rw [map_add, hr₁, hr₂]
        change actFun (M₁ + M₂) v = actFun M₁ v + actFun M₂ v
        rw [hactFun_eq (M₁ + M₂) (r₁ + r₂) hr12, hactFun_eq M₁ r₁ hr₁, hactFun_eq M₂ r₂ hr₂]
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
        rw [hactR1_mk, hactR1_mk, hactR1_mk, ← map_add]; congr 1; ext1; exact add_mul r₁.1 r₂.1 x.1 }
  have hdim_even := mat2_submodule_finrank act (⊤ : Submodule (ZMod p) V) (fun _ _ _ ↦ Submodule.mem_top)
  rw [finrank_top] at hdim_even
  let r := Module.finrank (ZMod p) ((⊤ : Submodule (ZMod p) V).map (act !![1, 0; 0, 0]))
  refine ⟨r, ?_⟩
  have hcard : Nat.card V = p ^ Module.finrank (ZMod p) V := by
    let : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := V), ZMod.card]
  have hrel : J.relIndex I = Nat.card V := rfl
  change J.relIndex I = (p ^ r) ^ 2
  rw [hrel, hcard, hdim_even]
  change p ^ (2 * r) = (p ^ r) ^ 2
  rw [mul_comm 2 r, pow_mul]

/-- If `p ∣ [I : K]` (with `p` prime) and `I / K` is finite, then `K ⊔ p • I` has strictly smaller
index in `I` (i.e. `[I : K ⊔ p • I] > 1`). -/
private lemma relIndex_sup_zsmul_gt_one {I K : AddSubgroup B37} (hKI : K ≤ I)
    {p : ℕ} [Fact p.Prime] (hp_dvd : p ∣ K.relIndex I)
    (hfin : Finite (I ⧸ K.addSubgroupOf I)) :
    1 < (K ⊔ I.map (zsmulAddGroupHom (p : ℤ))).relIndex I := by
  have hp_prime : Nat.Prime p := Fact.out
  set J : AddSubgroup B37 := K ⊔ I.map (zsmulAddGroupHom (p : ℤ))
  have hJI : J ≤ I := sup_le hKI (by rintro _ ⟨x, hxI, rfl⟩; exact I.zsmul_mem hxI (p : ℤ))
  have hJ_fin : Finite (I ⧸ J.addSubgroupOf I) := by
    let π : (I ⧸ K.addSubgroupOf I) →+ (I ⧸ J.addSubgroupOf I) :=
      QuotientAddGroup.map (K.addSubgroupOf I) (J.addSubgroupOf I) (AddMonoidHom.id I)
        (fun _ hx ↦ (le_sup_left : K ≤ J) hx)
    exact Finite.of_surjective π fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      exact ⟨QuotientAddGroup.mk' _ x, rfl⟩
  have hpos : 0 < J.relIndex I := Nat.card_pos
  by_contra hle
  have h1 : J.relIndex I = 1 := by omega
  have hJI_eq : J = I := by
    apply le_antisymm hJI
    intro x hxI
    have : Subsingleton (I ⧸ J.addSubgroupOf I) := (Nat.card_eq_one_iff_unique.mp h1).1
    have hq0 : QuotientAddGroup.mk' (J.addSubgroupOf I) ⟨x, hxI⟩ = 0 := Subsingleton.elim _ _
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq0
    exact hq0
  have hsurj : Function.Surjective (fun q : I ⧸ K.addSubgroupOf I ↦ p • q) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    have hxJ : x.1 ∈ J := by rw [hJI_eq]; exact x.2
    obtain ⟨k, hkK, m, hm, hxy⟩ := mem_sup_addSubgroup hxJ
    obtain ⟨y, hyI, hmy⟩ := hm
    refine ⟨QuotientAddGroup.mk' _ ⟨y, hyI⟩, ?_⟩
    dsimp only
    rw [← (QuotientAddGroup.mk' (K.addSubgroupOf I)).map_nsmul]
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
    change (-(p • ⟨y, hyI⟩ : I) + x).1 ∈ K
    have : (-(p • ⟨y, hyI⟩ : I) + x).1 = k := by
      change -(p • y) + x.1 = k
      have hmy' : m = (p : ℤ) • y := hmy.symm
      rw [← hxy, hmy', natCast_zsmul]; abel
    rw [this]; exact hkK
  let g : (I ⧸ K.addSubgroupOf I) →+ (I ⧸ K.addSubgroupOf I) :=
    { toFun := fun q ↦ p • q
      map_zero' := by simp
      map_add' := fun a b ↦ smul_add p a b }
  have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have : Fintype (I ⧸ K.addSubgroupOf I) := Fintype.ofFinite _
  have hp_dvd_card : p ∣ Fintype.card (I ⧸ K.addSubgroupOf I) := by
    rw [← Nat.card_eq_fintype_card]; exact hp_dvd
  obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card p hp_dvd_card
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at hq_ord; exact hp_prime.ne_one hq_ord.symm
  have hgq : g q = 0 := by dsimp [g]; rw [← hq_ord, addOrderOf_nsmul_eq_zero]
  exact hq0 (hbij.1 (hgq.trans (map_zero g).symm))

private lemma relIndex_isSquare_of_no_37 :
    ∀ d : ℕ, 0 < d → (∀ p : ℕ, p.Prime → p ∣ d → p ≠ 37) →
    ∀ (I K : AddSubgroup B37), K ≤ I →
      (∀ r ∈ R1, ∀ x ∈ I, r * x ∈ I) →
      (∀ r ∈ R1, ∀ x ∈ K, r * x ∈ K) →
      K.relIndex I = d → ∃ m : ℕ, d = m ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd_pos hno37 I K hKI hI_mul hK_mul hrel
    by_cases hd1 : d = 1
    · exact ⟨1, by omega⟩
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hd1
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp37 : p ≠ 37 := hno37 p hp_prime hp_dvd
    have hfin : Finite (I ⧸ K.addSubgroupOf I) :=
      Nat.finite_of_card_ne_zero (by change K.relIndex I ≠ 0; omega)
    obtain ⟨hKJ, hJI, hJ_mul, r, hr⟩ := quot_mod_p_card_isSquare hKI hI_mul hK_mul hp37 hfin
    set J : AddSubgroup B37 := K ⊔ I.map (zsmulAddGroupHom (p : ℤ))
    have hmul : K.relIndex J * J.relIndex I = K.relIndex I :=
      AddSubgroup.relIndex_mul_relIndex _ _ _ hKJ hJI
    have hJI_gt : 1 < J.relIndex I := relIndex_sup_zsmul_gt_one hKI (hrel ▸ hp_dvd) hfin
    have hKJ_pos : 0 < K.relIndex J := by
      by_contra h0; have h0' : K.relIndex J = 0 := by omega
      rw [h0', zero_mul] at hmul; omega
    have hKJ_lt : K.relIndex J < d := by
      rw [hrel] at hmul; nlinarith
    have hKJ_no37 : ∀ q : ℕ, q.Prime → q ∣ K.relIndex J → q ≠ 37 := fun q hq hqdvd ↦
      hno37 q hq (dvd_trans hqdvd ⟨J.relIndex I, by rw [← hrel, ← hmul]⟩)
    obtain ⟨m', hm'⟩ := ih (K.relIndex J) hKJ_lt hKJ_pos hKJ_no37 J K hKJ hJ_mul hK_mul rfl
    refine ⟨m' * p ^ r, ?_⟩
    rw [← hrel, ← hmul, hm', hr]
    ring

private lemma ideal_eq_of_mat2_witness {p : ℕ} [Fact p.Prime]
    (ρ : R1 →+* Matrix (Fin 2) (Fin 2) (ZMod p))
    (hρ_surj : Function.Surjective ρ)
    (hρ_ker : ∀ r : R1, ρ r = 0 ↔ ∃ y : R1, r = (p : ℤ) • y)
    {J : AddSubgroup B37} (hJ_le : J ≤ R1.toAddSubgroup)
    (hJ_mul : ∀ r ∈ R1, ∀ x ∈ J, r * x ∈ J)
    (hJ_p : ∀ r ∈ R1, (p : ℤ) • r ∈ J)
    (hJ_ne : ∃ x : R1, x.1 ∈ J ∧ ρ x ≠ 0)
    (v : Fin 2 → ZMod p) (hv : v ≠ 0)
    (hJ_kill : ∀ x : R1, x.1 ∈ J → ρ x *ᵥ v = 0)
    (i : Fin 3) (α : B37)
    (hLα_le : ∀ k : Fin 4, basisL37 i k * α ∈ R1)
    (hp_mem : ∃ u : Fin 4 → ℤ, ofCoord (basisL37 i) u * α = (p : B37))
    (hLα_kill : ∀ k : Fin 4, ρ ⟨basisL37 i k * α, hLα_le k⟩ *ᵥ v = 0)
    (hLα_ne : ∃ k : Fin 4, ρ ⟨basisL37 i k * α, hLα_le k⟩ ≠ 0) :
    J = (L37 i).map (AddMonoidHom.mulRight α) := by
  let K : AddSubgroup B37 := (L37 i).map (AddMonoidHom.mulRight α)
  have hK_le : K ≤ R1.toAddSubgroup := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_L37_iff_range i a).mp ha
    change ofCoord (basisL37 i) u * α ∈ R1
    simp only [ofCoord, Finset.sum_mul, smul_mul_assoc]
    exact R1.toAddSubgroup.sum_mem fun k _ ↦ R1.toAddSubgroup.zsmul_mem (hLα_le k) (u k)
  have hK_mul : ∀ r ∈ R1, ∀ x ∈ K, r * x ∈ K := by
    rintro r hr _ ⟨a, ha, rfl⟩
    exact ⟨r * a, L37_mul_left_R1 i hr ha, by simp [mul_assoc]⟩
  have hK_p : ∀ r ∈ R1, (p : ℤ) • r ∈ K := by
    obtain ⟨u, hu⟩ := hp_mem
    have hpK : (p : B37) ∈ K := ⟨ofCoord (basisL37 i) u, (mem_L37_iff_range i _).mpr ⟨u, rfl⟩, hu⟩
    intro r hr
    have heq : (p : ℤ) • r = r * (p : B37) := by
      ext <;> simp <;> ring
    rw [heq]
    exact hK_mul r hr (p : B37) hpK
  let leftAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+*
      Module.End (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    { toFun := fun A ↦ LinearMap.mulLeft (ZMod p) A
      map_one' := by ext M a b; simp
      map_mul' := fun A B ↦ by ext M a b; simp
      map_zero' := by ext M a b; simp
      map_add' := fun A B ↦ by ext M a b; simp [add_mul] }
  let Wv : Submodule (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    { carrier := {M | M *ᵥ v = 0}
      zero_mem' := by simp
      add_mem' := fun {A B} hA hB ↦ by change (A + B) *ᵥ v = 0; rw [Matrix.add_mulVec, hA, hB, add_zero]
      smul_mem' := fun c {A} hA ↦ by change (c • A) *ᵥ v = 0; rw [Matrix.smul_mulVec, hA, smul_zero] }
  have hWv_ne_top : Wv ≠ ⊤ := by
    intro htop
    have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ∈ Wv := htop ▸ Submodule.mem_top
    have h1' : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = 0 := h1
    rw [Matrix.one_mulVec] at h1'
    exact hv h1'
  have hWv_inv : ∀ A, ∀ M ∈ Wv, leftAct A M ∈ Wv := fun A M hM ↦ by
    change (A * M) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec, hM, Matrix.mulVec_zero]
  have hWv_dim_le : Module.finrank (ZMod p) Wv ≤ 2 := by
    have htop_dim : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p))) = 4 := by
      rw [finrank_top, Module.finrank_matrix, Fintype.card_fin]; norm_num
    have hlt : Module.finrank (ZMod p) Wv < 4 :=
      lt_of_lt_of_eq (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hWv_ne_top)) htop_dim
    have heven := mat2_submodule_finrank leftAct Wv hWv_inv
    omega
  have himg_eq_Wv : ∀ (L : AddSubgroup B37), L ≤ R1.toAddSubgroup →
      (∀ r ∈ R1, ∀ x ∈ L, r * x ∈ L) →
      (∀ x : R1, x.1 ∈ L → ρ x *ᵥ v = 0) →
      (∃ x : R1, x.1 ∈ L ∧ ρ x ≠ 0) →
      ∀ M ∈ Wv, ∃ x : R1, x.1 ∈ L ∧ ρ x = M := by
    intro L hL_le hL_mul hL_kill hL_ne
    let WL : Submodule (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
      { carrier := {M | ∃ x : R1, x.1 ∈ L ∧ ρ x = M}
        zero_mem' := ⟨0, L.zero_mem, map_zero ρ⟩
        add_mem' := by
          rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
          exact ⟨x₁ + x₂, L.add_mem hx₁ hx₂, map_add ρ x₁ x₂⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, rfl⟩
          refine ⟨(c.val : ℤ) • x, L.zsmul_mem hx _, ?_⟩
          rw [map_zsmul]
          ext a b
          change (c.val : ℤ) • (ρ x a b) = c * ρ x a b
          rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val] }
    have hWL_le : WL ≤ Wv := by rintro _ ⟨x, hxL, rfl⟩; exact hL_kill x hxL
    have hWL_inv : ∀ A, ∀ M ∈ WL, leftAct A M ∈ WL := by
      rintro A _ ⟨x, hxL, rfl⟩
      obtain ⟨r, rfl⟩ := hρ_surj A
      exact ⟨r * x, hL_mul r.1 r.2 x.1 hxL, map_mul ρ r x⟩
    have hWL_ne : WL ≠ ⊥ := by
      intro hbot
      obtain ⟨x, hxL, hxn⟩ := hL_ne
      have hmem : ρ x ∈ WL := ⟨x, hxL, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hxn hmem
    have hWL_pos : 0 < Module.finrank (ZMod p) WL := by
      by_contra h0; have h0' : Module.finrank (ZMod p) WL = 0 := by omega
      exact hWL_ne (Submodule.finrank_eq_zero.mp h0')
    have hWL_even := mat2_submodule_finrank leftAct WL hWL_inv
    have hWL_le_dim : Module.finrank (ZMod p) WL ≤ Module.finrank (ZMod p) Wv :=
      Submodule.finrank_mono hWL_le
    have hWL_eq : WL = Wv := Submodule.eq_of_le_of_finrank_eq hWL_le (by omega)
    intro M hM
    rw [← hWL_eq] at hM
    exact hM
  have hK_kill : ∀ x : R1, x.1 ∈ K → ρ x *ᵥ v = 0 := by
    intro x hxK
    obtain ⟨a, ha, hax⟩ := hxK
    obtain ⟨u, rfl⟩ := (mem_L37_iff_range i a).mp ha
    have hsum : x = ∑ k : Fin 4, (u k : ℤ) • (⟨basisL37 i k * α, hLα_le k⟩ : R1) := by
      ext1; rw [← hax]
      change ofCoord (basisL37 i) u * α = R1.subtype.toAddMonoidHom (∑ k : Fin 4, (u k : ℤ) • (⟨basisL37 i k * α, hLα_le k⟩ : R1))
      rw [map_sum]; simp only [map_zsmul, ofCoord, Finset.sum_mul, smul_mul_assoc]; rfl
    rw [hsum, map_sum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_zsmul]
    ext a
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, Matrix.smul_apply]
    have hk0 : (ρ ⟨basisL37 i k * α, hLα_le k⟩ *ᵥ v) a = 0 := congrFun (hLα_kill k) a
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hk0
    simp only [zsmul_eq_mul]
    linear_combination (u k : ZMod p) * hk0
  have hK_ne : ∃ x : R1, x.1 ∈ K ∧ ρ x ≠ 0 := by
    obtain ⟨k, hk⟩ := hLα_ne
    refine ⟨⟨basisL37 i k * α, hLα_le k⟩,
      ⟨basisL37 i k, (mem_L37_iff_range i _).mpr ⟨Pi.single k 1, ?_⟩, rfl⟩, hk⟩
    simp only [ofCoord, Fin.sum_univ_four]
    fin_cases k <;> simp
  have hWJ := himg_eq_Wv J hJ_le hJ_mul hJ_kill hJ_ne
  have hWK := himg_eq_Wv K hK_le hK_mul hK_kill hK_ne
  ext x
  constructor
  · intro hxJ
    obtain ⟨y, hyK, hyx⟩ := hWK (ρ ⟨x, hJ_le hxJ⟩) (hJ_kill ⟨x, hJ_le hxJ⟩ hxJ)
    have hker : ρ (⟨x, hJ_le hxJ⟩ - y) = 0 := by rw [map_sub, hyx, sub_self]
    obtain ⟨z, hz⟩ := (hρ_ker _).mp hker
    have hx_eq : x = y.1 + (p : ℤ) • z.1 := by
      have hz1 : x - y.1 = (p : ℤ) • z.1 := congrArg Subtype.val hz
      rw [← hz1]; abel
    rw [hx_eq]
    exact K.add_mem hyK (hK_p z.1 z.2)
  · intro hxK
    obtain ⟨y, hyJ, hyx⟩ := hWJ (ρ ⟨x, hK_le hxK⟩) (hK_kill ⟨x, hK_le hxK⟩ hxK)
    have hker : ρ (⟨x, hK_le hxK⟩ - y) = 0 := by rw [map_sub, hyx, sub_self]
    obtain ⟨z, hz⟩ := (hρ_ker _).mp hker
    have hx_eq : x = y.1 + (p : ℤ) • z.1 := by
      have hz1 : x - y.1 = (p : ℤ) • z.1 := congrArg Subtype.val hz
      rw [← hz1]; abel
    rw [hx_eq]
    exact J.add_mem hyJ (hJ_p z.1 z.2)

/-! ### Explicit `p = 2, 3, 5` index-`p²` ideal classification in `R₁` -/

set_option maxHeartbeats 800000 in
private lemma leftIdeal_R1_index_p_sq {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (J : AddSubgroup B37) (hJ_le : J ≤ R1.toAddSubgroup)
    (hJ_mul : ∀ r ∈ R1, ∀ x ∈ J, r * x ∈ J)
    (hJ_idx : J.relIndex R1.toAddSubgroup = p ^ 2) :
    ∃ i : Fin 3, ∃ α : B37, α ≠ 0 ∧ J = (L37 i).map (AddMonoidHom.mulRight α) := by
  have hp_prime : Nat.Prime p := by rcases hp with rfl | rfl | rfl <;> decide
  have hp37 : p ≠ 37 := by omega
  have hfin : Finite (R1.toAddSubgroup ⧸ J.addSubgroupOf R1.toAddSubgroup) :=
    Nat.finite_of_card_ne_zero (by change J.relIndex R1.toAddSubgroup ≠ 0; rw [hJ_idx]; exact pow_ne_zero 2 hp_prime.ne_zero)
  -- Show `p • R1 ≤ J` using `quot_mod_p_card_isSquare`
  have hq_sq : J ≤ J ⊔ R1.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ)) ∧
      J ⊔ R1.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ)) ≤ R1.toAddSubgroup ∧
      (∀ r ∈ R1, ∀ x ∈ J ⊔ R1.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ)), r * x ∈ J ⊔ R1.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))) ∧
      ∃ r : ℕ, (J ⊔ R1.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))).relIndex R1.toAddSubgroup = (p ^ r) ^ 2 := by
    let : Fact p.Prime := ⟨hp_prime⟩
    exact quot_mod_p_card_isSquare hJ_le (fun r hr x hx ↦ R1.mul_mem hr hx) hJ_mul hp37 hfin
  set J' : AddSubgroup B37 := J ⊔ R1.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))
  obtain ⟨hJJ', hJ'R, _, r, hr⟩ := hq_sq
  have hmul : J.relIndex J' * J'.relIndex R1.toAddSubgroup = p ^ 2 := by
    rw [AddSubgroup.relIndex_mul_relIndex _ _ _ hJJ' hJ'R, hJ_idx]
  have hr_pos : 0 < r := by
    have hgt : 1 < J'.relIndex R1.toAddSubgroup := by
      let : Fact p.Prime := ⟨hp_prime⟩
      exact relIndex_sup_zsmul_gt_one hJ_le (by rw [hJ_idx]; exact dvd_pow_self p (by norm_num)) hfin
    by_contra hr0; have hr0' : r = 0 := by omega
    rw [hr0', pow_zero, one_pow] at hr; omega
  have hr1 : r = 1 := by
    have hle : (p ^ r) ^ 2 ≤ p ^ 2 := by
      rw [← hr]
      exact Nat.le_of_dvd (pow_pos hp_prime.pos 2) ⟨J.relIndex J', by rw [mul_comm, hmul]⟩
    have : p ^ r ≤ p := by nlinarith
    have hp1 : 1 < p := hp_prime.one_lt
    by_contra hne
    have hr2 : 2 ≤ r := by omega
    have : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp_prime.pos hr2
    nlinarith
  have hJJ'_idx : J.relIndex J' = 1 := by
    rw [hr, hr1, pow_one] at hmul
    have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
    nlinarith
  have hJ_eq_J' : J = J' := by
    apply le_antisymm hJJ'
    intro x hxJ'
    have : Subsingleton (J' ⧸ J.addSubgroupOf J') :=
      (Nat.card_eq_one_iff_unique.mp hJJ'_idx).1
    have hq0 : QuotientAddGroup.mk' (J.addSubgroupOf J') ⟨x, hxJ'⟩ = 0 := Subsingleton.elim _ _
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq0
    exact hq0
  have hJ_p : ∀ r ∈ R1, (p : ℤ) • r ∈ J := fun r hr ↦ by
    rw [hJ_eq_J']; exact (le_sup_right : _ ≤ J') ⟨r, hr, rfl⟩
  -- Now construct the explicit `ρ` for `p ∈ {2, 3, 5}` and apply `mat2_left_ideal_dim2_exists_vec` + `ideal_eq_of_mat2_witness`
  have hsolve : ∀ [Fact p.Prime] (ρ : R1 →+* Matrix (Fin 2) (Fin 2) (ZMod p)),
      Function.Surjective ρ →
      (∀ x : R1, ρ x = 0 ↔ ∃ y : R1, x = (p : ℤ) • y) →
      ∃ v : Fin 2 → ZMod p, (v = ![1, 0] ∨ ∃ t : ZMod p, v = ![t, 1]) ∧
        (∀ x : R1, x.1 ∈ J → ρ x *ᵥ v = 0) ∧
        (∃ x : R1, x.1 ∈ J ∧ ρ x ≠ 0) := by
    intro _ ρ hρ_surj hρ_ker
    let WJ : Submodule (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
      { carrier := {M | ∃ x : R1, x.1 ∈ J ∧ ρ x = M}
        zero_mem' := ⟨0, J.zero_mem, map_zero ρ⟩
        add_mem' := by
          rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
          exact ⟨x₁ + x₂, J.add_mem hx₁ hx₂, map_add ρ x₁ x₂⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, rfl⟩
          refine ⟨(c.val : ℤ) • x, J.zsmul_mem hx _, ?_⟩
          rw [map_zsmul]
          ext a b
          change (c.val : ℤ) • (ρ x a b) = c * ρ x a b
          rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val] }
    -- Card of `M_2(ZMod p) / WJ` equals `J.relIndex R1 = p²`, so `|WJ| = p²`, hence `finrank WJ = 2`!
    let ψ : (R1.toAddSubgroup ⧸ J.addSubgroupOf R1.toAddSubgroup) →+
        ((Matrix (Fin 2) (Fin 2) (ZMod p)) ⧸ WJ.toAddSubgroup) :=
      QuotientAddGroup.lift (J.addSubgroupOf R1.toAddSubgroup)
        ((QuotientAddGroup.mk' WJ.toAddSubgroup).comp
          ({ toFun := fun x : R1.toAddSubgroup ↦ ρ ⟨x.1, x.2⟩
             map_zero' := map_zero ρ
             map_add' := fun a b ↦ map_add ρ ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ } :
            R1.toAddSubgroup →+ Matrix (Fin 2) (Fin 2) (ZMod p)))
        (fun x hxJ ↦ by
          change QuotientAddGroup.mk' WJ.toAddSubgroup (ρ ⟨x.1, x.2⟩) = 0
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
          exact ⟨⟨x.1, x.2⟩, hxJ, rfl⟩)
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        have hmem : ρ ⟨x.1, x.2⟩ ∈ WJ := by
          change QuotientAddGroup.mk' WJ.toAddSubgroup (ρ ⟨x.1, x.2⟩) = 0 at hq
          rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq
        obtain ⟨y, hyJ, hyx⟩ := hmem
        have hker : ρ (⟨x.1, x.2⟩ - y) = 0 := by rw [map_sub, hyx, sub_self]
        obtain ⟨z, hz⟩ := (hρ_ker _).mp hker
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        have hx_eq : x.1 = y.1 + (p : ℤ) • z.1 := by
          have hz1 : x.1 - y.1 = (p : ℤ) • z.1 := congrArg Subtype.val hz
          rw [← hz1]; abel
        change x.1 ∈ J
        rw [hx_eq]; exact J.add_mem hyJ (hJ_p z.1 z.2)
      · intro q
        obtain ⟨M, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        obtain ⟨r, rfl⟩ := hρ_surj M
        exact ⟨QuotientAddGroup.mk' _ ⟨r.1, r.2⟩, rfl⟩
    have hcard_q : Nat.card ((Matrix (Fin 2) (Fin 2) (ZMod p)) ⧸ WJ.toAddSubgroup) = p ^ 2 := by
      rw [← Nat.card_congr (Equiv.ofBijective ψ hψ_bij), ← hJ_idx]; rfl
    have hcard_tot : Nat.card WJ.toAddSubgroup *
        Nat.card ((Matrix (Fin 2) (Fin 2) (ZMod p)) ⧸ WJ.toAddSubgroup) =
        Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
      AddSubgroup.card_mul_index WJ.toAddSubgroup
    have hcard_mat : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
      rw [Nat.card_eq_fintype_card, show Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) =
        Fintype.card (Fin 2 → Fin 2 → ZMod p) from rfl,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card]; ring
    have hcard_WJ : Nat.card WJ.toAddSubgroup = p ^ 2 := by
      have h1 : Nat.card WJ.toAddSubgroup * p ^ 2 = p ^ 4 := by
        rw [hcard_q, hcard_mat] at hcard_tot; exact hcard_tot
      have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
      have h2 : Nat.card WJ.toAddSubgroup * p ^ 2 = p ^ 2 * p ^ 2 := by rw [h1]; ring
      exact Nat.eq_of_mul_eq_mul_right hp2_pos h2
    have hdim_WJ : Module.finrank (ZMod p) WJ = 2 := by
      let : Fintype WJ := Fintype.ofFinite WJ
      have hpow : p ^ Module.finrank (ZMod p) WJ = p ^ 2 := by
        rw [← hcard_WJ, show Nat.card WJ.toAddSubgroup = Nat.card WJ from rfl,
          Nat.card_eq_fintype_card,
          Module.card_eq_pow_finrank (K := ZMod p) (V := WJ), ZMod.card]
      exact Nat.pow_right_injective hp_prime.two_le hpow
    have hWJ_inv : ∀ A M, M ∈ WJ → A * M ∈ WJ := by
      rintro A _ ⟨x, hxJ, rfl⟩
      obtain ⟨r, rfl⟩ := hρ_surj A
      exact ⟨r * x, hJ_mul r.1 r.2 x.1 hxJ, map_mul ρ r x⟩
    obtain ⟨v, hv_form, hv_kill⟩ := mat2_left_ideal_dim2_exists_vec WJ hWJ_inv hdim_WJ
    have hWJ_ne : WJ ≠ ⊥ := by intro hbot; rw [hbot] at hdim_WJ; simp at hdim_WJ
    obtain ⟨M, hMWJ, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWJ_ne
    obtain ⟨x, hxJ, rfl⟩ := hMWJ
    exact ⟨v, hv_form, fun y hyJ ↦ hv_kill (ρ y) ⟨y, hyJ, rfl⟩, ⟨x, hxJ, hM0⟩⟩
  -- Helper: check a single witness `(i, α)` given coordinates `c` of `basisL37 i k * α` in `R1`
  have hwit : ∀ [Fact p.Prime] (ρ : R1 →+* Matrix (Fin 2) (Fin 2) (ZMod p))
      (f_eval : (Fin 4 → ℤ) → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (∀ x : Fin 4 → ℤ, ρ ⟨ofCoord basisR1 x, ⟨x, rfl⟩⟩ = f_eval x) →
      Function.Surjective ρ →
      (∀ x : R1, ρ x = 0 ↔ ∃ y : R1, x = (p : ℤ) • y) →
      ∀ (v : Fin 2 → ZMod p), v ≠ 0 →
      (∀ x : R1, x.1 ∈ J → ρ x *ᵥ v = 0) →
      (∃ x : R1, x.1 ∈ J ∧ ρ x ≠ 0) →
      ∀ (i : Fin 3) (α : B37) (c : Fin 4 → Fin 4 → ℤ) (u : Fin 4 → ℤ),
      α ≠ 0 →
      (∀ k : Fin 4, ofCoord basisR1 (c k) = basisL37 i k * α) →
      ofCoord (basisL37 i) u * α = ⟨(p : ℚ), 0, 0, 0⟩ →
      (∀ k : Fin 4, f_eval (c k) *ᵥ v = 0) →
      (∃ k : Fin 4, f_eval (c k) ≠ 0) →
      ∃ i' : Fin 3, ∃ α' : B37, α' ≠ 0 ∧ J = (L37 i').map (AddMonoidHom.mulRight α') := by
    intro _ ρ f_eval hρ_eval hρ_surj hρ_ker v hv hJ_kill hJ_ne i α c u hα0 hc hu hkill hne
    have hu' : ofCoord (basisL37 i) u * α = (p : B37) := by
      rw [hu]; ext <;> simp
    refine ⟨i, α, hα0, ideal_eq_of_mat2_witness ρ hρ_surj hρ_ker hJ_le hJ_mul hJ_p hJ_ne v hv
      hJ_kill i α (fun k ↦ ⟨c k, hc k⟩) ⟨u, hu'⟩ (fun k ↦ ?_) ?_⟩
    · have heq : (⟨basisL37 i k * α, ⟨c k, hc k⟩⟩ : R1) = ⟨ofCoord basisR1 (c k), ⟨c k, rfl⟩⟩ :=
        Subtype.ext (hc k).symm
      rw [heq, hρ_eval]; exact hkill k
    · obtain ⟨k, hk⟩ := hne
      refine ⟨k, ?_⟩
      have heq : (⟨basisL37 i k * α, ⟨c k, hc k⟩⟩ : R1) = ⟨ofCoord basisR1 (c k), ⟨c k, rfl⟩⟩ :=
        Subtype.ext (hc k).symm
      rw [heq, hρ_eval]; exact hk
  rcases hp with rfl | rfl | rfl
  · -- Case p = 2
    obtain ⟨v, hv_form, hJ_kill, hJ_ne⟩ := hsolve rhoR1Mod2 rhoR1Mod2_spec.1 rhoR1Mod2_spec.2
    rcases hv_form with rfl | ⟨t, rfl⟩
    · -- v = ![1, 0]: I13 * 1
      refine hwit rhoR1Mod2 fR1Mod2 rhoR1Mod2_apply_ofCoord rhoR1Mod2_spec.1 rhoR1Mod2_spec.2
        ![1, 0] (by decide) hJ_kill hJ_ne 2 1
        ![![-2, 0, 0, 0], ![0, -1, -1, 0], ![0, -1, 1, 0], ![1, -2, 0, -1]]
        ![-1, 0, 0, 0] one_ne_zero (fun k ↦ by
          fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisI13_37, basisI12_37, j37Conj] <;> norm_num))
        (by rw [show basisL37 2 = basisI13_37 from rfl, ofCoord_I13_37, ofCoord_I12_37]; ext <;> simp [j37Conj])
        (by decide) ⟨1, by decide⟩
    · fin_cases t
      · -- v = ![0, 1]: R1 * i
        refine hwit rhoR1Mod2 fR1Mod2 rhoR1Mod2_apply_ofCoord rhoR1Mod2_spec.1 rhoR1Mod2_spec.2
          ![0, 1] (by decide) hJ_kill hJ_ne 0 ⟨0, 1, 0, 0⟩
          ![![0, 1, 0, 0], ![-2, 0, 0, 0], ![0, 1, 0, 1], ![2, 0, -2, 0]]
          ![0, -1, 0, 0] (fun h ↦ by have := congrArg QuaternionAlgebra.imI h; simp at this)
          (fun k ↦ by fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisR1] <;> norm_num))
          (by rw [show basisL37 0 = basisR1 from rfl, ofCoord_R1]; ext <;> simp)
          (by decide) ⟨0, by decide⟩
      · -- v = ![1, 1]: I12 * 1
        refine hwit rhoR1Mod2 fR1Mod2 rhoR1Mod2_apply_ofCoord rhoR1Mod2_spec.1 rhoR1Mod2_spec.2
          ![1, 1] (by decide) hJ_kill hJ_ne 1 1
          ![![-2, 0, 0, 0], ![-1, 1, 1, 0], ![1, 1, -1, 0], ![1, 1, 0, -1]]
          ![-1, 0, 0, 0] one_ne_zero (fun k ↦ by
            fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisI12_37] <;> norm_num))
          (by rw [show basisL37 1 = basisI12_37 from rfl, ofCoord_I12_37]; ext <;> simp)
          (by decide) ⟨1, by decide⟩
  · -- Case p = 3 (a = 0, b = 1)
    obtain ⟨ρ, hρ_eval, hρ_surj, hρ_ker⟩ :=
      exists_mat2_rep_R1_mod_odd_of (p := 3) (by decide) (by decide) 0 1 (by decide)
    obtain ⟨v, hv_form, hJ_kill, hJ_ne⟩ := hsolve ρ hρ_surj hρ_ker
    rcases hv_form with rfl | ⟨t, rfl⟩
    · -- v = ![1, 0]: I12 * ⟨1/4, 3/8, 0, 1/8⟩
      refine hwit ρ (fR1ModOdd 3 0 1) hρ_eval hρ_surj hρ_ker
        ![1, 0] (by decide) hJ_kill hJ_ne 1 ⟨1 / 4, 3 / 8, 0, 1 / 8⟩
        ![![0, -1, -1, 0], ![-3, 0, 0, 0], ![2, 0, 0, -1], ![-1, -2, 1, -1]]
        ![0, -1, 0, 0] (fun h ↦ by have := congrArg QuaternionAlgebra.re h; norm_num at this)
        (fun k ↦ by fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisI12_37] <;> norm_num))
        (by rw [show basisL37 1 = basisI12_37 from rfl, ofCoord_I12_37]; ext <;> simp <;> norm_num)
        (by decide) ⟨0, by decide⟩
    · fin_cases t
      · -- v = ![0, 1]: I13 * ⟨1/4, -3/8, 0, -1/8⟩
        refine hwit ρ (fR1ModOdd 3 0 1) hρ_eval hρ_surj hρ_ker
          ![0, 1] (by decide) hJ_kill hJ_ne 2 ⟨1 / 4, -3 / 8, 0, -1 / 8⟩
          ![![-1, 1, 1, 0], ![-3, 0, 0, 0], ![2, -1, 0, -1], ![0, 1, -1, -1]]
          ![0, -1, 0, 0] (fun h ↦ by have := congrArg QuaternionAlgebra.re h; norm_num at this)
          (fun k ↦ by
            fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisI13_37, basisI12_37, j37Conj] <;> norm_num))
          (by rw [show basisL37 2 = basisI13_37 from rfl, ofCoord_I13_37, ofCoord_I12_37]; ext <;> simp [j37Conj] <;> norm_num)
          (by decide) ⟨0, by decide⟩
      · -- v = ![1, 1]: R1 * ⟨-1, 1, 0, 0⟩
        refine hwit ρ (fR1ModOdd 3 0 1) hρ_eval hρ_surj hρ_ker
          ![1, 1] (by decide) hJ_kill hJ_ne 0 ⟨-1, 1, 0, 0⟩
          ![![-1, 1, 0, 0], ![-2, -1, 0, 0], ![0, 1, -1, 1], ![2, 0, -2, -1]]
          ![-1, -1, 0, 0] (fun h ↦ by have := congrArg QuaternionAlgebra.re h; norm_num at this)
          (fun k ↦ by fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisR1] <;> norm_num))
          (by rw [show basisL37 0 = basisR1 from rfl, ofCoord_R1]; ext <;> simp; norm_num)
          (by decide) ⟨0, by decide⟩
      · -- v = ![2, 1]: R1 * ⟨-1, -1, 0, 0⟩
        refine hwit ρ (fR1ModOdd 3 0 1) hρ_eval hρ_surj hρ_ker
          ![2, 1] (by decide) hJ_kill hJ_ne 0 ⟨-1, -1, 0, 0⟩
          ![![-1, -1, 0, 0], ![2, -1, 0, 0], ![0, -1, -1, -1], ![-2, 0, 2, -1]]
          ![-1, 1, 0, 0] (fun h ↦ by have := congrArg QuaternionAlgebra.re h; norm_num at this)
          (fun k ↦ by fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisR1] <;> norm_num))
          (by rw [show basisL37 0 = basisR1 from rfl, ofCoord_R1]; ext <;> simp; norm_num)
          (by decide) ⟨0, by decide⟩
  · -- Case p = 5 (a = 1, b = 1)
    obtain ⟨ρ, hρ_eval, hρ_surj, hρ_ker⟩ :=
      exists_mat2_rep_R1_mod_odd_of (p := 5) (by decide) (by decide) 1 1 (by decide)
    obtain ⟨v, hv_form, hJ_kill, hJ_ne⟩ := hsolve ρ hρ_surj hρ_ker
    rcases hv_form with rfl | ⟨t, rfl⟩
    · -- v = ![1, 0]: R1 * ⟨-1/2, 1/4, 0, -1/4⟩
      refine hwit ρ (fR1ModOdd 5 1 1) hρ_eval hρ_surj hρ_ker
        ![1, 0] (by decide) hJ_kill hJ_ne 0 ⟨-1 / 2, 1 / 4, 0, -1 / 4⟩
        ![![0, 0, -1, 0], ![-1, 0, 0, 1], ![5, 0, -1, 0], ![1, -5, -1, -1]]
        ![-1, 0, 1, 0] (fun h ↦ by have := congrArg QuaternionAlgebra.re h; norm_num at this)
        (fun k ↦ by fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisR1] <;> norm_num))
        (by rw [show basisL37 0 = basisR1 from rfl, ofCoord_R1]; ext <;> simp <;> norm_num)
        (by decide) ⟨0, by decide⟩
    · fin_cases t
      · -- v = ![0, 1]: I12 * ⟨1/4, 1/4, 1/4, 0⟩
        refine hwit ρ (fR1ModOdd 5 1 1) hρ_eval hρ_surj hρ_ker
          ![0, 1] (by decide) hJ_kill hJ_ne 1 ⟨1 / 4, 1 / 4, 1 / 4, 0⟩
          ![![0, -1, 0, -1], ![-1, -2, 1, 0], ![-1, 3, 1, 0], ![3, 1, 2, 0]]
          ![0, -1, -1, 1] (fun h ↦ by have := congrArg QuaternionAlgebra.re h; norm_num at this)
          (fun k ↦ by fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisI12_37] <;> norm_num))
          (by rw [show basisL37 1 = basisI12_37 from rfl, ofCoord_I12_37]; ext <;> simp <;> norm_num)
          (by decide) ⟨0, by decide⟩
      · -- v = ![1, 1]: R1 * ⟨-1/2, -1/4, 0, 1/4⟩
        refine hwit ρ (fR1ModOdd 5 1 1) hρ_eval hρ_surj hρ_ker
          ![1, 1] (by decide) hJ_kill hJ_ne 0 ⟨-1 / 2, -1 / 4, 0, 1 / 4⟩
          ![![-1, 0, 1, 0], ![1, -1, 0, -1], ![-5, 0, 0, 0], ![-1, 5, 1, 0]]
          ![0, 0, -1, 0] (fun h ↦ by have := congrArg QuaternionAlgebra.re h; norm_num at this)
          (fun k ↦ by fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisR1] <;> norm_num))
          (by rw [show basisL37 0 = basisR1 from rfl, ofCoord_R1]; ext <;> simp <;> norm_num)
          (by decide) ⟨0, by decide⟩
      · -- v = ![2, 1]: I13 * ⟨3/4, -5/8, 0, 1/8⟩
        refine hwit ρ (fR1ModOdd 5 1 1) hρ_eval hρ_surj hρ_ker
          ![2, 1] (by decide) hJ_kill hJ_ne 2 ⟨3 / 4, -5 / 8, 0, 1 / 8⟩
          ![![-1, 1, -1, 0], ![1, 0, -1, 1], ![-4, -1, 1, 0], ![-1, -4, -1, 0]]
          ![-1, 0, -1, 0] (fun h ↦ by have := congrArg QuaternionAlgebra.re h; norm_num at this)
          (fun k ↦ by
            fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisI13_37, basisI12_37, j37Conj] <;> norm_num))
          (by rw [show basisL37 2 = basisI13_37 from rfl, ofCoord_I13_37, ofCoord_I12_37]; ext <;> simp [j37Conj] <;> norm_num)
          (by decide) ⟨0, by decide⟩
      · -- v = ![3, 1]: I13 * ⟨1/4, -1/4, 1/4, 0⟩
        refine hwit ρ (fR1ModOdd 5 1 1) hρ_eval hρ_surj hρ_ker
          ![3, 1] (by decide) hJ_kill hJ_ne 2 ⟨1 / 4, -1 / 4, 1 / 4, 0⟩
          ![![0, 0, 0, -1], ![0, 2, -1, 0], ![0, -3, -1, 0], ![5, -1, -2, 0]]
          ![0, -1, -1, 1] (fun h ↦ by have := congrArg QuaternionAlgebra.re h; norm_num at this)
          (fun k ↦ by
            fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisI13_37, basisI12_37, j37Conj] <;> norm_num))
          (by rw [show basisL37 2 = basisI13_37 from rfl, ofCoord_I13_37, ofCoord_I12_37]; ext <;> simp [j37Conj] <;> norm_num)
          (by decide) ⟨0, by decide⟩
      · -- v = ![4, 1]: I12 * ⟨3/4, 5/8, 0, -1/8⟩
        refine hwit ρ (fR1ModOdd 5 1 1) hρ_eval hρ_surj hρ_ker
          ![4, 1] (by decide) hJ_kill hJ_ne 1 ⟨3 / 4, 5 / 8, 0, -1 / 8⟩
          ![![-2, -1, 1, 0], ![0, 1, 1, 1], ![-3, 1, -1, 0], ![-2, 4, 1, 0]]
          ![-1, 0, -1, 0] (fun h ↦ by have := congrArg QuaternionAlgebra.re h; norm_num at this)
          (fun k ↦ by fin_cases k <;> (rw [ofCoord_R1]; ext <;> simp [basisL37, basisI12_37] <;> norm_num))
          (by rw [show basisL37 1 = basisI12_37 from rfl, ofCoord_I12_37]; ext <;> simp <;> norm_num)
          (by decide) ⟨0, by decide⟩

/-! ### Index-4 left `R₁`-subideals of `I₁₂` and `I₁₃`, and `h(B₃₇) = 3` -/

private def mulR1I12Mod2 (k : Fin 4) (v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  match k with
  | 0 => v
  | 1 => ![v 1 + v 2, v 0 + v 1 + v 2 + v 3, v 0 + v 1 + v 2 + v 3, v 1 + v 2]
  | 2 => ![v 0 + v 2 + v 3, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3, v 1 + v 2 + v 3]
  | 3 => ![v 0 + v 3, v 0 + v 3, v 0 + v 1 + v 2 + v 3, 0]

private def S0_I12 : Finset (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![0, 1, 1, 0], ![1, 0, 0, 0], ![1, 1, 1, 0]}
private def S1_I12 : Finset (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![0, 1, 0, 1], ![1, 0, 0, 1], ![1, 1, 0, 0]}
private def S2_I12 : Finset (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![0, 0, 1, 0], ![1, 1, 0, 1], ![1, 1, 1, 1]}

private abbrev inS0nz (u : Fin 4 → ZMod 2) : Prop :=
  u = ![0, 1, 1, 0] ∨ u = ![1, 0, 0, 0] ∨ u = ![1, 1, 1, 0]
private abbrev inS1nz (u : Fin 4 → ZMod 2) : Prop :=
  u = ![0, 1, 0, 1] ∨ u = ![1, 0, 0, 1] ∨ u = ![1, 1, 0, 0]
private abbrev inS2nz (u : Fin 4 → ZMod 2) : Prop :=
  u = ![0, 0, 1, 0] ∨ u = ![1, 1, 0, 1] ∨ u = ![1, 1, 1, 1]

private def eq4Z2 (u v : Fin 4 → ZMod 2) : Bool :=
  (u 0 == v 0) && (u 1 == v 1) && (u 2 == v 2) && (u 3 == v 3)

private lemma eq4Z2_iff (u v : Fin 4 → ZMod 2) : eq4Z2 u v = true ↔ u = v := by
  simp only [eq4Z2, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; ext i; fin_cases i <;> assumption
  · rintro rfl; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

private def inS0nzB (u : Fin 4 → ZMod 2) : Bool :=
  eq4Z2 u ![0, 1, 1, 0] || eq4Z2 u ![1, 0, 0, 0] || eq4Z2 u ![1, 1, 1, 0]
private def inS1nzB (u : Fin 4 → ZMod 2) : Bool :=
  eq4Z2 u ![0, 1, 0, 1] || eq4Z2 u ![1, 0, 0, 1] || eq4Z2 u ![1, 1, 0, 0]
private def inS2nzB (u : Fin 4 → ZMod 2) : Bool :=
  eq4Z2 u ![0, 0, 1, 0] || eq4Z2 u ![1, 1, 0, 1] || eq4Z2 u ![1, 1, 1, 1]

private def checkPairI12B (v w : Fin 4 → ZMod 2) : Bool :=
  let closed (k : Fin 4) (u : Fin 4 → ZMod 2) : Bool :=
    let r := mulR1I12Mod2 k u
    eq4Z2 r 0 || eq4Z2 r v || eq4Z2 r w || eq4Z2 r (v + w)
  if !eq4Z2 v 0 && !eq4Z2 w 0 && !eq4Z2 v w &&
      closed 0 v && closed 1 v && closed 2 v && closed 3 v &&
      closed 0 w && closed 1 w && closed 2 w && closed 3 w then
    (inS0nzB v && inS0nzB w) || (inS1nzB v && inS1nzB w) || (inS2nzB v && inS2nzB w)
  else true

private lemma mod2_I12_left_ideal_cases_aux :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Fin 2,
      checkPairI12B ![a0, a1, a2, a3] ![b0, b1, b2, b3] = true := by
  decide

private lemma mod2_I12_left_ideal_cases :
    ∀ v w : Fin 4 → ZMod 2, v ≠ 0 → w ≠ 0 → v ≠ w →
      (∀ k : Fin 4, mulR1I12Mod2 k v ∈ ({0, v, w, v + w} : Finset _) ∧
        mulR1I12Mod2 k w ∈ ({0, v, w, v + w} : Finset _)) →
      ({0, v, w, v + w} : Finset _) = S0_I12 ∨
      ({0, v, w, v + w} : Finset _) = S1_I12 ∨
      ({0, v, w, v + w} : Finset _) = S2_I12 := by
  intro v w hv hw hvw hcl
  have hv_eq : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
  have hw_eq : w = ![w 0, w 1, w 2, w 3] := by ext i; fin_cases i <;> rfl
  have hB : checkPairI12B v w = true := by
    rw [hv_eq, hw_eq]
    exact mod2_I12_left_ideal_cases_aux (v 0) (v 1) (v 2) (v 3) (w 0) (w 1) (w 2) (w 3)
  have hcond : (!eq4Z2 v 0 && !eq4Z2 w 0 && !eq4Z2 v w &&
      (eq4Z2 (mulR1I12Mod2 0 v) 0 || eq4Z2 (mulR1I12Mod2 0 v) v || eq4Z2 (mulR1I12Mod2 0 v) w || eq4Z2 (mulR1I12Mod2 0 v) (v + w)) &&
      (eq4Z2 (mulR1I12Mod2 1 v) 0 || eq4Z2 (mulR1I12Mod2 1 v) v || eq4Z2 (mulR1I12Mod2 1 v) w || eq4Z2 (mulR1I12Mod2 1 v) (v + w)) &&
      (eq4Z2 (mulR1I12Mod2 2 v) 0 || eq4Z2 (mulR1I12Mod2 2 v) v || eq4Z2 (mulR1I12Mod2 2 v) w || eq4Z2 (mulR1I12Mod2 2 v) (v + w)) &&
      (eq4Z2 (mulR1I12Mod2 3 v) 0 || eq4Z2 (mulR1I12Mod2 3 v) v || eq4Z2 (mulR1I12Mod2 3 v) w || eq4Z2 (mulR1I12Mod2 3 v) (v + w)) &&
      (eq4Z2 (mulR1I12Mod2 0 w) 0 || eq4Z2 (mulR1I12Mod2 0 w) v || eq4Z2 (mulR1I12Mod2 0 w) w || eq4Z2 (mulR1I12Mod2 0 w) (v + w)) &&
      (eq4Z2 (mulR1I12Mod2 1 w) 0 || eq4Z2 (mulR1I12Mod2 1 w) v || eq4Z2 (mulR1I12Mod2 1 w) w || eq4Z2 (mulR1I12Mod2 1 w) (v + w)) &&
      (eq4Z2 (mulR1I12Mod2 2 w) 0 || eq4Z2 (mulR1I12Mod2 2 w) v || eq4Z2 (mulR1I12Mod2 2 w) w || eq4Z2 (mulR1I12Mod2 2 w) (v + w)) &&
      (eq4Z2 (mulR1I12Mod2 3 w) 0 || eq4Z2 (mulR1I12Mod2 3 w) v || eq4Z2 (mulR1I12Mod2 3 w) w || eq4Z2 (mulR1I12Mod2 3 w) (v + w))) = true := by
    have hclB : ∀ k : Fin 4, ∀ u ∈ ({v, w} : Finset _),
        (eq4Z2 (mulR1I12Mod2 k u) 0 || eq4Z2 (mulR1I12Mod2 k u) v || eq4Z2 (mulR1I12Mod2 k u) w || eq4Z2 (mulR1I12Mod2 k u) (v + w)) = true := by
      intro k u hu
      have hmem : mulR1I12Mod2 k u ∈ ({0, v, w, v + w} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (hcl k).1
        · exact (hcl k).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [Bool.or_eq_true, eq4Z2_iff]
      tauto
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eq4Z2_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hw⟩, hvw⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact hclB _ _ (by simp)
  dsimp only [checkPairI12B] at hB
  rw [hcond, ite_eq_left rfl] at hB
  simp only [Bool.or_eq_true, Bool.and_eq_true, inS0nzB, inS1nzB, inS2nzB, eq4Z2_iff] at hB
  rcases hB with (⟨hv0, hw0⟩ | ⟨hv1, hw1⟩) | ⟨hv2, hw2⟩
  · left
    rcases hv0 with (rfl | rfl) | rfl <;> rcases hw0 with (rfl | rfl) | rfl <;>
      first | exact absurd rfl hvw | decide
  · right; left
    rcases hv1 with (rfl | rfl) | rfl <;> rcases hw1 with (rfl | rfl) | rfl <;>
      first | exact absurd rfl hvw | decide
  · right; right
    rcases hv2 with (rfl | rfl) | rfl <;> rcases hw2 with (rfl | rfl) | rfl <;>
      first | exact absurd rfl hvw | decide

private lemma leftIdeal_I12_index_4 (J : AddSubgroup B37) (hJ_le : J ≤ I12)
    (hJ_mul : ∀ r ∈ R1, ∀ x ∈ J, r * x ∈ J)
    (hJ_idx : J.relIndex I12 = 4) :
    ∃ i : Fin 3, ∃ α : B37, α ≠ 0 ∧ J = (L37 i).map (AddMonoidHom.mulRight α) := by
  have hfin : Finite (I12 ⧸ J.addSubgroupOf I12) :=
    Nat.finite_of_card_ne_zero (by change J.relIndex I12 ≠ 0; omega)
  have hq2 := quot_mod_p_card_isSquare hJ_le
    (fun r hr x hx ↦ R1_mul_mem_I12_37 hr hx) hJ_mul (p := 2) (by decide) hfin
  set J' : AddSubgroup B37 := J ⊔ I12.map (zsmulAddGroupHom (2 : ℤ))
  obtain ⟨hJJ', hJ'I, _, r, hr⟩ := hq2
  change J'.relIndex I12 = (2 ^ r) ^ 2 at hr
  have hmul : J.relIndex J' * J'.relIndex I12 = 4 := by
    rw [AddSubgroup.relIndex_mul_relIndex J J' I12 hJJ' hJ'I, hJ_idx]
  have hr_pos : 0 < r := by
    have hgt : 1 < J'.relIndex I12 :=
      relIndex_sup_zsmul_gt_one hJ_le (by rw [hJ_idx]; decide) hfin
    by_contra hr0; have hr0' : r = 0 := by omega
    rw [hr0', pow_zero, one_pow] at hr; omega
  have hr1 : r = 1 := by
    have hle : (2 ^ r) ^ 2 ≤ 4 := by
      rw [← hr]; exact Nat.le_of_dvd (by norm_num) ⟨J.relIndex J', by rw [mul_comm, hmul]⟩
    by_contra hne
    have hr2 : 2 ≤ r := by omega
    have : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num : 0 < 2) hr2
    nlinarith
  have hJ_eq_J' : J = J' := by
    have hJJ'_idx : J.relIndex J' = 1 := by rw [hr, hr1] at hmul; omega
    apply le_antisymm hJJ'
    intro x hxJ'
    have : Subsingleton (J' ⧸ J.addSubgroupOf J') := (Nat.card_eq_one_iff_unique.mp hJJ'_idx).1
    have hq0 : QuotientAddGroup.mk' (J.addSubgroupOf J') ⟨x, hxJ'⟩ = 0 := Subsingleton.elim _ _
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq0
    exact hq0
  have hJ_2 : ∀ x ∈ I12, (2 : ℤ) • x ∈ J := fun x hx ↦ by
    rw [hJ_eq_J']; exact (le_sup_right : _ ≤ J') ⟨x, hx, rfl⟩
  let coordI12Equiv : (Fin 4 → ℤ) ≃+ I12 :=
    AddEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨ofCoord basisI12_37 x, ⟨x, rfl⟩⟩
         map_zero' := Subtype.ext (TauTrack.GrossZagier.ofCoord_zero _)
         map_add' := fun a b ↦ Subtype.ext (TauTrack.GrossZagier.ofCoord_add _ a b) } :
        (Fin 4 → ℤ) →+ I12)
      ⟨fun _ _ h ↦ ofCoord_I12_37_injective (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  let π : I12 →+ (Fin 4 → ZMod 2) :=
    { toFun := fun x j ↦ ((coordI12Equiv.symm x j : ℤ) : ZMod 2)
      map_zero' := by ext j; simp
      map_add' := fun a b ↦ by ext j; simp }
  have hπ_surj : Function.Surjective π := fun v ↦
    ⟨coordI12Equiv (fun j ↦ ((v j).val : ℤ)), by ext j; simp [π]⟩
  have hπ_ker : ∀ x : I12, π x = 0 ↔ ∃ y : I12, x = (2 : ℤ) • y := by
    intro x; constructor
    · intro hx
      have hdvd : ∀ j : Fin 4, (2 : ℤ) ∣ coordI12Equiv.symm x j := fun j ↦ by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact congrFun hx j
      refine ⟨coordI12Equiv (fun j ↦ coordI12Equiv.symm x j / 2), ?_⟩
      apply coordI12Equiv.symm.injective
      rw [map_zsmul, coordI12Equiv.symm_apply_apply]
      ext j; exact (Int.mul_ediv_cancel' (hdvd j)).symm
    · rintro ⟨y, rfl⟩; ext j
      simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zsmul, Pi.smul_apply, zsmul_eq_mul,
        Int.cast_ofNat, Pi.zero_apply]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
  have hbasisR1_mem : ∀ k : Fin 4, basisR1 k ∈ R1 := fun k ↦
    ⟨Pi.single k 1, by simp only [ofCoord, Fin.sum_univ_four]; fin_cases k <;> simp⟩
  have hπ_mul : ∀ (k : Fin 4) (x : I12),
      π ⟨basisR1 k * x.1, R1_mul_mem_I12_37 (hbasisR1_mem k) x.2⟩ =
        mulR1I12Mod2 k (π x) := by
    intro k x
    set u := coordI12Equiv.symm x
    have hx : x.1 = ofCoord basisI12_37 u := (congrArg Subtype.val (coordI12Equiv.apply_symm_apply x)).symm
    have hπx : π x = fun j ↦ (u j : ZMod 2) := rfl
    rw [hπx]
    have hstep : ∀ (w : Fin 4 → ℤ), basisR1 k * x.1 = ofCoord basisI12_37 w →
        π ⟨basisR1 k * x.1, R1_mul_mem_I12_37 (hbasisR1_mem k) x.2⟩ =
          fun j ↦ (w j : ZMod 2) := by
      intro w hw
      have hcw : coordI12Equiv.symm ⟨basisR1 k * x.1, R1_mul_mem_I12_37 (hbasisR1_mem k) x.2⟩ = w := by
        apply coordI12Equiv.injective
        rw [coordI12Equiv.apply_symm_apply]; ext1; exact hw
      ext j; simp [π, hcw]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have h3 : (3 : ZMod 2) = 1 := rfl
    have h4 : (4 : ZMod 2) = 0 := rfl
    have h5 : (5 : ZMod 2) = 1 := rfl
    have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
    have hn : ∀ a : ZMod 2, -a = a := by decide
    fin_cases k
    · rw [hstep u (by rw [hx]; ext <;> simp [basisR1])]
      rfl
    · rw [hstep ![u 1 + u 2 + 2 * u 3, -u 0 - u 1 + u 2 - u 3, -u 0 - u 1 + u 2 + u 3, u 1 - u 2]
        (by rw [hx, ofCoord_I12_37, ofCoord_I12_37]; ext <;> simp [basisR1] <;> ring)]
      ext j; fin_cases j <;> simp [mulR1I12Mod2, h2, hsub, hn]
    · rw [hstep ![u 0 + 2 * u 1 - 3 * u 2 - u 3, -u 0 + u 1 + u 2 + 4 * u 3,
          u 0 + u 1 + u 2 + 3 * u 3, -u 1 - u 2 - u 3]
        (by rw [hx, ofCoord_I12_37, ofCoord_I12_37]; ext <;> simp [basisR1] <;> ring)]
      ext j; fin_cases j <;> simp [mulR1I12Mod2, h2, h3, h4, hsub, hn]
    · rw [hstep ![u 0 - 5 * u 3, -u 0 + 2 * u 1 - 4 * u 2 - u 3,
          -u 0 + 3 * u 1 - u 2 + u 3, 2 * u 0]
        (by rw [hx, ofCoord_I12_37, ofCoord_I12_37]; ext <;> simp [basisR1] <;> ring)]
      ext j; fin_cases j <;> simp [mulR1I12Mod2, h2, h3, h4, h5, hsub, hn]
  let WJ : AddSubgroup (Fin 4 → ZMod 2) := (J.addSubgroupOf I12).map π
  -- `|WJ| = 4`
  have hWJ_card : Nat.card WJ = 4 := by
    let ψ : (I12 ⧸ J.addSubgroupOf I12) →+ ((Fin 4 → ZMod 2) ⧸ WJ) :=
      QuotientAddGroup.lift (J.addSubgroupOf I12) ((QuotientAddGroup.mk' WJ).comp π)
        (fun x hxJ ↦ by
          change QuotientAddGroup.mk' WJ (π x) = 0
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
          exact ⟨x, hxJ, rfl⟩)
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        have hmem : π x ∈ WJ := by
          change QuotientAddGroup.mk' WJ (π x) = 0 at hq
          rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq
        obtain ⟨y, hyJ, hyx⟩ := hmem
        have hker : π (x - y) = 0 := by rw [map_sub, hyx, sub_self]
        obtain ⟨z, hz⟩ := (hπ_ker _).mp hker
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        have hx_eq : x.1 = y.1 + (2 : ℤ) • z.1 := by
          have hz1 : x.1 - y.1 = (2 : ℤ) • z.1 := congrArg Subtype.val hz
          rw [← hz1]; abel
        change x.1 ∈ J
        rw [hx_eq]; exact J.add_mem hyJ (hJ_2 z.1 z.2)
      · intro q
        obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        obtain ⟨x, rfl⟩ := hπ_surj v
        exact ⟨QuotientAddGroup.mk' _ x, rfl⟩
    have hq_card : Nat.card ((Fin 4 → ZMod 2) ⧸ WJ) = 4 := by
      rw [← Nat.card_congr (Equiv.ofBijective ψ hψ_bij), ← hJ_idx]; rfl
    have htot := AddSubgroup.card_mul_index WJ
    have h16 : Nat.card (Fin 4 → ZMod 2) = 16 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
    have hidx : WJ.index = 4 := hq_card
    rw [hidx, h16] at htot; omega
  classical
  let WJ_fin : Finset (Fin 4 → ZMod 2) := Finset.univ.filter (· ∈ WJ)
  have hWJ_fin_card : WJ_fin.card = 4 := by
    change (Finset.univ.filter (· ∈ WJ)).card = 4
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hWJ_card
  have h0_mem : (0 : Fin 4 → ZMod 2) ∈ WJ_fin := by simp [WJ_fin, WJ.zero_mem]
  have hne0 : (WJ_fin.erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0_mem, hWJ_fin_card]; omega
  obtain ⟨v, hv_er⟩ := hne0
  have hv_mem : v ∈ WJ_fin := Finset.mem_of_mem_erase hv_er
  have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv_er
  have hne1 : ((WJ_fin.erase 0).erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem h0_mem, hWJ_fin_card]; omega
  obtain ⟨w, hw_er⟩ := hne1
  have hw_er0 : w ∈ WJ_fin.erase 0 := Finset.mem_of_mem_erase hw_er
  have hw_mem : w ∈ WJ_fin := Finset.mem_of_mem_erase hw_er0
  have hvw : v ≠ w := (Finset.ne_of_mem_erase hw_er).symm
  have hw0 : w ≠ 0 := Finset.ne_of_mem_erase hw_er0
  have hWJ_eq : WJ_fin = {0, v, w, v + w} := by
    have hsub : ({0, v, w, v + w} : Finset _) ⊆ WJ_fin := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h0_mem
      · exact hv_mem
      · exact hw_mem
      · simp only [WJ_fin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact WJ.add_mem (Finset.mem_filter.mp hv_mem).2 (Finset.mem_filter.mp hw_mem).2
    have h4 : ({0, v, w, v + w} : Finset _).card = 4 := by
      have hvw0 : v + w ≠ 0 := fun h ↦ hvw (by
        have h2 : ∀ a : Fin 4 → ZMod 2, a + a = 0 := fun a ↦ by ext j; exact CharTwo.add_self_eq_zero _
        calc v = v + (w + w) := by rw [h2, add_zero]
          _ = (v + w) + w := (add_assoc v w w).symm
          _ = w := by rw [h, zero_add])
      have hvwv : v + w ≠ v := fun h ↦ hw0 (by simpa using h)
      have hvww : v + w ≠ w := fun h ↦ hv0 (by simpa [add_comm] using h)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp [hv0, hw0, hvw, hvw0.symm, hvwv.symm, hvww.symm, Ne.symm]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [h4, hWJ_fin_card])).symm
  have hclosed : ∀ k : Fin 4, mulR1I12Mod2 k v ∈ ({0, v, w, v + w} : Finset _) ∧
      mulR1I12Mod2 k w ∈ ({0, v, w, v + w} : Finset _) := by
    intro k
    have hmem_k : ∀ u ∈ WJ_fin, mulR1I12Mod2 k u ∈ WJ_fin := by
      intro u hu
      obtain ⟨x, hxJ, rfl⟩ := (Finset.mem_filter.mp hu).2
      simp only [WJ_fin, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hπ_mul k x]
      exact ⟨_, hJ_mul _ (hbasisR1_mem k) x.1 hxJ, rfl⟩
    rw [← hWJ_eq]
    exact ⟨hmem_k v hv_mem, hmem_k w hw_mem⟩
  have hcases := mod2_I12_left_ideal_cases v w hv0 hw0 hvw hclosed
  rw [← hWJ_eq] at hcases
  have hbasisL37_mem : ∀ (i : Fin 3) (k : Fin 4), basisL37 i k ∈ L37 i := fun i k ↦
    (mem_L37_iff_range i _).mpr ⟨Pi.single k 1, by simp only [ofCoord, Fin.sum_univ_four]; fin_cases k <;> simp⟩
  have hmatch : ∀ (i : Fin 3) (α : B37) (S : Finset (Fin 4 → ZMod 2)),
      WJ_fin = S → α ≠ 0 →
      ∀ (hK_le : ∀ a ∈ L37 i, a * α ∈ I12),
      (∀ x ∈ I12, (2 : ℤ) • x ∈ (L37 i).map (AddMonoidHom.mulRight α)) →
      (∀ k : Fin 4, π ⟨basisL37 i k * α, hK_le _ (hbasisL37_mem i k)⟩ ∈ S) →
      (∀ s ∈ S, ∃ x : I12, x.1 ∈ (L37 i).map (AddMonoidHom.mulRight α) ∧ π x = s) →
      ∃ i' : Fin 3, ∃ α' : B37, α' ≠ 0 ∧ J = (L37 i').map (AddMonoidHom.mulRight α') := by
    intro i α S hWS hα0 hK_le hK_2 hK_sub hK_surj
    refine ⟨i, α, hα0, ?_⟩
    let K := (L37 i).map (AddMonoidHom.mulRight α)
    ext x
    constructor
    · intro hxJ
      have hxS : π ⟨x, hJ_le hxJ⟩ ∈ S := by
        rw [← hWS]; simp only [WJ_fin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨x, hJ_le hxJ⟩, hxJ, rfl⟩
      obtain ⟨y, hyK, hyx⟩ := hK_surj _ hxS
      have hker : π (⟨x, hJ_le hxJ⟩ - y) = 0 := by rw [map_sub, hyx, sub_self]
      obtain ⟨z, hz⟩ := (hπ_ker _).mp hker
      have hx_eq : x = y.1 + (2 : ℤ) • z.1 := by
        have hz1 : x - y.1 = (2 : ℤ) • z.1 := congrArg Subtype.val hz
        rw [← hz1]; abel
      rw [hx_eq]; exact K.add_mem hyK (hK_2 z.1 z.2)
    · intro hxK
      obtain ⟨a, ha, rfl⟩ := hxK
      have haI : a * α ∈ I12 := hK_le a ha
      have hπ_in_S : π ⟨a * α, haI⟩ ∈ S := by
        obtain ⟨u, rfl⟩ := (mem_L37_iff_range i a).mp ha
        have hsum : (⟨ofCoord (basisL37 i) u * α, haI⟩ : I12) =
            ∑ k : Fin 4, (u k : ℤ) • (⟨basisL37 i k * α, hK_le _ (hbasisL37_mem i k)⟩ : I12) := by
          ext1
          change ofCoord (basisL37 i) u * α =
            I12.subtype (∑ k : Fin 4, (u k : ℤ) • (⟨basisL37 i k * α, hK_le _ (hbasisL37_mem i k)⟩ : I12))
          rw [map_sum]; simp only [map_zsmul, ofCoord, Finset.sum_mul, smul_mul_assoc]; rfl
        rw [hsum, map_sum, ← hWS]
        simp only [WJ_fin, Finset.mem_filter, Finset.mem_univ, true_and]
        refine WJ.sum_mem fun k _ ↦ ?_
        rw [map_zsmul]
        refine WJ.zsmul_mem ?_ (u k)
        have := hK_sub k
        rw [← hWS] at this
        exact (Finset.mem_filter.mp this).2
      rw [← hWS] at hπ_in_S
      obtain ⟨y, hyJ, hyx⟩ := (Finset.mem_filter.mp hπ_in_S).2
      have hker : π (⟨a * α, haI⟩ - y) = 0 := by rw [map_sub, hyx, sub_self]
      obtain ⟨z, hz⟩ := (hπ_ker _).mp hker
      have hx_eq : a * α = y.1 + (2 : ℤ) • z.1 := by
        have hz1 : a * α - y.1 = (2 : ℤ) • z.1 := congrArg Subtype.val hz
        rw [← hz1]; abel
      change a * α ∈ J
      rw [hx_eq]; exact J.add_mem hyJ (hJ_2 z.1 z.2)
  have hπ_eq_of_coord : ∀ (q : I12) (w : Fin 4 → ℤ), q.1 = ofCoord basisI12_37 w →
      π q = fun j ↦ (w j : ZMod 2) := by
    intro q w hw
    have hcw : coordI12Equiv.symm q = w := by
      apply coordI12Equiv.injective; rw [coordI12Equiv.apply_symm_apply]; ext1; exact hw
    ext j; simp [π, hcw]
  rcases hcases with hS0 | hS1 | hS2
  · -- S0_I12: R1 * 2
    let twoB : B37 := ⟨2, 0, 0, 0⟩
    have hK_le : ∀ a ∈ L37 0, a * twoB ∈ I12 := by
      rintro _ ⟨x, rfl⟩
      refine ⟨![-x 0 - x 2 - x 3, x 1 + x 2 + x 3, x 1 - x 2 + x 3, -2 * x 3], ?_⟩
      rw [ofCoord_R1, ofCoord_I12_37]; ext <;> simp [twoB] <;> ring
    refine hmatch 0 twoB S0_I12 hS0 (fun h ↦ by have := congrArg QuaternionAlgebra.re h; simp [twoB] at this) hK_le
      (fun x hx ↦ ⟨x, I12_37_le_R1 hx, by
        change x * twoB = (2 : ℤ) • x
        rw [two_zsmul]; ext <;> simp [twoB] <;> ring⟩)
      (fun k ↦ by
        fin_cases k
        · rw [hπ_eq_of_coord _ ![-1, 0, 0, 0] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisR1, twoB])]; decide
        · rw [hπ_eq_of_coord _ ![0, 1, 1, 0] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisR1, twoB]; ring)]; decide
        · rw [hπ_eq_of_coord _ ![-1, 1, -1, 0] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisR1, twoB] <;> ring)]; decide
        · rw [hπ_eq_of_coord _ ![-1, 1, 1, -2] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisR1, twoB] <;> ring)]; decide)
      (fun s hs ↦ by
        simp only [S0_I12, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨(0 : I12), AddSubgroup.zero_mem _, (map_zero π).trans (by decide)⟩
        · refine ⟨⟨ofCoord basisR1 ![0, 1, 0, 0] * twoB, hK_le _ ⟨_, rfl⟩⟩, ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
          refine (hπ_eq_of_coord ⟨_, _⟩ ![0, 1, 1, 0] (by dsimp only; rw [ofCoord_R1, ofCoord_I12_37]; ext <;> simp [twoB]; ring)).trans (by decide)
        · refine ⟨⟨ofCoord basisR1 ![1, 0, 0, 0] * twoB, hK_le _ ⟨_, rfl⟩⟩, ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
          refine (hπ_eq_of_coord ⟨_, _⟩ ![-1, 0, 0, 0] (by dsimp only; rw [ofCoord_R1, ofCoord_I12_37]; ext <;> simp [twoB])).trans (by decide)
        · refine ⟨⟨ofCoord basisR1 ![0, 0, 1, 0] * twoB, hK_le _ ⟨_, rfl⟩⟩, ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
          refine (hπ_eq_of_coord ⟨_, _⟩ ![-1, 1, -1, 0] (by dsimp only; rw [ofCoord_R1, ofCoord_I12_37]; ext <;> simp [twoB] <;> ring)).trans (by decide))
  · -- S1_I12: I13 * star (basisI23_37 0)
    let β : B37 := basisI23_37 0
    have hβ_mem : β ∈ I23 := ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four, β]⟩
    have hnrd_β : nrd β = 2 := by simp [β, basisI23_37, nrd_B37]; norm_num
    have hK_le : ∀ a ∈ L37 2, a * star β ∈ I12 := fun a ha ↦ I13_mul_star_I23 ha hβ_mem
    have hK_2 : ∀ x ∈ I12, (2 : ℤ) • x ∈ (L37 2).map (AddMonoidHom.mulRight (star β)) := by
      intro x hx
      refine ⟨x * β, I12_37_mul_I23_37 hx hβ_mem, ?_⟩
      change (x * β) * star β = (2 : ℤ) • x
      rw [mul_assoc, self_mul_star_B37, hnrd_β, two_zsmul]
      ext <;> simp <;> ring
    refine hmatch 2 (star β) S1_I12 hS1 (fun h ↦ by
      have := congrArg QuaternionAlgebra.re h; simp [β, basisI23_37] at this) hK_le hK_2
      (fun k ↦ by
        fin_cases k
        · rw [hπ_eq_of_coord _ ![-1, 1, 0, 0] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisI13_37, basisI12_37, β, basisI23_37] <;> ring)]; decide
        · rw [hπ_eq_of_coord _ ![1, 1, 0, 0] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisI13_37, basisI12_37, β, basisI23_37] <;> ring)]; decide
        · rw [hπ_eq_of_coord _ ![0, -1, 0, 1] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisI13_37, basisI12_37, β, basisI23_37] <;> ring)]; decide
        · rw [hπ_eq_of_coord _ ![1, 1, 2, 0] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisI13_37, basisI12_37, β, basisI23_37] <;> ring)]; decide)
      (fun s hs ↦ by
        simp only [S1_I12, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨(0 : I12), AddSubgroup.zero_mem _, (map_zero π).trans (by decide)⟩
        · refine ⟨⟨ofCoord basisI13_37 ![0, 0, 1, 0] * star β, hK_le _ ⟨_, rfl⟩⟩, ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
          refine (hπ_eq_of_coord ⟨_, _⟩ ![0, -1, 0, 1] (by dsimp only; rw [ofCoord_I13_37, ofCoord_I12_37, ofCoord_I12_37]; ext <;> simp [β, basisI23_37] <;> ring)).trans (by decide)
        · refine ⟨⟨ofCoord basisI13_37 ![1, 0, 1, 0] * star β, hK_le _ ⟨_, rfl⟩⟩, ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
          refine (hπ_eq_of_coord ⟨_, _⟩ ![-1, 0, 0, 1] (by dsimp only; rw [ofCoord_I13_37, ofCoord_I12_37, ofCoord_I12_37]; ext <;> simp [β, basisI23_37] <;> ring)).trans (by decide)
        · refine ⟨⟨ofCoord basisI13_37 ![1, 0, 0, 0] * star β, hK_le _ ⟨_, rfl⟩⟩, ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
          refine (hπ_eq_of_coord ⟨_, _⟩ ![-1, 1, 0, 0] (by dsimp only; rw [ofCoord_I13_37, ofCoord_I12_37, ofCoord_I12_37]; ext <;> simp [β, basisI23_37] <;> ring)).trans (by decide))
  · -- S2_I12: I13 * star (basisI23_37 1)
    let β : B37 := basisI23_37 1
    have hβ_mem : β ∈ I23 := ⟨![0, 1, 0, 0], by simp [ofCoord, Fin.sum_univ_four, β]⟩
    have hnrd_β : nrd β = 2 := by simp [β, basisI23_37, nrd_B37]; norm_num
    have hK_le : ∀ a ∈ L37 2, a * star β ∈ I12 := fun a ha ↦ I13_mul_star_I23 ha hβ_mem
    have hK_2 : ∀ x ∈ I12, (2 : ℤ) • x ∈ (L37 2).map (AddMonoidHom.mulRight (star β)) := by
      intro x hx
      refine ⟨x * β, I12_37_mul_I23_37 hx hβ_mem, ?_⟩
      change (x * β) * star β = (2 : ℤ) • x
      rw [mul_assoc, self_mul_star_B37, hnrd_β, two_zsmul]
      ext <;> simp <;> ring
    refine hmatch 2 (star β) S2_I12 hS2 (fun h ↦ by
      have := congrArg QuaternionAlgebra.re h; simp [β, basisI23_37] at this) hK_le hK_2
      (fun k ↦ by
        fin_cases k
        · rw [hπ_eq_of_coord _ ![0, 0, 1, 0] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisI13_37, basisI12_37, β, basisI23_37] <;> ring)]; decide
        · rw [hπ_eq_of_coord _ ![-1, 1, 1, -1] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisI13_37, basisI12_37, β, basisI23_37] <;> ring)]; decide
        · rw [hπ_eq_of_coord _ ![2, 0, 0, 0] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisI13_37, basisI12_37, β, basisI23_37] <;> ring)]; decide
        · rw [hπ_eq_of_coord _ ![1, -1, 0, -1] (by rw [ofCoord_I12_37]; ext <;> simp [basisL37, basisI13_37, basisI12_37, β, basisI23_37] <;> ring)]; decide)
      (fun s hs ↦ by
        simp only [S2_I12, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨(0 : I12), AddSubgroup.zero_mem _, (map_zero π).trans (by decide)⟩
        · refine ⟨⟨ofCoord basisI13_37 ![1, 0, 0, 0] * star β, hK_le _ ⟨_, rfl⟩⟩, ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
          refine (hπ_eq_of_coord ⟨_, _⟩ ![0, 0, 1, 0] (by dsimp only; rw [ofCoord_I13_37, ofCoord_I12_37, ofCoord_I12_37]; ext <;> simp [β, basisI23_37] <;> ring)).trans (by decide)
        · refine ⟨⟨ofCoord basisI13_37 ![0, 0, 0, 1] * star β, hK_le _ ⟨_, rfl⟩⟩, ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
          refine (hπ_eq_of_coord ⟨_, _⟩ ![1, -1, 0, -1] (by dsimp only; rw [ofCoord_I13_37, ofCoord_I12_37, ofCoord_I12_37]; ext <;> simp [β, basisI23_37] <;> ring)).trans (by decide)
        · refine ⟨⟨ofCoord basisI13_37 ![0, 1, 0, 0] * star β, hK_le _ ⟨_, rfl⟩⟩, ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
          refine (hπ_eq_of_coord ⟨_, _⟩ ![-1, 1, 1, -1] (by dsimp only; rw [ofCoord_I13_37, ofCoord_I12_37, ofCoord_I12_37]; ext <;> simp [β, basisI23_37] <;> ring)).trans (by decide))

private lemma leftIdeal_L37_index_4 (i₀ : Fin 3) (J : AddSubgroup B37) (hJ_le : J ≤ L37 i₀)
    (hJ_mul : ∀ r ∈ R1, ∀ x ∈ J, r * x ∈ J) (hJ_idx : J.relIndex (L37 i₀) = 4) :
    ∃ i : Fin 3, ∃ α : B37, α ≠ 0 ∧ J = (L37 i).map (AddMonoidHom.mulRight α) := by
  fin_cases i₀
  · exact leftIdeal_R1_index_p_sq (p := 2) (Or.inl rfl) J hJ_le hJ_mul hJ_idx
  · exact leftIdeal_I12_index_4 J hJ_le hJ_mul hJ_idx
  · -- Conjugate by `j37Conj` to reduce `I13` to `I12`
    let conjHom : B37 →+ B37 :=
      { toFun := j37Conj, map_zero' := by ext <;> simp [j37Conj], map_add' := j37Conj_add }
    let J' : AddSubgroup B37 := J.map conjHom
    have hJ'_le : J' ≤ I12 := by
      rintro _ ⟨x, hxJ, rfl⟩; exact j37Conj_mem_I12_37_iff.mpr (hJ_le hxJ)
    have hJ'_mul : ∀ r ∈ R1, ∀ x ∈ J', r * x ∈ J' := by
      rintro r hr _ ⟨x, hxJ, rfl⟩
      refine ⟨j37Conj r * x, hJ_mul _ (j37Conj_mem_R1 hr) x hxJ, ?_⟩
      change j37Conj (j37Conj r * x) = r * j37Conj x
      rw [j37Conj_mul, j37Conj_invol]
    have hJ'_idx : J'.relIndex I12 = 4 := by
      let φ : I13 →+ (I12 ⧸ J'.addSubgroupOf I12) :=
        (QuotientAddGroup.mk' (J'.addSubgroupOf I12)).comp
          ({ toFun := fun x : I13 ↦ ⟨j37Conj x.1, j37Conj_mem_I12_37_iff.mpr x.2⟩
             map_zero' := Subtype.ext (by ext <;> simp [j37Conj])
             map_add' := fun a b ↦ Subtype.ext (j37Conj_add a.1 b.1) } : I13 →+ I12)
      have hφ_surj : Function.Surjective φ := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        exact ⟨⟨j37Conj x.1, j37Conj_mem_I13_37_iff.mpr x.2⟩, by
          dsimp [φ]; congr 1; exact Subtype.ext (j37Conj_invol x.1)⟩
      have hφ_ker : φ.ker = J.addSubgroupOf I13 := by
        ext x
        simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf, J', AddSubgroup.mem_map]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          have : y = x.1 := by
            have := congrArg j37Conj hyx; simpa [conjHom, j37Conj_invol] using this
          exact this ▸ hy, fun hx ↦ ⟨x.1, hx, rfl⟩⟩
      have hcard := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
      rw [hφ_ker] at hcard
      change Nat.card (I12 ⧸ J'.addSubgroupOf I12) = 4
      rw [← hcard]; exact hJ_idx
    obtain ⟨i, α, hα0, hJ'eq⟩ := leftIdeal_I12_index_4 J' hJ'_le hJ'_mul hJ'_idx
    let w37 : Fin 3 → Fin 3 := ![0, 2, 1]
    refine ⟨w37 i, j37Conj α, fun h0 ↦ hα0 (by have := congrArg j37Conj h0; rw [j37Conj_invol] at this; rw [this]; ext <;> simp [j37Conj]), ?_⟩
    have hLw : ∀ a : B37, a ∈ L37 (w37 i) ↔ j37Conj a ∈ L37 i := fun a ↦ by
      fin_cases i
      · exact ⟨fun h ↦ j37Conj_mem_R1 h, fun h ↦ by have h1 := j37Conj_mem_R1 h; rwa [j37Conj_invol] at h1⟩
      · exact j37Conj_mem_I12_37_iff.symm
      · exact j37Conj_mem_I13_37_iff.symm
    ext x
    simp only [AddSubgroup.mem_map, AddMonoidHom.mulRight_apply]
    constructor
    · intro hxJ
      have hx' : j37Conj x ∈ J' := ⟨x, hxJ, rfl⟩
      rw [hJ'eq] at hx'
      obtain ⟨a, ha, hax⟩ := hx'
      refine ⟨j37Conj a, (hLw _).mpr (by simpa [j37Conj_invol] using ha), ?_⟩
      have := congrArg j37Conj hax
      simpa [j37Conj_mul, j37Conj_invol] using this
    · rintro ⟨a, ha, rfl⟩
      have hx' : j37Conj (a * j37Conj α) ∈ J' := by
        rw [hJ'eq]
        exact ⟨j37Conj a, (hLw a).mp ha, by rw [j37Conj_mul, j37Conj_invol]; rfl⟩
      obtain ⟨y, hyJ, hyx⟩ := hx'
      have hy : y = a * j37Conj α := by
        have := congrArg j37Conj hyx; simpa [conjHom, j37Conj_invol] using this
      exact hy ▸ hyJ

/-- **Class number `h(B₃₇) = 3`**: every nonzero left `R₁`-ideal in `R₁` is right-equivalent to
`R₁`, `I₁₂`, or `I₁₃`. -/
theorem leftIdeal_R1_three_classes (I : AddSubgroup B37) (hI_le : I ≤ R1.toAddSubgroup)
    (hI_mul : ∀ r ∈ R1, ∀ x ∈ I, r * x ∈ I) (hI_ne : I ≠ ⊥) :
    ∃ i : Fin 3, ∃ x : B37, x ≠ 0 ∧ I = (L37 i).map (AddMonoidHom.mulRight x) := by
  let I_coord : AddSubgroup (Fin 4 → ℤ) :=
    (I.addSubgroupOf R1.toAddSubgroup).map coordR1Equiv.symm.toAddMonoidHom
  obtain ⟨v, hv0, hvI, hrel⟩ := minkowski_R1 I hI_le hI_mul hI_ne
  let x₀ : B37 := ofCoord basisR1 v
  have hx₀0 : x₀ ≠ 0 := fun h0 ↦
    hv0 (ofCoord_R1_37_injective (by simpa [x₀, ofCoord_R1] using h0))
  let K : AddSubgroup B37 := R1.toAddSubgroup.map (AddMonoidHom.mulRight x₀)
  have hKI : K ≤ I := by
    rintro _ ⟨r, hr, rfl⟩; exact hI_mul r hr x₀ hvI
  have hK_mul : ∀ r ∈ R1, ∀ z ∈ K, r * z ∈ K := by
    rintro r hr _ ⟨a, ha, rfl⟩; exact ⟨r * a, R1.mul_mem hr ha, by simp [mul_assoc]⟩
  have hrel_eq : K.relIndex I = (leftMulR1Hom v).range.relIndex I_coord := by
    let φ : I_coord →+ (I ⧸ K.addSubgroupOf I) :=
      (QuotientAddGroup.mk' (K.addSubgroupOf I)).comp
        ({ toFun := fun u : I_coord ↦ ⟨ofCoord basisR1 u.1, by
             obtain ⟨⟨y, hyR⟩, hyI, hyu⟩ := u.2
             have : ofCoord basisR1 u.1 = y := by
               change coordR1Equiv.symm ⟨y, hyR⟩ = u.1 at hyu
               have h1 := congrArg coordR1Equiv hyu
               rw [coordR1Equiv.apply_symm_apply] at h1
               exact (congrArg Subtype.val h1).symm
             exact this ▸ hyI⟩
           map_zero' := Subtype.ext (TauTrack.GrossZagier.ofCoord_zero _)
           map_add' := fun a b ↦ Subtype.ext (TauTrack.GrossZagier.ofCoord_add _ a.1 b.1) } : I_coord →+ I)
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      refine ⟨⟨coordR1Equiv.symm ⟨y.1, hI_le y.2⟩, ⟨⟨y.1, hI_le y.2⟩, y.2, rfl⟩⟩, ?_⟩
      dsimp [φ]; congr 1; ext1
      exact congrArg (fun t : R1.toAddSubgroup ↦ t.1) (coordR1Equiv.apply_symm_apply ⟨y.1, hI_le y.2⟩)
    have hφ_ker : φ.ker = (leftMulR1Hom v).range.addSubgroupOf I_coord := by
      ext u
      simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range, K, AddSubgroup.mem_map,
        AddMonoidHom.mulRight_apply]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, ha⟩
        exact ⟨a, ofCoord_R1_37_injective (by rw [leftMulR1Hom_eq]; exact ha)⟩
      · rintro ⟨a, ha⟩
        exact ⟨ofCoord basisR1 a, ⟨a, rfl⟩, by rw [← leftMulR1Hom_eq, ha]⟩
    have hcard := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    rw [hφ_ker] at hcard
    exact hcard.symm
  let d : ℕ := K.relIndex I
  have hd_lt : d < 36 := by rw [show d = K.relIndex I from rfl, hrel_eq]; exact hrel
  have hd_pos : 0 < d := by
    -- `K` has finite index in `R1` since `nrd x₀ ∈ ℤ>0` gives `nrd x₀ • R1 ≤ K`
    obtain ⟨m, hm⟩ := nrd_mem_O37_int 0 ⟨v, rfl⟩
    have hm_pos : 0 < m := by exact_mod_cast hm ▸ nrd_pos_B37 hx₀0
    let q : ℕ := m.toNat
    have hq_pos : 0 < q := Int.lt_toNat.mpr hm_pos
    have hq_mem : ∀ r ∈ R1, q • r ∈ K := fun r hr ↦ by
      refine ⟨r * star x₀, R1.mul_mem hr (star_mem_R1_37 ⟨v, rfl⟩), ?_⟩
      change (r * star x₀) * x₀ = q • r
      rw [mul_assoc, star_mul_self_B37, hm,
        show (m : ℚ) = (q : ℚ) from by exact_mod_cast (Int.toNat_of_nonneg hm_pos.le).symm]
      ext <;> simp <;> ring
    have hI_fin : Finite (I ⧸ K.addSubgroupOf I) := by
      have : NeZero q := ⟨hq_pos.ne'⟩
      have hfin_R1 : Finite (R1.toAddSubgroup ⧸ K.addSubgroupOf R1.toAddSubgroup) := by
        let f : (Fin 4 → ZMod q) → (R1.toAddSubgroup ⧸ K.addSubgroupOf R1.toAddSubgroup) :=
          fun c ↦ QuotientAddGroup.mk' _ (coordR1Equiv (fun j ↦ (c j).val))
        refine Finite.of_surjective f fun z ↦ ?_
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
        set u := coordR1Equiv.symm r
        refine ⟨fun j ↦ (u j : ZMod q), ?_⟩
        dsimp only [f]
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
        change (-(coordR1Equiv (fun j ↦ ((u j : ZMod q).val : ℤ))) + r).1 ∈ K
        have hdiff : -(fun j ↦ ((u j : ZMod q).val : ℤ)) + u =
            q • (fun j ↦ (u j - ((u j : ZMod q).val : ℤ)) / (q : ℤ)) := by
          ext j
          have hdvd : (q : ℤ) ∣ u j - ((u j : ZMod q).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, sub_self]
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
          rw [Int.mul_ediv_cancel' hdvd]; ring
        have hr_eq : r = coordR1Equiv u := (coordR1Equiv.apply_symm_apply r).symm
        rw [hr_eq, ← map_neg, ← map_add, hdiff, map_nsmul]
        exact hq_mem _ (coordR1Equiv _).2
      let incl : (I ⧸ K.addSubgroupOf I) →+ (R1.toAddSubgroup ⧸ K.addSubgroupOf R1.toAddSubgroup) :=
        QuotientAddGroup.map (K.addSubgroupOf I) (K.addSubgroupOf R1.toAddSubgroup)
          (AddSubgroup.inclusion hI_le) (fun _ hx ↦ hx)
      have hincl_inj : Function.Injective incl := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
        change QuotientAddGroup.mk' (K.addSubgroupOf R1.toAddSubgroup) ⟨x.1, hI_le x.2⟩ = 0 at hz
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hz ⊢
        exact hz
      exact Finite.of_injective incl hincl_inj
    exact Nat.card_pos
  obtain ⟨m, hm⟩ := relIndex_isSquare_of_no_37 d hd_pos (fun p _ hp_dvd ↦ by
    have := Nat.le_of_dvd hd_pos hp_dvd; omega) I K hKI hI_mul hK_mul rfl
  -- Helper: `[L37 i₀ : p • L37 i₀] = p ^ 4`
  have hrelIndex_p_L37 : ∀ (i₀ : Fin 3) (p : ℕ), 0 < p →
      ((L37 i₀).map (zsmulAddGroupHom (p : ℤ))).relIndex (L37 i₀) = p ^ 4 := by
    intro i₀ p hp
    have : NeZero p := ⟨hp.ne'⟩
    let φ : L37 i₀ →+ (Fin 4 → ZMod p) :=
      { toFun := fun x j ↦ (((coordL37Equiv i₀).symm x j : ℤ) : ZMod p)
        map_zero' := by ext j; simp
        map_add' := fun a b ↦ by ext j; simp }
    have hφ_surj : Function.Surjective φ := fun v ↦
      ⟨coordL37Equiv i₀ (fun j ↦ ((v j).val : ℤ)), by ext j; simp [φ]⟩
    have hφ_ker : φ.ker = ((L37 i₀).map (zsmulAddGroupHom (p : ℤ))).addSubgroupOf (L37 i₀) := by
      ext x
      simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map,
        zsmulAddGroupHom_apply]
      constructor
      · intro hx
        have hdvd : ∀ j : Fin 4, (p : ℤ) ∣ (coordL37Equiv i₀).symm x j := fun j ↦ by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact congrFun hx j
        let y := coordL37Equiv i₀ (fun j ↦ (coordL37Equiv i₀).symm x j / p)
        refine ⟨y.1, y.2, ?_⟩
        have hy : (p : ℤ) • y = x := by
          apply (coordL37Equiv i₀).symm.injective
          rw [map_zsmul, (coordL37Equiv i₀).symm_apply_apply]
          ext j; exact Int.mul_ediv_cancel' (hdvd j)
        exact congrArg Subtype.val hy
      · rintro ⟨a, ha, hax⟩
        have hax' : (p : ℤ) • (⟨a, ha⟩ : L37 i₀) = x := Subtype.ext hax
        rw [← hax']
        ext j
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zsmul, Pi.smul_apply, zsmul_eq_mul,
          Int.cast_natCast, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    have hcard : Nat.card (L37 i₀ ⧸ φ.ker) = Nat.card (Fin 4 → ZMod p) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    rw [hφ_ker] at hcard
    change Nat.card (L37 i₀ ⧸ ((L37 i₀).map (zsmulAddGroupHom (p : ℤ))).addSubgroupOf (L37 i₀)) = p ^ 4
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  -- Pull back `M` along `mulRight (y / p)` when `[M : L37 i₀ * y] = p²` (`p ≠ 37`)
  have hstep_prime : ∀ (i₀ : Fin 3) (M : AddSubgroup B37) (y : B37) (p : ℕ) [Fact p.Prime],
      y ≠ 0 → p ≠ 37 →
      (∀ r ∈ R1, ∀ z ∈ M, r * z ∈ M) →
      ((L37 i₀).map (AddMonoidHom.mulRight y)) ≤ M →
      ((L37 i₀).map (AddMonoidHom.mulRight y)).relIndex M = p ^ 2 →
      ∃ J : AddSubgroup B37, J ≤ L37 i₀ ∧ (∀ r ∈ R1, ∀ z ∈ J, r * z ∈ J) ∧
        J.relIndex (L37 i₀) = p ^ 2 ∧
        M = J.map (AddMonoidHom.mulRight ((p : ℚ)⁻¹ • y)) := by
    intro i₀ M y p hp_inst hy0 hp37 hM_mul hLyM hidx
    let L := L37 i₀
    have hL_mul : ∀ r ∈ R1, ∀ z ∈ L, r * z ∈ L := fun r hr z hz ↦ L37_mul_left_R1 i₀ hr hz
    have hp_prime : Nat.Prime p := Fact.out
    have hLy_mul : ∀ r ∈ R1, ∀ z ∈ L.map (AddMonoidHom.mulRight y),
        r * z ∈ L.map (AddMonoidHom.mulRight y) := by
      rintro r hr _ ⟨a, ha, rfl⟩; exact ⟨r * a, hL_mul r hr a ha, by simp [mul_assoc]⟩
    have hfin : Finite (M ⧸ (L.map (AddMonoidHom.mulRight y)).addSubgroupOf M) :=
      Nat.finite_of_card_ne_zero (by change (L.map (AddMonoidHom.mulRight y)).relIndex M ≠ 0; rw [hidx]; exact pow_ne_zero 2 hp_prime.ne_zero)
    have hq_2 := quot_mod_p_card_isSquare hLyM hM_mul hLy_mul hp37 hfin
    set J' := L.map (AddMonoidHom.mulRight y) ⊔ M.map (zsmulAddGroupHom (p : ℤ))
    obtain ⟨h1, h2, _, r, hr⟩ := hq_2
    have hmul : (L.map (AddMonoidHom.mulRight y)).relIndex J' * J'.relIndex M = p ^ 2 := by
      rw [AddSubgroup.relIndex_mul_relIndex _ J' M h1 h2, hidx]
    have hpM : ∀ z ∈ M, (p : ℤ) • z ∈ L.map (AddMonoidHom.mulRight y) := by
      have hr_pos : 0 < r := by
        have hgt : 1 < J'.relIndex M :=
          relIndex_sup_zsmul_gt_one hLyM (by rw [hidx]; exact dvd_pow_self p (by norm_num)) hfin
        by_contra hr0; have hr0' : r = 0 := by omega
        rw [hr0', pow_zero, one_pow] at hr; omega
      have hr1 : r = 1 := by
        have hle : (p ^ r) ^ 2 ≤ p ^ 2 := by
          rw [← hr]
          exact Nat.le_of_dvd (pow_pos hp_prime.pos 2) ⟨_, by rw [mul_comm, hmul]⟩
        have hp1 : 1 < p := hp_prime.one_lt
        by_contra hne; have hr2 : 2 ≤ r := by omega
        have hpr : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp_prime.pos hr2
        have hsq : (p ^ 2) ^ 2 ≤ (p ^ r) ^ 2 := Nat.pow_le_pow_left hpr 2
        have hp2 : 2 ≤ p := hp_prime.two_le
        have h4le : 4 ≤ p ^ 2 := by nlinarith
        nlinarith [hsq, hle, h4le]
      have hidx1 : (L.map (AddMonoidHom.mulRight y)).relIndex J' = 1 := by
        rw [hr, hr1, pow_one] at hmul; have : 0 < p ^ 2 := pow_pos hp_prime.pos 2; nlinarith
      intro z hzM
      have hzJ' : (p : ℤ) • z ∈ J' := (le_sup_right : _ ≤ J') ⟨z, hzM, rfl⟩
      have : Subsingleton (J' ⧸ (L.map (AddMonoidHom.mulRight y)).addSubgroupOf J') :=
        (Nat.card_eq_one_iff_unique.mp hidx1).1
      have hq0 : QuotientAddGroup.mk' ((L.map (AddMonoidHom.mulRight y)).addSubgroupOf J') ⟨_, hzJ'⟩ = 0 :=
        Subsingleton.elim _ _
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq0
      exact hq0
    let mulY : B37 →+ B37 := AddMonoidHom.mulRight y
    have hmulY_inj : Function.Injective mulY := fun a b hab ↦ by
      have : (a - b) * y = 0 := by rw [sub_mul]; exact sub_eq_zero.mpr hab
      exact sub_eq_zero.mp ((mul_eq_zero_B37 this).resolve_right hy0)
    let J : AddSubgroup B37 := (M.map (zsmulAddGroupHom (p : ℤ))).comap mulY
    have hJ_le : J ≤ L := by
      intro a ha
      obtain ⟨z, hzM, hza⟩ := ha
      obtain ⟨b, hbL, hbz⟩ := hpM z hzM
      have hab : a = b := hmulY_inj (hza.symm.trans hbz.symm)
      exact hab ▸ hbL
    have hJ_mul : ∀ r ∈ R1, ∀ z ∈ J, r * z ∈ J := by
      rintro r hr z ⟨u, huM, huz⟩
      refine ⟨r * u, hM_mul r hr u huM, ?_⟩
      change (p : ℤ) • (r * u) = (r * z) * y
      have huz' : (p : ℤ) • u = z * y := huz
      rw [← mul_smul_comm, huz', mul_assoc]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hM_eq : M = J.map (AddMonoidHom.mulRight ((p : ℚ)⁻¹ • y)) := by
      ext z
      simp only [AddSubgroup.mem_map, AddMonoidHom.mulRight_apply]
      constructor
      · intro hzM
        obtain ⟨a, haL, ha_eq⟩ := hpM z hzM
        refine ⟨a, ⟨z, hzM, ha_eq.symm⟩, ?_⟩
        change a * ((p : ℚ)⁻¹ • y) = z
        rw [mul_smul_comm]
        have ha_eq' : a * y = (p : ℚ) • z := by
          have : a * y = (p : ℤ) • z := ha_eq
          rw [this]; ext <;> simp
        rw [ha_eq', smul_smul, inv_mul_cancel₀ hp0, one_smul]
      · rintro ⟨a, ⟨u, huM, hua⟩, rfl⟩
        have hua' : a * y = (p : ℚ) • u := by
          have : a * y = (p : ℤ) • u := hua.symm
          rw [this]; ext <;> simp
        have : a * ((p : ℚ)⁻¹ • y) = u := by
          rw [mul_smul_comm, hua', smul_smul, inv_mul_cancel₀ hp0, one_smul]
        rw [this]; exact huM
    have hpL_le_J : L.map (zsmulAddGroupHom (p : ℤ)) ≤ J := by
      rintro _ ⟨a, haL, rfl⟩
      refine ⟨a * y, hLyM ⟨a, haL, rfl⟩, ?_⟩
      change (p : ℤ) • (a * y) = ((p : ℤ) • a) * y
      rw [smul_mul_assoc]
    have hJ_pL_idx : (L.map (zsmulAddGroupHom (p : ℤ))).relIndex J = p ^ 2 := by
      let ψ : J →+ (M ⧸ (L.map (AddMonoidHom.mulRight y)).addSubgroupOf M) :=
        (QuotientAddGroup.mk' _).comp
          ({ toFun := fun a ↦ ⟨a.1 * ((p : ℚ)⁻¹ • y), by rw [hM_eq]; exact ⟨a.1, a.2, rfl⟩⟩
             map_zero' := Subtype.ext (zero_mul _)
             map_add' := fun a b ↦ Subtype.ext (add_mul a.1 b.1 _) } : J →+ M)
      have hψ_surj : Function.Surjective ψ := fun q ↦ by
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        have hz : z.1 ∈ J.map (AddMonoidHom.mulRight ((p : ℚ)⁻¹ • y)) := hM_eq ▸ z.2
        obtain ⟨a, haJ, haz⟩ := hz
        exact ⟨⟨a, haJ⟩, by dsimp [ψ]; congr 1; exact Subtype.ext haz⟩
      have hψ_ker : ψ.ker = (L.map (zsmulAddGroupHom (p : ℤ))).addSubgroupOf J := by
        ext a
        simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map, AddMonoidHom.mulRight_apply,
          zsmulAddGroupHom_apply]
        constructor
        · rintro ⟨b, hbL, hba⟩
          refine ⟨b, hbL, ?_⟩
          apply hmulY_inj
          change ((p : ℤ) • b) * y = a.1 * y
          have h1 : b * y = a.1 * ((p : ℚ)⁻¹ • y) := hba
          rw [mul_smul_comm] at h1
          have h2 : a.1 * y = (p : ℚ) • (b * y) := by
            rw [h1, smul_smul, mul_inv_cancel₀ hp0, one_smul]
          rw [h2]; ext <;> simp <;> ring
        · rintro ⟨b, hbL, hba⟩
          refine ⟨b, hbL, ?_⟩
          rw [← hba, mul_smul_comm]
          have : ((p : ℤ) • b) * y = (p : ℚ) • (b * y) := by ext <;> simp <;> ring
          rw [this, smul_smul, inv_mul_cancel₀ hp0, one_smul]
      have hcard : Nat.card (J ⧸ ψ.ker) = Nat.card (M ⧸ (L.map (AddMonoidHom.mulRight y)).addSubgroupOf M) :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
      rw [hψ_ker] at hcard
      change Nat.card (J ⧸ (L.map (zsmulAddGroupHom (p : ℤ))).addSubgroupOf J) = p ^ 2
      rw [hcard]; exact hidx
    have hJ_idx : J.relIndex L = p ^ 2 := by
      have hmul_L := AddSubgroup.relIndex_mul_relIndex _ _ _ hpL_le_J hJ_le
      rw [hJ_pL_idx, hrelIndex_p_L37 i₀ p hp_prime.pos] at hmul_L
      have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
      have h2 : p ^ 2 * J.relIndex L = p ^ 2 * p ^ 2 := by rw [hmul_L]; ring
      exact Nat.eq_of_mul_eq_mul_left hp2_pos h2
    exact ⟨J, hJ_le, hJ_mul, hJ_idx, hM_eq⟩
  have hm_lt : m < 6 := by nlinarith
  have hm_pos : 0 < m := by nlinarith
  interval_cases m
  · -- m = 1, d = 1: `I = K = R1 * x₀`
    refine ⟨0, x₀, hx₀0, ?_⟩
    apply le_antisymm _ hKI
    intro z hzI
    have : Subsingleton (I ⧸ K.addSubgroupOf I) := (Nat.card_eq_one_iff_unique.mp hm).1
    have hq0 : QuotientAddGroup.mk' (K.addSubgroupOf I) ⟨z, hzI⟩ = 0 := Subsingleton.elim _ _
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq0
    exact hq0
  · -- m = 2, d = 4
    obtain ⟨J, hJ_le, hJ_mul, hJ_idx, hI_eq⟩ := hstep_prime 0 I x₀ 2 hx₀0 (by decide) hI_mul hKI hm
    obtain ⟨i, α, hα0, rfl⟩ := leftIdeal_R1_index_p_sq (p := 2) (Or.inl rfl) J hJ_le hJ_mul hJ_idx
    refine ⟨i, α * ((2 : ℚ)⁻¹ • x₀), fun h0 ↦ by
      rcases mul_eq_zero_B37 h0 with h | h
      · exact hα0 h
      · exact hx₀0 ((smul_eq_zero.mp h).resolve_left (by norm_num)), ?_⟩
    rw [hI_eq]; ext z; simp [AddSubgroup.mem_map, mul_assoc]
  · -- m = 3, d = 9
    obtain ⟨J, hJ_le, hJ_mul, hJ_idx, hI_eq⟩ := hstep_prime 0 I x₀ 3 hx₀0 (by decide) hI_mul hKI hm
    obtain ⟨i, α, hα0, rfl⟩ := leftIdeal_R1_index_p_sq (p := 3) (Or.inr (Or.inl rfl)) J hJ_le hJ_mul hJ_idx
    refine ⟨i, α * ((3 : ℚ)⁻¹ • x₀), fun h0 ↦ by
      rcases mul_eq_zero_B37 h0 with h | h
      · exact hα0 h
      · exact hx₀0 ((smul_eq_zero.mp h).resolve_left (by norm_num)), ?_⟩
    rw [hI_eq]; ext z; simp [AddSubgroup.mem_map, mul_assoc]
  · -- m = 4, d = 16
    have hfin : Finite (I ⧸ K.addSubgroupOf I) :=
      Nat.finite_of_card_ne_zero (by change d ≠ 0; rw [hm]; norm_num)
    have hq2 := quot_mod_p_card_isSquare hKI hI_mul hK_mul (p := 2) (by decide) hfin
    set J' := K ⊔ I.map (zsmulAddGroupHom (2 : ℤ))
    obtain ⟨hKJ', hJ'I, hJ'_mul, r, hr⟩ := hq2
    change J'.relIndex I = (2 ^ r) ^ 2 at hr
    have hmul : K.relIndex J' * J'.relIndex I = 16 := by
      have h := AddSubgroup.relIndex_mul_relIndex K J' I hKJ' hJ'I
      change K.relIndex J' * J'.relIndex I = d at h
      rw [h, hm]; norm_num
    have hr_le : r ≤ 2 := by
      have hle : (2 ^ r) ^ 2 ≤ 16 := by
        rw [← hr]
        exact Nat.le_of_dvd (by norm_num) ⟨K.relIndex J', by rw [mul_comm, hmul]⟩
      by_contra hgt; have hr3 : 3 ≤ r := by omega
      have h2r : 8 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num : 0 < 2) hr3
      have hsq : 64 ≤ (2 ^ r) ^ 2 := by nlinarith
      omega
    have hr_pos : 0 < r := by
      have hgt : 1 < J'.relIndex I :=
        relIndex_sup_zsmul_gt_one hKI (by change 2 ∣ d; rw [hm]; decide) hfin
      by_contra hr0; have hr0' : r = 0 := by omega
      rw [hr0', pow_zero, one_pow] at hr; omega
    have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with rfl | rfl
    · -- `r = 1`: `[I : J'] = 4` and `[J' : K] = 4`!
      have hJ'I_idx : J'.relIndex I = 4 := by simpa using hr
      have hKJ'_idx : K.relIndex J' = 4 := by rw [hJ'I_idx] at hmul; omega
      obtain ⟨J₁, hJ₁_le, hJ₁_mul, hJ₁_idx, hJ'_eq⟩ :=
        hstep_prime 0 J' x₀ 2 hx₀0 (by decide) hJ'_mul hKJ' hKJ'_idx
      obtain ⟨i₀, α₁, hα₁0, rfl⟩ := leftIdeal_R1_index_p_sq (p := 2) (Or.inl rfl) J₁ hJ₁_le hJ₁_mul hJ₁_idx
      let y : B37 := α₁ * ((2 : ℚ)⁻¹ • x₀)
      have hy0 : y ≠ 0 := fun h0 ↦ by
        rcases mul_eq_zero_B37 h0 with h | h
        · exact hα₁0 h
        · exact hx₀0 ((smul_eq_zero.mp h).resolve_left (by norm_num))
      have hJ'_eq_y : J' = (L37 i₀).map (AddMonoidHom.mulRight y) := by
        rw [hJ'_eq]; ext z; simp [y, AddSubgroup.mem_map, mul_assoc]
      have hJ'I' : (L37 i₀).map (AddMonoidHom.mulRight y) ≤ I := hJ'_eq_y ▸ hJ'I
      have hJ'I_idx' : ((L37 i₀).map (AddMonoidHom.mulRight y)).relIndex I = 4 := hJ'_eq_y ▸ hJ'I_idx
      obtain ⟨J₂, hJ₂_le, hJ₂_mul, hJ₂_idx, hI_eq⟩ :=
        hstep_prime i₀ I y 2 hy0 (by decide) hI_mul hJ'I' hJ'I_idx'
      obtain ⟨i, α₂, hα₂0, rfl⟩ := leftIdeal_L37_index_4 i₀ J₂ hJ₂_le hJ₂_mul hJ₂_idx
      refine ⟨i, α₂ * ((2 : ℚ)⁻¹ • y), fun h0 ↦ by
        rcases mul_eq_zero_B37 h0 with h | h
        · exact hα₂0 h
        · exact hy0 ((smul_eq_zero.mp h).resolve_left (by norm_num)), ?_⟩
      rw [hI_eq]; ext z; simp [AddSubgroup.mem_map, mul_assoc]
    · -- `r = 2`: `[J' : I] = 16`, so `K = J'`, hence `2 • I ≤ K = R1 * x₀`, so `I = R1 * (x₀ / 2)`!
      have hKJ'_idx : K.relIndex J' = 1 := by rw [hr] at hmul; omega
      have hK_eq_J' : K = J' := by
        apply le_antisymm hKJ'; intro z hzJ'
        have : Subsingleton (J' ⧸ K.addSubgroupOf J') := (Nat.card_eq_one_iff_unique.mp hKJ'_idx).1
        have hq0 : QuotientAddGroup.mk' (K.addSubgroupOf J') ⟨z, hzJ'⟩ = 0 := Subsingleton.elim _ _
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq0
        exact hq0
      let y := (2 : ℚ)⁻¹ • x₀
      have hy0 : y ≠ 0 := fun h ↦ hx₀0 ((smul_eq_zero.mp h).resolve_left (by norm_num))
      have hI_le_Ry : I ≤ R1.toAddSubgroup.map (AddMonoidHom.mulRight y) := by
        intro z hzI
        have h2z : (2 : ℤ) • z ∈ K := by rw [hK_eq_J']; exact (le_sup_right : _ ≤ J') ⟨z, hzI, rfl⟩
        obtain ⟨a, haR, ha_eq⟩ := h2z
        refine ⟨a, haR, ?_⟩
        change a * ((2 : ℚ)⁻¹ • x₀) = z
        rw [mul_smul_comm]
        have ha' : a * x₀ = (2 : ℚ) • z := by
          have : a * x₀ = (2 : ℤ) • z := ha_eq
          rw [this, two_zsmul]; ext <;> simp <;> ring
        rw [ha', smul_smul]; norm_num
      have hK_Ry_idx : K.relIndex (R1.toAddSubgroup.map (AddMonoidHom.mulRight y)) = 16 := by
        let mulY : B37 →+ B37 := AddMonoidHom.mulRight y
        have hmulY_inj : Function.Injective mulY := fun a b hab ↦ by
          have : (a - b) * y = 0 := by rw [sub_mul]; exact sub_eq_zero.mpr hab
          exact sub_eq_zero.mp ((mul_eq_zero_B37 this).resolve_right hy0)
        let φ : R1.toAddSubgroup →+ (R1.toAddSubgroup.map mulY ⧸ K.addSubgroupOf (R1.toAddSubgroup.map mulY)) :=
          (QuotientAddGroup.mk' _).comp
            ({ toFun := fun a : R1.toAddSubgroup ↦ ⟨a.1 * y, ⟨a.1, a.2, rfl⟩⟩
               map_zero' := Subtype.ext (zero_mul _)
               map_add' := fun a b ↦ Subtype.ext (add_mul a.1 b.1 y) } : R1.toAddSubgroup →+ R1.toAddSubgroup.map mulY)
        have hφ_surj : Function.Surjective φ := fun q ↦ by
          obtain ⟨⟨_, a, ha, rfl⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
          exact ⟨⟨a, ha⟩, rfl⟩
        have hφ_ker : φ.ker = (R1.toAddSubgroup.map (zsmulAddGroupHom (2 : ℤ))).addSubgroupOf R1.toAddSubgroup := by
          ext a
          simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
            ZeroHom.coe_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
            AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map, zsmulAddGroupHom_apply, K,
            AddMonoidHom.mulRight_apply]
          constructor
          · rintro ⟨b, hb, hba⟩
            refine ⟨b, hb, ?_⟩
            apply hmulY_inj
            change ((2 : ℤ) • b) * ((2 : ℚ)⁻¹ • x₀) = a.1 * ((2 : ℚ)⁻¹ • x₀)
            have h2b : (2 : ℤ) • b = (2 : ℚ) • b := by rw [two_zsmul]; ext <;> simp <;> ring
            rw [← hba, h2b, mul_smul_comm, smul_mul_assoc, smul_smul]; norm_num
          · rintro ⟨b, hb, hba⟩
            refine ⟨b, hb, ?_⟩
            rw [← hba]; change b * x₀ = ((2 : ℤ) • b) * ((2 : ℚ)⁻¹ • x₀)
            have h2b : (2 : ℤ) • b = (2 : ℚ) • b := by rw [two_zsmul]; ext <;> simp <;> ring
            rw [h2b, mul_smul_comm, smul_mul_assoc, smul_smul]; norm_num
        have hcard := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
        rw [hφ_ker] at hcard
        have h16 : Nat.card (R1.toAddSubgroup ⧸ (R1.toAddSubgroup.map (zsmulAddGroupHom (2 : ℤ))).addSubgroupOf R1.toAddSubgroup) = 16 :=
          hrelIndex_p_L37 0 2 (by norm_num)
        rw [← h16]; exact hcard.symm
      have hI_Ry_idx : I.relIndex (R1.toAddSubgroup.map (AddMonoidHom.mulRight y)) = 1 := by
        have hmul_Ry := AddSubgroup.relIndex_mul_relIndex _ _ _ hKI hI_le_Ry
        rw [show K.relIndex I = d from rfl, hm, hK_Ry_idx] at hmul_Ry; omega
      refine ⟨0, y, hy0, le_antisymm hI_le_Ry fun z hz ↦ ?_⟩
      have : Subsingleton ((R1.toAddSubgroup.map (AddMonoidHom.mulRight y)) ⧸
          I.addSubgroupOf (R1.toAddSubgroup.map (AddMonoidHom.mulRight y))) :=
        (Nat.card_eq_one_iff_unique.mp hI_Ry_idx).1
      have hq0 : QuotientAddGroup.mk' (I.addSubgroupOf (R1.toAddSubgroup.map (AddMonoidHom.mulRight y))) ⟨z, hz⟩ = 0 :=
        Subsingleton.elim _ _
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq0
      exact hq0
  · -- m = 5, d = 25
    obtain ⟨J, hJ_le, hJ_mul, hJ_idx, hI_eq⟩ := hstep_prime 0 I x₀ 5 hx₀0 (by decide) hI_mul hKI hm
    obtain ⟨i, α, hα0, rfl⟩ := leftIdeal_R1_index_p_sq (p := 5) (Or.inr (Or.inr rfl)) J hJ_le hJ_mul hJ_idx
    refine ⟨i, α * ((5 : ℚ)⁻¹ • x₀), fun h0 ↦ by
      rcases mul_eq_zero_B37 h0 with h | h
      · exact hα0 h
      · exact hx₀0 ((smul_eq_zero.mp h).resolve_left (by norm_num)), ?_⟩
    rw [hI_eq]; ext z; simp [AddSubgroup.mem_map, mul_assoc]

end Lattices37

end TauTrack.GrossZagier.GrossHeight37
