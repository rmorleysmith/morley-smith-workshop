module

public import TauTrack.GrossZagier.GrossHeight37Fiber
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.HodgeRho.FourfoldClasses

/-!
# Gross Proposition 6.4 for Level 37 (`B₃₇`)

Part 4 (headline module) of the level-37 Gross Proposition 6.4 proof:
constructs the explicit mod-4 matrix representations of `R₁, R₂, R₃`, proves local gluing at all
primes `p ∣ D` (odd and even, both `p ∣ n₁` and sign-flip at `P₀ ∉ T`), evaluates the interior sum
(`interior_sum_eq_classPairs_37`), and assembles Gross (1987), Proposition 6.4 for `N = 37`
(`coeff37_grossTheta_eq_grossTraceRHS`): for every negative fundamental discriminant `D < 0` with
`χ_D(37) = -1`, the height-pairing modular form
`grossTheta ((embA D : ℚ) / 2) ((embC D : ℚ) / 2) ((embC D : ℚ) / 2)` has `q^m`-coefficients
equal to `GrossTraceLocal.grossTraceRHS 37 hD_fund m` for all `m : ℕ`.
-/

@[expose] public section

namespace TauTrack.GrossZagier.GrossHeight37

open TauCeti IsDedekindDomain NumberField Quaternion
open TauTrack.GrossZagier (B37 nrd ofCoord basisR1 basisR2 R1 R2 ofCoord_R1 ofCoord_R2
  ofCoord_mul_R1 ofCoord_mul_R2 two_mul_nrd_R1 two_mul_nrd_R2 mulR1 mulR2 embSet embA embC
  coeff37 grossTheta coeff37_thetaForm)
open TauTrack.GrossZagier.Orders37
open TauTrack.GrossZagier.QuadFieldConj
open TauTrack.GrossZagier.GrossGenus
open TauTrack.GrossZagier.GrossGenusTheory
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S52 (Gram37 gramA gramB gramC gramD qf)
open scoped NumberField Matrix

section OptimalEmbeddings37

/-! ### Section 4e: Local gluing at all primes `p ∣ D` and `interior_sum_eq_classPairs_37` -/

/-- Scaling factor converting `bimod37 i j` into the normalized fractional ideal `(L37 i)⁻¹ * L37 j`. -/
private def scaleL37 : Fin 3 → Fin 3 → ℚ
  | 1, 0 => 2
  | 2, 0 => 2
  | _, _ => 1

private lemma star_smul_B37 (q : ℚ) (x : B37) : star (q • x) = q • star x := by
  ext <;> simp

private lemma nrd_zsmul_B37 (n : ℤ) (x : B37) : nrd (n • x) = (n : ℚ) ^ 2 * nrd x := by
  rw [← Int.cast_smul_eq_zsmul ℚ]
  simp only [nrd_B37, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
  ring


private lemma scaleL37_pos (i j : Fin 3) : (0 : ℚ) < scaleL37 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [scaleL37]

private lemma scaleL37_w37_right (i j : Fin 3) : scaleL37 i (w37 j) = scaleL37 i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma scaleL37_w37_left (i j : Fin 3) : scaleL37 (w37 i) j = scaleL37 i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma scaleL37_self (i : Fin 3) : scaleL37 i i = 1 := by
  fin_cases i <;> rfl

/-- The normalized reduced-norm scale `nrdL37 j / nrdL37 i` of `(L37 i)⁻¹ * L37 j`, multiplicative in `(i, j)`. -/
private def nrdScaleN37 (i j : Fin 3) : ℚ :=
  (nrdL37 j : ℚ) / (nrdL37 i : ℚ)

private lemma nrdScaleN37_pos (i j : Fin 3) : (0 : ℚ) < nrdScaleN37 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [nrdScaleN37, nrdL37]

private lemma nrdScaleN37_mul_symm (i j : Fin 3) : nrdScaleN37 i j * nrdScaleN37 j i = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [nrdScaleN37, nrdL37]

private lemma nrdScaleN37_mul_eq (i j k : Fin 3) : nrdScaleN37 i j * nrdScaleN37 j k = nrdScaleN37 i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [nrdScaleN37, nrdL37]

private lemma nrdScaleN37_w37_right (i j : Fin 3) : nrdScaleN37 i (w37 j) = nrdScaleN37 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [nrdScaleN37, nrdL37, w37]

private lemma nrdScaleN37_w37_left (i j : Fin 3) : nrdScaleN37 (w37 i) j = nrdScaleN37 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [nrdScaleN37, nrdL37, w37]

private lemma nrdScaleN37_eq (i j : Fin 3) :
    nrdScaleN37 i j = (scaleL37 i j)⁻¹ ^ 2 * nrdScale37 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [nrdScaleN37, nrdL37, scaleL37, nrdScale37]

/-- The normalized `(O37 i, O37 j)`-bimodule `(L37 i)⁻¹ * L37 j`. -/
private def bimodN37 (i j : Fin 3) : AddSubgroup B37 :=
  (bimod37 i j).map (AddMonoidHom.mk' (fun x : B37 ↦ (scaleL37 i j)⁻¹ • x) (fun _ _ ↦ smul_add _ _ _))

private lemma mem_bimodN37_iff (i j : Fin 3) (x : B37) :
    x ∈ bimodN37 i j ↔ scaleL37 i j • x ∈ bimod37 i j := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change scaleL37 i j • ((scaleL37 i j)⁻¹ • y) ∈ bimod37 i j
    rw [smul_smul, mul_inv_cancel₀ (scaleL37_pos i j).ne', one_smul]
    exact hy
  · intro hx
    refine ⟨scaleL37 i j • x, hx, ?_⟩
    change (scaleL37 i j)⁻¹ • (scaleL37 i j • x) = x
    rw [smul_smul, inv_mul_cancel₀ (scaleL37_pos i j).ne', one_smul]

/-- The scaled adjugate `adjN37 i j c := (nrdScaleN37 i j)⁻¹ • star c` mapping `bimodN37 i j` into `bimodN37 j i`. -/
private def adjN37 (i j : Fin 3) (c : B37) : B37 :=
  (nrdScaleN37 i j)⁻¹ • star c

private lemma adjN37_mem_bimodN37 (i j : Fin 3) {c : B37} (hc : c ∈ bimodN37 i j) :
    adjN37 i j c ∈ bimodN37 j i := by
  rw [mem_bimodN37_iff] at hc ⊢
  have hsc : scaleL37 j i * (nrdScaleN37 i j)⁻¹ = scaleL37 i j := by
    fin_cases i <;> fin_cases j <;> norm_num [scaleL37, nrdScaleN37, nrdL37]
  dsimp only [adjN37]
  rw [smul_smul, hsc, ← star_smul_B37]
  exact star_mem_bimod37 i j hc

private lemma adjN37_mul_self (i j : Fin 3) (c : B37) :
    adjN37 i j c * c = (nrd c / nrdScaleN37 i j) • (1 : B37) := by
  dsimp only [adjN37]
  rw [Algebra.smul_mul_assoc, div_eq_inv_mul, ← smul_smul]
  congr 1
  ext <;> simp [nrd_B37] <;> ring

private lemma self_mul_adjN37 (i j : Fin 3) (c : B37) :
    c * adjN37 i j c = (nrd c / nrdScaleN37 i j) • (1 : B37) := by
  dsimp only [adjN37]
  rw [Algebra.mul_smul_comm, div_eq_inv_mul, ← smul_smul]
  congr 1
  ext <;> simp [nrd_B37] <;> ring

private lemma nrd_adjN37 (i j : Fin 3) (c : B37) :
    nrd (adjN37 i j c) = (nrdScaleN37 i j)⁻¹ ^ 2 * nrd c := by
  dsimp only [adjN37]
  simp only [nrd_B37, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
    smul_eq_mul]
  ring

private lemma adjN37_mul_self_of_nrd {i j : Fin 3} {c : B37} {n : ℕ}
    (hn : nrd c = nrdScaleN37 i j * (n : ℚ)) :
    adjN37 i j c * c = (n : ℤ) • (1 : B37) := by
  rw [adjN37_mul_self, hn, mul_div_cancel_left₀ _ (nrdScaleN37_pos i j).ne']
  ext <;> simp

private lemma self_mul_adjN37_of_nrd {i j : Fin 3} {c : B37} {n : ℕ}
    (hn : nrd c = nrdScaleN37 i j * (n : ℚ)) :
    c * adjN37 i j c = (n : ℤ) • (1 : B37) := by
  rw [self_mul_adjN37, hn, mul_div_cancel_left₀ _ (nrdScaleN37_pos i j).ne']
  ext <;> simp

private lemma adjN37_invol (i j : Fin 3) (x : B37) : adjN37 j i (adjN37 i j x) = x := by
  dsimp only [adjN37]
  rw [star_smul_B37, star_star, smul_smul, ← mul_inv, nrdScaleN37_mul_symm, inv_one, one_smul]

private lemma bimodN37_self_eq_O37 (i : Fin 3) (x : B37) : x ∈ bimodN37 i i ↔ x ∈ O37 i := by
  rw [mem_bimodN37_iff, scaleL37_self, one_smul]
  fin_cases i <;> rfl

private lemma j37Conj_mem_bimodN37 (i j : Fin 3) {b : B37} (hb : b ∈ bimodN37 i j) :
    j37Conj b ∈ bimodN37 (w37 i) (w37 j) := by
  rw [mem_bimodN37_iff] at hb ⊢
  rw [scaleL37_w37_left, scaleL37_w37_right]
  have h1 : scaleL37 i j • j37Conj b = j37Conj (scaleL37 i j • b) := by ext <;> simp [j37Conj]
  rw [h1]
  exact j37Conj_mem_bimod37 i j hb

private lemma mem_bimodN37_iff_L37_mul_le (i j : Fin 3) (x : B37) :
    x ∈ bimodN37 i j ↔ ∀ z ∈ L37 i, z * x ∈ L37 j := by
  constructor
  · intro hx z hz
    rw [mem_bimodN37_iff] at hx
    fin_cases i <;> fin_cases j
    · have hx' : x ∈ bimod37 0 0 := by simpa [scaleL37] using hx
      exact bimod37_mul_bimod37_le 0 0 0 hz hx'
    · have hx' : x ∈ bimod37 0 1 := by simpa [scaleL37] using hx
      exact bimod37_mul_bimod37_le 0 0 1 hz hx'
    · have hx' : x ∈ bimod37 0 2 := by simpa [scaleL37] using hx
      exact bimod37_mul_bimod37_le 0 0 2 hz hx'
    · have hx' : (2 : ℚ) • x ∈ bimod37 1 0 := by simpa [scaleL37] using hx
      rcases hx' with ⟨y, hy, h2x⟩
      have hx_eq : x = (1 / 2 : ℚ) • star y := by
        have := congrArg ((1 / 2 : ℚ) • ·) h2x
        change (1 / 2 : ℚ) • star y = (1 / 2 : ℚ) • ((2 : ℚ) • x) at this
        rw [smul_smul] at this; norm_num at this; exact this.symm
      rw [hx_eq, Algebra.mul_smul_comm]
      exact I12_mul_star_I12_div2 hz hy
    · have hx' : x ∈ bimod37 1 1 := by simpa [scaleL37] using hx
      exact bimod37_mul_bimod37_le 0 1 1 hz hx'
    · have hx' : x ∈ bimod37 1 2 := by simpa [scaleL37] using hx
      exact bimod37_mul_bimod37_le 0 1 2 hz hx'
    · have hx' : (2 : ℚ) • x ∈ bimod37 2 0 := by simpa [scaleL37] using hx
      rcases hx' with ⟨y, hy, h2x⟩
      have hx_eq : x = (1 / 2 : ℚ) • star y := by
        have := congrArg ((1 / 2 : ℚ) • ·) h2x
        change (1 / 2 : ℚ) • star y = (1 / 2 : ℚ) • ((2 : ℚ) • x) at this
        rw [smul_smul] at this; norm_num at this; exact this.symm
      rw [hx_eq, Algebra.mul_smul_comm]
      exact I13_mul_star_I13_div2 hz hy
    · have hx' : x ∈ bimod37 2 1 := by simpa [scaleL37] using hx
      exact bimod37_mul_bimod37_le 0 2 1 hz hx'
    · have hx' : x ∈ bimod37 2 2 := by simpa [scaleL37] using hx
      exact bimod37_mul_bimod37_le 0 2 2 hz hx'
  · intro hle
    have h1_0 : ∀ y : B37, (∀ z ∈ I12, z * y ∈ R1) → (2 : ℚ) • y ∈ I21_37 := by
      intro y hy
      set b₀ : B37 := ofCoord basisI12_37 ![1, 0, 0, 0]
      set b₁ : B37 := ofCoord basisI12_37 ![0, 1, 0, 0]
      have hb₀ : b₀ ∈ I12 := ⟨![1, 0, 0, 0], rfl⟩
      have hb₁ : b₁ ∈ I12 := ⟨![0, 1, 0, 0], rfl⟩
      have hdecomp : star b₁ * b₁ - star b₀ * b₀ = (2 : ℚ) • (1 : B37) := by
        ext <;> simp [b₀, b₁, ofCoord_I12_37] <;> ring
      have h2y : (2 : ℚ) • y = star b₁ * (b₁ * y) - star b₀ * (b₀ * y) := by
        calc (2 : ℚ) • y = ((2 : ℚ) • (1 : B37)) * y := by rw [Algebra.smul_mul_assoc, one_mul]
          _ = (star b₁ * b₁ - star b₀ * b₀) * y := by rw [hdecomp]
          _ = star b₁ * (b₁ * y) - star b₀ * (b₀ * y) := by rw [sub_mul, mul_assoc, mul_assoc]
      rw [h2y]
      exact (bimod37 1 0).sub_mem
        (bimod37_mul_bimod37_le 1 0 0 ⟨b₁, hb₁, rfl⟩ (hy b₁ hb₁))
        (bimod37_mul_bimod37_le 1 0 0 ⟨b₀, hb₀, rfl⟩ (hy b₀ hb₀))
    rw [mem_bimodN37_iff]
    fin_cases i <;> fin_cases j
    · have h1 := hle 1 R1.one_mem; rw [one_mul] at h1
      simpa [scaleL37, bimod37, L37] using h1
    · have h1 := hle 1 R1.one_mem; rw [one_mul] at h1
      simpa [scaleL37, bimod37, L37] using h1
    · have h1 := hle 1 R1.one_mem; rw [one_mul] at h1
      simpa [scaleL37, bimod37, L37] using h1
    · simpa [scaleL37, bimod37] using h1_0 x hle
    · simpa [scaleL37, bimod37] using (mul_mem_I12_37_iff_mem_R2 x).mp hle
    · simpa [scaleL37, bimod37] using (I12_37_mul_mem_I13_37_iff_mem_I23_37 x).mp hle
    · have hle' : ∀ z ∈ I12, z * j37Conj x ∈ R1 := fun z hz ↦ by
        have h1 := j37Conj_mem_R1 (hle (j37Conj z) (j37Conj_mem_I13_37_iff.mpr hz))
        rwa [j37Conj_mul, j37Conj_invol] at h1
      have h2 := j37Conj_mem_bimod37 1 0 (h1_0 (j37Conj x) hle')
      have h3 : j37Conj ((2 : ℚ) • j37Conj x) = (2 : ℚ) • x := by
        rw [show j37Conj ((2 : ℚ) • j37Conj x) = (2 : ℚ) • j37Conj (j37Conj x) by ext <;> simp [j37Conj], j37Conj_invol]
      simpa [scaleL37, w37, h3] using h2
    · have hle' : ∀ z ∈ I12, z * j37Conj x ∈ I13 := fun z hz ↦ by
        have h1 := j37Conj_mem_I13_37_iff.mpr (hle (j37Conj z) (j37Conj_mem_I13_37_iff.mpr hz))
        rwa [j37Conj_mul, j37Conj_invol] at h1
      have h2 := j37Conj_mem_bimod37 1 2 ((I12_37_mul_mem_I13_37_iff_mem_I23_37 (j37Conj x)).mp hle')
      simpa [scaleL37, w37, j37Conj_invol] using h2
    · have hle' : ∀ z ∈ I12, z * j37Conj x ∈ I12 := fun z hz ↦ by
        have h1 := j37Conj_mem_I12_37_iff.mpr (hle (j37Conj z) (j37Conj_mem_I13_37_iff.mpr hz))
        rwa [j37Conj_mul, j37Conj_invol] at h1
      have h2 := j37Conj_mem_bimod37 1 1 ((mul_mem_I12_37_iff_mem_R2 (j37Conj x)).mp hle')
      simpa [scaleL37, w37, j37Conj_invol] using h2

private lemma bimodN37_mul_bimodN37_le (i j k : Fin 3) {a b : B37}
    (ha : a ∈ bimodN37 i j) (hb : b ∈ bimodN37 j k) : a * b ∈ bimodN37 i k := by
  rw [mem_bimodN37_iff_L37_mul_le] at ha hb ⊢
  intro z hz
  rw [← mul_assoc]
  exact hb (z * a) (ha z hz)

private lemma O37_mul_bimodN37 (i j : Fin 3) {a b : B37}
    (ha : a ∈ O37 i) (hb : b ∈ bimodN37 i j) : a * b ∈ bimodN37 i j :=
  bimodN37_mul_bimodN37_le i i j ((bimodN37_self_eq_O37 i a).mpr ha) hb

private lemma bimodN37_mul_O37 (i j : Fin 3) {a b : B37}
    (ha : a ∈ bimodN37 i j) (hb : b ∈ O37 j) : a * b ∈ bimodN37 i j :=
  bimodN37_mul_bimodN37_le i j j ha ((bimodN37_self_eq_O37 j b).mpr hb)

private lemma bimodN37_mul_j37 (i j : Fin 3) {b : B37} (hb : b ∈ bimodN37 i j) :
    b * j37 ∈ bimodN37 i (w37 j) := by
  rw [mem_bimodN37_iff] at hb ⊢
  rw [scaleL37_w37_right, ← Algebra.smul_mul_assoc]
  exact bimod37_mul_j37 i j hb

/-- Normalized gluing set using `bimodN37` and `nrdScaleN37`. -/
private def GluingSetN37 {D : ℤ} [NeZero D.natAbs] (x₁ x₂ : X37 D) (n₁ n₂ : ℕ) : Set (B37 × B37) :=
  {p : B37 × B37 |
    p.1 ∈ bimodN37 x₁.1.1 x₂.1.1 ∧
    p.2 ∈ bimodN37 x₁.1.1 (w37 x₂.1.1) ∧
    x₁.1.2 ⟨0, 1⟩ * p.1 = p.1 * x₂.1.2 ⟨0, 1⟩ ∧
    x₁.1.2 ⟨0, 1⟩ * (p.2 * j37) = -(p.2 * j37) * x₂.1.2 ⟨0, 1⟩ ∧
    nrd p.1 = nrdScaleN37 x₁.1.1 x₂.1.1 * (n₁ : ℚ) ∧
    nrd p.2 = nrdScaleN37 x₁.1.1 (w37 x₂.1.1) * (n₂ : ℚ) ∧
    ∃ b ∈ bimodN37 x₁.1.1 x₂.1.1, p.1 + p.2 * j37 = x₁.1.2 ⟨0, 1⟩ * b}

private lemma ncard_GluingSet37_eq_GluingSetN37 {D : ℤ} [NeZero D.natAbs]
    (x₁ x₂ : X37 D) (n₁ n₂ : ℕ) :
    (GluingSet37 x₁ x₂ n₁ n₂).ncard = (GluingSetN37 x₁ x₂ n₁ n₂).ncard := by
  set s := scaleL37 x₁.1.1 x₂.1.1
  have hs_ne : s ≠ 0 := (scaleL37_pos x₁.1.1 x₂.1.1).ne'
  have hs_w : scaleL37 x₁.1.1 (w37 x₂.1.1) = s := scaleL37_w37_right x₁.1.1 x₂.1.1
  let f : B37 × B37 → B37 × B37 := fun p ↦ (s⁻¹ • p.1, s⁻¹ • p.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have ha : a₁ = b₁ := by
      have := congrArg (s • ·) h1; simpa [smul_smul, hs_ne] using this
    have hb : a₂ = b₂ := by
      have := congrArg (s • ·) h2; simpa [smul_smul, hs_ne] using this
    exact Prod.ext ha hb
  have himg : f '' GluingSet37 x₁ x₂ n₁ n₂ = GluingSetN37 x₁ x₂ n₁ n₂ := by
    have hnrd_smul : ∀ (q : ℚ) (u : B37), nrd (q • u) = q ^ 2 * nrd u := fun q u ↦ by
      simp only [nrd_B37, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]; ring
    ext ⟨a₁, a₂⟩
    simp only [Set.mem_image, GluingSet37, GluingSetN37, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨⟨c₁, c₂⟩, ⟨h1, h2, h3, h4, h5, h6, b, hb, hgb⟩, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      refine ⟨(mem_bimodN37_iff _ _ _).mpr (by simpa [s, smul_smul, hs_ne] using h1),
        (mem_bimodN37_iff _ _ _).mpr (by rw [hs_w, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]; exact h2),
        by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h3],
        by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_neg, Algebra.smul_mul_assoc, h4],
        by rw [hnrd_smul, h5, nrdScaleN37_eq]; ring,
        by rw [hnrd_smul, h6, nrdScaleN37_eq, hs_w]; ring,
        s⁻¹ • b, (mem_bimodN37_iff _ _ _).mpr (by simpa [s, smul_smul, hs_ne] using hb), ?_⟩
      change s⁻¹ • c₁ + (s⁻¹ • c₂) * j37 = x₁.1.2 ⟨0, 1⟩ * (s⁻¹ • b)
      dsimp only at hgb
      rw [Algebra.smul_mul_assoc, ← smul_add, ← hgb, Algebra.mul_smul_comm]
    · rintro ⟨h1, h2, h3, h4, h5, h6, b, hb, hgb⟩
      refine ⟨(s • a₁, s • a₂), ⟨(mem_bimodN37_iff _ _ _).mp h1,
        by rw [mem_bimodN37_iff, hs_w] at h2; exact h2,
        by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h3],
        by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_neg, Algebra.smul_mul_assoc, h4],
        by rw [hnrd_smul, h5, nrdScaleN37_eq]; change s ^ 2 * (s⁻¹ ^ 2 * nrdScale37 x₁.1.1 x₂.1.1 * (n₁ : ℚ)) = _; field_simp [hs_ne],
        by rw [hnrd_smul, h6, nrdScaleN37_eq, hs_w]; field_simp [hs_ne],
        s • b, (mem_bimodN37_iff _ _ _).mp hb,
        by rw [Algebra.smul_mul_assoc, ← smul_add, hgb, Algebra.mul_smul_comm]⟩,
        by simp [smul_smul, hs_ne]⟩
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

private lemma bimodN37_shell_finite (i j : Fin 3) (n : ℕ) :
    {c ∈ (bimodN37 i j : Set B37) | nrd c = nrdScaleN37 i j * (n : ℚ)}.Finite := by
  set s := scaleL37 i j
  have hs_ne : s ≠ 0 := (scaleL37_pos i j).ne'
  have hsub : {c ∈ (bimodN37 i j : Set B37) | nrd c = nrdScaleN37 i j * (n : ℚ)} ⊆
      (fun x : B37 ↦ s⁻¹ • x) '' {c ∈ (bimod37 i j : Set B37) | nrd c = nrdScale37 i j * (n : ℚ)} := by
    intro c ⟨hc_bim, hc_nrd⟩
    refine ⟨s • c, ⟨(mem_bimodN37_iff i j c).mp hc_bim, ?_⟩, by dsimp only; rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]⟩
    have hnrd_smul : nrd (s • c) = s ^ 2 * nrd c := by
      simp only [nrd_B37, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]; ring
    rw [hnrd_smul, hc_nrd, nrdScaleN37_eq]; change s ^ 2 * (s⁻¹ ^ 2 * nrdScale37 i j * (n : ℚ)) = _; field_simp [hs_ne]
  exact ((bimod37_shell_finite i j n).image _).subset hsub

private lemma card_intertwiningN_37_eq {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {x₁ x₂ : X37 D} (C : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (hact : clKAct37 hD_neg hD_fund C x₁ = x₂) {n : ℕ} (hn : 0 < n) :
    {c ∈ (bimodN37 x₁.1.1 x₂.1.1 : Set B37) |
      x₁.1.2 ⟨0, 1⟩ * c = c * x₂.1.2 ⟨0, 1⟩ ∧
      nrd c = nrdScaleN37 x₁.1.1 x₂.1.1 * (n : ℚ)}.ncard =
    2 * GrossGenus.idealClassCount C⁻¹ n := by
  set s := scaleL37 x₁.1.1 x₂.1.1
  have hs_ne : s ≠ 0 := (scaleL37_pos x₁.1.1 x₂.1.1).ne'
  have hinj : Function.Injective (fun x : B37 ↦ s⁻¹ • x) := fun a b h ↦ by
    have := congrArg (s • ·) h; simpa [smul_smul, hs_ne] using this
  have himg : (fun x : B37 ↦ s⁻¹ • x) ''
      {c ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
        x₁.1.2 ⟨0, 1⟩ * c = c * x₂.1.2 ⟨0, 1⟩ ∧
        nrd c = nrdScale37 x₁.1.1 x₂.1.1 * (n : ℚ)} =
      {c ∈ (bimodN37 x₁.1.1 x₂.1.1 : Set B37) |
        x₁.1.2 ⟨0, 1⟩ * c = c * x₂.1.2 ⟨0, 1⟩ ∧
        nrd c = nrdScaleN37 x₁.1.1 x₂.1.1 * (n : ℚ)} := by
    have hnrd_smul : ∀ (q : ℚ) (u : B37), nrd (q • u) = q ^ 2 * nrd u := fun q u ↦ by
      simp only [nrd_B37, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]; ring
    ext c; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu_bim, hu_comm, hu_nrd⟩, rfl⟩
      refine ⟨(mem_bimodN37_iff _ _ _).mpr (by simpa [s, smul_smul, hs_ne] using hu_bim),
        by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hu_comm],
        by rw [hnrd_smul, hu_nrd, nrdScaleN37_eq]; ring⟩
    · rintro ⟨hc_bim, hc_comm, hc_nrd⟩
      refine ⟨s • c, ⟨(mem_bimodN37_iff _ _ _).mp hc_bim,
        by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hc_comm],
        by rw [hnrd_smul, hc_nrd, nrdScaleN37_eq]; change s ^ 2 * (s⁻¹ ^ 2 * nrdScale37 x₁.1.1 x₂.1.1 * (n : ℚ)) = _; field_simp [hs_ne]⟩,
        by rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]⟩
  rw [← himg, Set.ncard_image_of_injective _ hinj]
  exact card_intertwining_37_eq hD_neg hD_fund hχ37 C hact hn

private lemma mem_bimodN37_div_of_coprime {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) {i j : Fin 3} {W : B37} (hW : W ∈ bimodN37 i j)
    (hdvd : ∀ P ∈ GrossGenus.primeDiscrsOf hD_fund, ∃ z ∈ bimodN37 i j, W = (P.natAbs : ℤ) • z) :
    ∃ z ∈ bimodN37 i j, W = (D.natAbs : ℤ) • z := by
  have habs_all : ∀ t : Finset ℤ, (∏ Q ∈ t, Q).natAbs = ∏ Q ∈ t, Q.natAbs := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | @insert Q t' hQ iht => rw [Finset.prod_insert hQ, Finset.prod_insert hQ, Int.natAbs_mul, iht]
  have hind : ∀ s : Finset ℤ, s ⊆ GrossGenus.primeDiscrsOf hD_fund →
      ∃ z ∈ bimodN37 i j, W = ((∏ P ∈ s, P.natAbs : ℕ) : ℤ) • z := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; exact ⟨W, hW, by simp⟩
    | @insert P s hP_not ih =>
      intro hs
      have hP : P ∈ GrossGenus.primeDiscrsOf hD_fund := hs (Finset.mem_insert_self P s)
      have hs' : s ⊆ GrossGenus.primeDiscrsOf hD_fund := (Finset.subset_insert P s).trans hs
      obtain ⟨z₁, hz₁, hW₁⟩ := hdvd P hP
      obtain ⟨z₂, hz₂, hW₂⟩ := ih hs'
      have hcop : IsCoprime (P.natAbs : ℤ) ((∏ Q ∈ s, Q.natAbs : ℕ) : ℤ) := by
        have h1 : IsCoprime P (∏ Q ∈ s, Q) :=
          IsCoprime.prod_right fun Q hQ ↦
            GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP (hs' hQ) (fun heq ↦ hP_not (heq ▸ hQ))
        have hnat : Nat.Coprime P.natAbs (∏ Q ∈ s, Q).natAbs := Int.isCoprime_iff_nat_coprime.mp h1
        rw [habs_all s] at hnat
        exact Int.isCoprime_iff_nat_coprime.mpr (by rwa [Int.natAbs_natCast, Int.natAbs_natCast])
      obtain ⟨a, b, hab⟩ := hcop
      refine ⟨a • z₂ + b • z₁,
        (bimodN37 i j).add_mem ((bimodN37 i j).zsmul_mem hz₂ a) ((bimodN37 i j).zsmul_mem hz₁ b), ?_⟩
      rw [Finset.prod_insert hP_not, Nat.cast_mul]
      calc W = (1 : ℤ) • W := (one_zsmul W).symm
        _ = (a * (P.natAbs : ℤ) + b * ((∏ Q ∈ s, Q.natAbs : ℕ) : ℤ)) • W := by rw [hab]
        _ = a • ((P.natAbs : ℤ) • W) + b • (((∏ Q ∈ s, Q.natAbs : ℕ) : ℤ) • W) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = a • ((P.natAbs : ℤ) • (((∏ Q ∈ s, Q.natAbs : ℕ) : ℤ) • z₂)) +
            b • (((∏ Q ∈ s, Q.natAbs : ℕ) : ℤ) • ((P.natAbs : ℤ) • z₁)) := by
              congr 1
              · rw [hW₂]
              · rw [hW₁]
        _ = ((P.natAbs : ℤ) * ((∏ Q ∈ s, Q.natAbs : ℕ) : ℤ)) • (a • z₂ + b • z₁) := by
              rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
              congr 1 <;> congr 1 <;> ring
  obtain ⟨z, hz, hWz⟩ := hind (GrossGenus.primeDiscrsOf hD_fund) (Finset.Subset.refl _)
  have habs : (∏ P ∈ GrossGenus.primeDiscrsOf hD_fund, P.natAbs) = D.natAbs := by
    rw [← habs_all, GrossGenus.primeDiscrsOf_prod hD_fund]
  rw [habs] at hWz
  exact ⟨z, hz, hWz⟩

/-! #### Explicit mod-4 matrix representations of `R1`, `R2`, `R3` -/

private lemma zmod4_eq_of_sub_eq_four_mul {a b c : ℤ} (h : a - b = 4 * c) :
    (a : ZMod 4) = (b : ZMod 4) :=
  (ZMod.intCast_eq_intCast_iff a b 4).mpr (Int.modEq_iff_dvd.mpr ⟨-c, by omega⟩)

private lemma ofCoord_zsmul (b : Fin 4 → B37) (n : ℤ) (x : Fin 4 → ℤ) :
    ofCoord b (n • x) = n • ofCoord b x := by
  simp only [ofCoord, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℚ n, Int.cast_mul, mul_smul]

private def matOfCoord1 (x : Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  !![(x 0 : ZMod 4) + 3 * x 3, 2 * x 1 + 3 * x 2 + 2 * x 3;
     (x 1 : ZMod 4) + x 2, (x 0 : ZMod 4) + x 2 + 2 * x 3]

private def matOfCoord2 (x : Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  !![(x 0 : ZMod 4) + 3 * x 1 + 2 * x 2 + 3 * x 3, 2 * x 1 + x 2;
     3 * x 1 + 3 * x 2, (x 0 : ZMod 4) + 2 * x 1 + 2 * x 2 + 2 * x 3]

private lemma matOfCoord1_mul (x y : Fin 4 → ℤ) :
    matOfCoord1 (mulR1 x y) = matOfCoord1 x * matOfCoord1 y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matOfCoord1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · have h1 : ((mulR1 x y 0 + 3 * mulR1 x y 3 : ℤ) : ZMod 4) =
        (((x 0 + 3 * x 3) * (y 0 + 3 * y 3) + (2 * x 1 + 3 * x 2 + 2 * x 3) * (y 1 + y 2) : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul (c := -(x 1 * y 1) - x 1 * y 2 - 2 * (x 2 * y 2) - 4 * (x 3 * y 3)) (by simp [mulR1]; ring)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h1
  · have h1 : ((2 * mulR1 x y 1 + 3 * mulR1 x y 2 + 2 * mulR1 x y 3 : ℤ) : ZMod 4) =
        (((x 0 + 3 * x 3) * (2 * y 1 + 3 * y 2 + 2 * y 3) + (2 * x 1 + 3 * x 2 + 2 * x 3) * (y 0 + y 2 + 2 * y 3) : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul (c := -(x 1 * y 2) + x 1 * y 3 + x 2 * y 1 - 4 * (x 2 * y 3) - 3 * (x 3 * y 1) + x 3 * y 2 - 2 * (x 3 * y 3)) (by simp [mulR1]; ring)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h1
  · have h1 : ((mulR1 x y 1 + mulR1 x y 2 : ℤ) : ZMod 4) =
        (((x 1 + x 2) * (y 0 + 3 * y 3) + (x 0 + x 2 + 2 * x 3) * (y 1 + y 2) : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul (c := -2 * (x 2 * y 3) - x 3 * y 1 + x 3 * y 2) (by simp [mulR1]; ring)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h1
  · have h1 : ((mulR1 x y 0 + mulR1 x y 2 + 2 * mulR1 x y 3 : ℤ) : ZMod 4) =
        (((x 1 + x 2) * (2 * y 1 + 3 * y 2 + 2 * y 3) + (x 0 + x 2 + 2 * x 3) * (y 0 + y 2 + 2 * y 3) : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul (c := -(x 1 * y 1) - x 1 * y 2 - 2 * (x 2 * y 2) - x 2 * y 3 - 3 * (x 3 * y 3)) (by simp [mulR1]; ring)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h1

private lemma matOfCoord2_mul (x y : Fin 4 → ℤ) :
    matOfCoord2 (mulR2 x y) = matOfCoord2 x * matOfCoord2 y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matOfCoord2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · have h1 : ((mulR2 x y 0 + 3 * mulR2 x y 1 + 2 * mulR2 x y 2 + 3 * mulR2 x y 3 : ℤ) : ZMod 4) =
        (((x 0 + 3 * x 1 + 2 * x 2 + 3 * x 3) * (y 0 + 3 * y 1 + 2 * y 2 + 3 * y 3) +
          (2 * x 1 + x 2) * (3 * y 1 + 3 * y 2) : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul (c := -4 * (x 1 * y 1) - 2 * (x 1 * y 2) - 3 * (x 1 * y 3) - 3 * (x 2 * y 1) - 3 * (x 2 * y 2) - x 3 * y 1 - 2 * (x 3 * y 2) - 3 * (x 3 * y 3)) (by simp [mulR2]; ring)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h1
  · have h1 : ((2 * mulR2 x y 1 + mulR2 x y 2 : ℤ) : ZMod 4) =
        (((x 0 + 3 * x 1 + 2 * x 2 + 3 * x 3) * (2 * y 1 + y 2) +
          (2 * x 1 + x 2) * (y 0 + 2 * y 1 + 2 * y 2 + 2 * y 3) : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul (c := -2 * (x 1 * y 1) - 2 * (x 1 * y 2) - x 1 * y 3 - x 2 * y 1 - x 2 * y 2 + x 2 * y 3 - x 3 * y 1 - 2 * (x 3 * y 2)) (by simp [mulR2]; ring)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h1
  · have h1 : ((3 * mulR2 x y 1 + 3 * mulR2 x y 2 : ℤ) : ZMod 4) =
        (((3 * x 1 + 3 * x 2) * (y 0 + 3 * y 1 + 2 * y 2 + 3 * y 3) +
          (x 0 + 2 * x 1 + 2 * x 2 + 2 * x 3) * (3 * y 1 + 3 * y 2) : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul (c := -3 * (x 1 * y 1) - 3 * (x 1 * y 2) - 3 * (x 1 * y 3) - 3 * (x 2 * y 1) - 3 * (x 2 * y 2) - 3 * (x 3 * y 2)) (by simp [mulR2]; ring)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h1
  · have h1 : ((mulR2 x y 0 + 2 * mulR2 x y 1 + 2 * mulR2 x y 2 + 2 * mulR2 x y 3 : ℤ) : ZMod 4) =
        (((3 * x 1 + 3 * x 2) * (2 * y 1 + y 2) +
          (x 0 + 2 * x 1 + 2 * x 2 + 2 * x 3) * (y 0 + 2 * y 1 + 2 * y 2 + 2 * y 3) : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul (c := -3 * (x 1 * y 1) - x 1 * y 2 - 2 * (x 1 * y 3) - 3 * (x 2 * y 1) - 3 * (x 2 * y 2) - x 3 * y 2 - 2 * (x 3 * y 3)) (by simp [mulR2]; ring)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h1

private lemma matOfCoord1_eq_zero_iff (x : Fin 4 → ℤ) :
    matOfCoord1 x = 0 ↔ ∀ k : Fin 4, (4 : ℤ) ∣ x k := by
  have hdec : ∀ a b c d : ZMod 4,
      (a + 3 * d = 0 ∧ 2 * b + 3 * c + 2 * d = 0 ∧ b + c = 0 ∧ a + c + 2 * d = 0) →
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by decide
  constructor
  · intro h k
    have h00 : (x 0 : ZMod 4) + 3 * x 3 = 0 := congrFun (congrFun h 0) 0
    have h01 : 2 * (x 1 : ZMod 4) + 3 * x 2 + 2 * x 3 = 0 := congrFun (congrFun h 0) 1
    have h10 : (x 1 : ZMod 4) + x 2 = 0 := congrFun (congrFun h 1) 0
    have h11 : (x 0 : ZMod 4) + x 2 + 2 * x 3 = 0 := congrFun (congrFun h 1) 1
    obtain ⟨z0, z1, z2, z3⟩ := hdec _ _ _ _ ⟨h00, h01, h10, h11⟩
    change ((4 : ℕ) : ℤ) ∣ x k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases k <;> assumption
  · intro h
    have hz : ∀ k : Fin 4, (x k : ZMod 4) = 0 := fun k ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (h k)
    ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoord1, hz]

private lemma matOfCoord2_eq_zero_iff (x : Fin 4 → ℤ) :
    matOfCoord2 x = 0 ↔ ∀ k : Fin 4, (4 : ℤ) ∣ x k := by
  have hdec : ∀ a b c d : ZMod 4,
      (a + 3 * b + 2 * c + 3 * d = 0 ∧ 2 * b + c = 0 ∧ 3 * b + 3 * c = 0 ∧ a + 2 * b + 2 * c + 2 * d = 0) →
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by decide
  constructor
  · intro h k
    have h00 : (x 0 : ZMod 4) + 3 * x 1 + 2 * x 2 + 3 * x 3 = 0 := congrFun (congrFun h 0) 0
    have h01 : 2 * (x 1 : ZMod 4) + x 2 = 0 := congrFun (congrFun h 0) 1
    have h10 : 3 * (x 1 : ZMod 4) + 3 * x 2 = 0 := congrFun (congrFun h 1) 0
    have h11 : (x 0 : ZMod 4) + 2 * x 1 + 2 * x 2 + 2 * x 3 = 0 := congrFun (congrFun h 1) 1
    obtain ⟨z0, z1, z2, z3⟩ := hdec _ _ _ _ ⟨h00, h01, h10, h11⟩
    change ((4 : ℕ) : ℤ) ∣ x k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases k <;> assumption
  · intro h
    have hz : ∀ k : Fin 4, (x k : ZMod 4) = 0 := fun k ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (h k)
    ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoord2, hz]

private lemma matOfCoord1_mod2_eq_zero_iff (x : Fin 4 → ℤ) :
    Matrix.map (matOfCoord1 x) (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = 0 ↔
      ∀ k : Fin 4, (2 : ℤ) ∣ x k := by
  have hcast : ∀ a : ℤ, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (a : ZMod 4) = (a : ZMod 2) := fun a ↦ map_intCast _ a
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h3z : (3 : ZMod 2) = 1 := by decide
  have hdec : ∀ a b c d : ZMod 2,
      (a + d = 0 ∧ c = 0 ∧ b + c = 0 ∧ a + c = 0) → (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by decide
  constructor
  · intro h k
    have h00 : (x 0 : ZMod 2) + x 3 = 0 := by
      have := congrFun (congrFun h 0) 0
      simp only [Matrix.map_apply, matOfCoord1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        map_add, map_mul, hcast, map_ofNat, Matrix.zero_apply, h3z, one_mul] at this
      exact this
    have h01 : (x 2 : ZMod 2) = 0 := by
      have := congrFun (congrFun h 0) 1
      simp only [Matrix.map_apply, matOfCoord1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, map_mul, hcast, map_ofNat, Matrix.zero_apply, h2z, h3z, zero_mul, one_mul, zero_add, add_zero] at this
      exact this
    have h10 : (x 1 : ZMod 2) + x 2 = 0 := by
      have := congrFun (congrFun h 1) 0
      simp only [Matrix.map_apply, matOfCoord1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, hcast, Matrix.zero_apply] at this
      exact this
    have h11 : (x 0 : ZMod 2) + x 2 = 0 := by
      have := congrFun (congrFun h 1) 1
      simp only [Matrix.map_apply, matOfCoord1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, map_mul, hcast, map_ofNat, Matrix.zero_apply, h2z, zero_mul, add_zero] at this
      exact this
    obtain ⟨z0, z1, z2, z3⟩ := hdec _ _ _ _ ⟨h00, h01, h10, h11⟩
    change ((2 : ℕ) : ℤ) ∣ x k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases k <;> assumption
  · intro h
    have hz : ∀ k : Fin 4, (x k : ZMod 2) = 0 := fun k ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (h k)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.map_apply, matOfCoord1, map_add, map_mul, hcast, hz]

private lemma matOfCoord2_mod2_eq_zero_iff (x : Fin 4 → ℤ) :
    Matrix.map (matOfCoord2 x) (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = 0 ↔
      ∀ k : Fin 4, (2 : ℤ) ∣ x k := by
  have hcast : ∀ a : ℤ, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (a : ZMod 4) = (a : ZMod 2) := fun a ↦ map_intCast _ a
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h3z : (3 : ZMod 2) = 1 := by decide
  have hdec : ∀ a b c d : ZMod 2,
      (a + b + d = 0 ∧ c = 0 ∧ b + c = 0 ∧ a = 0) → (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by decide
  constructor
  · intro h k
    have h00 : (x 0 : ZMod 2) + x 1 + x 3 = 0 := by
      have := congrFun (congrFun h 0) 0
      simp only [Matrix.map_apply, matOfCoord2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        map_add, map_mul, hcast, map_ofNat, Matrix.zero_apply, h2z, h3z, zero_mul, one_mul, add_zero] at this
      exact this
    have h01 : (x 2 : ZMod 2) = 0 := by
      have := congrFun (congrFun h 0) 1
      simp only [Matrix.map_apply, matOfCoord2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, map_mul, hcast, map_ofNat, Matrix.zero_apply, h2z, zero_mul, zero_add] at this
      exact this
    have h10 : (x 1 : ZMod 2) + x 2 = 0 := by
      have := congrFun (congrFun h 1) 0
      simp only [Matrix.map_apply, matOfCoord2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, map_mul, hcast, map_ofNat, Matrix.zero_apply, h3z, one_mul] at this
      exact this
    have h11 : (x 0 : ZMod 2) = 0 := by
      have := congrFun (congrFun h 1) 1
      simp only [Matrix.map_apply, matOfCoord2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, map_mul, hcast, map_ofNat, Matrix.zero_apply, h2z, zero_mul, add_zero] at this
      exact this
    obtain ⟨z0, z1, z2, z3⟩ := hdec _ _ _ _ ⟨h00, h01, h10, h11⟩
    change ((2 : ℕ) : ℤ) ∣ x k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases k <;> assumption
  · intro h
    have hz : ∀ k : Fin 4, (x k : ZMod 2) = 0 := fun k ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (h k)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.map_apply, matOfCoord2, map_add, map_mul, hcast, hz]

private lemma ofCoord_R1_inj : Function.Injective (ofCoord basisR1) := by
  intro x y h
  have hre := congrArg QuaternionAlgebra.re h
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  rw [ofCoord_R1, ofCoord_R1] at hre hi hj hk
  dsimp only at hre hi hj hk
  funext k; fin_cases k
  · exact_mod_cast (by linarith : (x 0 : ℚ) = y 0)
  · exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  · exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  · exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)

private lemma ofCoord_R2_inj : Function.Injective (ofCoord basisR2) := by
  intro x y h
  have hre := congrArg QuaternionAlgebra.re h
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  rw [ofCoord_R2, ofCoord_R2] at hre hi hj hk
  dsimp only at hre hi hj hk
  funext k; fin_cases k
  · exact_mod_cast (by linarith : (x 0 : ℚ) = y 0)
  · exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  · exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  · exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)

private lemma matOfCoord1_det_and_trace (x : Fin 4 → ℤ) :
    (∀ n : ℤ, nrd (ofCoord basisR1 x) = (n : ℚ) → (matOfCoord1 x).det = (n : ZMod 4)) ∧
    ((ofCoord basisR1 x).re = 0 → (matOfCoord1 x).trace = 0) := by
  constructor
  · intro n hn
    have hn_poly : n = x 0 ^ 2 + x 0 * x 2 + x 0 * x 3 + 2 * x 1 ^ 2 - x 1 * x 2 -
        2 * x 1 * x 3 + 5 * x 2 ^ 2 + x 2 * x 3 + 10 * x 3 ^ 2 := by
      have hq : (n : ℚ) = ((x 0 ^ 2 + x 0 * x 2 + x 0 * x 3 + 2 * x 1 ^ 2 - x 1 * x 2 -
          2 * x 1 * x 3 + 5 * x 2 ^ 2 + x 2 * x 3 + 10 * x 3 ^ 2 : ℤ) : ℚ) := by
        rw [← hn, ofCoord_R1, nrd_B37]; push_cast; ring
      exact_mod_cast hq
    rw [hn_poly, Matrix.det_fin_two]
    simp only [matOfCoord1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_cast
    exact zmod4_eq_of_sub_eq_four_mul
      (c := x 0 * x 3 - x 1 * x 1 - x 1 * x 2 - 2 * (x 2 * x 2) - x 3 * x 3) (by ring)
  · intro hre
    rw [ofCoord_R1] at hre; dsimp only at hre
    have hz : 2 * x 0 + x 2 + x 3 = 0 := by
      exact_mod_cast (by push_cast; linarith : ((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) = 0)
    rw [Matrix.trace_fin_two]
    simp only [matOfCoord1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : ((x 0 + 3 * x 3 + (x 0 + x 2 + 2 * x 3) : ℤ) : ZMod 4) = ((0 : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul (c := x 3) (by linarith)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h1

private lemma matOfCoord2_det_and_trace (x : Fin 4 → ℤ) :
    (∀ n : ℤ, nrd (ofCoord basisR2 x) = (n : ℚ) → (matOfCoord2 x).det = (n : ZMod 4)) ∧
    ((ofCoord basisR2 x).re = 0 → (matOfCoord2 x).trace = 0) := by
  constructor
  · intro n hn
    have hn_poly : n = x 0 ^ 2 + x 0 * x 1 + x 0 * x 3 + 4 * x 1 ^ 2 + x 1 * x 2 +
        4 * x 1 * x 3 + 5 * x 2 ^ 2 - 2 * x 2 * x 3 + 6 * x 3 ^ 2 := by
      have hq : (n : ℚ) = ((x 0 ^ 2 + x 0 * x 1 + x 0 * x 3 + 4 * x 1 ^ 2 + x 1 * x 2 +
          4 * x 1 * x 3 + 5 * x 2 ^ 2 - 2 * x 2 * x 3 + 6 * x 3 ^ 2 : ℤ) : ℚ) := by
        rw [← hn, ofCoord_R2, nrd_B37]; push_cast; ring
      exact_mod_cast hq
    rw [hn_poly, Matrix.det_fin_two]
    simp only [matOfCoord2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (((x 0 + 3 * x 1 + 2 * x 2 + 3 * x 3) * (x 0 + 2 * x 1 + 2 * x 2 + 2 * x 3) -
        (2 * x 1 + x 2) * (3 * x 1 + 3 * x 2) : ℤ) : ZMod 4) =
        ((x 0 ^ 2 + x 0 * x 1 + x 0 * x 3 + 4 * x 1 ^ 2 + x 1 * x 2 +
          4 * x 1 * x 3 + 5 * x 2 ^ 2 - 2 * x 2 * x 3 + 6 * x 3 ^ 2 : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul
        (c := x 0 * x 1 + x 0 * x 2 + x 0 * x 3 - x 1 * x 1 + 2 * (x 1 * x 3) - x 2 * x 2 + 3 * (x 2 * x 3)) (by ring)
    simpa [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h1
  · intro hre
    rw [ofCoord_R2] at hre; dsimp only at hre
    have hz : 2 * x 0 + x 1 + x 3 = 0 := by
      exact_mod_cast (by push_cast; linarith : ((2 * x 0 + x 1 + x 3 : ℤ) : ℚ) = 0)
    rw [Matrix.trace_fin_two]
    simp only [matOfCoord2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : ((x 0 + 3 * x 1 + 2 * x 2 + 3 * x 3 + (x 0 + 2 * x 1 + 2 * x 2 + 2 * x 3) : ℤ) : ZMod 4) = ((0 : ℤ) : ZMod 4) :=
      zmod4_eq_of_sub_eq_four_mul (c := x 1 + x 2 + x 3) (by linarith)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h1

/-- The ring homomorphism `matRep37 i : O37 i →+* Matrix (Fin 2) (Fin 2) (ZMod 4)`. -/
private noncomputable def matRep37 (i : Fin 3) : O37 i →+* Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  match i with
  | 0 =>
    { toFun := fun a ↦ matOfCoord1 (Classical.choose a.2)
      map_one' := by
        have h : Classical.choose (1 : O37 0).2 = ![1, 0, 0, 0] :=
          ofCoord_R1_inj ((Classical.choose_spec (1 : O37 0).2).trans ofCoord_one_R1.symm)
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> decide
      map_mul' := fun a b ↦ by
        have h : Classical.choose (a * b).2 = mulR1 (Classical.choose a.2) (Classical.choose b.2) := by
          apply ofCoord_R1_inj
          rw [Classical.choose_spec (a * b).2, ← ofCoord_mul_R1, Classical.choose_spec a.2,
            Classical.choose_spec b.2]; rfl
        rw [h, matOfCoord1_mul]
      map_zero' := by
        have h : Classical.choose (0 : O37 0).2 = 0 :=
          ofCoord_R1_inj ((Classical.choose_spec (0 : O37 0).2).trans (ofCoord_zero basisR1).symm)
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> decide
      map_add' := fun a b ↦ by
        have h : Classical.choose (a + b).2 = Classical.choose a.2 + Classical.choose b.2 := by
          apply ofCoord_R1_inj
          rw [Classical.choose_spec (a + b).2, ofCoord_add, Classical.choose_spec a.2,
            Classical.choose_spec b.2]; rfl
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoord1] <;> ring }
  | 1 =>
    { toFun := fun a ↦ matOfCoord2 (Classical.choose a.2)
      map_one' := by
        have h : Classical.choose (1 : O37 1).2 = ![1, 0, 0, 0] :=
          ofCoord_R2_inj ((Classical.choose_spec (1 : O37 1).2).trans ofCoord_one_R2.symm)
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> decide
      map_mul' := fun a b ↦ by
        have h : Classical.choose (a * b).2 = mulR2 (Classical.choose a.2) (Classical.choose b.2) := by
          apply ofCoord_R2_inj
          rw [Classical.choose_spec (a * b).2, ← ofCoord_mul_R2, Classical.choose_spec a.2,
            Classical.choose_spec b.2]; rfl
        rw [h, matOfCoord2_mul]
      map_zero' := by
        have h : Classical.choose (0 : O37 1).2 = 0 :=
          ofCoord_R2_inj ((Classical.choose_spec (0 : O37 1).2).trans (ofCoord_zero basisR2).symm)
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> decide
      map_add' := fun a b ↦ by
        have h : Classical.choose (a + b).2 = Classical.choose a.2 + Classical.choose b.2 := by
          apply ofCoord_R2_inj
          rw [Classical.choose_spec (a + b).2, ofCoord_add, Classical.choose_spec a.2,
            Classical.choose_spec b.2]; rfl
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoord2] <;> ring }
  | 2 =>
    { toFun := fun a ↦ matOfCoord2 (Classical.choose ((j37Conj_mem_O37_iff 1 a.1).mpr a.2))
      map_one' := by
        have h1 : j37Conj (1 : B37) = 1 := by ext <;> simp [j37Conj]
        have h : Classical.choose ((j37Conj_mem_O37_iff 1 (1 : O37 2).1).mpr (1 : O37 2).2) = ![1, 0, 0, 0] :=
          ofCoord_R2_inj ((Classical.choose_spec ((j37Conj_mem_O37_iff 1 (1 : O37 2).1).mpr (1 : O37 2).2)).trans (h1.trans ofCoord_one_R2.symm))
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> decide
      map_mul' := fun a b ↦ by
        have h : Classical.choose ((j37Conj_mem_O37_iff 1 (a * b).1).mpr (a * b).2) =
            mulR2 (Classical.choose ((j37Conj_mem_O37_iff 1 a.1).mpr a.2))
                  (Classical.choose ((j37Conj_mem_O37_iff 1 b.1).mpr b.2)) := by
          apply ofCoord_R2_inj
          rw [Classical.choose_spec ((j37Conj_mem_O37_iff 1 (a * b).1).mpr (a * b).2), ← ofCoord_mul_R2,
            Classical.choose_spec ((j37Conj_mem_O37_iff 1 a.1).mpr a.2),
            Classical.choose_spec ((j37Conj_mem_O37_iff 1 b.1).mpr b.2)]
          exact j37Conj_mul a.1 b.1
        rw [h, matOfCoord2_mul]
      map_zero' := by
        have hz : j37Conj (0 : B37) = 0 := by ext <;> simp [j37Conj]
        have h : Classical.choose ((j37Conj_mem_O37_iff 1 (0 : O37 2).1).mpr (0 : O37 2).2) = 0 :=
          ofCoord_R2_inj ((Classical.choose_spec ((j37Conj_mem_O37_iff 1 (0 : O37 2).1).mpr (0 : O37 2).2)).trans (hz.trans (ofCoord_zero basisR2).symm))
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> decide
      map_add' := fun a b ↦ by
        have h : Classical.choose ((j37Conj_mem_O37_iff 1 (a + b).1).mpr (a + b).2) =
            Classical.choose ((j37Conj_mem_O37_iff 1 a.1).mpr a.2) +
            Classical.choose ((j37Conj_mem_O37_iff 1 b.1).mpr b.2) := by
          apply ofCoord_R2_inj
          rw [Classical.choose_spec ((j37Conj_mem_O37_iff 1 (a + b).1).mpr (a + b).2), ofCoord_add,
            Classical.choose_spec ((j37Conj_mem_O37_iff 1 a.1).mpr a.2),
            Classical.choose_spec ((j37Conj_mem_O37_iff 1 b.1).mpr b.2)]
          exact j37Conj_add a.1 b.1
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoord2] <;> ring }

private lemma matRep37_props (i : Fin 3) (a : O37 i) :
    (matRep37 i a = 0 ↔ ∃ b : O37 i, a.1 = (4 : ℤ) • b.1) ∧
    (Matrix.map (matRep37 i a) (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = 0 ↔
      ∃ b : O37 i, a.1 = (2 : ℤ) • b.1) ∧
    (∀ n : ℤ, nrd a.1 = (n : ℚ) → (matRep37 i a).det = (n : ZMod 4)) ∧
    (a.1.re = 0 → (matRep37 i a).trace = 0) := by
  fin_cases i
  · set x := Classical.choose a.2
    have hx : ofCoord basisR1 x = a.1 := Classical.choose_spec a.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change matOfCoord1 x = 0 ↔ _
      rw [matOfCoord1_eq_zero_iff]
      constructor
      · intro h
        refine ⟨⟨ofCoord basisR1 (fun k ↦ x k / 4), ⟨_, rfl⟩⟩, ?_⟩
        rw [← hx, ← ofCoord_zsmul]
        congr 1; funext k; exact (Int.mul_ediv_cancel' (h k)).symm
      · rintro ⟨⟨_, ⟨y, rfl⟩⟩, hy⟩ k
        have hxy : x = (4 : ℤ) • y := ofCoord_R1_inj (by rw [hx, hy, ofCoord_zsmul])
        exact ⟨y k, by rw [hxy]; simp⟩
    · change Matrix.map (matOfCoord1 x) (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = 0 ↔ _
      rw [matOfCoord1_mod2_eq_zero_iff]
      constructor
      · intro h
        refine ⟨⟨ofCoord basisR1 (fun k ↦ x k / 2), ⟨_, rfl⟩⟩, ?_⟩
        rw [← hx, ← ofCoord_zsmul]
        congr 1; funext k; exact (Int.mul_ediv_cancel' (h k)).symm
      · rintro ⟨⟨_, ⟨y, rfl⟩⟩, hy⟩ k
        have hxy : x = (2 : ℤ) • y := ofCoord_R1_inj (by rw [hx, hy, ofCoord_zsmul])
        exact ⟨y k, by rw [hxy]; simp⟩
    · intro n hn; exact (matOfCoord1_det_and_trace x).1 n (hx.symm ▸ hn)
    · intro hre; exact (matOfCoord1_det_and_trace x).2 (hx.symm ▸ hre)
  · set x := Classical.choose a.2
    have hx : ofCoord basisR2 x = a.1 := Classical.choose_spec a.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change matOfCoord2 x = 0 ↔ _
      rw [matOfCoord2_eq_zero_iff]
      constructor
      · intro h
        refine ⟨⟨ofCoord basisR2 (fun k ↦ x k / 4), ⟨_, rfl⟩⟩, ?_⟩
        rw [← hx, ← ofCoord_zsmul]
        congr 1; funext k; exact (Int.mul_ediv_cancel' (h k)).symm
      · rintro ⟨⟨_, ⟨y, rfl⟩⟩, hy⟩ k
        have hxy : x = (4 : ℤ) • y := ofCoord_R2_inj (by rw [hx, hy, ofCoord_zsmul])
        exact ⟨y k, by rw [hxy]; simp⟩
    · change Matrix.map (matOfCoord2 x) (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = 0 ↔ _
      rw [matOfCoord2_mod2_eq_zero_iff]
      constructor
      · intro h
        refine ⟨⟨ofCoord basisR2 (fun k ↦ x k / 2), ⟨_, rfl⟩⟩, ?_⟩
        rw [← hx, ← ofCoord_zsmul]
        congr 1; funext k; exact (Int.mul_ediv_cancel' (h k)).symm
      · rintro ⟨⟨_, ⟨y, rfl⟩⟩, hy⟩ k
        have hxy : x = (2 : ℤ) • y := ofCoord_R2_inj (by rw [hx, hy, ofCoord_zsmul])
        exact ⟨y k, by rw [hxy]; simp⟩
    · intro n hn; exact (matOfCoord2_det_and_trace x).1 n (hx.symm ▸ hn)
    · intro hre; exact (matOfCoord2_det_and_trace x).2 (hx.symm ▸ hre)
  · have ha2 : j37Conj a.1 ∈ R2 := (j37Conj_mem_O37_iff 1 a.1).mpr a.2
    set x := Classical.choose ha2
    have hx : ofCoord basisR2 x = j37Conj a.1 := Classical.choose_spec ha2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change matOfCoord2 x = 0 ↔ _
      rw [matOfCoord2_eq_zero_iff]
      constructor
      · intro h
        have hmem : j37Conj (ofCoord basisR2 (fun k ↦ x k / 4)) ∈ O37 2 :=
          (j37Conj_mem_O37_iff 1 _).mp (by rw [j37Conj_invol]; exact ⟨_, rfl⟩)
        refine ⟨⟨j37Conj (ofCoord basisR2 (fun k ↦ x k / 4)), hmem⟩, ?_⟩
        have h1 : j37Conj a.1 = (4 : ℤ) • ofCoord basisR2 (fun k ↦ x k / 4) := by
          rw [← hx, ← ofCoord_zsmul]; congr 1; funext k; exact (Int.mul_ediv_cancel' (h k)).symm
        have h2 := congrArg j37Conj h1
        rw [j37Conj_invol, j37Conj_zsmul] at h2
        exact h2
      · rintro ⟨b, hb⟩ k
        have hb2 : j37Conj b.1 ∈ R2 := (j37Conj_mem_O37_iff 1 b.1).mpr b.2
        obtain ⟨y, hy⟩ := hb2
        have hxy : x = (4 : ℤ) • y := ofCoord_R2_inj (by
          rw [hx, hb, j37Conj_zsmul, ofCoord_zsmul, hy])
        exact ⟨y k, by rw [hxy]; simp⟩
    · change Matrix.map (matOfCoord2 x) (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = 0 ↔ _
      rw [matOfCoord2_mod2_eq_zero_iff]
      constructor
      · intro h
        have hmem : j37Conj (ofCoord basisR2 (fun k ↦ x k / 2)) ∈ O37 2 :=
          (j37Conj_mem_O37_iff 1 _).mp (by rw [j37Conj_invol]; exact ⟨_, rfl⟩)
        refine ⟨⟨j37Conj (ofCoord basisR2 (fun k ↦ x k / 2)), hmem⟩, ?_⟩
        have h1 : j37Conj a.1 = (2 : ℤ) • ofCoord basisR2 (fun k ↦ x k / 2) := by
          rw [← hx, ← ofCoord_zsmul]; congr 1; funext k; exact (Int.mul_ediv_cancel' (h k)).symm
        have h2 := congrArg j37Conj h1
        rw [j37Conj_invol, j37Conj_zsmul] at h2
        exact h2
      · rintro ⟨b, hb⟩ k
        have hb2 : j37Conj b.1 ∈ R2 := (j37Conj_mem_O37_iff 1 b.1).mpr b.2
        obtain ⟨y, hy⟩ := hb2
        have hxy : x = (2 : ℤ) • y := ofCoord_R2_inj (by
          rw [hx, hb, j37Conj_zsmul, ofCoord_zsmul, hy])
        exact ⟨y k, by rw [hxy]; simp⟩
    · intro n hn
      exact (matOfCoord2_det_and_trace x).1 n (by rw [hx, nrd_j37Conj]; exact hn)
    · intro hre
      exact (matOfCoord2_det_and_trace x).2 (by rw [hx]; simpa [j37Conj] using hre)

/-! #### Four finite `ZMod 2` / `ZMod 4` matrix lemmas (proved by `decide`) -/

private def matMod2Hom : Matrix (Fin 2) (Fin 2) (ZMod 4) →+* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun M := Matrix.map M (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> decide
  map_mul' A B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> decide
  map_add' A B := by ext i j; simp [Matrix.map_apply, map_add]

private lemma zmod2_odd_nat (n : ℕ) (h : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := h; simp [show (2 : ZMod 2) = 0 by decide]

private lemma zmod2_mat_comm_sq_one_entries (a b c d x y z w : ZMod 2)
    (h : a * a + b * c = 1 ∧ a * b + b * d = 0 ∧
         c * a + d * c = 0 ∧ c * b + d * d = 1 ∧
         ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∧
         a * x + b * z = x * a + y * c ∧ a * y + b * w = x * b + y * d ∧
         c * x + d * z = z * a + w * c ∧ c * y + d * w = z * b + w * d ∧
         x * w - y * z = 1) :
    (x = 1 ∧ y = 0 ∧ z = 0 ∧ w = 1) ∨ (x = a ∧ y = b ∧ z = c ∧ w = d) := by
  have h2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  obtain ⟨h00, h01, h10, h11, hne, hc00, hc01, hc10, hc11, hdet⟩ := h
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    rcases h2 c with rfl | rfl <;> rcases h2 d with rfl | rfl <;>
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;>
    rcases h2 z with rfl | rfl <;> rcases h2 w with rfl | rfl <;>
    (first | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ |
      (exfalso; first | exact absurd h00 (by decide) | exact absurd h01 (by decide) |
        exact absurd h10 (by decide) | exact absurd h11 (by decide) |
        exact hne ⟨rfl, rfl, rfl, rfl⟩ | exact absurd hc00 (by decide) |
        exact absurd hc01 (by decide) | exact absurd hc10 (by decide) |
        exact absurd hdet (by decide)))

private lemma zmod2_mat_comm_sq_one (W R : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hW2 : W * W = 1) (hWne : W ≠ 1) (hcomm : W * R = R * W) (hdet : R.det = 1) :
    R = 1 ∨ R = W := by
  have h00 : W 0 0 * W 0 0 + W 0 1 * W 1 0 = 1 := by
    have := congrFun (congrFun hW2 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : W 0 0 * W 0 1 + W 0 1 * W 1 1 = 0 := by
    have := congrFun (congrFun hW2 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : W 1 0 * W 0 0 + W 1 1 * W 1 0 = 0 := by
    have := congrFun (congrFun hW2 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : W 1 0 * W 0 1 + W 1 1 * W 1 1 = 1 := by
    have := congrFun (congrFun hW2 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hne : ¬ (W 0 0 = 1 ∧ W 0 1 = 0 ∧ W 1 0 = 0 ∧ W 1 1 = 1) := by
    rintro ⟨e00, e01, e10, e11⟩
    apply hWne; ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
  have hc00 : W 0 0 * R 0 0 + W 0 1 * R 1 0 = R 0 0 * W 0 0 + R 0 1 * W 1 0 := by
    have := congrFun (congrFun hcomm 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc01 : W 0 0 * R 0 1 + W 0 1 * R 1 1 = R 0 0 * W 0 1 + R 0 1 * W 1 1 := by
    have := congrFun (congrFun hcomm 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc10 : W 1 0 * R 0 0 + W 1 1 * R 1 0 = R 1 0 * W 0 0 + R 1 1 * W 1 0 := by
    have := congrFun (congrFun hcomm 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc11 : W 1 0 * R 0 1 + W 1 1 * R 1 1 = R 1 0 * W 0 1 + R 1 1 * W 1 1 := by
    have := congrFun (congrFun hcomm 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by rwa [Matrix.det_fin_two] at hdet
  rcases zmod2_mat_comm_sq_one_entries _ _ _ _ _ _ _ _ ⟨h00, h01, h10, h11, hne, hc00, hc01, hc10, hc11, hdet'⟩
    with ⟨e00, e01, e10, e11⟩ | ⟨e00, e01, e10, e11⟩
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]

private lemma zmod2_mat_nilp_comm_entries (a b c d x y z w : ZMod 2)
    (h : a * a + b * c = 0 ∧ a * b + b * d = 0 ∧
         c * a + d * c = 0 ∧ c * b + d * d = 0 ∧
         a * x + b * z = x * a + y * c ∧ a * y + b * w = x * b + y * d ∧
         c * x + d * z = z * a + w * c ∧ c * y + d * w = z * b + w * d ∧
         x * w - y * z = 1) :
    (a * (1 + x) + b * z = 0) ∧ (a * y + b * (1 + w) = 0) ∧
    (c * (1 + x) + d * z = 0) ∧ (c * y + d * (1 + w) = 0) := by
  revert a b c d x y z w h; decide

private lemma zmod2_mat_nilp_comm (W R : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hW2 : W * W = 0) (hcomm : W * R = R * W) (hdet : R.det = 1) :
    W * (1 + R) = 0 := by
  have h00 : W 0 0 * W 0 0 + W 0 1 * W 1 0 = 0 := by
    have := congrFun (congrFun hW2 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : W 0 0 * W 0 1 + W 0 1 * W 1 1 = 0 := by
    have := congrFun (congrFun hW2 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : W 1 0 * W 0 0 + W 1 1 * W 1 0 = 0 := by
    have := congrFun (congrFun hW2 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : W 1 0 * W 0 1 + W 1 1 * W 1 1 = 0 := by
    have := congrFun (congrFun hW2 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc00 : W 0 0 * R 0 0 + W 0 1 * R 1 0 = R 0 0 * W 0 0 + R 0 1 * W 1 0 := by
    have := congrFun (congrFun hcomm 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc01 : W 0 0 * R 0 1 + W 0 1 * R 1 1 = R 0 0 * W 0 1 + R 0 1 * W 1 1 := by
    have := congrFun (congrFun hcomm 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc10 : W 1 0 * R 0 0 + W 1 1 * R 1 0 = R 1 0 * W 0 0 + R 1 1 * W 1 0 := by
    have := congrFun (congrFun hcomm 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc11 : W 1 0 * R 0 1 + W 1 1 * R 1 1 = R 1 0 * W 0 1 + R 1 1 * W 1 1 := by
    have := congrFun (congrFun hcomm 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by rwa [Matrix.det_fin_two] at hdet
  obtain ⟨e00, e01, e10, e11⟩ := zmod2_mat_nilp_comm_entries _ _ _ _ _ _ _ _ ⟨h00, h01, h10, h11, hc00, hc01, hc10, hc11, hdet'⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11]

private lemma zmod4_mat_det2_det3_mod2 (a b c x y z : ZMod 4)
    (hWdet : -(a * a) - b * c = 2) (hRdet : -(x * x) - y * z = 3)
    (hanti : 2 * a * x + b * z + c * y = 0) :
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 1) ∧
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y = 0) ∧
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z = 0) := by
  revert a b c x y z hWdet hRdet hanti; decide

private lemma zmod4_mat_det2_det3_exists_sign (a b c x y z : ZMod 4)
    (hWdet : -(a * a) - b * c = 2) (hRdet : -(x * x) - y * z = 3)
    (hanti : 2 * a * x + b * z + c * y = 0) :
    let W : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![a, b; c, -a]
    let R : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![x, y; z, -x]
    W * (1 + R) = 0 ∨ W * (1 - R) = 0 := by
  revert a b c x y z hWdet hRdet hanti; decide

/-! #### Ramified prime representative `z ∈ bimod37 x.1.1 x'.1.1` -/

private lemma ramified_rep_37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {p : ℕ} (hp : p.Prime)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_norm : Ideal.absNorm 𝔭.1 = p)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (x : X37 D) :
    let x' := clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭) x
    ∃ z ∈ bimodN37 x.1.1 x'.1.1,
      nrd z = nrdScaleN37 x.1.1 x'.1.1 * (p : ℚ) ∧
      (∀ α : QuadraticAlgebra ℚ (D : ℚ) 0, x.1.2 α * z = z * x'.1.2 α) ∧
      (∀ πK ∈ 𝔭.1, ∃ t ∈ bimodN37 x'.1.1 x.1.1, x.1.2 πK.1 = z * t) ∧
      (∀ (i₀ : Fin 3) (c : B37), (∀ w ∈ L37 i₀, w * c ∈ idealProd37 x.1.2 (L37 x.1.1) 𝔭.1) →
        ∃ c' ∈ bimodN37 i₀ x'.1.1, c * z = (p : ℤ) • c') ∧
      (∀ w ∈ L37 x'.1.1, w * adjN37 x.1.1 x'.1.1 z ∈ idealProd37 x.1.2 (L37 x.1.1) 𝔭.1) := by
  have h𝔭_ne : 𝔭.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔭.2
  obtain ⟨j, g, hg, hL, hφ'⟩ := idealProd37_rep hD_neg hD_fund x.1.1 x.1.2 x.2 𝔭.1 h𝔭_ne
  set x' : X37 D := clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭) x
  have hx'_eq : x' = ⟨(j, (conjB37 hg).toAlgHom.comp x.1.2), hφ'⟩ := by
    dsimp only [x']
    rw [clKAct37_mk0]
    exact idealAct37_eq_of_rep hD_neg hD_fund 𝔭.1 h𝔭_ne hg hL hφ'
  have hg_bimod : g ∈ bimodN37 j x.1.1 := by
    rw [mem_bimodN37_iff_L37_mul_le]
    intro w hw
    have hmem : w * g ∈ idealProd37 x.1.2 (L37 x.1.1) 𝔭.1 := by
      rw [hL]; exact ⟨w, hw, rfl⟩
    exact idealProd37_le x.1.2
      (fun γ u hu ↦ (mul_mem_L37_iff x.1.1 _).mpr (algHom_mem_O37 hD_neg hD_fund x.1.1 x.1.2 x.2 γ) u hu)
      𝔭.1 hmem
  have hg_nrd : nrd g = nrdScaleN37 j x.1.1 * (p : ℚ) := by
    have h1 := nrd_idealProd37_rep hD_neg hD_fund 𝔭.1 h𝔭_ne x.2 hg hL
    rw [h𝔭_norm] at h1
    have hne : (nrdL37 j : ℚ) ≠ 0 := by fin_cases j <;> norm_num [nrdL37]
    dsimp only [nrdScaleN37]
    field_simp [hne]; linarith
  set z : B37 := adjN37 j x.1.1 g
  have hz_bimod : z ∈ bimodN37 x.1.1 j := adjN37_mem_bimodN37 j x.1.1 hg_bimod
  have hz_nrd : nrd z = nrdScaleN37 x.1.1 j * (p : ℚ) := by
    rw [nrd_adjN37, hg_nrd]
    have h1 : (nrdScaleN37 j x.1.1)⁻¹ = nrdScaleN37 x.1.1 j := by
      have h := nrdScaleN37_mul_symm x.1.1 j
      field_simp [(nrdScaleN37_pos j x.1.1).ne']; linarith
    rw [h1]
    linear_combination (nrdScaleN37 x.1.1 j * (p : ℚ)) * nrdScaleN37_mul_symm x.1.1 j
  have hzg : z * g = (p : ℤ) • (1 : B37) := adjN37_mul_self_of_nrd hg_nrd
  have hgz : g * z = (p : ℤ) • (1 : B37) := self_mul_adjN37_of_nrd hg_nrd
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz_comm : ∀ α : QuadraticAlgebra ℚ (D : ℚ) 0,
      x.1.2 α * z = z * ((conjB37 hg).toAlgHom.comp x.1.2) α := by
    intro α
    have h1 : g * x.1.2 α = ((conjB37 hg).toAlgHom.comp x.1.2) α * g := by
      change g * x.1.2 α = (g * x.1.2 α * invB37 g) * g
      rw [mul_assoc, invB37_mul hg, mul_one]
    have h2 : (p : ℤ) • (x.1.2 α * z) = (p : ℤ) • (z * ((conjB37 hg).toAlgHom.comp x.1.2) α) := by
      calc (p : ℤ) • (x.1.2 α * z)
          = ((p : ℤ) • (1 : B37)) * (x.1.2 α * z) := by rw [Algebra.smul_mul_assoc, one_mul]
        _ = z * (g * x.1.2 α) * z := by rw [← hzg]; simp only [mul_assoc]
        _ = z * (((conjB37 hg).toAlgHom.comp x.1.2) α * g) * z := by rw [h1]
        _ = z * ((conjB37 hg).toAlgHom.comp x.1.2) α * (g * z) := by simp only [mul_assoc]
        _ = (p : ℤ) • (z * ((conjB37 hg).toAlgHom.comp x.1.2) α) := by rw [hgz, Algebra.mul_smul_comm, mul_one]
    have h3 : (p : ℚ) • (x.1.2 α * z) = (p : ℚ) • (z * ((conjB37 hg).toAlgHom.comp x.1.2) α) := by
      simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
    have h4 := congrArg ((p : ℚ)⁻¹ • ·) h3
    simpa [smul_smul, hp_ne] using h4
  have hz_t : ∀ πK ∈ 𝔭.1, ∃ t ∈ bimodN37 j x.1.1, x.1.2 πK.1 = z * t := by
    intro πK hπK
    refine ⟨(p : ℚ)⁻¹ • (g * x.1.2 πK.1), ?_, ?_⟩
    · rw [mem_bimodN37_iff_L37_mul_le]
      intro w hw
      have hwg : w * g ∈ idealProd37 x.1.2 (L37 x.1.1) 𝔭.1 := by rw [hL]; exact ⟨w, hw, rfl⟩
      have hprod_p : w * g * x.1.2 πK.1 ∈ idealProd37 x.1.2 (L37 x.1.1) (𝔭.1 * 𝔭.1) := by
        have hgen : ∀ y ∈ idealProd37 x.1.2 (L37 x.1.1) 𝔭.1,
            y * x.1.2 πK.1 ∈ idealProd37 x.1.2 (L37 x.1.1) (𝔭.1 * 𝔭.1) := by
          intro y hy
          induction hy using AddSubgroup.closure_induction with
          | mem _ h =>
            rcases h with ⟨u, hu, α, hα, rfl⟩
            rw [mul_assoc, ← map_mul]
            exact AddSubgroup.subset_closure ⟨u, hu, α * πK, Ideal.mul_mem_mul hα hπK, rfl⟩
          | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
          | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
          | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
        exact hgen (w * g) hwg
      rw [h𝔭_sq] at hprod_p
      have hp_mem : ∀ y ∈ idealProd37 x.1.2 (L37 x.1.1) (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}),
          (p : ℚ)⁻¹ • y ∈ L37 x.1.1 := by
        intro y hy
        induction hy using AddSubgroup.closure_induction with
        | mem _ h =>
          rcases h with ⟨u, hu, α, hα, rfl⟩
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hα
          have hα_eq : x.1.2 α.1 = (p : ℚ) • x.1.2 r.1 := by
            have h1 : α.1 = ((p : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) * r.1 := by
              have h2 : algebraMap (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (QuadraticAlgebra ℚ (D : ℚ) 0) α =
                  algebraMap (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (QuadraticAlgebra ℚ (D : ℚ) 0) ((p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) * r) :=
                congrArg (algebraMap _ _) hr
              rw [map_mul, map_natCast] at h2
              exact h2.trans (by congr 1)
            rw [h1, map_mul]
            have hp_map : x.1.2 ((p : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((p : ℚ) : B37) := by
              change x.1.2 (algebraMap ℚ _ (p : ℚ)) = ((p : ℚ) : B37)
              rw [AlgHom.commutes]; ext <;> simp
            rw [hp_map]; ext <;> simp
          change (p : ℚ)⁻¹ • (u * x.1.2 α.1) ∈ L37 x.1.1
          rw [hα_eq, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hp_ne, one_smul]
          exact (mul_mem_L37_iff x.1.1 _).mpr (algHom_mem_O37 hD_neg hD_fund x.1.1 x.1.2 x.2 r) u hu
        | zero => rw [smul_zero]; exact (L37 x.1.1).zero_mem
        | add a b _ _ ha hb => rw [smul_add]; exact (L37 x.1.1).add_mem ha hb
        | neg a _ ha => rw [smul_neg]; exact (L37 x.1.1).neg_mem ha
      have := hp_mem (w * g * x.1.2 πK.1) hprod_p
      simpa only [Algebra.mul_smul_comm, mul_assoc] using this
    · rw [Algebra.mul_smul_comm, ← mul_assoc, hzg, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast,
        Algebra.smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hp_ne, one_smul]
  have hz_div : ∀ (i₀ : Fin 3) (c : B37), (∀ w ∈ L37 i₀, w * c ∈ idealProd37 x.1.2 (L37 x.1.1) 𝔭.1) →
      ∃ c' ∈ bimodN37 i₀ j, c * z = (p : ℤ) • c' := by
    intro i₀ c hc
    refine ⟨(p : ℚ)⁻¹ • (c * z), ?_, ?_⟩
    · rw [mem_bimodN37_iff_L37_mul_le]
      intro w hw
      have hwc : w * c ∈ (L37 j).map (AddMonoidHom.mulRight g) := by rw [← hL]; exact hc w hw
      obtain ⟨u, hu, hug⟩ := hwc
      change u * g = w * c at hug
      have heq : w * ((p : ℚ)⁻¹ • (c * z)) = u := by
        rw [Algebra.mul_smul_comm, ← mul_assoc, ← hug, mul_assoc, hgz,
          ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, Algebra.mul_smul_comm, mul_one,
          smul_smul, inv_mul_cancel₀ hp_ne, one_smul]
      rw [heq]; exact hu
    · rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx'_eq]; exact hz_bimod
  · rw [hx'_eq]; exact hz_nrd
  · intro α; rw [hx'_eq]; exact hz_comm α
  · intro πK hπK; rw [hx'_eq]; exact hz_t πK hπK
  · intro i₀ c hc; rw [hx'_eq]; exact hz_div i₀ c hc
  · intro w hw
    have hw' : w ∈ L37 j := by rw [hx'_eq] at hw; exact hw
    have hadj : adjN37 x.1.1 x'.1.1 z = g := by
      have : x'.1.1 = j := congrArg (fun y : X37 D ↦ y.1.1) hx'_eq
      rw [this]; exact adjN37_invol j x.1.1 g
    rw [hadj, hL]; exact ⟨w, hw', rfl⟩

/-! #### Divisibility of intertwiners by ramified primes `𝔭 ∣ (p)` -/

set_option maxHeartbeats 800000 in
private lemma intertwiner_ramified_props {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime)
    (h𝔭_norm : Ideal.absNorm 𝔭.1 = GrossTraceLocal.primeOfPrimeDiscr P)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {((GrossTraceLocal.primeOfPrimeDiscr P : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    {x₁ x₂ : X37 D} (hx₁ : x₁ ∈ X37Pos hD_neg hD_fund hχ37) (hx₂ : x₂ ∈ X37Pos hD_neg hD_fund hχ37)
    {c : B37} (hc_bim : c ∈ bimodN37 x₁.1.1 x₂.1.1)
    (hc_comm : x₁.1.2 ⟨0, 1⟩ * c = c * x₂.1.2 ⟨0, 1⟩)
    {n : ℕ} (hn_pos : 0 < n) (hc_nrd : nrd c = nrdScaleN37 x₁.1.1 x₂.1.1 * (n : ℚ)) :
    let p := GrossTraceLocal.primeOfPrimeDiscr P
    (p ∣ n → ∀ πK ∈ 𝔭.1, ∃ z ∈ bimodN37 x₁.1.1 x₂.1.1, x₁.1.2 πK.1 * c = (p : ℤ) • z) ∧
    (p ∣ n → ∀ w ∈ L37 x₁.1.1, w * c ∈ idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭.1) ∧
    (p * p ∣ n → ∃ z ∈ bimodN37 x₁.1.1 x₂.1.1, c = (p : ℤ) • z) := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  have hp : p.Prime := GrossTraceLocal.primeOfPrimeDiscr_prime
    (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  -- Pick `A ∈ Cl(K)` with `clKAct37 A x₁ = x₂`, represented by `𝔞`!
  let e := clK_equiv_X37Pos hD_neg hD_fund hχ37
  let A : ClassGroup (𝓞 K) := e.symm ⟨x₂, hx₂⟩ * (e.symm ⟨x₁, hx₁⟩)⁻¹
  have hact : clKAct37 hD_neg hD_fund A x₁ = x₂ := by
    have h1 : x₁ = (e (e.symm ⟨x₁, hx₁⟩)).1 := (congrArg Subtype.val (e.apply_symm_apply ⟨x₁, hx₁⟩)).symm
    have h2 : x₂ = (e (e.symm ⟨x₂, hx₂⟩)).1 := (congrArg Subtype.val (e.apply_symm_apply ⟨x₂, hx₂⟩)).symm
    rw [h1, h2]
    show clKAct37 hD_neg hD_fund A (clKAct37 hD_neg hD_fund (e.symm ⟨x₁, hx₁⟩) _) =
      clKAct37 hD_neg hD_fund (e.symm ⟨x₂, hx₂⟩) _
    rw [← clKAct37_mul]; congr 1; simp [A]
  obtain ⟨𝔞, h𝔞_cls⟩ := ClassGroup.mk0_surjective A
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔞.2
  obtain ⟨j, g, hg, hL_𝔞, hφ'⟩ := idealProd37_rep hD_neg hD_fund x₁.1.1 x₁.1.2 x₁.2 𝔞.1 h𝔞_ne
  have hact_eq : (⟨(j, (conjB37 hg).toAlgHom.comp x₁.1.2), hφ'⟩ : X37 D) = x₂ := by
    rw [← hact, ← h𝔞_cls, clKAct37_mk0]
    exact (idealAct37_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne hg hL_𝔞 hφ').symm
  have hj_eq : j = x₂.1.1 := congrArg (fun x : X37 D ↦ x.1.1) hact_eq
  have hφ₂_eq : ∀ z : K, x₂.1.2 z = g * x₁.1.2 z * invB37 g := by
    intro z
    have h1 : (⟨(j, (conjB37 hg).toAlgHom.comp x₁.1.2), hφ'⟩ : X37 D).1.2 = x₂.1.2 :=
      congrArg (fun x : X37 D ↦ x.1.2) hact_eq
    rw [← h1]; rfl
  have hφ₂g : ∀ z : K, x₂.1.2 z * g = g * x₁.1.2 z := fun z ↦ by
    rw [hφ₂_eq z, mul_assoc (g * _), invB37_mul hg, mul_one]
  -- `c * g` commutes with `x₁.1.2 ⟨0, 1⟩`, hence `c * g = x₁.1.2 αK`!
  have hcg_comm : x₁.1.2 ⟨0, 1⟩ * (c * g) = (c * g) * x₁.1.2 ⟨0, 1⟩ := by
    rw [← mul_assoc, hc_comm, mul_assoc, hφ₂g ⟨0, 1⟩, ← mul_assoc]
  obtain ⟨αK, hαK⟩ := centralizer_K_in_B37 hD_neg x₁.1.2 hcg_comm.symm
  have hcg_in_𝔞 : ∀ w ∈ L37 x₁.1.1, w * x₁.1.2 αK ∈ idealProd37 x₁.1.2 (L37 x₁.1.1) 𝔞.1 := by
    intro w hw
    rw [hL_𝔞, hαK, ← mul_assoc, hj_eq]
    exact ⟨w * c, (mem_bimodN37_iff_L37_mul_le x₁.1.1 x₂.1.1 c).mp hc_bim w hw, rfl⟩
  have hα_O37 : x₁.1.2 αK ∈ O37 x₁.1.1 := by
    rw [← mul_mem_L37_iff x₁.1.1]
    intro w hw
    exact idealProd37_le x₁.1.2
      (fun γ u hu ↦ (mul_mem_L37_iff x₁.1.1 _).mpr (algHom_mem_O37 hD_neg hD_fund x₁.1.1 x₁.1.2 x₁.2 γ) u hu)
      𝔞.1 (hcg_in_𝔞 w hw)
  have hα_int : IsIntegral ℤ αK := by
    obtain ⟨f, hf_monic, hf_eval⟩ := isIntegral_O37 x₁.1.1 hα_O37
    refine ⟨f, hf_monic, ?_⟩
    apply RingHom.injective x₁.1.2.toRingHom
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : x₁.1.2.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ B37 :=
      RingHom.ext fun n ↦ by simp
    rw [hcomp]
    exact hf_eval
  let α : 𝓞 K := ⟨αK, hα_int⟩
  have hα_mem_𝔞 : α ∈ 𝔞.1 :=
    (mem_ideal_iff_L37_mul_le_idealProd37 hD_neg hD_fund x₁.2 h𝔞_ne α).mp hcg_in_𝔞
  obtain ⟨I, hI_eq⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem_𝔞))
  have hg_nrd : nrd g = nrdScaleN37 x₂.1.1 x₁.1.1 * (Ideal.absNorm 𝔞.1 : ℚ) := by
    have h1 := nrd_idealProd37_rep hD_neg hD_fund 𝔞.1 h𝔞_ne x₁.2 hg hL_𝔞
    rw [hj_eq] at h1
    have hne : (nrdL37 x₂.1.1 : ℚ) ≠ 0 := by generalize x₂.1.1 = k; fin_cases k <;> norm_num [nrdL37]
    dsimp only [nrdScaleN37]
    field_simp [hne]; linarith
  have hα_norm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm 𝔞.1 * n := by
    have h1 := absNorm_span_singleton_eq_norm_K hD_neg α
    have h2 : (α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2) = nrd (x₁.1.2 αK) := (nrd_algHom_B37 hD_neg x₁.1.2 αK).symm
    rw [h2, hαK, nrd_mul_B37, hc_nrd, hg_nrd] at h1
    have hsc : nrdScaleN37 x₁.1.1 x₂.1.1 * nrdScaleN37 x₂.1.1 x₁.1.1 = 1 := nrdScaleN37_mul_symm x₁.1.1 x₂.1.1
    have hq : (Ideal.absNorm (Ideal.span {α}) : ℚ) = ((Ideal.absNorm 𝔞.1 * n : ℕ) : ℚ) := by
      rw [h1, Nat.cast_mul]; linear_combination (Ideal.absNorm 𝔞.1 : ℚ) * (n : ℚ) * hsc
    exact_mod_cast hq
  have hI_norm : Ideal.absNorm I = n := by
    have h1 := congrArg Ideal.absNorm hI_eq
    rw [map_mul, hα_norm] at h1
    have h𝔞_pos : 0 < Ideal.absNorm 𝔞.1 :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔞_ne)
    exact mul_left_cancel₀ h𝔞_pos.ne' h1.symm
  have hI_ne : I ≠ ⊥ := by intro hb; rw [hb, Ideal.absNorm_bot] at hI_norm; omega
  have h𝔭_ne : 𝔭.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔭.2
  have h𝔭_dvd_of_norm : ∀ (L : Ideal (𝓞 K)), L ≠ ⊥ → p ∣ Ideal.absNorm L → 𝔭.1 ∣ L := by
    intro L hL_ne hpL
    have hprod : (UniqueFactorizationMonoid.normalizedFactors L).prod = L := by
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hL_ne
      have hu1 : u = 1 := Subsingleton.elim u 1
      simpa [hu1] using hu
    have hnp : Ideal.absNorm L =
        ((UniqueFactorizationMonoid.normalizedFactors L).map Ideal.absNorm).prod := by
      conv_lhs => rw [← hprod, map_multiset_prod]
    rw [hnp] at hpL
    have hmult : ∀ M : Multiset (Ideal (𝓞 K)), p ∣ (M.map Ideal.absNorm).prod →
        ∃ 𝔮 ∈ M, p ∣ Ideal.absNorm 𝔮 := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp at hM; exact absurd hM hp.ne_one
      | @cons a M ihM =>
        rw [Multiset.map_cons, Multiset.prod_cons] at hM
        rcases hp.dvd_mul.mp hM with ha | hM'
        · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
        · obtain ⟨𝔮, h𝔮, hpq⟩ := ihM hM'; exact ⟨𝔮, Multiset.mem_cons_of_mem h𝔮, hpq⟩
    obtain ⟨𝔮, h𝔮_mem, hpq⟩ := hmult _ hpL
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem)
    have h𝔮_ne : 𝔮 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem).ne_zero
    have hp_mem_𝔮 : (p : 𝓞 K) ∈ 𝔮 := by
      have : Fact p.Prime := ⟨hp⟩
      have hcard : p ∣ Nat.card (𝓞 K ⧸ 𝔮) := by rw [← Ideal.absNorm_eq_natCard]; exact hpq
      have h𝔮_pos : Ideal.absNorm 𝔮 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne
      have : Finite (𝓞 K ⧸ 𝔮) := Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact h𝔮_pos)
      have := Fintype.ofFinite (𝓞 K ⧸ 𝔮)
      rw [Nat.card_eq_fintype_card] at hcard
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := 𝓞 K ⧸ 𝔮) p hcard
      have hx0 : x ≠ 0 := by intro h0; subst h0; simp only [addOrderOf_zero] at hx; exact hp.ne_one hx.symm
      have hpx : (p : 𝓞 K ⧸ 𝔮) * x = 0 := by
        rw [show (p : 𝓞 K ⧸ 𝔮) * x = p • x by rw [nsmul_eq_mul],
          ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
      have : IsDomain (𝓞 K ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
      rcases mul_eq_zero.mp hpx with hp0 | hx0'
      · exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact hp0)
      · exact absurd hx0' hx0
    have hle : 𝔭.1 * 𝔭.1 ≤ 𝔮 := by rw [h𝔭_sq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_𝔮)
    have h𝔭_le : 𝔭.1 ≤ 𝔮 := by rcases h𝔮_prime.mul_le.mp hle with h | h <;> exact h
    have h𝔭_eq : 𝔭.1 = 𝔮 := (h𝔭_prime.isMaximal h𝔭_ne).eq_of_le h𝔮_prime.ne_top h𝔭_le
    rw [h𝔭_eq]
    exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮_mem
  have hβ_mem_bim : ∀ β ∈ 𝔞.1, x₁.1.2 β.1 * invB37 g ∈ bimodN37 x₁.1.1 x₂.1.1 := by
    intro β hβ
    rw [mem_bimodN37_iff_L37_mul_le]
    intro w hw
    have h1 : w * x₁.1.2 β.1 ∈ (L37 x₂.1.1).map (AddMonoidHom.mulRight g) := by
      rw [← hj_eq, ← hL_𝔞]
      exact AddSubgroup.subset_closure ⟨w, hw, β, hβ, rfl⟩
    obtain ⟨u, hu, hug⟩ := h1
    change u * g = w * x₁.1.2 β.1 at hug
    rw [← mul_assoc, ← hug, mul_assoc, mul_invB37 hg, mul_one]; exact hu
  have hspan_p_mul : ∀ x ∈ Ideal.span {(p : 𝓞 K)} * 𝔞.1, ∃ β ∈ 𝔞.1, x = (p : 𝓞 K) * β := by
    intro x hx
    have hsub : Ideal.span {(p : 𝓞 K)} * 𝔞.1 ≤ Submodule.map (LinearMap.mulLeft (𝓞 K) (p : 𝓞 K)) 𝔞.1 := by
      rw [Ideal.mul_le]; intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨r * b, 𝔞.1.mul_mem_left r hb, by change (p : 𝓞 K) * (r * b) = (p : 𝓞 K) * r * b; ring⟩
    obtain ⟨β, hβ, hβ_eq⟩ := hsub hx
    exact ⟨β, hβ, hβ_eq.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hpn πK hπK
    obtain ⟨I', hI'⟩ := h𝔭_dvd_of_norm I hI_ne (hI_norm ▸ hpn)
    have hmem : πK * α ∈ Ideal.span {(p : 𝓞 K)} * 𝔞.1 := by
      have hle : Ideal.span {πK * α} ≤ Ideal.span {(p : 𝓞 K)} * 𝔞.1 := by
        rw [← Ideal.span_singleton_mul_span_singleton, hI_eq, hI', ← h𝔭_sq]
        calc Ideal.span {πK} * (𝔞.1 * (𝔭.1 * I'))
            = (Ideal.span {πK} * 𝔭.1) * 𝔞.1 * I' := by ring
          _ ≤ (𝔭.1 * 𝔭.1) * 𝔞.1 * ⊤ :=
              Ideal.mul_mono (Ideal.mul_mono_left (Ideal.mul_mono_left
                (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπK)))) le_top
          _ = (𝔭.1 * 𝔭.1) * 𝔞.1 := Ideal.mul_top _
      exact hle (Ideal.subset_span rfl)
    obtain ⟨β, hβ_𝔞, hβ_eq⟩ := hspan_p_mul _ hmem
    refine ⟨x₁.1.2 β.1 * invB37 g, hβ_mem_bim β hβ_𝔞, ?_⟩
    have h1 : x₁.1.2 πK.1 * x₁.1.2 αK = x₁.1.2 ((p : 𝓞 K) : K) * x₁.1.2 β.1 := by
      have := congrArg (fun z : 𝓞 K ↦ x₁.1.2 (algebraMap (𝓞 K) K z)) hβ_eq
      rw [map_mul, map_mul, map_mul, map_mul] at this
      exact this
    rw [hαK] at h1
    have hp_map : x₁.1.2 ((p : 𝓞 K) : K) = ((p : ℚ) : B37) := by
      change x₁.1.2 (algebraMap ℚ _ (p : ℚ)) = ((p : ℚ) : B37)
      rw [AlgHom.commutes]; ext <;> simp
    rw [hp_map] at h1
    have h2 := congrArg (· * invB37 g) h1
    rw [mul_assoc, mul_assoc c, mul_invB37 hg, mul_one, mul_assoc] at h2
    rw [h2]; ext <;> simp
  · intro hpn w hw
    obtain ⟨I', hI'⟩ := h𝔭_dvd_of_norm I hI_ne (hI_norm ▸ hpn)
    have hα_in : α ∈ 𝔞.1 * 𝔭.1 := by
      have hle : Ideal.span {α} ≤ 𝔞.1 * 𝔭.1 := by
        rw [hI_eq, hI', ← mul_assoc]
        exact Ideal.mul_le_left
      exact hle (Ideal.subset_span rfl)
    have hwc_g : w * c * g ∈ idealProd37 x₁.1.2 (L37 x₁.1.1) (𝔞.1 * 𝔭.1) := by
      rw [mul_assoc, ← hαK]
      exact AddSubgroup.subset_closure ⟨w, hw, α, hα_in, rfl⟩
    rw [← idealProd37_mul_ideal, hL_𝔞, hj_eq] at hwc_g
    have hmap : idealProd37 x₁.1.2 ((L37 x₂.1.1).map (AddMonoidHom.mulRight g)) 𝔭.1 =
        (idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭.1).map (AddMonoidHom.mulRight g) := by
      refine le_antisymm ?_ ?_
      · rw [idealProd37, AddSubgroup.closure_le]
        rintro _ ⟨_, ⟨u, hu, rfl⟩, γ, hγ, rfl⟩
        refine ⟨u * x₂.1.2 γ.1, AddSubgroup.subset_closure ⟨u, hu, γ, hγ, rfl⟩, ?_⟩
        change u * x₂.1.2 γ.1 * g = u * g * x₁.1.2 γ.1
        rw [mul_assoc, hφ₂g γ.1, ← mul_assoc]
      · rintro _ ⟨y, hy, rfl⟩
        induction hy using AddSubgroup.closure_induction with
        | mem _ h =>
          rcases h with ⟨u, hu, γ, hγ, rfl⟩
          refine AddSubgroup.subset_closure ⟨u * g, ⟨u, hu, rfl⟩, γ, hγ, ?_⟩
          change u * x₂.1.2 γ.1 * g = u * g * x₁.1.2 γ.1
          rw [mul_assoc, hφ₂g γ.1, ← mul_assoc]
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
        | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
    rw [hmap] at hwc_g
    obtain ⟨y, hy, hyg⟩ := hwc_g
    have hwc_eq : w * c = y := by
      have h1 := congrArg (· * invB37 g) hyg
      change y * g * invB37 g = w * c * g * invB37 g at h1
      rw [mul_assoc, mul_invB37 hg, mul_one, mul_assoc, mul_invB37 hg, mul_one] at h1
      exact h1.symm
    rw [hwc_eq]; exact hy
  · intro hp2n
    obtain ⟨I', hI'⟩ := h𝔭_dvd_of_norm I hI_ne (hI_norm ▸ dvd_trans (dvd_mul_right p p) hp2n)
    have hI'_ne : I' ≠ ⊥ := fun hb ↦ hI_ne (by rw [hI', hb, Ideal.mul_bot])
    have hI'_norm : p ∣ Ideal.absNorm I' := by
      have hm := congrArg Ideal.absNorm hI'
      rw [map_mul, hI_norm, h𝔭_norm] at hm
      obtain ⟨k, hk⟩ := hp2n
      rw [hk, mul_assoc] at hm
      exact ⟨k, mul_left_cancel₀ hp.ne_zero hm.symm⟩
    obtain ⟨I'', hI''⟩ := h𝔭_dvd_of_norm I' hI'_ne hI'_norm
    have hmem : α ∈ Ideal.span {(p : 𝓞 K)} * 𝔞.1 := by
      have hle : Ideal.span {α} ≤ Ideal.span {(p : 𝓞 K)} * 𝔞.1 := by
        rw [hI_eq, hI', hI'', ← h𝔭_sq]
        calc 𝔞.1 * (𝔭.1 * (𝔭.1 * I''))
            = (𝔭.1 * 𝔭.1) * 𝔞.1 * I'' := by ring
          _ ≤ (𝔭.1 * 𝔭.1) * 𝔞.1 * ⊤ := Ideal.mul_mono_right le_top
          _ = (𝔭.1 * 𝔭.1) * 𝔞.1 := Ideal.mul_top _
      exact hle (Ideal.subset_span rfl)
    obtain ⟨β, hβ_𝔞, hβ_eq⟩ := hspan_p_mul _ hmem
    refine ⟨x₁.1.2 β.1 * invB37 g, hβ_mem_bim β hβ_𝔞, ?_⟩
    have h1 : x₁.1.2 αK = x₁.1.2 ((p : 𝓞 K) : K) * x₁.1.2 β.1 := by
      have := congrArg (fun z : 𝓞 K ↦ x₁.1.2 (algebraMap (𝓞 K) K z)) hβ_eq
      rw [map_mul, map_mul] at this
      exact this
    rw [hαK] at h1
    have hp_map : x₁.1.2 ((p : 𝓞 K) : K) = ((p : ℚ) : B37) := by
      change x₁.1.2 (algebraMap ℚ _ (p : ℚ)) = ((p : ℚ) : B37)
      rw [AlgHom.commutes]; ext <;> simp
    rw [hp_map] at h1
    have h2 := congrArg (· * invB37 g) h1
    rw [mul_assoc c, mul_invB37 hg, mul_one, mul_assoc] at h2
    rw [h2]; ext <;> simp

/-! #### Local gluing when `p ∣ n₁` (all primes, odd and `p = 2`) -/

set_option maxHeartbeats 1000000 in
private lemma interior_gluing_p_dvd_n1_37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    {x₁ x₂ : X37 D} (hx₁ : x₁ ∈ X37Pos hD_neg hD_fund hχ37) (hx₂ : x₂ ∈ X37Pos hD_neg hD_fund hχ37)
    {c₁ c₂ : B37} (hc₁_bim : c₁ ∈ bimodN37 x₁.1.1 x₂.1.1) (hc₂_bim : c₂ ∈ bimodN37 x₁.1.1 (w37 x₂.1.1))
    (hc₁_comm : x₁.1.2 ⟨0, 1⟩ * c₁ = c₁ * x₂.1.2 ⟨0, 1⟩)
    (hc₂_anti : x₁.1.2 ⟨0, 1⟩ * (c₂ * j37) = -(c₂ * j37) * x₂.1.2 ⟨0, 1⟩)
    {m n₁ n₂ : ℕ} (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂)
    (hc₁_nrd : nrd c₁ = nrdScaleN37 x₁.1.1 x₂.1.1 * (n₁ : ℚ))
    (hc₂_nrd : nrd c₂ = nrdScaleN37 x₁.1.1 (w37 x₂.1.1) * (n₂ : ℚ))
    (hsum : n₁ + 37 * n₂ = m * D.natAbs)
    (hp_dvd : GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁) :
    ∃ z ∈ bimodN37 x₁.1.1 x₂.1.1, x₁.1.2 ⟨0, 1⟩ * (c₁ + c₂ * j37) = (P.natAbs : ℤ) • z := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  obtain ⟨hp, ⟨kP, hkP1, hkP_eq⟩, hP_dvd_D, hp_dvd_D, _, hp_ne37⟩ :=
    primeDiscrsOf_props 37 hD_neg hD_fund hχ37 hP
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  have hp_dvd_n₂ : p ∣ n₂ := by
    have h1 : p ∣ 37 * n₂ := by
      have hmn : p ∣ m * D.natAbs := dvd_mul_of_dvd_right hp_dvd_D m
      rw [← hsum] at hmn
      exact (Nat.dvd_add_right hp_dvd).mp hmn
    have hcop37 : Nat.Coprime p 37 := (Nat.coprime_primes hp (by decide : Nat.Prime 37)).mpr hp_ne37
    exact hcop37.dvd_of_dvd_mul_left h1
  obtain ⟨𝔭, _, h𝔭_prime, h𝔭_norm, h𝔭_sq, _, _, _⟩ := ramifiedPrimeOfDvd hD_neg hD_fund hP
  set x₂W : X37 D := tau37 D (conjX37 D x₂)
  have hx₂W : x₂W ∈ X37Pos hD_neg hD_fund hχ37 := tau37_conjX37_mem_X37Pos hD_neg hD_fund hχ37 hx₂
  have hc₂_comm : x₁.1.2 ⟨0, 1⟩ * c₂ = c₂ * x₂W.1.2 ⟨0, 1⟩ := by
    change x₁.1.2 ⟨0, 1⟩ * c₂ = c₂ * j37Conj (x₂.1.2 (conjK D ⟨0, 1⟩))
    have hneg : conjK D (⟨0, 1⟩ : K) = -⟨0, 1⟩ := by ext <;> simp [conjK]
    rw [hneg, map_neg, j37Conj_neg, j37Conj_eq]
    have h1 := congrArg (· * invB37 j37) hc₂_anti
    rw [mul_assoc (x₁.1.2 ⟨0, 1⟩), mul_assoc c₂, mul_invB37 j37_ne_zero, mul_one] at h1
    rw [h1]; simp only [neg_mul, mul_neg, mul_assoc]
  have hp1 := intertwiner_ramified_props hD_neg hD_fund hχ37 hP 𝔭 h𝔭_prime h𝔭_norm h𝔭_sq hx₁ hx₂
    hc₁_bim hc₁_comm hn₁_pos hc₁_nrd
  have hp2 := intertwiner_ramified_props hD_neg hD_fund hχ37 hP 𝔭 h𝔭_prime h𝔭_norm h𝔭_sq hx₁ hx₂W
    hc₂_bim hc₂_comm hn₂_pos hc₂_nrd
  by_cases hp_odd : p ≠ 2
  · -- Odd prime `p`: `P.natAbs = p`, `δK ∈ 𝔭.1`, so `δ₁ * c₁` and `δ₁ * (c₂ * j37)` are EACH in `p • bimod`!
    have hP_abs : P.natAbs = p := by
      rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd with hev | ⟨q, hq, _, rfl⟩
      · exfalso
        have h2P : 2 ∣ P.natAbs := by
          rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl <;> decide
        rw [hkP_eq] at h2P
        exact hp_odd ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2P) |>.resolve_left (by decide) |>.symm)
      · have hqabs : (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs = q :=
          TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
        rw [hqabs] at hkP_eq ⊢
        have hdvd : p ∣ q := hkP_eq ▸ dvd_pow_self p (by omega)
        exact ((Nat.dvd_prime hq).mp hdvd |>.resolve_left hp.ne_one).symm
    have hδ_int : IsIntegral ℤ (⟨0, 1⟩ : K) := by
      rw [mem_O_K_iff_exists_int hD_neg hD_fund]
      refine ⟨-D, 2, ?_⟩
      ext <;> simp [omegaD, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
    let δK : 𝓞 K := ⟨⟨0, 1⟩, hδ_int⟩
    have hδ_mem : δK ∈ 𝔭.1 := by
      have hsq : δK * δK = (D : 𝓞 K) := by
        apply Subtype.ext; change (⟨0, 1⟩ : K) * ⟨0, 1⟩ = (D : K)
        dsimp only [K]; ext <;> simp [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
      have hp_mem : (p : 𝓞 K) ∈ 𝔭.1 := by
        have : Ideal.span {(p : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq]; exact Ideal.mul_le_left
        exact this (Ideal.subset_span rfl)
      have hDz : (p : ℤ) ∣ D := Int.natCast_dvd.mpr hp_dvd_D
      obtain ⟨k, hk⟩ := hDz
      have hsq_mem : δK * δK ∈ 𝔭.1 := by
        rw [hsq]
        have : (D : 𝓞 K) = (p : 𝓞 K) * (k : 𝓞 K) := by exact_mod_cast hk
        rw [this]; exact 𝔭.1.mul_mem_right _ hp_mem
      rcases h𝔭_prime.mem_or_mem hsq_mem with h | h <;> exact h
    obtain ⟨z₁, hz₁, hz₁_eq⟩ := hp1.1 hp_dvd δK hδ_mem
    obtain ⟨z₂, hz₂, hz₂_eq⟩ := hp2.1 hp_dvd_n₂ δK hδ_mem
    refine ⟨z₁ + z₂ * j37, (bimodN37 x₁.1.1 x₂.1.1).add_mem hz₁ (by
      have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hz₂; rwa [w37_invol] at this), ?_⟩
    rw [hP_abs, mul_add, ← mul_assoc, hz₁_eq, hz₂_eq, Algebra.smul_mul_assoc, smul_add]
  · -- Even prime `p = 2`: `P ∈ {-4, 8, -8}`, `4 ∣ D`, `δ₁ = 2 * ω₁`!
    push Not at hp_odd
    have hP_cases : P = -4 ∨ P = 8 ∨ P = -8 := by
      rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd with hev | ⟨q, _, hqodd, rfl⟩
      · exact TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev
      · exfalso
        rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs] at hkP_eq
        have h2q : 2 ∣ q := by
          have hkP' : 2 ^ kP = q := by rw [← hp_odd]; exact hkP_eq.symm
          rw [← hkP']; exact dvd_pow_self 2 (by omega)
        obtain ⟨r, hr⟩ := hqodd; obtain ⟨s, hs⟩ := h2q; omega
    have hD_even : 4 ∣ D := by
      rcases hP_cases with rfl | rfl | rfl
      · exact dvd_trans (by decide : (4 : ℤ) ∣ -4) hP_dvd_D
      · exact dvd_trans (by decide : (4 : ℤ) ∣ 8) hP_dvd_D
      · exact dvd_trans (by decide : (4 : ℤ) ∣ -8) hP_dvd_D
    obtain ⟨d₀, hd₀⟩ := hD_even
    have hω_int : IsIntegral ℤ (⟨0, (1 / 2 : ℚ)⟩ : K) := by
      rw [mem_O_K_iff_exists_int hD_neg hD_fund]
      refine ⟨-2 * d₀, 1, ?_⟩
      change (⟨0, (1 / 2 : ℚ)⟩ : K) = ⟨((-2 * d₀ : ℤ) : ℚ), 0⟩ + ⟨(1 : ℚ), 0⟩ * omegaD D
      ext <;> simp only [omegaD, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, hd₀] <;> push_cast <;> ring
    let ωK : 𝓞 K := ⟨⟨0, (1 / 2 : ℚ)⟩, hω_int⟩
    have hδ_eq_2ω : ∀ φ : K →ₐ[ℚ] B37, φ ⟨0, 1⟩ = (2 : ℤ) • φ ωK.1 := fun φ ↦ by
      have h1 : (⟨0, 1⟩ : K) = (2 : ℚ) • ωK.1 := by
        change (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = (2 : ℚ) • ⟨0, (1 / 2 : ℚ)⟩
        ext <;> simp
      rw [h1, map_smul]; norm_cast
    have hω_sq : ∀ φ : K →ₐ[ℚ] B37, φ ωK.1 * φ ωK.1 = (d₀ : ℤ) • (1 : B37) := fun φ ↦ by
      have h1 : ωK.1 * ωK.1 = ((d₀ : ℚ) : K) := by
        change ({ re := 0, im := (1 / 2 : ℚ) } * { re := 0, im := (1 / 2 : ℚ) } : QuadraticAlgebra ℚ (D : ℚ) 0) =
          ((d₀ : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0)
        ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ratCast]; rw [hd₀]; push_cast; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_ratCast]; ring
      rw [← map_mul, h1]
      have h2 : φ ((d₀ : ℚ) : K) = ((d₀ : ℚ) : B37) := by
        change φ (algebraMap ℚ _ (d₀ : ℚ)) = ((d₀ : ℚ) : B37); rw [AlgHom.commutes]; ext <;> simp
      rw [h2]; rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp
    have hω_re : ∀ φ : K →ₐ[ℚ] B37, (φ ωK.1).re = 0 := fun φ ↦ by
      have h1 := hδ_eq_2ω φ
      have hδ_re : (φ ⟨0, 1⟩).re = 0 := by
        have hsq := phi_delta_sq φ
        have hre := congrArg QuaternionAlgebra.re hsq
        have hi := congrArg QuaternionAlgebra.imI hsq
        have hj := congrArg QuaternionAlgebra.imJ hsq
        have hk := congrArg QuaternionAlgebra.imK hsq
        simp at hre hi hj hk
        by_contra hne
        have h1' : (φ ⟨0, 1⟩).imI = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hne
        have h2' : (φ ⟨0, 1⟩).imJ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hne
        have h3' : (φ ⟨0, 1⟩).imK = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hne
        rw [h1', h2', h3'] at hre
        have : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
        nlinarith [sq_nonneg (φ ⟨0, 1⟩).re]
      have := congrArg QuaternionAlgebra.re h1
      rw [hδ_re, ← Int.cast_smul_eq_zsmul ℚ] at this; simp at this; linarith
    have hω_nrd : ∀ φ : K →ₐ[ℚ] B37, nrd (φ ωK.1) = ((-d₀ : ℤ) : ℚ) := fun φ ↦ by
      rw [nrd_algHom_B37 hD_neg φ ωK.1]; simp [ωK, hd₀]; ring
    have h2_dvd_n1 : 2 ∣ n₁ := hp_odd ▸ hp_dvd
    have h2_dvd_n2 : 2 ∣ n₂ := hp_odd ▸ hp_dvd_n₂
    have h𝔭_norm2 : Ideal.absNorm 𝔭.1 = 2 := h𝔭_norm.trans hp_odd
    have h𝔭_sq2 : 𝔭.1 * 𝔭.1 = Ideal.span {(2 : 𝓞 K)} := by
      rw [h𝔭_sq]; congr 1; simp [p, hp_odd]
    rcases hP_cases with hP4 | hP8
    · -- Case `P = -4`: `P.natAbs = 4`, `d₀` is odd (`d₀ % 4 = 3`), need `x₁.1.2 ωK.1 * (c₁ + c₂ * j37) ∈ 2 • bimod`!
      have hP_abs : P.natAbs = 4 := by rw [hP4]; decide
      rw [hP_abs]
      suffices h2 : ∃ z ∈ bimodN37 x₁.1.1 x₂.1.1, c₁ + c₂ * j37 = (2 : ℤ) • z by
        obtain ⟨z, hz, hz_eq⟩ := h2
        refine ⟨x₁.1.2 ωK.1 * z, O37_mul_bimodN37 _ _ (algHom_mem_O37 hD_neg hD_fund _ _ x₁.2 ωK) hz, ?_⟩
        rw [hδ_eq_2ω x₁.1.2, hz_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
      by_cases h4n1 : 4 ∣ n₁
      · have h4n2 : 4 ∣ n₂ := by
          have h1 : 4 ∣ 37 * n₂ := by
            have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (by rw [hd₀]; exact dvd_mul_right 4 d₀)
            have hmn : 4 ∣ m * D.natAbs := dvd_mul_of_dvd_right h4D m
            rw [← hsum] at hmn; exact (Nat.dvd_add_right h4n1).mp hmn
          exact (by decide : Nat.Coprime 4 37).dvd_of_dvd_mul_left h1
        obtain ⟨z₁, hz₁, hz₁_eq⟩ := hp1.2.2 (show p * p ∣ n₁ by rw [hp_odd]; exact h4n1)
        obtain ⟨z₂, hz₂, hz₂_eq⟩ := hp2.2.2 (show p * p ∣ n₂ by rw [hp_odd]; exact h4n2)
        refine ⟨z₁ + z₂ * j37, (bimodN37 x₁.1.1 x₂.1.1).add_mem hz₁ (by
          have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hz₂; rwa [w37_invol] at this), ?_⟩
        rw [hz₁_eq, hz₂_eq]; change ((p : ℤ) • z₁) + ((p : ℤ) • z₂) * j37 = (2 : ℤ) • (z₁ + z₂ * j37)
        rw [hp_odd, Algebra.smul_mul_assoc, smul_add]; rfl
      · -- `n₁ ≡ 2 (mod 4)` and `n₂ ≡ 2 (mod 4)`! Factor out `z₂` for `𝔭` at `x₂`!
        have hd₀_odd : Odd (-d₀) := by
          rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
          · omega
          · have hdiv : D / 4 = d₀ := by omega
            rw [hdiv] at h4
            have h2ndvd : ¬ (2 : ℤ) ∣ d₀ := by
              intro h2d; obtain ⟨k, hk⟩ := h2d
              have h8D : (8 : ℤ) ∣ D := ⟨k, by omega⟩
              -- Wait: `P = -4` is in `primeDiscrsOf hD_fund`, so `D / (-4)` is odd!
              have hcop := GrossGenus.isCoprime_prod_sdiff hD_fund (Finset.singleton_subset_iff.mpr hP)
              rw [Finset.prod_singleton, hP4] at hcop
              have hprod : (-4 : ℤ) * (∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {-4}, Q) = D := by
                have h1 := Finset.prod_union (f := fun Q : ℤ ↦ Q) (Finset.disjoint_sdiff (s := {P}) (t := GrossGenus.primeDiscrsOf hD_fund))
                rw [Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hP),
                  GrossGenus.primeDiscrsOf_prod hD_fund, Finset.prod_singleton, hP4] at h1
                exact h1.symm
              have h2q : (2 : ℤ) ∣ ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {-4}, Q := ⟨-k, by linarith⟩
              have h21 : (2 : ℤ) ∣ 1 := (hcop.isUnit_of_dvd' (by decide : (2 : ℤ) ∣ -4) h2q).dvd
              omega
            rcases h4 with h | h <;> (have : d₀ % 2 ≠ 0 := fun h0 ↦ h2ndvd (Int.dvd_of_emod_eq_zero h0); exact ⟨(-d₀ - 1) / 2, by omega⟩)
        have h1ω_mem : (1 : 𝓞 K) + ωK ∈ 𝔭.1 := by
          have hsq : ((1 : 𝓞 K) + ωK) * ((1 : 𝓞 K) + ωK) ∈ 𝔭.1 := by
            have h1d0 : (2 : ℤ) ∣ 1 + d₀ := by obtain ⟨r, hr⟩ := hd₀_odd; exact ⟨-r, by omega⟩
            obtain ⟨k₁, hk₁⟩ := h1d0
            have heq : ((1 : 𝓞 K) + ωK) * ((1 : 𝓞 K) + ωK) = (2 : 𝓞 K) * ((k₁ : 𝓞 K) + ωK) := by
              apply Subtype.ext
              change ((1 + ({ re := 0, im := (1 / 2 : ℚ) } : QuadraticAlgebra ℚ (D : ℚ) 0)) *
                  (1 + { re := 0, im := (1 / 2 : ℚ) })) =
                (2 : QuadraticAlgebra ℚ (D : ℚ) 0) * ((k₁ : QuadraticAlgebra ℚ (D : ℚ) 0) + { re := 0, im := (1 / 2 : ℚ) })
              have hk₁q : (1 : ℚ) + (d₀ : ℚ) = 2 * (k₁ : ℚ) := by exact_mod_cast hk₁
              ext
              · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one,
                  QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_add,
                  QuadraticAlgebra.im_one, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_intCast]
                rw [hd₀]; push_cast; linarith
              · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one,
                  QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_add,
                  QuadraticAlgebra.im_one, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_intCast]
                ring
            rw [heq]
            have h2mem : (2 : 𝓞 K) ∈ 𝔭.1 := by
              have : Ideal.span {(2 : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq2]; exact Ideal.mul_le_left
              exact this (Ideal.subset_span rfl)
            exact 𝔭.1.mul_mem_right _ h2mem
          rcases h𝔭_prime.mem_or_mem hsq with h | h <;> exact h
        obtain ⟨z₂, hz₂_bim, hz₂_nrd, hz₂_comm, hz₂_t, hz₂_div, _⟩ :=
          ramified_rep_37 hD_neg hD_fund Nat.prime_two 𝔭 h𝔭_norm2 h𝔭_sq2 x₂
        set x₂' : X37 D := clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭) x₂
        obtain ⟨u₁, hu₁_bim, hu₁_eq⟩ := hz₂_div x₁.1.1 c₁ (hp1.2.1 hp_dvd)
        -- Also `c₂ * j37 * z₂ = (c₂ * j37Conj z₂) * j37`: show `c₂ * j37Conj z₂ ∈ 2 • bimod`!
        have hc₂_z₂ : ∃ u₂ ∈ bimodN37 x₁.1.1 (w37 x₂'.1.1), c₂ * j37Conj z₂ = (2 : ℤ) • u₂ := by
          have hj_mem : ∀ w ∈ L37 x₁.1.1, w * c₂ ∈ idealProd37 x₂W.1.2 (L37 x₂W.1.1) 𝔭.1 := hp2.2.1 hp_dvd_n₂
          -- `j37Conj z₂` satisfies `L37 x₂W * φ₂W(𝔭) = ...` — even simpler: `z₂` maps `L37 x₂' * adj z₂ = L37 x₂ * φ₂(𝔭)`!
          -- Better: apply `ramified_rep_37` directly? We only need `u₂ * j37 = (1/2) • (c₂ * j37 * z₂) ∈ bimodN37 x₁.1.1 x₂'.1.1`!
          -- Check: `∀ w ∈ L37 x₁.1.1, w * (c₂ * j37) ∈ idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭.1`!
          have hcj_in : ∀ w ∈ L37 x₁.1.1, w * (c₂ * j37) ∈ idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭.1 := by
            intro w hw
            have h1 := hj_mem w hw
            -- `w * c₂ ∈ idealProd37 x₂W.1.2 (L37 (w37 x₂.1.1)) 𝔭.1` ⇒ multiply on right by `j37`!
            have hconj_𝔭 : conjIdeal 𝔭.1 = 𝔭.1 := by
              have h := (ramifiedPrimeOfDvd hD_neg hD_fund hP).choose_spec
              -- Wait: `𝔭` is the UNIQUE prime above `2`, so `conjIdeal 𝔭.1 = 𝔭.1`!
              have hle : 𝔭.1 * 𝔭.1 ≤ conjIdeal 𝔭.1 := by
                rw [h𝔭_sq2]
                have : Ideal.span {(2 : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq2]; exact Ideal.mul_le_left
                have h2c : conjIdeal (Ideal.span {(2 : 𝓞 K)}) ≤ conjIdeal 𝔭.1 := Ideal.map_mono this
                have h2eq : conjIdeal (Ideal.span {(2 : 𝓞 K)}) = Ideal.span {(2 : 𝓞 K)} := by
                  simpa using conjIdeal_span_int (D := D) 2
                rwa [h2eq] at h2c
              have hcp : (conjIdeal 𝔭.1).IsPrime := Ideal.map_isPrime_of_equiv conjOK
              have hle' : 𝔭.1 ≤ conjIdeal 𝔭.1 := by rcases hcp.mul_le.mp hle with h | h <;> exact h
              exact ((h𝔭_prime.isMaximal (nonZeroDivisors.ne_zero 𝔭.2)).eq_of_le hcp.ne_top hle').symm
            have hgen : ∀ y ∈ idealProd37 x₂W.1.2 (L37 x₂W.1.1) 𝔭.1,
                y * j37 ∈ idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭.1 := by
              intro y hy
              induction hy using AddSubgroup.closure_induction with
              | mem _ h =>
                rcases h with ⟨u, hu, γ, hγ, rfl⟩
                have hu' : u * j37 ∈ L37 x₂.1.1 := by
                  have h0 : ∀ i : Fin 3, ∀ v : B37, v ∈ L37 i → v ∈ bimodN37 0 i := fun i v hv ↦ by
                    rw [mem_bimodN37_iff]; fin_cases i <;> simpa [scaleL37, bimod37, L37] using hv
                  have h2 := bimodN37_mul_j37 0 (w37 x₂.1.1) (h0 (w37 x₂.1.1) u hu)
                  rw [w37_invol] at h2
                  have hL : ∀ i : Fin 3, ∀ v : B37, v ∈ bimodN37 0 i → v ∈ L37 i := fun i v hv ↦ by
                    rw [mem_bimodN37_iff] at hv; fin_cases i <;> simpa [scaleL37, bimod37, L37] using hv
                  exact hL x₂.1.1 _ h2
                have hγ' : conjOK γ ∈ 𝔭.1 := by
                  rw [← hconj_𝔭, mem_conjIdeal_iff, conjOK_invol]; exact hγ
                refine AddSubgroup.subset_closure ⟨u * j37, hu', conjOK γ, hγ', ?_⟩
                change u * j37Conj (x₂.1.2 (conjK D γ.1)) * j37 = u * j37 * x₂.1.2 (conjK D γ.1)
                rw [mul_assoc u, mul_assoc u, j37Conj_eq, mul_assoc (j37 * _), invB37_mul j37_ne_zero, mul_one]
              | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
              | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
              | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
            rw [← mul_assoc]; exact hgen (w * c₂) h1
          obtain ⟨v₂, hv₂_bim, hv₂_eq⟩ := hz₂_div x₁.1.1 (c₂ * j37) hcj_in
          have hv₂_eq' : c₂ * j37 * z₂ = (2 : ℤ) • v₂ := by simpa using hv₂_eq
          refine ⟨v₂ * invB37 j37, ?_, ?_⟩
          · -- `v₂ * invB37 j37 = (1/2) • (c₂ * j37Conj z₂)`: show `v₂ * invB37 j37 ∈ bimodN37 x₁.1.1 (w37 x₂'.1.1)`!
            have h2v : (2 : ℤ) • (v₂ * invB37 j37) = c₂ * j37Conj z₂ := by
              rw [← Algebra.smul_mul_assoc, ← hv₂_eq', mul_assoc c₂ j37 z₂, mul_assoc c₂, ← j37Conj_eq]
            have h37v : (37 : ℤ) • (v₂ * invB37 j37) ∈ bimodN37 x₁.1.1 (w37 x₂'.1.1) := by
              have heq : (37 : ℤ) • (v₂ * invB37 j37) = -v₂ * j37 := by
                rw [neg_mul, ← Int.cast_smul_eq_zsmul ℚ, ← Algebra.mul_smul_comm]
                have : ((37 : ℤ) : ℚ) • invB37 j37 = -j37 := by
                  rw [invB37, QuadFieldConj.invQuat, nrd_j37]; ext <;> simp [j37, smul_eq_mul]
                rw [this, mul_neg]
              rw [heq, neg_mul]
              exact (bimodN37 x₁.1.1 (w37 x₂'.1.1)).neg_mem (bimodN37_mul_j37 x₁.1.1 x₂'.1.1 hv₂_bim)
            have h2v_mem : (2 : ℤ) • (v₂ * invB37 j37) ∈ bimodN37 x₁.1.1 (w37 x₂'.1.1) := by
              rw [h2v]
              exact bimodN37_mul_bimodN37_le x₁.1.1 (w37 x₂.1.1) (w37 x₂'.1.1) hc₂_bim
                (j37Conj_mem_bimodN37 x₂.1.1 x₂'.1.1 hz₂_bim)
            have hlin : v₂ * invB37 j37 = (19 : ℤ) • ((2 : ℤ) • (v₂ * invB37 j37)) + (-1 : ℤ) • ((37 : ℤ) • (v₂ * invB37 j37)) := by
              rw [smul_smul, smul_smul, ← add_smul]; norm_num
            rw [hlin]
            exact (bimodN37 x₁.1.1 (w37 x₂'.1.1)).add_mem
              ((bimodN37 x₁.1.1 (w37 x₂'.1.1)).zsmul_mem h2v_mem 19)
              ((bimodN37 x₁.1.1 (w37 x₂'.1.1)).zsmul_mem h37v (-1))
          · rw [← Algebra.smul_mul_assoc, ← hv₂_eq', mul_assoc c₂ j37 z₂, mul_assoc c₂, ← j37Conj_eq]
        obtain ⟨u₂, hu₂_bim, hu₂_eq⟩ := hc₂_z₂
        have hu₂j_eq : (c₂ * j37) * z₂ = (2 : ℤ) • (u₂ * j37) := by
          rw [← Algebra.smul_mul_assoc, ← hu₂_eq, j37Conj_eq]
          simp only [mul_assoc, invB37_mul j37_ne_zero, mul_one]
        have hu₁_nrd : nrd u₁ = nrdScaleN37 x₁.1.1 x₂'.1.1 * ((n₁ / 2 : ℕ) : ℚ) := by
          have h1 := congrArg nrd hu₁_eq
          rw [nrd_mul_B37, hc₁_nrd, hz₂_nrd, nrd_zsmul_B37] at h1
          have hsc := nrdScaleN37_mul_eq x₁.1.1 x₂.1.1 x₂'.1.1
          have hn1q : (n₁ : ℚ) = 2 * ((n₁ / 2 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' h2_dvd_n1).symm
          rw [hn1q] at h1; norm_num at h1
          linarith [show nrdScaleN37 x₁.1.1 x₂.1.1 * (2 * ((n₁ / 2 : ℕ) : ℚ)) *
            (nrdScaleN37 x₂.1.1 x₂'.1.1 * 2) = 4 * (nrdScaleN37 x₁.1.1 x₂'.1.1 * ((n₁ / 2 : ℕ) : ℚ)) by
              rw [← hsc]; ring]
        have hu₂_nrd : nrd u₂ = nrdScaleN37 x₁.1.1 (w37 x₂'.1.1) * ((n₂ / 2 : ℕ) : ℚ) := by
          have h1 := congrArg nrd hu₂_eq
          rw [nrd_mul_B37, hc₂_nrd, nrd_j37Conj, hz₂_nrd, nrd_zsmul_B37] at h1
          have hsc : nrdScaleN37 x₁.1.1 (w37 x₂.1.1) * nrdScaleN37 x₂.1.1 x₂'.1.1 = nrdScaleN37 x₁.1.1 (w37 x₂'.1.1) := by
            rw [nrdScaleN37_w37_right, nrdScaleN37_w37_right]; exact nrdScaleN37_mul_eq _ _ _
          have hn2q : (n₂ : ℚ) = 2 * ((n₂ / 2 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' h2_dvd_n2).symm
          rw [hn2q] at h1; norm_num at h1
          linarith [show nrdScaleN37 x₁.1.1 (w37 x₂.1.1) * (2 * ((n₂ / 2 : ℕ) : ℚ)) *
            (nrdScaleN37 x₂.1.1 x₂'.1.1 * 2) = 4 * (nrdScaleN37 x₁.1.1 (w37 x₂'.1.1) * ((n₂ / 2 : ℕ) : ℚ)) by
              rw [← hsc]; ring]
        have hn1_half_odd : Odd (n₁ / 2) := by
          rw [Nat.odd_iff]; obtain ⟨k, hk⟩ := h2_dvd_n1
          rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
          by_contra h0; exact h4n1 ⟨k / 2, by omega⟩
        have hn2_half_odd : Odd (n₂ / 2) := by
          have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (by rw [hd₀]; exact dvd_mul_right 4 d₀)
          obtain ⟨k1, hk1⟩ := h2_dvd_n1; obtain ⟨k2, hk2⟩ := h2_dvd_n2
          obtain ⟨kD, hkD⟩ := h4D
          rw [hk1, hk2, hkD] at hsum
          rw [hk2, Nat.mul_div_cancel_left k2 (by decide : 0 < 2)]
          rw [hk1, Nat.mul_div_cancel_left k1 (by decide : 0 < 2)] at hn1_half_odd
          obtain ⟨r, hr⟩ := hn1_half_odd
          have hsum2 : 2 * k1 + 37 * (2 * k2) = 4 * (m * kD) := by linarith
          exact ⟨(k2 - 1) / 2, by omega⟩
        -- Now `c₁ + c₂ * j37 = (u₁ + u₂ * j37) * adjN37 x₂.1.1 x₂'.1.1 z₂`!
        have hsum_fac : c₁ + c₂ * j37 = (u₁ + u₂ * j37) * adjN37 x₂.1.1 x₂'.1.1 z₂ := by
          have hz₂_self : z₂ * adjN37 x₂.1.1 x₂'.1.1 z₂ = (2 : ℤ) • (1 : B37) := by
            simpa using self_mul_adjN37_of_nrd hz₂_nrd
          have hu₁_eq' : c₁ * z₂ = (2 : ℤ) • u₁ := by simpa using hu₁_eq
          have h1 : (2 : ℤ) • (c₁ + c₂ * j37) = (2 : ℤ) • ((u₁ + u₂ * j37) * adjN37 x₂.1.1 x₂'.1.1 z₂) := by
            calc (2 : ℤ) • (c₁ + c₂ * j37)
                = (c₁ + c₂ * j37) * ((2 : ℤ) • (1 : B37)) := by rw [Algebra.mul_smul_comm, mul_one]
              _ = ((c₁ + c₂ * j37) * z₂) * adjN37 x₂.1.1 x₂'.1.1 z₂ := by
                    rw [← hz₂_self, mul_assoc]
              _ = ((2 : ℤ) • (u₁ + u₂ * j37)) * adjN37 x₂.1.1 x₂'.1.1 z₂ := by
                    rw [add_mul, hu₁_eq', hu₂j_eq, ← smul_add]
              _ = (2 : ℤ) • ((u₁ + u₂ * j37) * adjN37 x₂.1.1 x₂'.1.1 z₂) := Algebra.smul_mul_assoc _ _ _
          have h2 : (2 : ℚ) • (c₁ + c₂ * j37) = (2 : ℚ) • ((u₁ + u₂ * j37) * adjN37 x₂.1.1 x₂'.1.1 z₂) := by
            simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
          have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
        -- Compute `r := adjN37 x₁.1.1 x₂'.1.1 u₁ * (u₂ * j37) ∈ O37 x₂'.1.1`!
        set r : B37 := adjN37 x₁.1.1 x₂'.1.1 u₁ * (u₂ * j37)
        have hr_O37 : r ∈ O37 x₂'.1.1 := by
          rw [← bimodN37_self_eq_O37]
          exact bimodN37_mul_bimodN37_le x₂'.1.1 x₁.1.1 x₂'.1.1
            (adjN37_mem_bimodN37 x₁.1.1 x₂'.1.1 hu₁_bim)
            (by have := bimodN37_mul_j37 x₁.1.1 (w37 x₂'.1.1) hu₂_bim; rwa [w37_invol] at this)
        have hr_nrd : nrd r = ((37 * (n₁ / 2) * (n₂ / 2) : ℕ) : ℚ) := by
          rw [nrd_mul_B37, nrd_adjN37, hu₁_nrd, nrd_mul_B37, hu₂_nrd, nrd_j37, nrdScaleN37_w37_right]
          have hne := (nrdScaleN37_pos x₁.1.1 x₂'.1.1).ne'
          push_cast; field_simp [hne]
        have hu₁_comm : x₁.1.2 ωK.1 * u₁ = u₁ * x₂'.1.2 ωK.1 := by
          have hu₁_eq' : c₁ * z₂ = (2 : ℤ) • u₁ := by simpa using hu₁_eq
          have h1 : (2 : ℤ) • (x₁.1.2 ωK.1 * u₁) = (2 : ℤ) • (u₁ * x₂'.1.2 ωK.1) := by
            rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, ← hu₁_eq']
            have hc1ω : x₁.1.2 ωK.1 * c₁ = c₁ * x₂.1.2 ωK.1 := by
              have h := hc₁_comm; rw [hδ_eq_2ω x₁.1.2, hδ_eq_2ω x₂.1.2, Algebra.smul_mul_assoc,
                Algebra.mul_smul_comm] at h
              have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * c₁) = (2 : ℚ) • (c₁ * x₂.1.2 ωK.1) := by
                simpa [← Int.cast_smul_eq_zsmul ℚ] using h
              have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul] using h''
            rw [← mul_assoc, hc1ω, mul_assoc, hz₂_comm ωK.1, ← mul_assoc]
          have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * u₁) = (2 : ℚ) • (u₁ * x₂'.1.2 ωK.1) := by
            simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
          have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul] using h''
        have hu₂j_anti : x₁.1.2 ωK.1 * (u₂ * j37) = -(u₂ * j37) * x₂'.1.2 ωK.1 := by
          have h1 : (2 : ℤ) • (x₁.1.2 ωK.1 * (u₂ * j37)) = (2 : ℤ) • (-(u₂ * j37) * x₂'.1.2 ωK.1) := by
            rw [← Algebra.mul_smul_comm, neg_mul, smul_neg, ← Algebra.smul_mul_assoc (2 : ℤ) (u₂ * j37), ← hu₂j_eq]
            have hc2ω : x₁.1.2 ωK.1 * (c₂ * j37) = -(c₂ * j37) * x₂.1.2 ωK.1 := by
              have h := hc₂_anti; rw [hδ_eq_2ω x₁.1.2, hδ_eq_2ω x₂.1.2, Algebra.smul_mul_assoc,
                Algebra.mul_smul_comm] at h
              have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * (c₂ * j37)) = (2 : ℚ) • (-(c₂ * j37) * x₂.1.2 ωK.1) := by
                simpa [← Int.cast_smul_eq_zsmul ℚ] using h
              have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul] using h''
            rw [← mul_assoc, hc2ω, neg_mul, neg_mul, mul_assoc (c₂ * j37), hz₂_comm ωK.1, ← mul_assoc]
          have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * (u₂ * j37)) = (2 : ℚ) • (-(u₂ * j37) * x₂'.1.2 ωK.1) := by
            simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
          have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul] using h''
        have hωr_anti : x₂'.1.2 ωK.1 * r = -r * x₂'.1.2 ωK.1 := by
          have hadj_comm : adjN37 x₁.1.1 x₂'.1.1 u₁ * x₁.1.2 ωK.1 = x₂'.1.2 ωK.1 * adjN37 x₁.1.1 x₂'.1.1 u₁ := by
            have h1 := congrArg star hu₁_comm; simp only [star_mul] at h1
            have hs1 : star (x₁.1.2 ωK.1) = -x₁.1.2 ωK.1 := by ext <;> simp [hω_re x₁.1.2]
            have hs2 : star (x₂'.1.2 ωK.1) = -x₂'.1.2 ωK.1 := by ext <;> simp [hω_re x₂'.1.2]
            rw [hs1, hs2, mul_neg, neg_mul] at h1
            have h2 := neg_inj.mp h1
            dsimp only [adjN37]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h2]
          calc x₂'.1.2 ωK.1 * r = (x₂'.1.2 ωK.1 * adjN37 x₁.1.1 x₂'.1.1 u₁) * (u₂ * j37) := (mul_assoc _ _ _).symm
            _ = adjN37 x₁.1.1 x₂'.1.1 u₁ * (x₁.1.2 ωK.1 * (u₂ * j37)) := by rw [← hadj_comm, mul_assoc]
            _ = -r * x₂'.1.2 ωK.1 := by rw [hu₂j_anti]; simp only [r, mul_neg, neg_mul, mul_assoc]
        -- By `zmod2_mat_comm_sq_one`, EITHER `1 + r ∈ 2 • O37 x₂'.1.1` OR `x₂'.1.2 ωK.1 + r ∈ 2 • O37 x₂'.1.1`!
        let ωO : O37 x₂'.1.1 := ⟨x₂'.1.2 ωK.1, algHom_mem_O37 hD_neg hD_fund _ _ x₂'.2 ωK⟩
        let rO : O37 x₂'.1.1 := ⟨r, hr_O37⟩
        let f2 : O37 x₂'.1.1 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
          matMod2Hom.comp (matRep37 x₂'.1.1)
        have hW2 : f2 ωO * f2 ωO = 1 := by
          rw [← map_mul]
          have h1 : ωO * ωO = (d₀ : ℤ) • (1 : O37 x₂'.1.1) := Subtype.ext (hω_sq x₂'.1.2)
          rw [h1, map_zsmul, map_one]
          obtain ⟨q, hq⟩ := hd₀_odd
          have hd0m : (d₀ : ZMod 2) = 1 := by
            have : d₀ = 2 * (-q - 1) + 1 := by omega
            rw [this]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
          rw [← Int.cast_smul_eq_zsmul (ZMod 2), hd0m, one_smul]
        have hWne : f2 ωO ≠ 1 := by
          intro h1
          have h0 : f2 (ωO - 1) = 0 := by rw [map_sub, map_one, h1, sub_self]
          obtain ⟨b, hb⟩ := (matRep37_props x₂'.1.1 (ωO - 1)).2.1.mp h0
          have hnb : nrd (ωO - 1).1 = 4 * nrd b.1 := by rw [hb, nrd_zsmul_B37]; norm_num
          have hn1 : nrd (ωO - 1).1 = ((1 - d₀ : ℤ) : ℚ) := by
            have hsub : (ωO - 1).1 = x₂'.1.2 (ωK.1 - 1) := by rw [map_sub, map_one]; rfl
            rw [hsub, nrd_algHom_B37 hD_neg x₂'.1.2 (ωK.1 - 1)]
            change (({ re := 0, im := (1 / 2 : ℚ) } - 1 : QuadraticAlgebra ℚ (D : ℚ) 0).re) ^ 2 -
                (D : ℚ) * (({ re := 0, im := (1 / 2 : ℚ) } - 1 : QuadraticAlgebra ℚ (D : ℚ) 0).im) ^ 2 = ((1 - d₀ : ℤ) : ℚ)
            simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
            rw [hd₀]; push_cast; ring
          obtain ⟨kb, hkb⟩ := nrd_O37_int x₂'.1.1 b.2
          have hz : (1 - d₀ : ℤ) = 4 * kb := by
            have hq : ((1 - d₀ : ℤ) : ℚ) = ((4 * kb : ℤ) : ℚ) := by rw [← hn1, hnb, hkb]; push_cast; ring
            exact_mod_cast hq
          rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
          · omega
          · have hdiv : D / 4 = d₀ := by omega
            rw [hdiv] at h4; rcases h4 with h | h <;> omega
        have hcomm2 : f2 ωO * f2 rO = f2 rO * f2 ωO := by
          rw [← map_mul, ← map_mul]
          have h1 : ωO * rO = -(rO * ωO) := Subtype.ext (by simpa [neg_mul] using hωr_anti)
          rw [h1, map_neg]
          have hneg : ∀ x : ZMod 2, -x = x := by decide
          ext i j; exact hneg _
        have hdet2 : (f2 rO).det = 1 := by
          have hdet4 := (matRep37_props x₂'.1.1 rO).2.2.1 ((37 * (n₁ / 2) * (n₂ / 2) : ℕ) : ℤ) (by rw [Int.cast_natCast]; exact hr_nrd)
          have hmap_det : (f2 rO).det = ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (matRep37 x₂'.1.1 rO).det := by
            simp [f2, matMod2Hom, Matrix.det_fin_two]
          rw [hmap_det, hdet4, map_intCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul,
            zmod2_odd_nat _ hn1_half_odd, zmod2_odd_nat _ hn2_half_odd]
          decide
        have h1r_mul : ∃ z ∈ bimodN37 x₂'.1.1 x₂.1.1, ((n₁ / 2 : ℕ) : ℤ) • (1 : B37) * adjN37 x₂.1.1 x₂'.1.1 z₂ +
            r * adjN37 x₂.1.1 x₂'.1.1 z₂ = (2 : ℤ) • z := by
          have hn1_m2 : (((n₁ / 2 : ℕ) : ℤ) : ZMod 2) = 1 := by
            rw [Int.cast_natCast]; exact zmod2_odd_nat _ hn1_half_odd
          rcases zmod2_mat_comm_sq_one (f2 ωO) (f2 rO) hW2 hWne hcomm2 hdet2 with hR1 | hRW
          · have h0 : f2 (((n₁ / 2 : ℕ) : ℤ) • (1 : O37 x₂'.1.1) + rO) = 0 := by
              rw [map_add, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2), hn1_m2, one_smul, hR1]
              have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
              ext i j; exact hadd _
            obtain ⟨b, hb⟩ := (matRep37_props x₂'.1.1 (((n₁ / 2 : ℕ) : ℤ) • 1 + rO)).2.1.mp h0
            refine ⟨b.1 * adjN37 x₂.1.1 x₂'.1.1 z₂,
              bimodN37_mul_bimodN37_le x₂'.1.1 x₂'.1.1 x₂.1.1 ((bimodN37_self_eq_O37 _ _).mpr b.2)
                (adjN37_mem_bimodN37 _ _ hz₂_bim), ?_⟩
            rw [← add_mul, ← Algebra.smul_mul_assoc]; congr 1
          · -- `rO ≡ ωO (mod 2)` ⇒ `(n₁/2) + rO ≡ 1 + ωO (mod 2)`! And `(1 + ωO) * adj z₂ = 2 • t`!
            obtain ⟨t, ht_bim, ht_eq⟩ := hz₂_t (1 + ωK) h1ω_mem
            have h1ω'_eq : x₂'.1.2 (1 + ωK).1 = t * z₂ := by
              have h1 : z₂ * x₂'.1.2 (1 + ωK).1 = z₂ * (t * z₂) := by
                rw [← hz₂_comm (1 + ωK).1, ht_eq, mul_assoc]
              have h2 := congrArg (adjN37 x₂.1.1 x₂'.1.1 z₂ * ·) h1
              rw [← mul_assoc, ← mul_assoc, adjN37_mul_self_of_nrd hz₂_nrd,
                Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, one_mul] at h2
              have h3 : (2 : ℚ) • x₂'.1.2 (1 + ωK).1 = (2 : ℚ) • (t * z₂) := by
                simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
              have h4 := congrArg ((2 : ℚ)⁻¹ • ·) h3; simpa [smul_smul] using h4
            have h1ω'_adj : (1 + x₂'.1.2 ωK.1) * adjN37 x₂.1.1 x₂'.1.1 z₂ = (2 : ℤ) • t := by
              have h1 : (1 + x₂'.1.2 ωK.1) = x₂'.1.2 (1 + ωK).1 := by
                rw [show (1 + ωK).1 = 1 + ωK.1 from rfl, map_add, map_one]
              rw [h1, h1ω'_eq, mul_assoc, self_mul_adjN37_of_nrd hz₂_nrd, Algebra.mul_smul_comm, mul_one]; rfl
            have h0 : f2 (((n₁ / 2 : ℕ) : ℤ) • (1 : O37 x₂'.1.1) + rO - (1 + ωO)) = 0 := by
              rw [map_sub, map_add, map_add, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2),
                hn1_m2, one_smul, hRW, sub_self]
            obtain ⟨b, hb⟩ := (matRep37_props x₂'.1.1 (((n₁ / 2 : ℕ) : ℤ) • 1 + rO - (1 + ωO))).2.1.mp h0
            refine ⟨b.1 * adjN37 x₂.1.1 x₂'.1.1 z₂ + t,
              (bimodN37 x₂'.1.1 x₂.1.1).add_mem
                (bimodN37_mul_bimodN37_le x₂'.1.1 x₂'.1.1 x₂.1.1 ((bimodN37_self_eq_O37 _ _).mpr b.2)
                  (adjN37_mem_bimodN37 _ _ hz₂_bim)) ht_bim, ?_⟩
            have hdecomp : ((n₁ / 2 : ℕ) : ℤ) • (1 : B37) + r = (2 : ℤ) • b.1 + (1 + x₂'.1.2 ωK.1) := by
              have hb' : ((n₁ / 2 : ℕ) : ℤ) • (1 : B37) + r - (1 + x₂'.1.2 ωK.1) = (2 : ℤ) • b.1 := hb
              exact eq_add_of_sub_eq hb'
            rw [← add_mul, hdecomp, add_mul, Algebra.smul_mul_assoc, h1ω'_adj, smul_add]
        -- Multiply `h1r_mul` on the left by `u₁` to get `(n₁/2) • (c₁ + c₂ * j37) ∈ 2 • bimod`!
        obtain ⟨z₀, hz₀_bim, hz₀_eq⟩ := h1r_mul
        have hprod : ((n₁ / 2 : ℕ) : ℤ) • (c₁ + c₂ * j37) = (2 : ℤ) • (u₁ * z₀) := by
          have h1 := congrArg (u₁ * ·) hz₀_eq
          rw [Algebra.mul_smul_comm] at h1
          rw [← h1, hsum_fac, mul_add, ← mul_assoc, ← mul_assoc,
            Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc]
          rw [← mul_assoc u₁ (adjN37 x₁.1.1 x₂'.1.1 u₁), self_mul_adjN37_of_nrd hu₁_nrd,
            Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, ← smul_add, add_mul]
        have hcop_z : IsCoprime ((n₁ / 2 : ℕ) : ℤ) (2 : ℤ) := by
          rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 by decide]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨s, hs⟩ ↦ by
            have hodd : (n₁ / 2) % 2 = 1 := Nat.odd_iff.mp hn1_half_odd; omega).symm
        obtain ⟨a_b, b_b, hab⟩ := hcop_z
        have hc_sum_bim : c₁ + c₂ * j37 ∈ bimodN37 x₁.1.1 x₂.1.1 :=
          (bimodN37 x₁.1.1 x₂.1.1).add_mem hc₁_bim
            (by have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hc₂_bim; rwa [w37_invol] at this)
        refine ⟨a_b • (u₁ * z₀) + b_b • (c₁ + c₂ * j37),
          (bimodN37 x₁.1.1 x₂.1.1).add_mem
            ((bimodN37 x₁.1.1 x₂.1.1).zsmul_mem (bimodN37_mul_bimodN37_le _ _ _ hu₁_bim hz₀_bim) a_b)
            ((bimodN37 x₁.1.1 x₂.1.1).zsmul_mem hc_sum_bim b_b), ?_⟩
        calc c₁ + c₂ * j37 = (1 : ℤ) • (c₁ + c₂ * j37) := (one_zsmul _).symm
          _ = (a_b * ((n₁ / 2 : ℕ) : ℤ) + b_b * 2) • (c₁ + c₂ * j37) := by rw [hab]
          _ = a_b • (((n₁ / 2 : ℕ) : ℤ) • (c₁ + c₂ * j37)) + b_b • ((2 : ℤ) • (c₁ + c₂ * j37)) := by
                rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = (2 : ℤ) • (a_b • (u₁ * z₀) + b_b • (c₁ + c₂ * j37)) := by
                rw [hprod, smul_comm a_b (2 : ℤ), smul_comm b_b (2 : ℤ), ← smul_add]
    · -- Case `P = ±8`: `P.natAbs = 8`, `d₀ = 2 * k₀` with `k₀` odd, need `x₁.1.2 ωK.1 * (c₁ + c₂ * j37) ∈ 4 • bimod`!
      have hP_abs : P.natAbs = 8 := by rcases hP8 with rfl | rfl <;> decide
      have h8D : (8 : ℤ) ∣ D := by
        rcases hP8 with h8 | hm8
        · exact h8 ▸ hP_dvd_D
        · exact dvd_trans (by decide : (8 : ℤ) ∣ -8) (hm8 ▸ hP_dvd_D)
      have h2d₀ : (2 : ℤ) ∣ d₀ := by obtain ⟨k, hk⟩ := h8D; exact ⟨k, by omega⟩
      obtain ⟨k₀, hk₀⟩ := h2d₀
      have hk₀_odd : Odd (-k₀) := by
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, hsf, _⟩
        · omega
        · have hdiv : D / 4 = 2 * k₀ := by omega
          rw [hdiv] at hsf
          have h2ndvd : ¬ (2 : ℤ) ∣ k₀ := by
            intro h2k; obtain ⟨s, rfl⟩ := h2k
            have hu : IsUnit (2 : ℤ) := hsf 2 ⟨s, by ring⟩
            rcases Int.isUnit_iff.mp hu with h | h <;> omega
          have : k₀ % 2 ≠ 0 := fun h0 ↦ h2ndvd (Int.dvd_of_emod_eq_zero h0)
          exact ⟨(-k₀ - 1) / 2, by omega⟩
      have hω_mem_𝔭 : ωK ∈ 𝔭.1 := by
        have hsq : ωK * ωK ∈ 𝔭.1 := by
          have heq : ωK * ωK = (2 : 𝓞 K) * (k₀ : 𝓞 K) := by
            apply Subtype.ext
            change ({ re := 0, im := (1 / 2 : ℚ) } * { re := 0, im := (1 / 2 : ℚ) } : QuadraticAlgebra ℚ (D : ℚ) 0) =
              (2 : QuadraticAlgebra ℚ (D : ℚ) 0) * (k₀ : QuadraticAlgebra ℚ (D : ℚ) 0)
            ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_intCast,
                QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_intCast]
              rw [hd₀, hk₀]; push_cast; ring
            · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_intCast,
                QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_intCast]
              ring
          rw [heq]
          have h2mem : (2 : 𝓞 K) ∈ 𝔭.1 := by
            have : Ideal.span {(2 : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq2]; exact Ideal.mul_le_left
            exact this (Ideal.subset_span rfl)
          exact 𝔭.1.mul_mem_right _ h2mem
        rcases h𝔭_prime.mem_or_mem hsq with h | h <;> exact h
      rw [hP_abs]
      suffices h4 : ∃ z ∈ bimodN37 x₁.1.1 x₂.1.1, x₁.1.2 ωK.1 * (c₁ + c₂ * j37) = (4 : ℤ) • z by
        obtain ⟨z, hz, hz_eq⟩ := h4
        refine ⟨z, hz, ?_⟩
        rw [hδ_eq_2ω x₁.1.2, Algebra.smul_mul_assoc, hz_eq, smul_smul]; norm_num
      by_cases h4n1 : 4 ∣ n₁
      · have h4n2 : 4 ∣ n₂ := by
          have h1 : 4 ∣ 37 * n₂ := by
            have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (by rw [hd₀]; exact dvd_mul_right 4 d₀)
            have hmn : 4 ∣ m * D.natAbs := dvd_mul_of_dvd_right h4D m
            rw [← hsum] at hmn; exact (Nat.dvd_add_right h4n1).mp hmn
          exact (by decide : Nat.Coprime 4 37).dvd_of_dvd_mul_left h1
        obtain ⟨c₁', hc₁'_bim, hc₁'_eq0⟩ := hp1.2.2 (show p * p ∣ n₁ by rw [hp_odd]; exact h4n1)
        obtain ⟨c₂', hc₂'_bim, hc₂'_eq0⟩ := hp2.2.2 (show p * p ∣ n₂ by rw [hp_odd]; exact h4n2)
        have hc₁'_eq : c₁ = (2 : ℤ) • c₁' := by simpa [p, hp_odd] using hc₁'_eq0
        have hc₂'_eq : c₂ = (2 : ℤ) • c₂' := by simpa [p, hp_odd] using hc₂'_eq0
        suffices h2' : ∃ z ∈ bimodN37 x₁.1.1 x₂.1.1, x₁.1.2 ωK.1 * (c₁' + c₂' * j37) = (2 : ℤ) • z by
          obtain ⟨z, hz, hz_eq⟩ := h2'
          refine ⟨z, hz, ?_⟩
          rw [hc₁'_eq, hc₂'_eq, Algebra.smul_mul_assoc, ← smul_add, Algebra.mul_smul_comm, hz_eq, smul_smul]; norm_num
        have hc₁'_comm : x₁.1.2 ⟨0, 1⟩ * c₁' = c₁' * x₂.1.2 ⟨0, 1⟩ := by
          have h1 : (2 : ℚ) • (x₁.1.2 ⟨0, 1⟩ * c₁') = (2 : ℚ) • (c₁' * x₂.1.2 ⟨0, 1⟩) := by
            have := hc₁_comm; rw [hc₁'_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at this
            simpa [← Int.cast_smul_eq_zsmul ℚ] using this
          have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
        have hc₂'_comm : x₁.1.2 ⟨0, 1⟩ * c₂' = c₂' * x₂W.1.2 ⟨0, 1⟩ := by
          have h1 : (2 : ℚ) • (x₁.1.2 ⟨0, 1⟩ * c₂') = (2 : ℚ) • (c₂' * x₂W.1.2 ⟨0, 1⟩) := by
            have := hc₂_comm; rw [hc₂'_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at this
            simpa [← Int.cast_smul_eq_zsmul ℚ] using this
          have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
        have hc₁'_nrd : nrd c₁' = nrdScaleN37 x₁.1.1 x₂.1.1 * ((n₁ / 4 : ℕ) : ℚ) := by
          have h1 := congrArg nrd hc₁'_eq
          rw [hc₁_nrd, nrd_zsmul_B37] at h1; norm_num at h1
          have hn1q : (n₁ : ℚ) = 4 * ((n₁ / 4 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' h4n1).symm
          rw [hn1q] at h1; linarith
        have hc₂'_nrd : nrd c₂' = nrdScaleN37 x₁.1.1 (w37 x₂.1.1) * ((n₂ / 4 : ℕ) : ℚ) := by
          have h1 := congrArg nrd hc₂'_eq
          rw [hc₂_nrd, nrd_zsmul_B37] at h1; norm_num at h1
          have hn2q : (n₂ : ℚ) = 4 * ((n₂ / 4 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' h4n2).symm
          rw [hn2q] at h1; linarith
        by_cases h8n1 : 8 ∣ n₁
        · have h2_n1' : 2 ∣ n₁ / 4 := by obtain ⟨k, hk⟩ := h8n1; exact ⟨k, by omega⟩
          have h2_n2' : 2 ∣ n₂ / 4 := by
            have h8D_n : 8 ∣ D.natAbs := Int.natCast_dvd.mp h8D
            obtain ⟨k1, hk1⟩ := h8n1; obtain ⟨kD, hkD⟩ := h8D_n
            have h8n2 : 8 ∣ 37 * n₂ := by
              rw [hk1, hkD] at hsum
              have h1 : 8 * k1 + 37 * n₂ = 8 * (m * kD) := by linarith
              exact ⟨m * kD - k1, by omega⟩
            have h8n2' : 8 ∣ n₂ := (by decide : Nat.Coprime 8 37).dvd_of_dvd_mul_left h8n2
            obtain ⟨k2, hk2⟩ := h8n2'; exact ⟨k2, by omega⟩
          have hn1'_pos : 0 < n₁ / 4 := Nat.div_pos (Nat.le_of_dvd hn₁_pos h4n1) (by decide)
          have hn2'_pos : 0 < n₂ / 4 := Nat.div_pos (Nat.le_of_dvd hn₂_pos h4n2) (by decide)
          have h1' := intertwiner_ramified_props hD_neg hD_fund hχ37 hP 𝔭 h𝔭_prime h𝔭_norm h𝔭_sq hx₁ hx₂
            hc₁'_bim hc₁'_comm hn1'_pos hc₁'_nrd
          have h2' := intertwiner_ramified_props hD_neg hD_fund hχ37 hP 𝔭 h𝔭_prime h𝔭_norm h𝔭_sq hx₁ hx₂W
            hc₂'_bim hc₂'_comm hn2'_pos hc₂'_nrd
          obtain ⟨z₁, hz₁, hz₁_eq⟩ := h1'.1 (show p ∣ n₁ / 4 by rw [hp_odd]; exact h2_n1') ωK hω_mem_𝔭
          obtain ⟨z₂, hz₂, hz₂_eq⟩ := h2'.1 (show p ∣ n₂ / 4 by rw [hp_odd]; exact h2_n2') ωK hω_mem_𝔭
          refine ⟨z₁ + z₂ * j37, (bimodN37 x₁.1.1 x₂.1.1).add_mem hz₁ (by
            have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hz₂; rwa [w37_invol] at this), ?_⟩
          have hz₁_eq' : x₁.1.2 ωK.1 * c₁' = (2 : ℤ) • z₁ := by simpa [p, hp_odd] using hz₁_eq
          have hz₂_eq' : x₁.1.2 ωK.1 * c₂' = (2 : ℤ) • z₂ := by simpa [p, hp_odd] using hz₂_eq
          rw [mul_add, ← mul_assoc, hz₁_eq', hz₂_eq', Algebra.smul_mul_assoc, smul_add]
        · -- `n₁ / 4` is odd and `n₂ / 4` is odd! Use `zmod2_mat_nilp_comm`!
          have hn1'_odd : Odd (n₁ / 4) := by
            rw [Nat.odd_iff]; obtain ⟨k, hk⟩ := h4n1
            rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 4)]
            by_contra h0; exact h8n1 ⟨k / 2, by omega⟩
          have hn2'_odd : Odd (n₂ / 4) := by
            have h8D_n : 8 ∣ D.natAbs := Int.natCast_dvd.mp h8D
            obtain ⟨k1, hk1⟩ := h4n1; obtain ⟨k2, hk2⟩ := h4n2; obtain ⟨kD, hkD⟩ := h8D_n
            rw [hk1, hk2, hkD] at hsum
            rw [hk1, Nat.mul_div_cancel_left k1 (by decide : 0 < 4)] at hn1'_odd
            rw [hk2, Nat.mul_div_cancel_left k2 (by decide : 0 < 4)]
            have hsum4 : 4 * k1 + 37 * (4 * k2) = 8 * (m * kD) := by linarith
            obtain ⟨r, hr⟩ := hn1'_odd; exact ⟨(k2 - 1) / 2, by omega⟩
          set r' : B37 := adjN37 x₁.1.1 x₂.1.1 c₁' * (c₂' * j37)
          have hr'_O37 : r' ∈ O37 x₂.1.1 := by
            rw [← bimodN37_self_eq_O37]
            exact bimodN37_mul_bimodN37_le x₂.1.1 x₁.1.1 x₂.1.1 (adjN37_mem_bimodN37 _ _ hc₁'_bim)
              (by have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hc₂'_bim; rwa [w37_invol] at this)
          have hr'_nrd : nrd r' = ((37 * (n₁ / 4) * (n₂ / 4) : ℕ) : ℚ) := by
            rw [nrd_mul_B37, nrd_adjN37, hc₁'_nrd, nrd_mul_B37, hc₂'_nrd, nrd_j37, nrdScaleN37_w37_right]
            have hne := (nrdScaleN37_pos x₁.1.1 x₂.1.1).ne'
            push_cast; field_simp [hne]
          have hc₁'_ω : x₁.1.2 ωK.1 * c₁' = c₁' * x₂.1.2 ωK.1 := by
            have h := hc₁'_comm; rw [hδ_eq_2ω x₁.1.2, hδ_eq_2ω x₂.1.2, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm] at h
            have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * c₁') = (2 : ℚ) • (c₁' * x₂.1.2 ωK.1) := by
              simpa [← Int.cast_smul_eq_zsmul ℚ] using h
            have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul] using h''
          have hc₂'j_ω : x₁.1.2 ωK.1 * (c₂' * j37) = -(c₂' * j37) * x₂.1.2 ωK.1 := by
            have h1 : (2 : ℤ) • (x₁.1.2 ωK.1 * (c₂' * j37)) = (2 : ℤ) • (-(c₂' * j37) * x₂.1.2 ωK.1) := by
              rw [← Algebra.mul_smul_comm, neg_mul, smul_neg, ← Algebra.smul_mul_assoc (2 : ℤ) (c₂' * j37),
                ← Algebra.smul_mul_assoc (2 : ℤ) c₂', ← hc₂'_eq]
              have h := hc₂_anti; rw [hδ_eq_2ω x₁.1.2, hδ_eq_2ω x₂.1.2, Algebra.smul_mul_assoc,
                Algebra.mul_smul_comm] at h
              have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * (c₂ * j37)) = (2 : ℚ) • (-(c₂ * j37) * x₂.1.2 ωK.1) := by
                simpa [← Int.cast_smul_eq_zsmul ℚ] using h
              have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul, neg_mul] using h''
            have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * (c₂' * j37)) = (2 : ℚ) • (-(c₂' * j37) * x₂.1.2 ωK.1) := by
              simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
            have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul] using h''
          have hωr'_anti : x₂.1.2 ωK.1 * r' = -r' * x₂.1.2 ωK.1 := by
            have hadj_comm : adjN37 x₁.1.1 x₂.1.1 c₁' * x₁.1.2 ωK.1 = x₂.1.2 ωK.1 * adjN37 x₁.1.1 x₂.1.1 c₁' := by
              have h1 := congrArg star hc₁'_ω; simp only [star_mul] at h1
              have hs1 : star (x₁.1.2 ωK.1) = -x₁.1.2 ωK.1 := by ext <;> simp [hω_re x₁.1.2]
              have hs2 : star (x₂.1.2 ωK.1) = -x₂.1.2 ωK.1 := by ext <;> simp [hω_re x₂.1.2]
              rw [hs1, hs2, mul_neg, neg_mul] at h1
              dsimp only [adjN37]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h1]
            calc x₂.1.2 ωK.1 * r' = (x₂.1.2 ωK.1 * adjN37 x₁.1.1 x₂.1.1 c₁') * (c₂' * j37) := (mul_assoc _ _ _).symm
              _ = adjN37 x₁.1.1 x₂.1.1 c₁' * (x₁.1.2 ωK.1 * (c₂' * j37)) := by rw [← hadj_comm, mul_assoc]
              _ = -r' * x₂.1.2 ωK.1 := by rw [hc₂'j_ω]; simp only [r', mul_neg, neg_mul, mul_assoc]
          let ωO : O37 x₂.1.1 := ⟨x₂.1.2 ωK.1, algHom_mem_O37 hD_neg hD_fund _ _ x₂.2 ωK⟩
          let rO : O37 x₂.1.1 := ⟨r', hr'_O37⟩
          let f2 : O37 x₂.1.1 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
            matMod2Hom.comp (matRep37 x₂.1.1)
          have hW2 : f2 ωO * f2 ωO = 0 := by
            rw [← map_mul]
            have h1 : ωO * ωO = (d₀ : ℤ) • (1 : O37 x₂.1.1) := Subtype.ext (hω_sq x₂.1.2)
            rw [h1, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2), hk₀]
            push_cast; simp [show (2 : ZMod 2) = 0 by decide]
          have hcomm2 : f2 ωO * f2 rO = f2 rO * f2 ωO := by
            rw [← map_mul, ← map_mul]
            have h1 : ωO * rO = -(rO * ωO) := Subtype.ext (by simpa [neg_mul] using hωr'_anti)
            rw [h1, map_neg]
            have hneg : ∀ x : ZMod 2, -x = x := by decide
            ext i j; exact hneg _
          have hdet2 : (f2 rO).det = 1 := by
            have hdet4 := (matRep37_props x₂.1.1 rO).2.2.1 ((37 * (n₁ / 4) * (n₂ / 4) : ℕ) : ℤ) (by rw [Int.cast_natCast]; exact hr'_nrd)
            have hmap_det : (f2 rO).det = ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (matRep37 x₂.1.1 rO).det := by
              simp [f2, matMod2Hom, Matrix.det_fin_two]
            rw [hmap_det, hdet4, map_intCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul,
              zmod2_odd_nat _ hn1'_odd, zmod2_odd_nat _ hn2'_odd]
            decide
          have hnilp := zmod2_mat_nilp_comm (f2 ωO) (f2 rO) hW2 hcomm2 hdet2
          have hn1_m2 : (((n₁ / 4 : ℕ) : ℤ) : ZMod 2) = 1 := by
            rw [Int.cast_natCast]; exact zmod2_odd_nat _ hn1'_odd
          have h0 : f2 (ωO * (((n₁ / 4 : ℕ) : ℤ) • 1 + rO)) = 0 := by
            rw [map_mul, map_add, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2), hn1_m2, one_smul]
            exact hnilp
          obtain ⟨b, hb⟩ := (matRep37_props x₂.1.1 (ωO * (((n₁ / 4 : ℕ) : ℤ) • 1 + rO))).2.1.mp h0
          have hprod : ((n₁ / 4 : ℕ) : ℤ) • (x₁.1.2 ωK.1 * (c₁' + c₂' * j37)) = (2 : ℤ) • (c₁' * b.1) := by
            have h1 := congrArg (c₁' * ·) hb
            rw [Algebra.mul_smul_comm] at h1
            rw [← h1]
            change ((n₁ / 4 : ℕ) : ℤ) • (x₁.1.2 ωK.1 * (c₁' + c₂' * j37)) =
              c₁' * (x₂.1.2 ωK.1 * (((n₁ / 4 : ℕ) : ℤ) • (1 : B37) + r'))
            rw [← mul_assoc, ← hc₁'_ω, mul_assoc (x₁.1.2 ωK.1), mul_add c₁', Algebra.mul_smul_comm, mul_one,
              ← mul_assoc c₁' (adjN37 x₁.1.1 x₂.1.1 c₁'), self_mul_adjN37_of_nrd hc₁'_nrd,
              Algebra.smul_mul_assoc, one_mul, ← smul_add, Algebra.mul_smul_comm]
          have hcop_z : IsCoprime ((n₁ / 4 : ℕ) : ℤ) (2 : ℤ) := by
            rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 by decide]
            exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨s, hs⟩ ↦ by
              have hodd : (n₁ / 4) % 2 = 1 := Nat.odd_iff.mp hn1'_odd; omega).symm
          obtain ⟨a_b, b_b, hab⟩ := hcop_z
          have hW_bim : x₁.1.2 ωK.1 * (c₁' + c₂' * j37) ∈ bimodN37 x₁.1.1 x₂.1.1 :=
            O37_mul_bimodN37 _ _ (algHom_mem_O37 hD_neg hD_fund _ _ x₁.2 ωK)
              ((bimodN37 x₁.1.1 x₂.1.1).add_mem hc₁'_bim
                (by have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hc₂'_bim; rwa [w37_invol] at this))
          refine ⟨a_b • (c₁' * b.1) + b_b • (x₁.1.2 ωK.1 * (c₁' + c₂' * j37)),
            (bimodN37 x₁.1.1 x₂.1.1).add_mem
              ((bimodN37 x₁.1.1 x₂.1.1).zsmul_mem (bimodN37_mul_O37 _ _ hc₁'_bim b.2) a_b)
              ((bimodN37 x₁.1.1 x₂.1.1).zsmul_mem hW_bim b_b), ?_⟩
          calc x₁.1.2 ωK.1 * (c₁' + c₂' * j37) = (1 : ℤ) • _ := (one_zsmul _).symm
            _ = (a_b * ((n₁ / 4 : ℕ) : ℤ) + b_b * 2) • _ := by rw [hab]
            _ = a_b • (((n₁ / 4 : ℕ) : ℤ) • _) + b_b • ((2 : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
            _ = (2 : ℤ) • _ := by rw [hprod, smul_add, smul_comm a_b, smul_comm b_b]
      · -- `n₁ ≡ 2 (mod 4)` and `n₂ ≡ 2 (mod 4)`! Factor out `z₂` for `𝔭` at `x₂` and use `zmod4_mat_det2_det3_mod2`!
        obtain ⟨z₂, hz₂_bim, hz₂_nrd, hz₂_comm, hz₂_t, hz₂_div, _⟩ :=
          ramified_rep_37 hD_neg hD_fund Nat.prime_two 𝔭 h𝔭_norm2 h𝔭_sq2 x₂
        set x₂' : X37 D := clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭) x₂
        obtain ⟨u₁, hu₁_bim, hu₁_eq⟩ := hz₂_div x₁.1.1 c₁ (hp1.2.1 hp_dvd)
        have hc₂_z₂ : ∃ u₂ ∈ bimodN37 x₁.1.1 (w37 x₂'.1.1), c₂ * j37Conj z₂ = (2 : ℤ) • u₂ := by
          have hj_mem : ∀ w ∈ L37 x₁.1.1, w * c₂ ∈ idealProd37 x₂W.1.2 (L37 x₂W.1.1) 𝔭.1 := hp2.2.1 hp_dvd_n₂
          have hconj_𝔭 : conjIdeal 𝔭.1 = 𝔭.1 := by
            have hle : 𝔭.1 * 𝔭.1 ≤ conjIdeal 𝔭.1 := by
              rw [h𝔭_sq2]
              have : Ideal.span {(2 : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq2]; exact Ideal.mul_le_left
              have h2c : conjIdeal (Ideal.span {(2 : 𝓞 K)}) ≤ conjIdeal 𝔭.1 := Ideal.map_mono this
              have h2eq : conjIdeal (Ideal.span {(2 : 𝓞 K)}) = Ideal.span {(2 : 𝓞 K)} := by
                simpa using conjIdeal_span_int (D := D) 2
              rwa [h2eq] at h2c
            have hcp : (conjIdeal 𝔭.1).IsPrime := Ideal.map_isPrime_of_equiv conjOK
            have hle' : 𝔭.1 ≤ conjIdeal 𝔭.1 := by rcases hcp.mul_le.mp hle with h | h <;> exact h
            exact ((h𝔭_prime.isMaximal (nonZeroDivisors.ne_zero 𝔭.2)).eq_of_le hcp.ne_top hle').symm
          have hcj_in : ∀ w ∈ L37 x₁.1.1, w * (c₂ * j37) ∈ idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭.1 := by
            intro w hw; have h1 := hj_mem w hw
            have hgen : ∀ y ∈ idealProd37 x₂W.1.2 (L37 x₂W.1.1) 𝔭.1,
                y * j37 ∈ idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭.1 := by
              intro y hy
              induction hy using AddSubgroup.closure_induction with
              | mem _ h =>
                rcases h with ⟨u, hu, γ, hγ, rfl⟩
                have hu' : u * j37 ∈ L37 x₂.1.1 := by
                  have h0 : ∀ i : Fin 3, ∀ v : B37, v ∈ L37 i → v ∈ bimodN37 0 i := fun i v hv ↦ by
                    rw [mem_bimodN37_iff]; fin_cases i <;> simpa [scaleL37, bimod37, L37] using hv
                  have h2 := bimodN37_mul_j37 0 (w37 x₂.1.1) (h0 (w37 x₂.1.1) u hu)
                  rw [w37_invol] at h2
                  have hL : ∀ i : Fin 3, ∀ v : B37, v ∈ bimodN37 0 i → v ∈ L37 i := fun i v hv ↦ by
                    rw [mem_bimodN37_iff] at hv; fin_cases i <;> simpa [scaleL37, bimod37, L37] using hv
                  exact hL x₂.1.1 _ h2
                have hγ' : conjOK γ ∈ 𝔭.1 := by rw [← hconj_𝔭, mem_conjIdeal_iff, conjOK_invol]; exact hγ
                refine AddSubgroup.subset_closure ⟨u * j37, hu', conjOK γ, hγ', ?_⟩
                change u * j37Conj (x₂.1.2 (conjK D γ.1)) * j37 = u * j37 * x₂.1.2 (conjK D γ.1)
                rw [mul_assoc u, mul_assoc u, j37Conj_eq, mul_assoc (j37 * _), invB37_mul j37_ne_zero, mul_one]
              | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
              | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
              | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
            rw [← mul_assoc]; exact hgen (w * c₂) h1
          obtain ⟨v₂, hv₂_bim, hv₂_eq⟩ := hz₂_div x₁.1.1 (c₂ * j37) hcj_in
          have hv₂_eq' : c₂ * j37 * z₂ = (2 : ℤ) • v₂ := by simpa using hv₂_eq
          refine ⟨v₂ * invB37 j37, ?_, ?_⟩
          · have h2v : (2 : ℤ) • (v₂ * invB37 j37) = c₂ * j37Conj z₂ := by
              rw [← Algebra.smul_mul_assoc, ← hv₂_eq', mul_assoc c₂ j37 z₂, mul_assoc c₂, ← j37Conj_eq]
            have h37v : (37 : ℤ) • (v₂ * invB37 j37) ∈ bimodN37 x₁.1.1 (w37 x₂'.1.1) := by
              have heq : (37 : ℤ) • (v₂ * invB37 j37) = -v₂ * j37 := by
                rw [neg_mul, ← Int.cast_smul_eq_zsmul ℚ, ← Algebra.mul_smul_comm]
                have : ((37 : ℤ) : ℚ) • invB37 j37 = -j37 := by
                  rw [invB37, QuadFieldConj.invQuat, nrd_j37]; ext <;> simp [j37, smul_eq_mul]
                rw [this, mul_neg]
              rw [heq, neg_mul]
              exact (bimodN37 x₁.1.1 (w37 x₂'.1.1)).neg_mem (bimodN37_mul_j37 x₁.1.1 x₂'.1.1 hv₂_bim)
            have h2v_mem : (2 : ℤ) • (v₂ * invB37 j37) ∈ bimodN37 x₁.1.1 (w37 x₂'.1.1) := by
              rw [h2v]
              exact bimodN37_mul_bimodN37_le x₁.1.1 (w37 x₂.1.1) (w37 x₂'.1.1) hc₂_bim
                (j37Conj_mem_bimodN37 x₂.1.1 x₂'.1.1 hz₂_bim)
            have hlin : v₂ * invB37 j37 = (19 : ℤ) • ((2 : ℤ) • (v₂ * invB37 j37)) + (-1 : ℤ) • ((37 : ℤ) • (v₂ * invB37 j37)) := by
              rw [smul_smul, smul_smul, ← add_smul]; norm_num
            rw [hlin]
            exact (bimodN37 x₁.1.1 (w37 x₂'.1.1)).add_mem
              ((bimodN37 x₁.1.1 (w37 x₂'.1.1)).zsmul_mem h2v_mem 19)
              ((bimodN37 x₁.1.1 (w37 x₂'.1.1)).zsmul_mem h37v (-1))
          · rw [← Algebra.smul_mul_assoc, ← hv₂_eq', mul_assoc c₂ j37 z₂, mul_assoc c₂, ← j37Conj_eq]
        obtain ⟨u₂, hu₂_bim, hu₂_eq⟩ := hc₂_z₂
        have hu₂j_eq : (c₂ * j37) * z₂ = (2 : ℤ) • (u₂ * j37) := by
          rw [← Algebra.smul_mul_assoc, ← hu₂_eq, j37Conj_eq]
          simp only [mul_assoc, invB37_mul j37_ne_zero, mul_one]
        have hu₁_nrd : nrd u₁ = nrdScaleN37 x₁.1.1 x₂'.1.1 * ((n₁ / 2 : ℕ) : ℚ) := by
          have h1 := congrArg nrd hu₁_eq; rw [nrd_mul_B37, hc₁_nrd, hz₂_nrd] at h1
          rw [nrd_zsmul_B37] at h1; norm_num at h1
          have hsc := nrdScaleN37_mul_eq x₁.1.1 x₂.1.1 x₂'.1.1
          have hn1q : (n₁ : ℚ) = 2 * ((n₁ / 2 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' h2_dvd_n1).symm
          rw [hn1q] at h1; linarith [show nrdScaleN37 x₁.1.1 x₂.1.1 * (2 * ((n₁ / 2 : ℕ) : ℚ)) *
            (nrdScaleN37 x₂.1.1 x₂'.1.1 * 2) = 4 * (nrdScaleN37 x₁.1.1 x₂'.1.1 * ((n₁ / 2 : ℕ) : ℚ)) by rw [← hsc]; ring]
        have hu₂_nrd : nrd u₂ = nrdScaleN37 x₁.1.1 (w37 x₂'.1.1) * ((n₂ / 2 : ℕ) : ℚ) := by
          have h1 := congrArg nrd hu₂_eq; rw [nrd_mul_B37, hc₂_nrd, nrd_j37Conj, hz₂_nrd] at h1
          rw [nrd_zsmul_B37] at h1; norm_num at h1
          have hsc : nrdScaleN37 x₁.1.1 (w37 x₂.1.1) * nrdScaleN37 x₂.1.1 x₂'.1.1 = nrdScaleN37 x₁.1.1 (w37 x₂'.1.1) := by
            rw [nrdScaleN37_w37_right, nrdScaleN37_w37_right]; exact nrdScaleN37_mul_eq _ _ _
          have hn2q : (n₂ : ℚ) = 2 * ((n₂ / 2 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' h2_dvd_n2).symm
          rw [hn2q] at h1; linarith [show nrdScaleN37 x₁.1.1 (w37 x₂.1.1) * (2 * ((n₂ / 2 : ℕ) : ℚ)) *
            (nrdScaleN37 x₂.1.1 x₂'.1.1 * 2) = 4 * (nrdScaleN37 x₁.1.1 (w37 x₂'.1.1) * ((n₂ / 2 : ℕ) : ℚ)) by rw [← hsc]; ring]
        have hn1_half_odd : Odd (n₁ / 2) := by
          rw [Nat.odd_iff]; obtain ⟨k, hk⟩ := h2_dvd_n1
          rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
          by_contra h0; exact h4n1 ⟨k / 2, by omega⟩
        have hsum_half : n₁ / 2 + 37 * (n₂ / 2) = m * (D.natAbs / 2) := by
          have h2D : 2 ∣ D.natAbs := Int.natCast_dvd.mp (dvd_trans (by decide : (2 : ℤ) ∣ 4) (by rw [hd₀]; exact dvd_mul_right 4 d₀))
          obtain ⟨k1, hk1⟩ := h2_dvd_n1; obtain ⟨k2, hk2⟩ := h2_dvd_n2; obtain ⟨kD, hkD⟩ := h2D
          rw [hk1, hk2, hkD] at hsum ⊢
          rw [Nat.mul_div_cancel_left k1 (by decide : 0 < 2), Nat.mul_div_cancel_left k2 (by decide : 0 < 2),
            Nat.mul_div_cancel_left kD (by decide : 0 < 2)]
          have h2eq : 2 * (k1 + 37 * k2) = 2 * (m * kD) := by linarith
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq
        have h4_dvd_halfD : 4 ∣ D.natAbs / 2 := by
          have h8D_n : 8 ∣ D.natAbs := Int.natCast_dvd.mp h8D
          obtain ⟨k, hk⟩ := h8D_n; rw [hk]; exact ⟨k, by omega⟩
        have hz₂_self : z₂ * adjN37 x₂.1.1 x₂'.1.1 z₂ = (2 : ℤ) • (1 : B37) := by
          simpa using self_mul_adjN37_of_nrd hz₂_nrd
        have hu₁_eq' : c₁ * z₂ = (2 : ℤ) • u₁ := by simpa using hu₁_eq
        have hsum_fac : c₁ + c₂ * j37 = (u₁ + u₂ * j37) * adjN37 x₂.1.1 x₂'.1.1 z₂ := by
          have h1 : (2 : ℤ) • (c₁ + c₂ * j37) = (2 : ℤ) • ((u₁ + u₂ * j37) * adjN37 x₂.1.1 x₂'.1.1 z₂) := by
            calc (2 : ℤ) • (c₁ + c₂ * j37)
                = (c₁ + c₂ * j37) * ((2 : ℤ) • (1 : B37)) := by rw [Algebra.mul_smul_comm, mul_one]
              _ = ((c₁ + c₂ * j37) * z₂) * adjN37 x₂.1.1 x₂'.1.1 z₂ := by rw [← hz₂_self, mul_assoc]
              _ = ((2 : ℤ) • (u₁ + u₂ * j37)) * adjN37 x₂.1.1 x₂'.1.1 z₂ := by rw [add_mul, hu₁_eq', hu₂j_eq, ← smul_add]
              _ = (2 : ℤ) • ((u₁ + u₂ * j37) * adjN37 x₂.1.1 x₂'.1.1 z₂) := Algebra.smul_mul_assoc _ _ _
          have h2 : (2 : ℚ) • (c₁ + c₂ * j37) = (2 : ℚ) • ((u₁ + u₂ * j37) * adjN37 x₂.1.1 x₂'.1.1 z₂) := by
            simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
          have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
        obtain ⟨t, ht_bim, ht_eq⟩ := hz₂_t ωK hω_mem_𝔭
        have hω'_eq : x₂'.1.2 ωK.1 = t * z₂ := by
          have h1 : z₂ * x₂'.1.2 ωK.1 = z₂ * (t * z₂) := by rw [← hz₂_comm ωK.1, ht_eq, mul_assoc]
          have h2 := congrArg (adjN37 x₂.1.1 x₂'.1.1 z₂ * ·) h1
          rw [← mul_assoc, ← mul_assoc, adjN37_mul_self_of_nrd hz₂_nrd, Algebra.smul_mul_assoc, one_mul,
            Algebra.smul_mul_assoc, one_mul] at h2
          have h3 : (2 : ℚ) • x₂'.1.2 ωK.1 = (2 : ℚ) • (t * z₂) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
          have h4 := congrArg ((2 : ℚ)⁻¹ • ·) h3; simpa [smul_smul] using h4
        have hω'_adj : x₂'.1.2 ωK.1 * adjN37 x₂.1.1 x₂'.1.1 z₂ = (2 : ℤ) • t := by
          rw [hω'_eq, mul_assoc, hz₂_self, Algebra.mul_smul_comm, mul_one]
        set r : B37 := adjN37 x₁.1.1 x₂'.1.1 u₁ * (u₂ * j37)
        have hr_O37 : r ∈ O37 x₂'.1.1 := by
          rw [← bimodN37_self_eq_O37]
          exact bimodN37_mul_bimodN37_le x₂'.1.1 x₁.1.1 x₂'.1.1 (adjN37_mem_bimodN37 _ _ hu₁_bim)
            (by have := bimodN37_mul_j37 x₁.1.1 (w37 x₂'.1.1) hu₂_bim; rwa [w37_invol] at this)
        have hr_nrd : nrd r = ((37 * (n₁ / 2) * (n₂ / 2) : ℕ) : ℚ) := by
          rw [nrd_mul_B37, nrd_adjN37, hu₁_nrd, nrd_mul_B37, hu₂_nrd, nrd_j37, nrdScaleN37_w37_right]
          have hne := (nrdScaleN37_pos x₁.1.1 x₂'.1.1).ne'; push_cast; field_simp [hne]
        have hu₁_comm : x₁.1.2 ωK.1 * u₁ = u₁ * x₂'.1.2 ωK.1 := by
          have h1 : (2 : ℤ) • (x₁.1.2 ωK.1 * u₁) = (2 : ℤ) • (u₁ * x₂'.1.2 ωK.1) := by
            rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, ← hu₁_eq']
            have hc1ω : x₁.1.2 ωK.1 * c₁ = c₁ * x₂.1.2 ωK.1 := by
              have h := hc₁_comm; rw [hδ_eq_2ω x₁.1.2, hδ_eq_2ω x₂.1.2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at h
              have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * c₁) = (2 : ℚ) • (c₁ * x₂.1.2 ωK.1) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h
              have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul] using h''
            rw [← mul_assoc, hc1ω, mul_assoc, hz₂_comm ωK.1, ← mul_assoc]
          have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * u₁) = (2 : ℚ) • (u₁ * x₂'.1.2 ωK.1) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
          have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul] using h''
        have hu₂j_anti : x₁.1.2 ωK.1 * (u₂ * j37) = -(u₂ * j37) * x₂'.1.2 ωK.1 := by
          have h1 : (2 : ℤ) • (x₁.1.2 ωK.1 * (u₂ * j37)) = (2 : ℤ) • (-(u₂ * j37) * x₂'.1.2 ωK.1) := by
            rw [← Algebra.mul_smul_comm, neg_mul, smul_neg, ← Algebra.smul_mul_assoc (2 : ℤ) (u₂ * j37), ← hu₂j_eq]
            have hc2ω : x₁.1.2 ωK.1 * (c₂ * j37) = -(c₂ * j37) * x₂.1.2 ωK.1 := by
              have h := hc₂_anti; rw [hδ_eq_2ω x₁.1.2, hδ_eq_2ω x₂.1.2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at h
              have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * (c₂ * j37)) = (2 : ℚ) • (-(c₂ * j37) * x₂.1.2 ωK.1) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h
              have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul] using h''
            rw [← mul_assoc, hc2ω, neg_mul, neg_mul, mul_assoc (c₂ * j37), hz₂_comm ωK.1, ← mul_assoc]
          have h' : (2 : ℚ) • (x₁.1.2 ωK.1 * (u₂ * j37)) = (2 : ℚ) • (-(u₂ * j37) * x₂'.1.2 ωK.1) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
          have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'; simpa [smul_smul] using h''
        have hωr_anti : x₂'.1.2 ωK.1 * r = -r * x₂'.1.2 ωK.1 := by
          have hadj_comm : adjN37 x₁.1.1 x₂'.1.1 u₁ * x₁.1.2 ωK.1 = x₂'.1.2 ωK.1 * adjN37 x₁.1.1 x₂'.1.1 u₁ := by
            have h1 := congrArg star hu₁_comm; simp only [star_mul] at h1
            have hs1 : star (x₁.1.2 ωK.1) = -x₁.1.2 ωK.1 := by ext <;> simp [hω_re x₁.1.2]
            have hs2 : star (x₂'.1.2 ωK.1) = -x₂'.1.2 ωK.1 := by ext <;> simp [hω_re x₂'.1.2]
            rw [hs1, hs2, mul_neg, neg_mul] at h1
            dsimp only [adjN37]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h1]
          calc x₂'.1.2 ωK.1 * r = (x₂'.1.2 ωK.1 * adjN37 x₁.1.1 x₂'.1.1 u₁) * (u₂ * j37) := (mul_assoc _ _ _).symm
            _ = adjN37 x₁.1.1 x₂'.1.1 u₁ * (x₁.1.2 ωK.1 * (u₂ * j37)) := by rw [← hadj_comm, mul_assoc]
            _ = -r * x₂'.1.2 ωK.1 := by rw [hu₂j_anti]; simp only [r, mul_neg, neg_mul, mul_assoc]
        have hr_re : r.re = 0 := by
          have hsum0 : x₂'.1.2 ωK.1 * r + r * x₂'.1.2 ωK.1 = 0 := by rw [hωr_anti, neg_mul, neg_add_cancel]
          have hi := congrArg QuaternionAlgebra.imI hsum0
          have hj := congrArg QuaternionAlgebra.imJ hsum0
          have hk := congrArg QuaternionAlgebra.imK hsum0
          simp [hω_re x₂'.1.2] at hi hj hk
          have h1 : r.re * (x₂'.1.2 ωK.1).imI = 0 := by linarith
          have h2 : r.re * (x₂'.1.2 ωK.1).imJ = 0 := by linarith
          have h3 : r.re * (x₂'.1.2 ωK.1).imK = 0 := by linarith
          have hsq : r.re ^ 2 * (2 * (x₂'.1.2 ωK.1).imI ^ 2 + 37 * (x₂'.1.2 ωK.1).imJ ^ 2 + 74 * (x₂'.1.2 ωK.1).imK ^ 2) = 0 := by
            linear_combination (2 * r.re * (x₂'.1.2 ωK.1).imI) * h1 +
              (37 * r.re * (x₂'.1.2 ωK.1).imJ) * h2 + (74 * r.re * (x₂'.1.2 ωK.1).imK) * h3
          have hdn : 2 * (x₂'.1.2 ωK.1).imI ^ 2 + 37 * (x₂'.1.2 ωK.1).imJ ^ 2 + 74 * (x₂'.1.2 ωK.1).imK ^ 2 = ((-d₀ : ℤ) : ℚ) := by
            have := hω_nrd x₂'.1.2; rw [nrd_B37, hω_re x₂'.1.2] at this; linarith
          rw [hdn] at hsq
          have hd0ne : ((-d₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : -d₀ ≠ 0)
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hd0ne)
        -- Apply `zmod4_mat_det2_det3_mod2` to `matRep37 x₂'.1.1 ωO` and `matRep37 x₂'.1.1 rO`!
        let ωO : O37 x₂'.1.1 := ⟨x₂'.1.2 ωK.1, algHom_mem_O37 hD_neg hD_fund _ _ x₂'.2 ωK⟩
        let rO : O37 x₂'.1.1 := ⟨r, hr_O37⟩
        set W := matRep37 x₂'.1.1 ωO
        set R := matRep37 x₂'.1.1 rO
        have hWtr : W 0 0 + W 1 1 = 0 := by simpa [Matrix.trace_fin_two] using (matRep37_props x₂'.1.1 ωO).2.2.2 (hω_re x₂'.1.2)
        have hRtr : R 0 0 + R 1 1 = 0 := by simpa [Matrix.trace_fin_two] using (matRep37_props x₂'.1.1 rO).2.2.2 hr_re
        have hW11 : W 1 1 = -W 0 0 := eq_neg_of_add_eq_zero_right hWtr
        have hR11 : R 1 1 = -R 0 0 := eq_neg_of_add_eq_zero_right hRtr
        have hWdet : -(W 0 0 * W 0 0) - W 0 1 * W 1 0 = 2 := by
          have hd := (matRep37_props x₂'.1.1 ωO).2.2.1 (-d₀) (hω_nrd x₂'.1.2)
          change W.det = ((-d₀ : ℤ) : ZMod 4) at hd
          rw [Matrix.det_fin_two, hW11] at hd
          have h2m : ((-d₀ : ℤ) : ZMod 4) = 2 := by
            obtain ⟨q, hq⟩ := hk₀_odd
            change ((-d₀ : ℤ) : ZMod 4) = ((2 : ℤ) : ZMod 4)
            exact zmod4_eq_of_sub_eq_four_mul (c := q) (by rw [hk₀]; linear_combination 2 * hq)
          rw [h2m] at hd; linear_combination hd
        have hRdet : -(R 0 0 * R 0 0) - R 0 1 * R 1 0 = 3 := by
          have hd := (matRep37_props x₂'.1.1 rO).2.2.1 ((37 * (n₁ / 2) * (n₂ / 2) : ℕ) : ℤ) (by rw [Int.cast_natCast]; exact hr_nrd)
          change R.det = (((37 * (n₁ / 2) * (n₂ / 2) : ℕ) : ℤ) : ZMod 4) at hd
          rw [Matrix.det_fin_two, hR11] at hd
          have h3m : (((37 * (n₁ / 2) * (n₂ / 2) : ℕ) : ℤ) : ZMod 4) = 3 := by
            have hsum4 : ((n₁ / 2 : ℕ) : ZMod 4) + 37 * ((n₂ / 2 : ℕ) : ZMod 4) = 0 := by
              have h1 : ((n₁ / 2 + 37 * (n₂ / 2) : ℕ) : ZMod 4) = ((m * (D.natAbs / 2) : ℕ) : ZMod 4) := by rw [hsum_half]
              have h0 : ((D.natAbs / 2 : ℕ) : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ 4).mpr h4_dvd_halfD
              simpa [h0] using h1
            have h37n2 : 37 * ((n₂ / 2 : ℕ) : ZMod 4) = -((n₁ / 2 : ℕ) : ZMod 4) := eq_neg_of_add_eq_zero_right hsum4
            have hsq1 : ((n₁ / 2 : ℕ) : ZMod 4) ^ 2 = 1 := by
              obtain ⟨q, hq⟩ := hn1_half_odd; rw [hq]; push_cast
              have : (2 * (q : ZMod 4) + 1) ^ 2 = 4 * (q : ZMod 4) ^ 2 + 4 * (q : ZMod 4) + 1 := by ring
              have h4z : (4 : ZMod 4) = 0 := by decide
              rw [this, h4z]; simp
            push_cast
            calc (37 : ZMod 4) * ((n₁ / 2 : ℕ) : ZMod 4) * ((n₂ / 2 : ℕ) : ZMod 4)
                = ((n₁ / 2 : ℕ) : ZMod 4) * (37 * ((n₂ / 2 : ℕ) : ZMod 4)) := by ring
              _ = -((n₁ / 2 : ℕ) : ZMod 4) ^ 2 := by rw [h37n2]; ring
              _ = 3 := by rw [hsq1]; decide
          rw [h3m] at hd; linear_combination hd
        have hanti4 : 2 * W 0 0 * R 0 0 + W 0 1 * R 1 0 + W 1 0 * R 0 1 = 0 := by
          have h1 : W * R + R * W = 0 := by
            rw [← map_mul, ← map_mul, ← map_add]
            have h0 : ωO * rO + rO * ωO = 0 := Subtype.ext (by
              change x₂'.1.2 ωK.1 * r + r * x₂'.1.2 ωK.1 = 0; rw [hωr_anti, neg_mul, neg_add_cancel])
            rw [h0, map_zero]
          have h00 := congrFun (congrFun h1 0) 0
          simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h00
          linear_combination h00
        obtain ⟨hx1, hy0, hz0⟩ := zmod4_mat_det2_det3_mod2 (W 0 0) (W 0 1) (W 1 0) (R 0 0) (R 0 1) (R 1 0)
          hWdet hRdet hanti4
        -- Hence `((n₁/2) • 1 - rO) ≡ 0 (mod 2)`!
        have h1mr_mod2 : Matrix.map (matRep37 x₂'.1.1 (((n₁ / 2 : ℕ) : ℤ) • 1 - rO))
            (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = 0 := by
          have hn1_m2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ((n₁ / 2 : ℕ) : ZMod 4) = 1 := by
            rw [map_natCast]; exact zmod2_odd_nat _ hn1_half_odd
          have hsub1 : (1 : ZMod 2) - 1 = 0 := by decide
          have hneg1 : -(1 : ZMod 2) = 1 := by decide
          rw [map_sub, map_zsmul, map_one]
          change Matrix.map (((n₁ / 2 : ℕ) : ℤ) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) - R) _ = 0
          have hn1_z : (((n₁ : ℤ) / 2 : ℤ) : ZMod 2) = 1 := by
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv, Int.cast_natCast]
            exact zmod2_odd_nat _ hn1_half_odd
          have hx1' : (R 0 0).cast = (1 : ZMod 2) := hx1
          have hadd1 : (1 : ZMod 2) + 1 = 0 := by decide
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.map_apply, ← Int.cast_smul_eq_zsmul (ZMod 4),
              map_sub, map_neg, hn1_z, hx1, hx1', hy0, hz0, hR11, hadd1]
        obtain ⟨b, hb⟩ := (matRep37_props x₂'.1.1 (((n₁ / 2 : ℕ) : ℤ) • 1 - rO)).2.1.mp h1mr_mod2
        -- Now `((n₁/2) : ℤ) • (ω₁ * (c₁ + c₂ * j37)) = 4 • (u₁ * b.1 * t)`!
        have hprod : ((n₁ / 2 : ℕ) : ℤ) • (x₁.1.2 ωK.1 * (c₁ + c₂ * j37)) = (4 : ℤ) • (u₁ * b.1 * t) := by
          have h1 : adjN37 x₁.1.1 x₂'.1.1 u₁ * (x₁.1.2 ωK.1 * (c₁ + c₂ * j37)) = (4 : ℤ) • (b.1 * t) := by
            have hadj_comm : adjN37 x₁.1.1 x₂'.1.1 u₁ * x₁.1.2 ωK.1 = x₂'.1.2 ωK.1 * adjN37 x₁.1.1 x₂'.1.1 u₁ := by
              have h' := congrArg star hu₁_comm; simp only [star_mul] at h'
              have hs1 : star (x₁.1.2 ωK.1) = -x₁.1.2 ωK.1 := by ext <;> simp [hω_re x₁.1.2]
              have hs2 : star (x₂'.1.2 ωK.1) = -x₂'.1.2 ωK.1 := by ext <;> simp [hω_re x₂'.1.2]
              rw [hs1, hs2, mul_neg, neg_mul] at h'
              dsimp only [adjN37]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h']
            calc adjN37 x₁.1.1 x₂'.1.1 u₁ * (x₁.1.2 ωK.1 * (c₁ + c₂ * j37))
                = (x₂'.1.2 ωK.1 * (adjN37 x₁.1.1 x₂'.1.1 u₁ * (u₁ + u₂ * j37))) * adjN37 x₂.1.1 x₂'.1.1 z₂ := by
                    rw [hsum_fac, ← mul_assoc, hadj_comm]; simp only [mul_assoc]
              _ = (x₂'.1.2 ωK.1 * (((n₁ / 2 : ℕ) : ℤ) • (1 : B37) + r)) * adjN37 x₂.1.1 x₂'.1.1 z₂ := by
                    rw [mul_add, adjN37_mul_self_of_nrd hu₁_nrd]
              _ = ((((n₁ / 2 : ℕ) : ℤ) • (1 : B37) - r) * x₂'.1.2 ωK.1) * adjN37 x₂.1.1 x₂'.1.1 z₂ := by
                    rw [mul_add, sub_mul, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul,
                      hωr_anti, neg_mul, sub_eq_add_neg]
              _ = ((2 : ℤ) • b.1) * ((2 : ℤ) • t) := by rw [mul_assoc, hω'_adj]; congr 1
              _ = (4 : ℤ) • (b.1 * t) := by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
          have h2 := congrArg (u₁ * ·) h1
          rw [← mul_assoc, self_mul_adjN37_of_nrd hu₁_nrd, Algebra.smul_mul_assoc, one_mul,
            Algebra.mul_smul_comm, ← mul_assoc u₁ b.1 t] at h2
          exact h2
        have hcop_z : IsCoprime ((n₁ / 2 : ℕ) : ℤ) (4 : ℤ) := by
          rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, show (4 : ℤ).natAbs = 4 by decide]
          exact Nat.Coprime.pow_right 2 (Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨s, hs⟩ ↦ by
            have hodd : (n₁ / 2) % 2 = 1 := Nat.odd_iff.mp hn1_half_odd; omega).symm
        obtain ⟨a_b, b_b, hab⟩ := hcop_z
        have hW_bim : x₁.1.2 ωK.1 * (c₁ + c₂ * j37) ∈ bimodN37 x₁.1.1 x₂.1.1 :=
          O37_mul_bimodN37 _ _ (algHom_mem_O37 hD_neg hD_fund _ _ x₁.2 ωK)
            ((bimodN37 x₁.1.1 x₂.1.1).add_mem hc₁_bim
              (by have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hc₂_bim; rwa [w37_invol] at this))
        refine ⟨a_b • (u₁ * b.1 * t) + b_b • (x₁.1.2 ωK.1 * (c₁ + c₂ * j37)),
          (bimodN37 x₁.1.1 x₂.1.1).add_mem
            ((bimodN37 x₁.1.1 x₂.1.1).zsmul_mem
              (bimodN37_mul_bimodN37_le _ _ _ (bimodN37_mul_O37 _ _ hu₁_bim b.2) ht_bim) a_b)
            ((bimodN37 x₁.1.1 x₂.1.1).zsmul_mem hW_bim b_b), ?_⟩
        calc x₁.1.2 ωK.1 * (c₁ + c₂ * j37) = (1 : ℤ) • _ := (one_zsmul _).symm
          _ = (a_b * ((n₁ / 2 : ℕ) : ℤ) + b_b * 4) • _ := by rw [hab]
          _ = a_b • (((n₁ / 2 : ℕ) : ℤ) • _) + b_b • ((4 : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = (4 : ℤ) • _ := by rw [hprod, smul_add, smul_comm a_b, smul_comm b_b]

/-! #### Sign-flip at `P₀ ∉ T` (`¬ p₀ ∣ n₁`) for odd `p₀`, `P₀ = -4`, and `P₀ = ±8` -/

private lemma odd_prime_gluing_dichotomy_37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp_ne2 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 2)
    (hp_ne37 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 37)
    {i : Fin 3} {δ r : B37} (hδ_O : δ ∈ O37 i) (hr_O : r ∈ O37 i)
    (hδ_re : δ.re = 0) (hr_re : r.re = 0)
    (hδ_nrd : nrd δ = (D.natAbs : ℚ))
    (hδr_anti : δ * r = -r * δ)
    {m n₁ n₂ : ℕ} (hr_nrd : nrd r = ((37 * n₁ * n₂ : ℕ) : ℚ))
    (hsum : n₁ + 37 * n₂ = m * D.natAbs)
    (_hp_ndvd : ¬ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁) :
    let p := GrossTraceLocal.primeOfPrimeDiscr P
    (∃ z ∈ O37 i, (n₁ : ℤ) • δ + δ * r = (p : ℤ) • z) ∨
    (∃ z ∈ O37 i, (n₁ : ℤ) • δ - δ * r = (p : ℤ) • z) := by
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp : (GrossTraceLocal.primeOfPrimeDiscr P).Prime := GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  have hP_dvd_D : P ∣ D := by rw [← GrossGenus.primeDiscrsOf_prod hD_fund]; exact Finset.dvd_prod_of_mem id hP
  have hp_dvd_D : p ∣ D.natAbs := dvd_trans (hkP_eq ▸ dvd_pow_self _ (by omega)) (Int.natAbs_dvd_natAbs.mpr hP_dvd_D)
  -- Express `8 • δ` and `8 • r` as pure-imaginary integer vectors!
  have h8_int : ∀ (j : Fin 3) (x : B37), x ∈ O37 j → x.re = 0 →
      ∃ a b c : ℤ, (8 : ℚ) • x = ⟨0, (a : ℚ), (b : ℚ), (c : ℚ)⟩ := by
    intro j x hx hre
    fin_cases j
    · obtain ⟨w, rfl⟩ := hx; rw [ofCoord_R1] at hre
      refine ⟨8 * w 1 - 2 * w 2 - 4 * w 3, 4 * w 3, 2 * w 2, ?_⟩
      ext <;> simp [ofCoord_R1] <;> [linarith; ring; ring; ring]
    · obtain ⟨w, rfl⟩ := hx; rw [ofCoord_R2] at hre
      refine ⟨3 * w 1 - 7 * w 2 - 6 * w 3, -2 * w 1 - 2 * w 2, -w 1 + w 2 - 2 * w 3, ?_⟩
      ext <;> simp [ofCoord_R2] <;> [linarith; ring; ring; ring]
    · have hx2 : j37Conj x ∈ R2 := (j37Conj_mem_O37_iff 1 x).mpr hx
      obtain ⟨w, hw⟩ := hx2
      have hx_eq : x = j37Conj (ofCoord basisR2 w) := by rw [hw, j37Conj_invol]
      rw [hx_eq] at hre ⊢; rw [ofCoord_R2] at hre
      refine ⟨-(3 * w 1 - 7 * w 2 - 6 * w 3), -2 * w 1 - 2 * w 2, -(-w 1 + w 2 - 2 * w 3), ?_⟩
      ext <;> simp [ofCoord_R2, j37Conj] at hre ⊢ <;> [linarith; ring; ring; ring]
  obtain ⟨a, b, c, h8δ⟩ := h8_int i δ hδ_O hδ_re
  obtain ⟨d, e, f, h8r⟩ := h8_int i r hr_O hr_re
  have habc_sq : 2 * a ^ 2 + 37 * b ^ 2 + 74 * c ^ 2 = 64 * (D.natAbs : ℤ) := by
    have h1 : nrd ((8 : ℚ) • δ) = 64 * nrd δ := by simp [nrd_B37]; ring
    rw [h8δ, nrd_B37, hδ_nrd] at h1; dsimp only at h1
    have hq : ((2 * a ^ 2 + 37 * b ^ 2 + 74 * c ^ 2 : ℤ) : ℚ) = ((64 * (D.natAbs : ℤ) : ℤ) : ℚ) := by
      rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul,
        Int.cast_pow, Int.cast_pow, Int.cast_pow, Int.cast_mul,
        Int.cast_ofNat, Int.cast_ofNat, Int.cast_ofNat, Int.cast_ofNat, Int.cast_natCast]
      linarith
    exact_mod_cast hq
  have hdef_sq : 2 * d ^ 2 + 37 * e ^ 2 + 74 * f ^ 2 = 64 * 37 * (n₁ : ℤ) * (n₂ : ℤ) := by
    have h1 : nrd ((8 : ℚ) • r) = 64 * nrd r := by simp [nrd_B37]; ring
    rw [h8r, nrd_B37, hr_nrd] at h1; dsimp only at h1
    exact_mod_cast (by push_cast at h1 ⊢; linarith :
      ((2 * d ^ 2 + 37 * e ^ 2 + 74 * f ^ 2 : ℤ) : ℚ) = ((64 * 37 * (n₁ : ℤ) * (n₂ : ℤ) : ℤ) : ℚ))
  have hdot : 2 * a * d + 37 * b * e + 74 * c * f = 0 := by
    have hsum0 : ((8 : ℚ) • δ) * ((8 : ℚ) • r) + ((8 : ℚ) • r) * ((8 : ℚ) • δ) = 0 := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        smul_smul, smul_smul, ← smul_add, hδr_anti, neg_mul, neg_add_cancel, smul_zero]
    have hre := congrArg QuaternionAlgebra.re hsum0
    rw [h8δ, h8r] at hre; simp at hre
    exact_mod_cast (by push_cast; linarith : ((2 * a * d + 37 * b * e + 74 * c * f : ℤ) : ℚ) = 0)
  have hp2_ndvd_D : ¬ (p * p ∣ D.natAbs) := by
    intro hp2D
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, hsf⟩ | ⟨hmod, hsf, _⟩
    · exact hp.ne_one (Nat.isUnit_iff.mp (Int.squarefree_natAbs.mpr hsf p hp2D))
    · have hsfN : Squarefree (D / 4).natAbs := Int.squarefree_natAbs.mpr hsf
      have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hmod)
      have hcop : Nat.Coprime (p * p) 4 :=
        (Nat.Coprime.mul_left ((Nat.coprime_primes hp Nat.prime_two).mpr hp_ne2)
          ((Nat.coprime_primes hp Nat.prime_two).mpr hp_ne2)).pow_right 2
      have hdiv : (D / 4).natAbs = D.natAbs / 4 := by omega
      rw [hdiv] at hsfN
      obtain ⟨k, hk⟩ := h4D
      have hp2_4 : p * p ∣ D.natAbs / 4 := by
        rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 4)]
        exact hcop.dvd_of_dvd_mul_left (hk ▸ hp2D)
      exact hp.ne_one (Nat.isUnit_iff.mp (hsfN p hp2_4))
  have habc_nz : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 ∨ (c : ZMod p) ≠ 0 := by
    by_contra hall; push Not at hall; obtain ⟨ha0, hb0, hc0⟩ := hall
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    obtain ⟨c', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0
    have hp2z : (p : ℤ) * (p : ℤ) ∣ 64 * (D.natAbs : ℤ) :=
      ⟨2 * a' ^ 2 + 37 * b' ^ 2 + 74 * c' ^ 2, by linarith⟩
    have hp2n : p * p ∣ 64 * D.natAbs := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp2z)
    have hcop64 : Nat.Coprime (p * p) 64 :=
      (Nat.Coprime.mul_left ((Nat.coprime_primes hp Nat.prime_two).mpr hp_ne2)
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp_ne2)).pow_right 6
    exact hp2_ndvd_D (hcop64.dvd_of_dvd_mul_left hp2n)
  -- Work in `ZMod p`: `64 • (δ * r) = ⟨0, 37*(b*f - c*e), 2*(c*d - a*f), a*e - b*d⟩` is `lam • (8 • δ) (mod p)`!
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hp_ne2 h2
  have h37_ne : (37 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hdvd : p ∣ 37 := (ZMod.natCast_eq_zero_iff 37 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 37)).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hp_ne37 h2
  have habc_m : 2 * (a : ZMod p) ^ 2 + 37 * (b : ZMod p) ^ 2 + 74 * (c : ZMod p) ^ 2 = 0 := by
    have h1 := congrArg (Int.cast (R := ZMod p)) habc_sq
    have hD0 : (D.natAbs : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_D
    have hD_abs0 : ((|D| : ℤ) : ZMod p) = 0 := by rw [← Int.natCast_natAbs, Int.cast_natCast]; exact hD0
    push_cast at h1; rw [hD_abs0, mul_zero] at h1; exact h1
  have hdot_m : 2 * (a : ZMod p) * d + 37 * b * e + 74 * c * f = 0 := by
    have h1 := congrArg (Int.cast (R := ZMod p)) hdot; simpa using h1
  have hdef_m : 2 * (d : ZMod p) ^ 2 + 37 * (e : ZMod p) ^ 2 + 74 * (f : ZMod p) ^ 2 =
      -(8 * (n₁ : ZMod p)) ^ 2 := by
    have h1 := congrArg (Int.cast (R := ZMod p)) hdef_sq
    have hsum_m : (n₁ : ZMod p) + 37 * (n₂ : ZMod p) = 0 := by
      have h2 : ((n₁ + 37 * n₂ : ℕ) : ZMod p) = ((m * D.natAbs : ℕ) : ZMod p) := by rw [hsum]
      have hD0 : (D.natAbs : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_D
      simpa [hD0] using h2
    have h37n2 : 37 * (n₂ : ZMod p) = -(n₁ : ZMod p) := eq_neg_of_add_eq_zero_right hsum_m
    push_cast at h1; rw [h1]; linear_combination (64 * (n₁ : ZMod p)) * h37n2
  set wx : ZMod p := 37 * ((b : ZMod p) * f - c * e)
  set wy : ZMod p := 2 * ((c : ZMod p) * d - a * f)
  set wz : ZMod p := (a : ZMod p) * e - b * d
  have hprop1 : (a : ZMod p) * wy - b * wx = 0 := by
    dsimp only [wx, wy]; linear_combination (c : ZMod p) * hdot_m - (f : ZMod p) * habc_m
  have hprop2' : 2 * ((a : ZMod p) * wz - c * wx) = 0 := by
    dsimp only [wx, wz]; linear_combination -(b : ZMod p) * hdot_m + (e : ZMod p) * habc_m
  have hprop2'' : (a : ZMod p) * wz - c * wx = 0 := (mul_eq_zero.mp hprop2').resolve_left h2_ne
  have hprop3' : 37 * ((b : ZMod p) * wz - c * wy) = 0 := by
    dsimp only [wy, wz]; linear_combination (a : ZMod p) * hdot_m - (d : ZMod p) * habc_m
  have hprop3 : (b : ZMod p) * wz - c * wy = 0 := (mul_eq_zero.mp hprop3').resolve_left h37_ne
  have hlam_ex : ∃ lam : ZMod p, wx = lam * a ∧ wy = lam * b ∧ wz = lam * c := by
    rcases habc_nz with ha | hb | hc
    · refine ⟨wx * (a : ZMod p)⁻¹, by field_simp [ha], ?_, ?_⟩
      · have h1 : (a : ZMod p) * wy = (b : ZMod p) * wx := sub_eq_zero.mp hprop1
        apply mul_left_cancel₀ ha; rw [h1]; field_simp [ha]
      · have h2 : (a : ZMod p) * wz = (c : ZMod p) * wx := sub_eq_zero.mp hprop2''
        apply mul_left_cancel₀ ha; rw [h2]; field_simp [ha]
    · refine ⟨wy * (b : ZMod p)⁻¹, ?_, by field_simp [hb], ?_⟩
      · have h1 : (a : ZMod p) * wy = (b : ZMod p) * wx := sub_eq_zero.mp hprop1
        apply mul_left_cancel₀ hb; rw [← h1]; field_simp [hb]
      · have h3 : (b : ZMod p) * wz = (c : ZMod p) * wy := sub_eq_zero.mp hprop3
        apply mul_left_cancel₀ hb; rw [h3]; field_simp [hb]
    · refine ⟨wz * (c : ZMod p)⁻¹, ?_, ?_, by field_simp [hc]⟩
      · have h2 : (a : ZMod p) * wz = (c : ZMod p) * wx := sub_eq_zero.mp hprop2''
        apply mul_left_cancel₀ hc; rw [← h2]; field_simp [hc]
      · have h3 : (b : ZMod p) * wz = (c : ZMod p) * wy := sub_eq_zero.mp hprop3
        apply mul_left_cancel₀ hc; rw [← h3]; field_simp [hc]
  obtain ⟨lam, hwx, hwy, hwz⟩ := hlam_ex
  have hlam_sq : lam ^ 2 = (8 * (n₁ : ZMod p)) ^ 2 := by
    have hcx : 37 * (wy * f - wz * e) = (8 * (n₁ : ZMod p)) ^ 2 * a := by
      dsimp only [wy, wz]; linear_combination (d : ZMod p) * hdot_m - (a : ZMod p) * hdef_m
    have hcx' : 37 * (wy * f - wz * e) = lam ^ 2 * a := by
      rw [hwy, hwz]
      have hwx' : 37 * ((b : ZMod p) * f - c * e) = lam * a := hwx
      linear_combination lam * hwx'
    have hcy : 2 * (wz * d - wx * f) = (8 * (n₁ : ZMod p)) ^ 2 * b := by
      dsimp only [wx, wz]; linear_combination (e : ZMod p) * hdot_m - (b : ZMod p) * hdef_m
    have hcy' : 2 * (wz * d - wx * f) = lam ^ 2 * b := by
      rw [hwz, hwx]
      have hwy' : 2 * ((c : ZMod p) * d - a * f) = lam * b := hwy
      linear_combination lam * hwy'
    have hcz : wx * e - wy * d = (8 * (n₁ : ZMod p)) ^ 2 * c := by
      dsimp only [wx, wy]; linear_combination (f : ZMod p) * hdot_m - (c : ZMod p) * hdef_m
    have hcz' : wx * e - wy * d = lam ^ 2 * c := by
      rw [hwx, hwy]
      have hwz' : (a : ZMod p) * e - b * d = lam * c := hwz
      linear_combination lam * hwz'
    rcases habc_nz with ha | hb | hc
    · exact mul_right_cancel₀ ha (hcx'.symm.trans hcx)
    · exact mul_right_cancel₀ hb (hcy'.symm.trans hcy)
    · exact mul_right_cancel₀ hc (hcz'.symm.trans hcz)
  -- Now for `s ∈ {1, -1}` with `8 * n₁ + s * lam = 0`, `64 • (n₁ • δ + s • (δ * r))` is divisible by `p` in `ℤ⁴`!
  have hdiv_of_zero : ∀ s : ℤ, 8 * (n₁ : ZMod p) + (s : ZMod p) * lam = 0 →
      ∃ z ∈ O37 i, (n₁ : ℤ) • δ + s • (δ * r) = (p : ℤ) • z := by
    intro s hs0
    have h64 : (64 : ℚ) • ((n₁ : ℤ) • δ + s • (δ * r)) =
        ⟨0, (((8 * (n₁ : ℤ) * a + s * (37 * (b * f - c * e)) : ℤ) : ℚ)),
          (((8 * (n₁ : ℤ) * b + s * (2 * (c * d - a * f)) : ℤ) : ℚ)),
          (((8 * (n₁ : ℤ) * c + s * (a * e - b * d) : ℤ) : ℚ))⟩ := by
      have h64δr : (64 : ℚ) • (δ * r) = ((8 : ℚ) • δ) * ((8 : ℚ) • r) := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
      have h64δ : (64 : ℚ) • ((n₁ : ℤ) • δ) = (8 * (n₁ : ℤ) : ℚ) • ((8 : ℚ) • δ) := by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]; congr 1; push_cast; ring
      have hdot_q : 2 * (a : ℚ) * d + 37 * b * e + 74 * c * f = 0 := by exact_mod_cast hdot
      rw [smul_add, h64δ, smul_comm (64 : ℚ) s, h64δr, h8δ, h8r]
      ext
      · simp [-mul_eq_mul_left_iff, -mul_eq_zero, ← Int.cast_smul_eq_zsmul ℚ]; linear_combination -(s : ℚ) * hdot_q
      · simp [-mul_eq_mul_left_iff, -mul_eq_zero, ← Int.cast_smul_eq_zsmul ℚ]; ring
      · simp [-mul_eq_mul_left_iff, -mul_eq_zero, ← Int.cast_smul_eq_zsmul ℚ]; ring
      · simp [-mul_eq_mul_left_iff, -mul_eq_zero, ← Int.cast_smul_eq_zsmul ℚ]
    have hd1 : (p : ℤ) ∣ 8 * (n₁ : ℤ) * a + s * (37 * (b * f - c * e)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have : 8 * (n₁ : ZMod p) * a + s * wx = (8 * (n₁ : ZMod p) + s * lam) * a := by rw [hwx]; ring
      rw [show 37 * ((b : ZMod p) * f - c * e) = wx from rfl, this, hs0, zero_mul]
    have hd2 : (p : ℤ) ∣ 8 * (n₁ : ℤ) * b + s * (2 * (c * d - a * f)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have : 8 * (n₁ : ZMod p) * b + s * wy = (8 * (n₁ : ZMod p) + s * lam) * b := by rw [hwy]; ring
      rw [show 2 * ((c : ZMod p) * d - a * f) = wy from rfl, this, hs0, zero_mul]
    have hd3 : (p : ℤ) ∣ 8 * (n₁ : ℤ) * c + s * (a * e - b * d) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have : 8 * (n₁ : ZMod p) * c + s * wz = (8 * (n₁ : ZMod p) + s * lam) * c := by rw [hwz]; ring
      rw [show (a : ZMod p) * e - b * d = wz from rfl, this, hs0, zero_mul]
    obtain ⟨t₁, ht₁⟩ := hd1; obtain ⟨t₂, ht₂⟩ := hd2; obtain ⟨t₃, ht₃⟩ := hd3
    -- Note `8 • t ∈ O37 i` for ANY integer vector `t = ⟨0, t₁, t₂, t₃⟩`!
    have h8_mem : ∀ u₁ u₂ u₃ : ℤ, (8 : ℚ) • (⟨0, (u₁ : ℚ), (u₂ : ℚ), (u₃ : ℚ)⟩ : B37) ∈ O37 i := by
      intro u₁ u₂ u₃
      have h8i : (⟨0, 8, 0, 0⟩ : B37) ∈ O37 i := by
        have h : ∀ j : Fin 3, (⟨0, 8, 0, 0⟩ : B37) ∈ O37 j := fun j ↦ by
          fin_cases j
          · exact ⟨![0, 8, 0, 0], by rw [ofCoord_R1]; ext <;> simp⟩
          · exact ⟨![0, 4, -4, -4], by rw [ofCoord_R2]; ext <;> simp <;> norm_num⟩
          · exact (j37Conj_mem_O37_iff 1 _).mp ⟨![0, -4, 4, 4], by rw [ofCoord_R2]; ext <;> simp [j37Conj] <;> norm_num⟩
        exact h i
      have h8j : (⟨0, 0, 8, 0⟩ : B37) ∈ O37 i := by
        have h : ∀ j : Fin 3, (⟨0, 0, 8, 0⟩ : B37) ∈ O37 j := fun j ↦ by
          fin_cases j
          · exact ⟨![-8, 8, 0, 16], by rw [ofCoord_R1]; ext <;> simp <;> norm_num⟩
          · exact ⟨![8, -20, -12, 4], by rw [ofCoord_R2]; ext <;> simp <;> norm_num⟩
          · exact (j37Conj_mem_O37_iff 1 _).mp ⟨![8, -20, -12, 4], by rw [ofCoord_R2]; ext <;> simp [j37Conj] <;> norm_num⟩
        exact h i
      have h8k : (⟨0, 0, 0, 8⟩ : B37) ∈ O37 i := by
        have h : ∀ j : Fin 3, (⟨0, 0, 0, 8⟩ : B37) ∈ O37 j := fun j ↦ by
          fin_cases j
          · exact ⟨![-16, 8, 32, 0], by rw [ofCoord_R1]; ext <;> simp <;> norm_num⟩
          · exact ⟨![16, -12, 12, -20], by rw [ofCoord_R2]; ext <;> simp <;> norm_num⟩
          · exact (j37Conj_mem_O37_iff 1 _).mp ⟨![-16, 12, -12, 20], by rw [ofCoord_R2]; ext <;> simp [j37Conj] <;> norm_num⟩
        exact h i
      have heq : (8 : ℚ) • (⟨0, (u₁ : ℚ), (u₂ : ℚ), (u₃ : ℚ)⟩ : B37) =
          u₁ • (⟨0, 8, 0, 0⟩ : B37) + u₂ • (⟨0, 0, 8, 0⟩ : B37) + u₃ • (⟨0, 0, 0, 8⟩ : B37) := by
        ext <;> simp <;> ring
      rw [heq]
      exact (O37 i).add_mem ((O37 i).add_mem ((O37 i).zsmul_mem h8i u₁) ((O37 i).zsmul_mem h8j u₂))
        ((O37 i).zsmul_mem h8k u₃)
    set W := (n₁ : ℤ) • δ + s • (δ * r)
    have hW_O : W ∈ O37 i := (O37 i).add_mem ((O37 i).zsmul_mem hδ_O n₁) ((O37 i).zsmul_mem ((O37 i).mul_mem hδ_O hr_O) s)
    let t8 : B37 := (8 : ℚ) • (⟨0, (t₁ : ℚ), (t₂ : ℚ), (t₃ : ℚ)⟩ : B37)
    have ht8_O : t8 ∈ O37 i := h8_mem t₁ t₂ t₃
    have h512 : (512 : ℤ) • W = (p : ℤ) • t8 := by
      have h1 := congrArg ((8 : ℚ) • ·) h64
      rw [ht₁, ht₂, ht₃] at h1
      have h2 : (8 : ℚ) • ((64 : ℚ) • W) = (512 : ℤ) • W := by rw [smul_smul, ← Int.cast_smul_eq_zsmul ℚ]; norm_num
      rw [h2] at h1; rw [h1]; ext <;> simp [t8] <;> ring
    have hcop512 : IsCoprime (512 : ℤ) (p : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by
        simpa [Int.natAbs_natCast] using Nat.Coprime.pow_left 9 ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp_ne2)))
    obtain ⟨u, v, huv⟩ := hcop512
    refine ⟨u • t8 + v • W, (O37 i).add_mem ((O37 i).zsmul_mem ht8_O u) ((O37 i).zsmul_mem hW_O v), ?_⟩
    calc W = (1 : ℤ) • W := (one_zsmul W).symm
      _ = (u * 512 + v * (p : ℤ)) • W := by rw [huv]
      _ = u • ((512 : ℤ) • W) + v • ((p : ℤ) • W) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = (p : ℤ) • (u • t8 + v • W) := by rw [h512, smul_comm u (p : ℤ), smul_comm v (p : ℤ), ← smul_add]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlam_sq with hpos | hneg
  · right
    obtain ⟨z, hz, hzeq⟩ := hdiv_of_zero (-1) (by rw [hpos]; simp)
    exact ⟨z, hz, by simpa [sub_eq_add_neg] using hzeq⟩
  · left
    obtain ⟨z, hz, hzeq⟩ := hdiv_of_zero 1 (by rw [hneg]; simp)
    exact ⟨z, hz, by simpa using hzeq⟩

set_option maxHeartbeats 1200000 in
private lemma interior_gluing_not_dvd_flip_37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {P₀ : ℤ} (hP₀ : P₀ ∈ GrossGenus.primeDiscrsOf hD_fund)
    (𝔭₀ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭₀_prime : 𝔭₀.1.IsPrime)
    (h𝔭₀_norm : Ideal.absNorm 𝔭₀.1 = GrossTraceLocal.primeOfPrimeDiscr P₀)
    (h𝔭₀_sq : 𝔭₀.1 * 𝔭₀.1 = Ideal.span {((GrossTraceLocal.primeOfPrimeDiscr P₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    {x₁ x₂ : X37 D}
    {z₁ z₂ : B37}
    (_hz₁_bim : z₁ ∈ bimodN37 x₁.1.1 (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₁).1.1)
    (_hz₂_bim : z₂ ∈ bimodN37 x₂.1.1 (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₂).1.1)
    (hz₁_nrd : nrd z₁ = nrdScaleN37 x₁.1.1 (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₁).1.1 *
      (GrossTraceLocal.primeOfPrimeDiscr P₀ : ℚ))
    (hz₂_nrd : nrd z₂ = nrdScaleN37 x₂.1.1 (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₂).1.1 *
      (GrossTraceLocal.primeOfPrimeDiscr P₀ : ℚ))
    (hz₁_comm : ∀ α, x₁.1.2 α * z₁ = z₁ * (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₁).1.2 α)
    (hz₂_comm : ∀ α, x₂.1.2 α * z₂ = z₂ * (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₂).1.2 α)
    (hz₂_t : ∀ πK ∈ 𝔭₀.1, ∃ t ∈ bimodN37 (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₂).1.1 x₂.1.1,
      x₂.1.2 πK.1 = z₂ * t)
    {c₁ c₂ : B37} (hc₁_bim : c₁ ∈ bimodN37 x₁.1.1 x₂.1.1) (hc₂_bim : c₂ ∈ bimodN37 x₁.1.1 (w37 x₂.1.1))
    (hc₁_comm : x₁.1.2 ⟨0, 1⟩ * c₁ = c₁ * x₂.1.2 ⟨0, 1⟩)
    (hc₂_anti : x₁.1.2 ⟨0, 1⟩ * (c₂ * j37) = -(c₂ * j37) * x₂.1.2 ⟨0, 1⟩)
    {m n₁ n₂ : ℕ}
    (hc₁_nrd : nrd c₁ = nrdScaleN37 x₁.1.1 x₂.1.1 * (n₁ : ℚ))
    (hc₂_nrd : nrd c₂ = nrdScaleN37 x₁.1.1 (w37 x₂.1.1) * (n₂ : ℚ))
    (hsum : n₁ + 37 * n₂ = m * D.natAbs)
    (hp₀_ndvd : ¬ GrossTraceLocal.primeOfPrimeDiscr P₀ ∣ n₁)
    (hc₁'_bim : ((GrossTraceLocal.primeOfPrimeDiscr P₀ : ℚ)⁻¹ •
        (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₁).1.1 z₁ * c₁ * z₂)) ∈
      bimodN37 (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₁).1.1
        (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₂).1.1)
    (hc₂'_bim : ((GrossTraceLocal.primeOfPrimeDiscr P₀ : ℚ)⁻¹ •
        (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₁).1.1 z₁ * c₂ * j37Conj z₂)) ∈
      bimodN37 (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₁).1.1
        (w37 (clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₂).1.1)) :
    let x₁' := clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₁
    let x₂' := clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₂
    let p₀ := GrossTraceLocal.primeOfPrimeDiscr P₀
    let c₁' := (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 x₁'.1.1 z₁ * c₁ * z₂)
    let c₂' := (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 x₁'.1.1 z₁ * c₂ * j37Conj z₂)
    (∃ z ∈ bimodN37 x₁'.1.1 x₂'.1.1, x₁'.1.2 ⟨0, 1⟩ * (c₁' + c₂' * j37) = (P₀.natAbs : ℤ) • z) ↔
    ¬ (∃ z ∈ bimodN37 x₁.1.1 x₂.1.1, x₁.1.2 ⟨0, 1⟩ * (c₁ + c₂ * j37) = (P₀.natAbs : ℤ) • z) := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hP₀_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP₀
  obtain ⟨hp₀, ⟨kP, hkP1, hkP_eq⟩, hP₀_dvd_D, hp₀_dvd_D, hcop_P₀_iff, hp₀_ne37⟩ :=
    primeDiscrsOf_props 37 hD_neg hD_fund hχ37 hP₀
  set p₀ := GrossTraceLocal.primeOfPrimeDiscr P₀
  set x₁' := clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₁
  set x₂' := clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔭₀) x₂
  set c₁' := (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 x₁'.1.1 z₁ * c₁ * z₂)
  set c₂' := (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 x₁'.1.1 z₁ * c₂ * j37Conj z₂)
  have hp₀_ne : (p₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀.ne_zero
  have hcop_n1 : Nat.Coprime n₁ P₀.natAbs := (hcop_P₀_iff n₁).mpr (hp₀.coprime_iff_not_dvd.mpr hp₀_ndvd).symm
  have hcop_n1_z : IsCoprime (n₁ : ℤ) (P₀.natAbs : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by rwa [Int.natAbs_natCast, Int.natAbs_natCast])
  have hc₁'_nrd : nrd c₁' = nrdScaleN37 x₁'.1.1 x₂'.1.1 * (n₁ : ℚ) := by
    dsimp only [c₁']
    have hn_smul : ∀ (a : ℚ) (x : B37), nrd (a • x) = a ^ 2 * nrd x := fun a x ↦ by simp [nrd_B37]; ring
    rw [hn_smul, nrd_mul_B37, nrd_mul_B37, nrd_adjN37, hz₁_nrd, hc₁_nrd, hz₂_nrd]
    have h1 : (nrdScaleN37 x₁.1.1 x₁'.1.1)⁻¹ = nrdScaleN37 x₁'.1.1 x₁.1.1 := by
      have h := nrdScaleN37_mul_symm x₁'.1.1 x₁.1.1; field_simp [(nrdScaleN37_pos x₁.1.1 x₁'.1.1).ne']; linarith
    have h2 : nrdScaleN37 x₁'.1.1 x₁.1.1 * nrdScaleN37 x₁.1.1 x₂.1.1 * nrdScaleN37 x₂.1.1 x₂'.1.1 =
        nrdScaleN37 x₁'.1.1 x₂'.1.1 := by
      rw [nrdScaleN37_mul_eq, nrdScaleN37_mul_eq]
    rw [← h2, ← h1]; field_simp [hp₀_ne, (nrdScaleN37_pos x₁.1.1 x₁'.1.1).ne']
  have hc₁'_comm : x₁'.1.2 ⟨0, 1⟩ * c₁' = c₁' * x₂'.1.2 ⟨0, 1⟩ := by
    have hadj_comm : x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 x₁'.1.1 z₁ = adjN37 x₁.1.1 x₁'.1.1 z₁ * x₁.1.2 ⟨0, 1⟩ := by
      have h1 := hz₁_comm ⟨0, 1⟩
      have h2 : (p₀ : ℤ) • (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 x₁'.1.1 z₁) =
          (p₀ : ℤ) • (adjN37 x₁.1.1 x₁'.1.1 z₁ * x₁.1.2 ⟨0, 1⟩) := by
        calc (p₀ : ℤ) • (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 x₁'.1.1 z₁)
            = adjN37 x₁.1.1 x₁'.1.1 z₁ * (z₁ * x₁'.1.2 ⟨0, 1⟩) * adjN37 x₁.1.1 x₁'.1.1 z₁ := by
                rw [← mul_assoc (adjN37 _ _ _), adjN37_mul_self_of_nrd hz₁_nrd, Algebra.smul_mul_assoc, one_mul]
                exact (Algebra.smul_mul_assoc _ _ _).symm
          _ = adjN37 x₁.1.1 x₁'.1.1 z₁ * (x₁.1.2 ⟨0, 1⟩ * z₁) * adjN37 x₁.1.1 x₁'.1.1 z₁ := by rw [← h1]
          _ = adjN37 x₁.1.1 x₁'.1.1 z₁ * x₁.1.2 ⟨0, 1⟩ * (z₁ * adjN37 x₁.1.1 x₁'.1.1 z₁) := by simp only [mul_assoc]
          _ = (p₀ : ℤ) • (adjN37 x₁.1.1 x₁'.1.1 z₁ * x₁.1.2 ⟨0, 1⟩) := by
                rw [self_mul_adjN37_of_nrd hz₁_nrd, Algebra.mul_smul_comm, mul_one]
      have h3 : (p₀ : ℚ) • (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 x₁'.1.1 z₁) =
          (p₀ : ℚ) • (adjN37 x₁.1.1 x₁'.1.1 z₁ * x₁.1.2 ⟨0, 1⟩) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
      have h4 := congrArg ((p₀ : ℚ)⁻¹ • ·) h3; simpa [smul_smul, hp₀_ne] using h4
    dsimp only [c₁']
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
    calc x₁'.1.2 ⟨0, 1⟩ * (adjN37 x₁.1.1 x₁'.1.1 z₁ * c₁ * z₂)
        = (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 x₁'.1.1 z₁) * c₁ * z₂ := by simp only [mul_assoc]
      _ = adjN37 x₁.1.1 x₁'.1.1 z₁ * (x₁.1.2 ⟨0, 1⟩ * c₁) * z₂ := by rw [hadj_comm]; simp only [mul_assoc]
      _ = adjN37 x₁.1.1 x₁'.1.1 z₁ * c₁ * (x₂.1.2 ⟨0, 1⟩ * z₂) := by rw [hc₁_comm]; simp only [mul_assoc]
      _ = adjN37 x₁.1.1 x₁'.1.1 z₁ * c₁ * z₂ * x₂'.1.2 ⟨0, 1⟩ := by rw [hz₂_comm ⟨0, 1⟩]; simp only [mul_assoc]
  -- Define `r = adj c₁ * (c₂ * j37) ∈ O37 x₂.1.1` and `r' = adj c₁' * (c₂' * j37) ∈ O37 x₂'.1.1`!
  set δ₁ := x₁.1.2 ⟨0, 1⟩; set δ₂ := x₂.1.2 ⟨0, 1⟩
  set δ₁' := x₁'.1.2 ⟨0, 1⟩; set δ₂' := x₂'.1.2 ⟨0, 1⟩
  set r : B37 := adjN37 x₁.1.1 x₂.1.1 c₁ * (c₂ * j37)
  set r' : B37 := adjN37 x₁'.1.1 x₂'.1.1 c₁' * (c₂' * j37)
  have hδ_re : ∀ φ : K →ₐ[ℚ] B37, (φ ⟨0, 1⟩).re = 0 := fun φ ↦ by
    have hsq := phi_delta_sq φ
    have hre := congrArg QuaternionAlgebra.re hsq
    have hi := congrArg QuaternionAlgebra.imI hsq
    have hj := congrArg QuaternionAlgebra.imJ hsq
    have hk := congrArg QuaternionAlgebra.imK hsq
    simp at hre hi hj hk
    by_contra hne
    have h1 := (mul_eq_zero.mp (by linarith : (φ ⟨0, 1⟩).re * (φ ⟨0, 1⟩).imI = 0)).resolve_left hne
    have h2 := (mul_eq_zero.mp (by linarith : (φ ⟨0, 1⟩).re * (φ ⟨0, 1⟩).imJ = 0)).resolve_left hne
    have h3 := (mul_eq_zero.mp (by linarith : (φ ⟨0, 1⟩).re * (φ ⟨0, 1⟩).imK = 0)).resolve_left hne
    rw [h1, h2, h3] at hre; have : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    nlinarith [sq_nonneg (φ ⟨0, 1⟩).re]
  have hδ_O37 : ∀ x : X37 D, x.1.2 ⟨0, 1⟩ ∈ O37 x.1.1 := fun x ↦ by
    have h2ω : (2 : ℚ) • x.1.2 (omegaD D) - ((D : ℚ) : B37) = x.1.2 ⟨0, 1⟩ := by
      have := congrArg x.1.2 (two_smul_omegaD_sub_D (D := D))
      rw [map_sub, map_smul] at this
      have hD_map : x.1.2 ((D : ℚ) : K) = ((D : ℚ) : B37) := by
        change x.1.2 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B37); rw [AlgHom.commutes]; ext <;> simp
      rwa [hD_map] at this
    rw [← h2ω, show (2 : ℚ) • x.1.2 (omegaD D) = (2 : ℤ) • x.1.2 (omegaD D) by norm_cast,
      show ((D : ℚ) : B37) = (D : B37) by norm_cast]
    exact (O37 x.1.1).sub_mem ((O37 x.1.1).zsmul_mem x.2 2) (intCast_mem (O37 x.1.1) D)
  have hr_O37 : r ∈ O37 x₂.1.1 := by
    rw [← bimodN37_self_eq_O37]
    exact bimodN37_mul_bimodN37_le _ _ _ (adjN37_mem_bimodN37 _ _ hc₁_bim)
      (by have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hc₂_bim; rwa [w37_invol] at this)
  have hr'_O37 : r' ∈ O37 x₂'.1.1 := by
    rw [← bimodN37_self_eq_O37]
    exact bimodN37_mul_bimodN37_le _ _ _ (adjN37_mem_bimodN37 _ _ hc₁'_bim)
      (by have := bimodN37_mul_j37 x₁'.1.1 (w37 x₂'.1.1) hc₂'_bim; rwa [w37_invol] at this)
  have hr_nrd : nrd r = ((37 * n₁ * n₂ : ℕ) : ℚ) := by
    rw [nrd_mul_B37, nrd_adjN37, hc₁_nrd, nrd_mul_B37, hc₂_nrd, nrd_j37, nrdScaleN37_w37_right]
    have hne := (nrdScaleN37_pos x₁.1.1 x₂.1.1).ne'; push_cast; field_simp [hne]
  have hδ₂r_anti : δ₂ * r = -r * δ₂ := by
    have hadj : adjN37 x₁.1.1 x₂.1.1 c₁ * δ₁ = δ₂ * adjN37 x₁.1.1 x₂.1.1 c₁ := by
      have h1 := congrArg star hc₁_comm; simp only [star_mul] at h1
      have hs1 : star δ₁ = -δ₁ := by ext <;> simp [δ₁, hδ_re x₁.1.2]
      have hs2 : star δ₂ = -δ₂ := by ext <;> simp [δ₂, hδ_re x₂.1.2]
      rw [hs1, hs2, mul_neg, neg_mul] at h1
      dsimp only [adjN37]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h1]
    calc δ₂ * r = (δ₂ * adjN37 x₁.1.1 x₂.1.1 c₁) * (c₂ * j37) := (mul_assoc _ _ _).symm
      _ = adjN37 x₁.1.1 x₂.1.1 c₁ * (δ₁ * (c₂ * j37)) := by rw [← hadj, mul_assoc]
      _ = -r * δ₂ := by rw [hc₂_anti]; simp only [r, mul_neg, neg_mul, mul_assoc]
  have hr_re : r.re = 0 := by
    have hsum0 : δ₂ * r + r * δ₂ = 0 := by rw [hδ₂r_anti, neg_mul, neg_add_cancel]
    have hi := congrArg QuaternionAlgebra.imI hsum0
    have hj := congrArg QuaternionAlgebra.imJ hsum0
    have hk := congrArg QuaternionAlgebra.imK hsum0
    simp [δ₂, hδ_re x₂.1.2] at hi hj hk
    have h1 : r.re * δ₂.imI = 0 := by dsimp only [δ₂]; linarith
    have h2 : r.re * δ₂.imJ = 0 := by dsimp only [δ₂]; linarith
    have h3 : r.re * δ₂.imK = 0 := by dsimp only [δ₂]; linarith
    have hsq : r.re ^ 2 * (2 * δ₂.imI ^ 2 + 37 * δ₂.imJ ^ 2 + 74 * δ₂.imK ^ 2) = 0 := by
      linear_combination (2 * r.re * δ₂.imI) * h1 + (37 * r.re * δ₂.imJ) * h2 + (74 * r.re * δ₂.imK) * h3
    have hdn : 2 * δ₂.imI ^ 2 + 37 * δ₂.imJ ^ 2 + 74 * δ₂.imK ^ 2 = (D.natAbs : ℚ) := by
      have h := nrd_algHom_B37 hD_neg x₂.1.2 ⟨0, 1⟩
      have hD_abs : -(D : ℚ) = (D.natAbs : ℚ) := by
        have h1 : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
        have h2 : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h1]
        rw [Int.cast_natCast, Int.cast_neg] at h2; exact h2.symm
      rw [nrd_B37, hδ_re x₂.1.2] at h
      simp only [zero_pow (by decide : 2 ≠ 0), one_pow, mul_one, zero_sub, zero_add] at h
      rw [hD_abs] at h; exact h
    rw [hdn] at hsq
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne)))
  have hr'_eq : r' = (p₀ : ℚ)⁻¹ • (adjN37 x₂.1.1 x₂'.1.1 z₂ * r * z₂) := by
    have hj_conj : j37Conj z₂ * j37 = j37 * z₂ := by
      rw [j37Conj_eq, mul_assoc, invB37_mul j37_ne_zero, mul_one]
    have hadj_c1' : adjN37 x₁'.1.1 x₂'.1.1 c₁' = (p₀ : ℚ)⁻¹ • (adjN37 x₂.1.1 x₂'.1.1 z₂ * adjN37 x₁.1.1 x₂.1.1 c₁ * z₁) := by
      dsimp only [adjN37, c₁']
      simp only [star_smul_B37, star_mul, star_star, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, mul_assoc]
      congr 1
      have hsc : nrdScaleN37 x₁'.1.1 x₂'.1.1 = (nrdScaleN37 x₁.1.1 x₁'.1.1)⁻¹ * nrdScaleN37 x₁.1.1 x₂.1.1 * nrdScaleN37 x₂.1.1 x₂'.1.1 := by
        have h1 : (nrdScaleN37 x₁.1.1 x₁'.1.1)⁻¹ = nrdScaleN37 x₁'.1.1 x₁.1.1 := by
          have h := nrdScaleN37_mul_symm x₁'.1.1 x₁.1.1; field_simp [(nrdScaleN37_pos x₁.1.1 x₁'.1.1).ne']; linarith
        rw [h1, nrdScaleN37_mul_eq, nrdScaleN37_mul_eq]
      rw [hsc]; field_simp [(nrdScaleN37_pos x₁.1.1 x₁'.1.1).ne', (nrdScaleN37_pos x₁.1.1 x₂.1.1).ne',
        (nrdScaleN37_pos x₂.1.1 x₂'.1.1).ne', hp₀_ne]
    rw [show r' = adjN37 x₁'.1.1 x₂'.1.1 c₁' * (c₂' * j37) from rfl, hadj_c1']
    dsimp only [c₂']
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      mul_assoc _ _ j37, hj_conj]
    have hmid : adjN37 x₂.1.1 x₂'.1.1 z₂ * adjN37 x₁.1.1 x₂.1.1 c₁ * z₁ *
        (adjN37 x₁.1.1 x₁'.1.1 z₁ * c₂ * (j37 * z₂)) =
        (p₀ : ℚ) • (adjN37 x₂.1.1 x₂'.1.1 z₂ * r * z₂) := by
      calc adjN37 x₂.1.1 x₂'.1.1 z₂ * adjN37 x₁.1.1 x₂.1.1 c₁ * z₁ *
            (adjN37 x₁.1.1 x₁'.1.1 z₁ * c₂ * (j37 * z₂))
          = adjN37 x₂.1.1 x₂'.1.1 z₂ * adjN37 x₁.1.1 x₂.1.1 c₁ * (z₁ * adjN37 x₁.1.1 x₁'.1.1 z₁) * (c₂ * j37) * z₂ := by
              simp only [mul_assoc]
        _ = (p₀ : ℚ) • (adjN37 x₂.1.1 x₂'.1.1 z₂ * r * z₂) := by
              rw [self_mul_adjN37_of_nrd hz₁_nrd, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast,
                Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
              simp only [r, mul_assoc]
    rw [hmid, smul_smul]; congr 1; field_simp [hp₀_ne]
  -- Equivalence between gluing in `bimod` and gluing in `O37` via `adj c₁`!
  have hred : (∃ z ∈ bimodN37 x₁.1.1 x₂.1.1, δ₁ * (c₁ + c₂ * j37) = (P₀.natAbs : ℤ) • z) ↔
      (∃ u ∈ O37 x₂.1.1, (n₁ : ℤ) • δ₂ + δ₂ * r = (P₀.natAbs : ℤ) • u) := by
    have hadj : adjN37 x₁.1.1 x₂.1.1 c₁ * (δ₁ * (c₁ + c₂ * j37)) = (n₁ : ℤ) • δ₂ + δ₂ * r := by
      have hadj_δ : adjN37 x₁.1.1 x₂.1.1 c₁ * δ₁ = δ₂ * adjN37 x₁.1.1 x₂.1.1 c₁ := by
        have h1 := congrArg star hc₁_comm; simp only [star_mul] at h1
        have hs1 : star δ₁ = -δ₁ := by ext <;> simp [δ₁, hδ_re x₁.1.2]
        have hs2 : star δ₂ = -δ₂ := by ext <;> simp [δ₂, hδ_re x₂.1.2]
        rw [hs1, hs2, mul_neg, neg_mul] at h1
        dsimp only [adjN37]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h1]
      calc adjN37 x₁.1.1 x₂.1.1 c₁ * (δ₁ * (c₁ + c₂ * j37))
          = δ₂ * (adjN37 x₁.1.1 x₂.1.1 c₁ * c₁ + adjN37 x₁.1.1 x₂.1.1 c₁ * (c₂ * j37)) := by
              rw [← mul_assoc, hadj_δ, mul_assoc, mul_add]
        _ = (n₁ : ℤ) • δ₂ + δ₂ * r := by
              rw [adjN37_mul_self_of_nrd hc₁_nrd, mul_add, Algebra.mul_smul_comm, mul_one]
    constructor
    · rintro ⟨z, hz, hz_eq⟩
      refine ⟨adjN37 x₁.1.1 x₂.1.1 c₁ * z, (bimodN37_self_eq_O37 _ _).mp
        (bimodN37_mul_bimodN37_le _ _ _ (adjN37_mem_bimodN37 _ _ hc₁_bim) hz), ?_⟩
      rw [← hadj, hz_eq, Algebra.mul_smul_comm]
    · rintro ⟨u, hu, hu_eq⟩
      have hprod : (n₁ : ℤ) • (δ₁ * (c₁ + c₂ * j37)) = (P₀.natAbs : ℤ) • (c₁ * u) := by
        have h1 := congrArg (c₁ * ·) (hadj.trans hu_eq)
        rw [← mul_assoc, self_mul_adjN37_of_nrd hc₁_nrd, Algebra.smul_mul_assoc, one_mul,
          Algebra.mul_smul_comm] at h1
        exact h1
      obtain ⟨a_b, b_b, hab⟩ := hcop_n1_z
      have hW_bim : δ₁ * (c₁ + c₂ * j37) ∈ bimodN37 x₁.1.1 x₂.1.1 :=
        O37_mul_bimodN37 _ _ (hδ_O37 x₁) ((bimodN37 x₁.1.1 x₂.1.1).add_mem hc₁_bim
          (by have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hc₂_bim; rwa [w37_invol] at this))
      refine ⟨a_b • (c₁ * u) + b_b • (δ₁ * (c₁ + c₂ * j37)),
        (bimodN37 x₁.1.1 x₂.1.1).add_mem
          ((bimodN37 x₁.1.1 x₂.1.1).zsmul_mem (bimodN37_mul_O37 _ _ hc₁_bim hu) a_b)
          ((bimodN37 x₁.1.1 x₂.1.1).zsmul_mem hW_bim b_b), ?_⟩
      calc δ₁ * (c₁ + c₂ * j37) = (1 : ℤ) • _ := (one_zsmul _).symm
        _ = (a_b * (n₁ : ℤ) + b_b * (P₀.natAbs : ℤ)) • _ := by rw [hab]
        _ = a_b • ((n₁ : ℤ) • _) + b_b • ((P₀.natAbs : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (P₀.natAbs : ℤ) • _ := by rw [hprod, smul_add, smul_comm a_b, smul_comm b_b]
  have hred' : (∃ z ∈ bimodN37 x₁'.1.1 x₂'.1.1, δ₁' * (c₁' + c₂' * j37) = (P₀.natAbs : ℤ) • z) ↔
      (∃ u ∈ O37 x₂'.1.1, (n₁ : ℤ) • δ₂' + δ₂' * r' = (P₀.natAbs : ℤ) • u) := by
    have hadj : adjN37 x₁'.1.1 x₂'.1.1 c₁' * (δ₁' * (c₁' + c₂' * j37)) = (n₁ : ℤ) • δ₂' + δ₂' * r' := by
      have hadj_δ : adjN37 x₁'.1.1 x₂'.1.1 c₁' * δ₁' = δ₂' * adjN37 x₁'.1.1 x₂'.1.1 c₁' := by
        have h1 := congrArg star hc₁'_comm; simp only [star_mul] at h1
        have hs1 : star δ₁' = -δ₁' := by ext <;> simp [δ₁', hδ_re x₁'.1.2]
        have hs2 : star δ₂' = -δ₂' := by ext <;> simp [δ₂', hδ_re x₂'.1.2]
        rw [hs1, hs2, mul_neg, neg_mul] at h1
        dsimp only [adjN37]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h1]
      calc adjN37 x₁'.1.1 x₂'.1.1 c₁' * (δ₁' * (c₁' + c₂' * j37))
          = δ₂' * (adjN37 x₁'.1.1 x₂'.1.1 c₁' * c₁' + adjN37 x₁'.1.1 x₂'.1.1 c₁' * (c₂' * j37)) := by
              rw [← mul_assoc, hadj_δ, mul_assoc, mul_add]
        _ = (n₁ : ℤ) • δ₂' + δ₂' * r' := by
              rw [adjN37_mul_self_of_nrd hc₁'_nrd, mul_add, Algebra.mul_smul_comm, mul_one]
    constructor
    · rintro ⟨z, hz, hz_eq⟩
      refine ⟨adjN37 x₁'.1.1 x₂'.1.1 c₁' * z, (bimodN37_self_eq_O37 _ _).mp
        (bimodN37_mul_bimodN37_le _ _ _ (adjN37_mem_bimodN37 _ _ hc₁'_bim) hz), ?_⟩
      rw [← hadj, hz_eq, Algebra.mul_smul_comm]
    · rintro ⟨u, hu, hu_eq⟩
      have hprod : (n₁ : ℤ) • (δ₁' * (c₁' + c₂' * j37)) = (P₀.natAbs : ℤ) • (c₁' * u) := by
        have h1 := congrArg (c₁' * ·) (hadj.trans hu_eq)
        rw [← mul_assoc, self_mul_adjN37_of_nrd hc₁'_nrd, Algebra.smul_mul_assoc, one_mul,
          Algebra.mul_smul_comm] at h1
        exact h1
      obtain ⟨a_b, b_b, hab⟩ := hcop_n1_z
      have hW_bim : δ₁' * (c₁' + c₂' * j37) ∈ bimodN37 x₁'.1.1 x₂'.1.1 :=
        O37_mul_bimodN37 _ _ (hδ_O37 x₁') ((bimodN37 x₁'.1.1 x₂'.1.1).add_mem hc₁'_bim
          (by have := bimodN37_mul_j37 x₁'.1.1 (w37 x₂'.1.1) hc₂'_bim; rwa [w37_invol] at this))
      refine ⟨a_b • (c₁' * u) + b_b • (δ₁' * (c₁' + c₂' * j37)),
        (bimodN37 x₁'.1.1 x₂'.1.1).add_mem
          ((bimodN37 x₁'.1.1 x₂'.1.1).zsmul_mem (bimodN37_mul_O37 _ _ hc₁'_bim hu) a_b)
          ((bimodN37 x₁'.1.1 x₂'.1.1).zsmul_mem hW_bim b_b), ?_⟩
      calc δ₁' * (c₁' + c₂' * j37) = (1 : ℤ) • _ := (one_zsmul _).symm
        _ = (a_b * (n₁ : ℤ) + b_b * (P₀.natAbs : ℤ)) • _ := by rw [hab]
        _ = a_b • ((n₁ : ℤ) • _) + b_b • ((P₀.natAbs : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (P₀.natAbs : ℤ) • _ := by rw [hprod, smul_add, smul_comm a_b, smul_comm b_b]
  dsimp only
  rw [hred, hred']
  -- Now split into odd `p₀ ≠ 2` vs even `p₀ = 2` (`P₀ = -4` or `P₀ = ±8`)!
  by_cases hp_odd : p₀ ≠ 2
  · have hP_abs : P₀.natAbs = p₀ := by
      rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP₀_pd with hev | ⟨q, hq, _, rfl⟩
      · exfalso
        have h2P : 2 ∣ P₀.natAbs := by
          rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl <;> decide
        rw [hkP_eq] at h2P
        exact hp_odd ((Nat.dvd_prime hp₀).mp (Nat.prime_two.dvd_of_dvd_pow h2P) |>.resolve_left (by decide) |>.symm)
      · rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs] at hkP_eq ⊢
        exact ((Nat.dvd_prime hq).mp (hkP_eq ▸ dvd_pow_self p₀ (by omega)) |>.resolve_left hp₀.ne_one).symm
    rw [hP_abs]
    have hδ_int : IsIntegral ℤ (⟨0, 1⟩ : K) := by
      rw [mem_O_K_iff_exists_int hD_neg hD_fund]
      refine ⟨-D, 2, ?_⟩
      ext <;> simp [omegaD, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
    let δK : 𝓞 K := ⟨⟨0, 1⟩, hδ_int⟩
    have hδ_mem : δK ∈ 𝔭₀.1 := by
      have hsq : δK * δK = (D : 𝓞 K) := by
        apply Subtype.ext; change (⟨0, 1⟩ : K) * ⟨0, 1⟩ = (D : K)
        dsimp only [K]; ext <;> simp [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
      have hp_mem : (p₀ : 𝓞 K) ∈ 𝔭₀.1 := by
        have : Ideal.span {(p₀ : 𝓞 K)} ≤ 𝔭₀.1 := by rw [← h𝔭₀_sq]; exact Ideal.mul_le_left
        exact this (Ideal.subset_span rfl)
      obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr hp₀_dvd_D
      have hsq_mem : δK * δK ∈ 𝔭₀.1 := by
        rw [hsq, show (D : 𝓞 K) = (p₀ : 𝓞 K) * (k : 𝓞 K) by exact_mod_cast hk]
        exact 𝔭₀.1.mul_mem_right _ hp_mem
      rcases h𝔭₀_prime.mem_or_mem hsq_mem with h | h <;> exact h
    obtain ⟨t, ht_bim, ht_eq⟩ := hz₂_t δK hδ_mem
    have hδ₂'_eq : δ₂' = t * z₂ := by
      have h1 : z₂ * δ₂' = z₂ * (t * z₂) := by rw [← hz₂_comm ⟨0, 1⟩, ht_eq, mul_assoc]
      have h2 := congrArg (adjN37 x₂.1.1 x₂'.1.1 z₂ * ·) h1
      rw [← mul_assoc, ← mul_assoc, adjN37_mul_self_of_nrd hz₂_nrd, Algebra.smul_mul_assoc, one_mul,
        Algebra.smul_mul_assoc, one_mul] at h2
      have h3 : (p₀ : ℚ) • δ₂' = (p₀ : ℚ) • (t * z₂) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
      have h4 := congrArg ((p₀ : ℚ)⁻¹ • ·) h3; simpa [smul_smul, hp₀_ne] using h4
    have hδ₂'_r' : δ₂' * r' = t * r * z₂ := by
      rw [hδ₂'_eq, hr'_eq, Algebra.mul_smul_comm]
      calc (p₀ : ℚ)⁻¹ • (t * z₂ * (adjN37 x₂.1.1 x₂'.1.1 z₂ * r * z₂))
          = (p₀ : ℚ)⁻¹ • (t * (z₂ * adjN37 x₂.1.1 x₂'.1.1 z₂) * r * z₂) := by simp only [mul_assoc]
        _ = t * r * z₂ := by
              rw [self_mul_adjN37_of_nrd hz₂_nrd, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast,
                Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
                smul_smul, inv_mul_cancel₀ hp₀_ne, one_smul]
    have ht_nrd : nrd t = nrdScaleN37 x₂'.1.1 x₂.1.1 * ((D.natAbs / p₀ : ℕ) : ℚ) := by
      have h1 := congrArg nrd ht_eq
      have hD_abs : nrd δ₂ = (D.natAbs : ℚ) := by
        rw [nrd_algHom_B37 hD_neg x₂.1.2 ⟨0, 1⟩]
        have h' : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
        have h'' : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h']
        rw [Int.cast_natCast, Int.cast_neg] at h''; simp [h'']
      rw [hD_abs, nrd_mul_B37, hz₂_nrd] at h1
      have hDq : (D.natAbs : ℚ) = (p₀ : ℚ) * ((D.natAbs / p₀ : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hp₀_dvd_D).symm
      rw [hDq] at h1
      have hsc : (nrdScaleN37 x₂.1.1 x₂'.1.1)⁻¹ = nrdScaleN37 x₂'.1.1 x₂.1.1 := by
        have h := nrdScaleN37_mul_symm x₂'.1.1 x₂.1.1; field_simp [(nrdScaleN37_pos x₂.1.1 x₂'.1.1).ne']; linarith
      have h2 : nrdScaleN37 x₂.1.1 x₂'.1.1 * nrd t = ((D.natAbs / p₀ : ℕ) : ℚ) := by
        apply mul_left_cancel₀ hp₀_ne; linarith
      have h3 := congrArg (nrdScaleN37 x₂'.1.1 x₂.1.1 * ·) h2
      rw [← mul_assoc, nrdScaleN37_mul_symm, one_mul] at h3; exact h3
    have hcop_t : IsCoprime ((D.natAbs / p₀ : ℕ) : ℤ) (p₀ : ℤ) := by
      refine Int.isCoprime_iff_nat_coprime.mpr (by
        rw [Int.natAbs_natCast, Int.natAbs_natCast]
        refine (hp₀.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
        obtain ⟨k, hk⟩ := hp₀_dvd_D
        rw [hk, Nat.mul_div_cancel_left k hp₀.pos] at hd
        obtain ⟨s, rfl⟩ := hd
        have hp2D : p₀ * p₀ ∣ D.natAbs := ⟨s, by rw [hk]; ring⟩
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, hsf⟩ | ⟨hmod, hsf, _⟩
        · exact hp₀.ne_one (Nat.isUnit_iff.mp (Int.squarefree_natAbs.mpr hsf p₀ hp2D))
        · have hsfN : Squarefree (D / 4).natAbs := Int.squarefree_natAbs.mpr hsf
          have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hmod)
          have hcop4 : Nat.Coprime (p₀ * p₀) 4 :=
            (Nat.Coprime.mul_left ((Nat.coprime_primes hp₀ Nat.prime_two).mpr hp_odd)
              ((Nat.coprime_primes hp₀ Nat.prime_two).mpr hp_odd)).pow_right 2
          rw [show (D / 4).natAbs = D.natAbs / 4 by omega] at hsfN
          obtain ⟨q, hq⟩ := h4D
          have hp2_4 : p₀ * p₀ ∣ D.natAbs / 4 := by
            rw [hq, Nat.mul_div_cancel_left q (by decide : 0 < 4)]
            exact hcop4.dvd_of_dvd_mul_left (hq ▸ hp2D)
          exact hp₀.ne_one (Nat.isUnit_iff.mp (hsfN p₀ hp2_4)))
    -- Exact transport: `t * (n₁ • δ₂ + s • (δ₂ * r)) * adj t = (|D|/p₀) • (n₁ • δ₂' - s • (δ₂' * r'))`!
    have htrans : ∀ s : ℤ,
        t * ((n₁ : ℤ) • δ₂ + s • (δ₂ * r)) * adjN37 x₂'.1.1 x₂.1.1 t =
        ((D.natAbs / p₀ : ℕ) : ℤ) • ((n₁ : ℤ) • δ₂' + (-s) • (δ₂' * r')) := fun s ↦ by
      have h1 : (n₁ : ℤ) • δ₂ + s • (δ₂ * r) = (n₁ : ℤ) • (z₂ * t) - s • (r * (z₂ * t)) := by
        rw [← ht_eq, hδ₂r_anti, neg_mul, smul_neg, sub_eq_add_neg]
      rw [h1, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have ha : t * (z₂ * t) * adjN37 x₂'.1.1 x₂.1.1 t = ((D.natAbs / p₀ : ℕ) : ℤ) • δ₂' := by
        calc t * (z₂ * t) * adjN37 x₂'.1.1 x₂.1.1 t = (t * z₂) * (t * adjN37 x₂'.1.1 x₂.1.1 t) := by simp only [mul_assoc]
          _ = ((D.natAbs / p₀ : ℕ) : ℤ) • δ₂' := by rw [← hδ₂'_eq, self_mul_adjN37_of_nrd ht_nrd, Algebra.mul_smul_comm, mul_one]
      have hb : t * (r * (z₂ * t)) * adjN37 x₂'.1.1 x₂.1.1 t = ((D.natAbs / p₀ : ℕ) : ℤ) • (δ₂' * r') := by
        calc t * (r * (z₂ * t)) * adjN37 x₂'.1.1 x₂.1.1 t = (t * r * z₂) * (t * adjN37 x₂'.1.1 x₂.1.1 t) := by simp only [mul_assoc]
          _ = ((D.natAbs / p₀ : ℕ) : ℤ) • (δ₂' * r') := by rw [← hδ₂'_r', self_mul_adjN37_of_nrd ht_nrd, Algebra.mul_smul_comm, mul_one]
      rw [ha, hb, smul_comm (n₁ : ℤ), smul_comm s, ← smul_sub, sub_eq_add_neg, ← _root_.neg_smul]
    have hmap_sign : ∀ s : ℤ,
        (∃ u ∈ O37 x₂.1.1, (n₁ : ℤ) • δ₂ + s • (δ₂ * r) = (p₀ : ℤ) • u) →
        (∃ u' ∈ O37 x₂'.1.1, (n₁ : ℤ) • δ₂' + (-s) • (δ₂' * r') = (p₀ : ℤ) • u') := by
      rintro s ⟨u, hu, hu_eq⟩
      set W' := (n₁ : ℤ) • δ₂' + (-s) • (δ₂' * r')
      have hW'_O : W' ∈ O37 x₂'.1.1 :=
        (O37 x₂'.1.1).add_mem ((O37 x₂'.1.1).zsmul_mem (hδ_O37 x₂') n₁)
          ((O37 x₂'.1.1).zsmul_mem ((O37 x₂'.1.1).mul_mem (hδ_O37 x₂') hr'_O37) (-s))
      have hmul : ((D.natAbs / p₀ : ℕ) : ℤ) • W' = (p₀ : ℤ) • (t * u * adjN37 x₂'.1.1 x₂.1.1 t) := by
        rw [← htrans s, hu_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have htu_O : t * u * adjN37 x₂'.1.1 x₂.1.1 t ∈ O37 x₂'.1.1 :=
        (bimodN37_self_eq_O37 _ _).mp (bimodN37_mul_bimodN37_le _ _ _ (bimodN37_mul_O37 _ _ ht_bim hu)
          (adjN37_mem_bimodN37 _ _ ht_bim))
      obtain ⟨a_b, b_b, hab⟩ := hcop_t
      refine ⟨a_b • (t * u * adjN37 x₂'.1.1 x₂.1.1 t) + b_b • W',
        (O37 x₂'.1.1).add_mem ((O37 x₂'.1.1).zsmul_mem htu_O a_b) ((O37 x₂'.1.1).zsmul_mem hW'_O b_b), ?_⟩
      calc W' = (1 : ℤ) • W' := (one_zsmul W').symm
        _ = (a_b * ((D.natAbs / p₀ : ℕ) : ℤ) + b_b * (p₀ : ℤ)) • W' := by rw [hab]
        _ = a_b • (((D.natAbs / p₀ : ℕ) : ℤ) • W') + b_b • ((p₀ : ℤ) • W') := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (p₀ : ℤ) • _ := by rw [hmul, smul_comm a_b (p₀ : ℤ), smul_comm b_b (p₀ : ℤ), ← smul_add]
    have hnot_both : ¬ ((∃ u' ∈ O37 x₂'.1.1, (n₁ : ℤ) • δ₂' + δ₂' * r' = (p₀ : ℤ) • u') ∧
        (∃ u' ∈ O37 x₂'.1.1, (n₁ : ℤ) • δ₂' - δ₂' * r' = (p₀ : ℤ) • u')) := by
      rintro ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
      have hsum_u : ((2 * n₁ : ℕ) : ℤ) • δ₂' = (p₀ : ℤ) • (u₁ + u₂) := by
        have hadd := congrArg₂ (· + ·) h1 h2
        rw [← smul_add] at hadd
        rw [← hadd, Nat.cast_mul, Nat.cast_ofNat, mul_zsmul, two_zsmul]; abel
      have hcop2n1 : IsCoprime ((2 * n₁ : ℕ) : ℤ) (p₀ : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          rw [Int.natAbs_natCast, Int.natAbs_natCast]
          exact Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_two hp₀).mpr (Ne.symm hp_odd))
            (hp₀.coprime_iff_not_dvd.mpr hp₀_ndvd).symm)
      obtain ⟨a_b, b_b, hab⟩ := hcop2n1
      let u0 := a_b • (u₁ + u₂) + b_b • δ₂'
      have hu0_O : u0 ∈ O37 x₂'.1.1 :=
        (O37 x₂'.1.1).add_mem ((O37 x₂'.1.1).zsmul_mem ((O37 x₂'.1.1).add_mem hu₁ hu₂) a_b)
          ((O37 x₂'.1.1).zsmul_mem (hδ_O37 x₂') b_b)
      have hδ_div : δ₂' = (p₀ : ℤ) • u0 := by
        calc δ₂' = (1 : ℤ) • δ₂' := (one_zsmul δ₂').symm
          _ = (a_b * ((2 * n₁ : ℕ) : ℤ) + b_b * (p₀ : ℤ)) • δ₂' := by rw [hab]
          _ = a_b • (((2 * n₁ : ℕ) : ℤ) • δ₂') + b_b • ((p₀ : ℤ) • δ₂') := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = (p₀ : ℤ) • u0 := by rw [hsum_u, smul_comm a_b (p₀ : ℤ), smul_comm b_b (p₀ : ℤ), ← smul_add]
      obtain ⟨ku, hku⟩ := nrd_O37_int x₂'.1.1 hu0_O
      have hD_abs : nrd δ₂' = (D.natAbs : ℚ) := by
        rw [nrd_algHom_B37 hD_neg x₂'.1.2 ⟨0, 1⟩]
        have h' : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
        have h'' : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h']
        rw [Int.cast_natCast, Int.cast_neg] at h''; simp [h'']
      have hq : ((D.natAbs : ℤ) : ℚ) = (((p₀ : ℤ) ^ 2 * ku : ℤ) : ℚ) := by
        rw [Int.cast_natCast, ← hD_abs, hδ_div, nrd_zsmul_B37, hku]; push_cast; ring
      have hz : (D.natAbs : ℤ) = (p₀ : ℤ) ^ 2 * ku := by exact_mod_cast hq
      have hp2D : p₀ * p₀ ∣ D.natAbs := Int.natCast_dvd_natCast.mp (by rw [Nat.cast_mul]; exact ⟨ku, by linarith⟩)
      have hcop_self := hcop_t
      obtain ⟨k, hk⟩ := hp₀_dvd_D
      obtain ⟨s, hs⟩ := hp2D
      have hpk : p₀ ∣ D.natAbs / p₀ := by rw [hk, Nat.mul_div_cancel_left k hp₀.pos]; exact ⟨s, mul_left_cancel₀ hp₀.ne_zero (by linarith)⟩
      have : (p₀ : ℤ) ∣ 1 := (hcop_t.isUnit_of_dvd' (Int.natCast_dvd_natCast.mpr hpk) dvd_rfl).dvd
      have hle1 : p₀ ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) this)
      have := hp₀.two_le; omega
    constructor
    · intro h' h
      have hminus := hmap_sign 1 (by simpa using h)
      exact hnot_both ⟨h', by simpa [sub_eq_add_neg] using hminus⟩
    · intro hnot
      have hdich := odd_prime_gluing_dichotomy_37 hD_neg hD_fund hP₀ hp_odd hp₀_ne37
        (hδ_O37 x₂) hr_O37 (hδ_re x₂.1.2) hr_re
        (by rw [nrd_algHom_B37 hD_neg x₂.1.2 ⟨0, 1⟩]
            have h' : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
            have h'' : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h']
            rw [Int.cast_natCast, Int.cast_neg] at h''; simp [h''])
        hδ₂r_anti hr_nrd hsum hp₀_ndvd
      have hminus : ∃ u ∈ O37 x₂.1.1, (n₁ : ℤ) • δ₂ - δ₂ * r = (p₀ : ℤ) • u := hdich.resolve_left hnot
      have hplus := hmap_sign (-1) (by simpa [sub_eq_add_neg] using hminus)
      simpa using hplus
  · -- Even prime `p₀ = 2`: `P₀ ∈ {-4, 8, -8}`, `n₁` is odd!
    push Not at hp_odd
    have hP_cases : P₀ = -4 ∨ P₀ = 8 ∨ P₀ = -8 := by
      rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP₀_pd with hev | ⟨q, _, hqodd, rfl⟩
      · exact TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev
      · exfalso
        rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs] at hkP_eq
        have h2q : 2 ∣ q := by
          have hkP' : 2 ^ kP = q := by rw [← hp_odd]; exact hkP_eq.symm
          rw [← hkP']; exact dvd_pow_self 2 (by omega)
        obtain ⟨a, ha⟩ := hqodd; obtain ⟨b, hb⟩ := h2q; omega
    have hD_even : 4 ∣ D := by
      rcases hP_cases with rfl | rfl | rfl
      · exact dvd_trans (by decide : (4 : ℤ) ∣ -4) hP₀_dvd_D
      · exact dvd_trans (by decide : (4 : ℤ) ∣ 8) hP₀_dvd_D
      · exact dvd_trans (by decide : (4 : ℤ) ∣ -8) hP₀_dvd_D
    obtain ⟨d₀, hd₀⟩ := hD_even
    have hω_int : IsIntegral ℤ (⟨0, (1 / 2 : ℚ)⟩ : K) := by
      rw [mem_O_K_iff_exists_int hD_neg hD_fund]
      refine ⟨-2 * d₀, 1, ?_⟩
      change (⟨0, (1 / 2 : ℚ)⟩ : K) = ⟨((-2 * d₀ : ℤ) : ℚ), 0⟩ + ⟨(1 : ℚ), 0⟩ * omegaD D
      ext <;> simp only [omegaD, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, hd₀] <;> push_cast <;> ring
    let ωK : 𝓞 K := ⟨⟨0, (1 / 2 : ℚ)⟩, hω_int⟩
    have hδ_eq_2ω : ∀ φ : K →ₐ[ℚ] B37, φ ⟨0, 1⟩ = (2 : ℤ) • φ ωK.1 := fun φ ↦ by
      have h1 : (⟨0, 1⟩ : K) = (2 : ℚ) • ωK.1 := by
        change (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = (2 : ℚ) • ⟨0, (1 / 2 : ℚ)⟩
        ext <;> simp
      rw [h1, map_smul]; norm_cast
    have hω_sq : ∀ φ : K →ₐ[ℚ] B37, φ ωK.1 * φ ωK.1 = (d₀ : ℤ) • (1 : B37) := fun φ ↦ by
      have h1 : ωK.1 * ωK.1 = ((d₀ : ℚ) : K) := by
        change ({ re := 0, im := (1 / 2 : ℚ) } * { re := 0, im := (1 / 2 : ℚ) } : QuadraticAlgebra ℚ (D : ℚ) 0) =
          ((d₀ : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0)
        ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ratCast]; rw [hd₀]; push_cast; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_ratCast]; ring
      rw [← map_mul, h1]
      have h2 : φ ((d₀ : ℚ) : K) = ((d₀ : ℚ) : B37) := by
        change φ (algebraMap ℚ _ (d₀ : ℚ)) = ((d₀ : ℚ) : B37); rw [AlgHom.commutes]; ext <;> simp
      rw [h2]; rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp
    have hω_re : ∀ φ : K →ₐ[ℚ] B37, (φ ωK.1).re = 0 := fun φ ↦ by
      have := congrArg QuaternionAlgebra.re (hδ_eq_2ω φ)
      rw [hδ_re φ, ← Int.cast_smul_eq_zsmul ℚ] at this; simp at this; linarith
    have hω_nrd : ∀ φ : K →ₐ[ℚ] B37, nrd (φ ωK.1) = ((-d₀ : ℤ) : ℚ) := fun φ ↦ by
      rw [nrd_algHom_B37 hD_neg φ ωK.1]; simp [ωK, hd₀]; ring
    have hn1_odd : Odd n₁ := Nat.odd_iff.mpr (by
      have : ¬ 2 ∣ n₁ := hp_odd ▸ hp₀_ndvd; omega)
    have hn2_odd : Odd n₂ := by
      have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (by rw [hd₀]; exact dvd_mul_right 4 d₀)
      obtain ⟨kD, hkD⟩ := h4D; obtain ⟨a, ha⟩ := hn1_odd
      rw [hkD, ha] at hsum
      have h4m : 2 * a + 1 + 37 * n₂ = 4 * (m * kD) := by linarith
      exact ⟨(n₂ - 1) / 2, by omega⟩
    set ω₂ := x₂.1.2 ωK.1; set ω₂' := x₂'.1.2 ωK.1
    have hω₂_O : ω₂ ∈ O37 x₂.1.1 := algHom_mem_O37 hD_neg hD_fund _ _ x₂.2 ωK
    have hω₂'_O : ω₂' ∈ O37 x₂'.1.1 := algHom_mem_O37 hD_neg hD_fund _ _ x₂'.2 ωK
    have hω₂r_anti : ω₂ * r = -r * ω₂ := by
      have h1 : x₂.1.2 ⟨0, 1⟩ * r = -r * x₂.1.2 ⟨0, 1⟩ := hδ₂r_anti
      rw [hδ_eq_2ω x₂.1.2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at h1
      have h2 : (2 : ℚ) • (ω₂ * r) = (2 : ℚ) • (-r * ω₂) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
      have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
    have h2_mem_𝔭₀ : (2 : 𝓞 K) ∈ 𝔭₀.1 := by
      have hsq2 : 𝔭₀.1 * 𝔭₀.1 = Ideal.span {(2 : 𝓞 K)} := by
        rw [h𝔭₀_sq]; congr 1; simp [p₀, hp_odd]
      have : Ideal.span {(2 : 𝓞 K)} ≤ 𝔭₀.1 := by rw [← hsq2]; exact Ideal.mul_le_left
      exact this (Ideal.subset_span rfl)
    rcases hP_cases with hP4 | hP8
    · -- Case `P₀ = -4`: `P₀.natAbs = 4`, `d₀ ≡ 3 (mod 4)`!
      have hP_abs : P₀.natAbs = 4 := by rw [hP4]; decide
      rw [hP_abs]
      have hd₀_mod4 : d₀ % 4 = 3 := by
        have hcop := GrossGenus.isCoprime_prod_sdiff hD_fund (Finset.singleton_subset_iff.mpr hP₀)
        rw [Finset.prod_singleton, hP4] at hcop
        have hprod : (-4 : ℤ) * (∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {P₀}, Q) = D := by
          have h1 := Finset.prod_union (f := fun Q : ℤ ↦ Q) (Finset.disjoint_sdiff (s := {P₀}) (t := GrossGenus.primeDiscrsOf hD_fund))
          rw [Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hP₀),
            GrossGenus.primeDiscrsOf_prod hD_fund, Finset.prod_singleton] at h1
          rw [← hP4]; exact h1.symm
        have h2ndvd : ¬ (2 : ℤ) ∣ d₀ := by
          rintro ⟨k, hk⟩
          have h2q : (2 : ℤ) ∣ ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {P₀}, Q := ⟨-k, by linarith⟩
          rw [hP4] at h2q
          have h21 : (2 : ℤ) ∣ 1 := (hcop.isUnit_of_dvd' (by decide : (2 : ℤ) ∣ -4) h2q).dvd
          omega
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
        · omega
        · have hdiv : D / 4 = d₀ := by omega
          rw [hdiv] at h4
          have : d₀ % 2 ≠ 0 := fun h0 ↦ h2ndvd (Int.dvd_of_emod_eq_zero h0)
          rcases h4 with h | h <;> omega
      -- Reduce `(n₁ : ℤ) • δ₂ + δ₂ * r ∈ 4 • O37` to `1 + r ∈ 2 • O37` (for both `x₂` and `x₂'`)!
      have hred_4 : ∀ (x : X37 D) (u : B37), u ∈ O37 x.1.1 →
          ((∃ v ∈ O37 x.1.1, (n₁ : ℤ) • x.1.2 ⟨0, 1⟩ + x.1.2 ⟨0, 1⟩ * u = (4 : ℤ) • v) ↔
            ∃ v ∈ O37 x.1.1, (1 : B37) + u = (2 : ℤ) • v) := by
        intro x u hu
        have hωx_O : x.1.2 ωK.1 ∈ O37 x.1.1 := algHom_mem_O37 hD_neg hD_fund _ _ x.2 ωK
        constructor
        · rintro ⟨v, hv, hv_eq⟩
          have h1 : x.1.2 ωK.1 * ((n₁ : ℤ) • (1 : B37) + u) = (2 : ℤ) • v := by
            have h2 : (2 : ℚ) • (x.1.2 ωK.1 * ((n₁ : ℤ) • (1 : B37) + u)) = (2 : ℚ) • ((2 : ℤ) • v) := by
              rw [mul_add, Algebra.mul_smul_comm, mul_one,
                smul_add, ← Algebra.smul_mul_assoc, smul_comm (2 : ℚ) (n₁ : ℤ),
                show (2 : ℚ) • x.1.2 ωK.1 = x.1.2 ⟨0, 1⟩ by rw [hδ_eq_2ω]; norm_cast, hv_eq]
              simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
            have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
          have hmul := congrArg (x.1.2 ωK.1 * ·) h1
          rw [← mul_assoc, hω_sq x.1.2, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm] at hmul
          have hcop : IsCoprime d₀ (2 : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by
              have : ¬ 2 ∣ d₀.natAbs := fun h ↦ by have : (2 : ℤ) ∣ d₀ := Int.natCast_dvd.mpr h; omega
              simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr this).symm)
          obtain ⟨a_b, b_b, hab⟩ := hcop
          have hsum_O : (n₁ : ℤ) • (1 : B37) + u ∈ O37 x.1.1 :=
            (O37 x.1.1).add_mem ((O37 x.1.1).zsmul_mem (O37 x.1.1).one_mem n₁) hu
          obtain ⟨k1, hk1⟩ := hn1_odd
          have h1u : (1 : B37) + u = ((n₁ : ℤ) • (1 : B37) + u) - (2 : ℤ) • ((k1 : ℤ) • (1 : B37)) := by
            rw [hk1]; push_cast; rw [add_zsmul, one_zsmul, mul_zsmul]; abel
          refine ⟨a_b • (x.1.2 ωK.1 * v) + b_b • ((n₁ : ℤ) • (1 : B37) + u) - (k1 : ℤ) • (1 : B37),
            (O37 x.1.1).sub_mem ((O37 x.1.1).add_mem
              ((O37 x.1.1).zsmul_mem ((O37 x.1.1).mul_mem hωx_O hv) a_b)
              ((O37 x.1.1).zsmul_mem hsum_O b_b)) ((O37 x.1.1).zsmul_mem (O37 x.1.1).one_mem k1), ?_⟩
          rw [h1u, smul_sub]
          congr 1
          calc (n₁ : ℤ) • (1 : B37) + u = (1 : ℤ) • _ := (one_zsmul _).symm
            _ = (a_b * d₀ + b_b * 2) • _ := by rw [hab]
            _ = a_b • (d₀ • _) + b_b • ((2 : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
            _ = (2 : ℤ) • _ := by rw [hmul, smul_comm a_b (2 : ℤ), smul_comm b_b (2 : ℤ), ← smul_add]
        · rintro ⟨v, hv, hv_eq⟩
          obtain ⟨k1, hk1⟩ := hn1_odd
          refine ⟨x.1.2 ωK.1 * (v + (k1 : ℤ) • (1 : B37)),
            (O37 x.1.1).mul_mem hωx_O ((O37 x.1.1).add_mem hv ((O37 x.1.1).zsmul_mem (O37 x.1.1).one_mem k1)), ?_⟩
          have hnu : (n₁ : ℤ) • (1 : B37) + u = (2 : ℤ) • (v + (k1 : ℤ) • (1 : B37)) := by
            rw [smul_add, ← hv_eq, hk1]; push_cast; rw [add_zsmul, one_zsmul, mul_zsmul]; abel
          calc (n₁ : ℤ) • x.1.2 ⟨0, 1⟩ + x.1.2 ⟨0, 1⟩ * u
              = x.1.2 ⟨0, 1⟩ * ((n₁ : ℤ) • (1 : B37) + u) := by rw [mul_add, Algebra.mul_smul_comm, mul_one]
            _ = ((2 : ℤ) • x.1.2 ωK.1) * ((2 : ℤ) • (v + (k1 : ℤ) • (1 : B37))) := by rw [hδ_eq_2ω, hnu]
            _ = (4 : ℤ) • (x.1.2 ωK.1 * (v + (k1 : ℤ) • (1 : B37))) := by
                  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
      change (∃ v ∈ O37 x₂'.1.1, (n₁ : ℤ) • x₂'.1.2 ⟨0, 1⟩ + x₂'.1.2 ⟨0, 1⟩ * r' = (4 : ℤ) • v) ↔
        ¬ (∃ v ∈ O37 x₂.1.1, (n₁ : ℤ) • x₂.1.2 ⟨0, 1⟩ + x₂.1.2 ⟨0, 1⟩ * r = (4 : ℤ) • v)
      rw [hred_4 x₂' r' hr'_O37, hred_4 x₂ r hr_O37]
      -- Now use `1 + ωK ∈ 𝔭₀.1` ⇒ `1 + ω₂ = z₂ * t`, `1 + ω₂' = t * z₂`, and our EXACT identity:
      -- `t * (m_t • 1 + (k₁ • 1 - ω₂) * r) * adj t = m_t^2 • (1 + r')`!
      have h1ω_mem : (1 : 𝓞 K) + ωK ∈ 𝔭₀.1 := by
        have hsq : ((1 : 𝓞 K) + ωK) * ((1 : 𝓞 K) + ωK) ∈ 𝔭₀.1 := by
          have heq : ((1 : 𝓞 K) + ωK) * ((1 : 𝓞 K) + ωK) = (2 : 𝓞 K) * ((((1 + d₀) / 2 : ℤ) : 𝓞 K) + ωK) := by
            apply Subtype.ext
            change ((1 + ({ re := 0, im := (1 / 2 : ℚ) } : QuadraticAlgebra ℚ (D : ℚ) 0)) *
                (1 + { re := 0, im := (1 / 2 : ℚ) })) =
              (2 : QuadraticAlgebra ℚ (D : ℚ) 0) *
                ((((1 + d₀) / 2 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) + { re := 0, im := (1 / 2 : ℚ) })
            have h2d : 2 * ((1 + d₀) / 2) = 1 + d₀ := by omega
            have h2dq : (2 : ℚ) * (((1 + d₀) / 2 : ℤ) : ℚ) = 1 + (d₀ : ℚ) := by exact_mod_cast h2d
            ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one,
                QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_add,
                QuadraticAlgebra.im_one, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_intCast]
              rw [hd₀]; push_cast; linarith
            · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one,
                QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_add,
                QuadraticAlgebra.im_one, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_intCast]
              ring
          rw [heq]; exact 𝔭₀.1.mul_mem_right _ h2_mem_𝔭₀
        rcases h𝔭₀_prime.mem_or_mem hsq with h | h <;> exact h
      obtain ⟨t, ht_bim, ht_eq⟩ := hz₂_t (1 + ωK) h1ω_mem
      have h1ω₂_eq : (1 : B37) + ω₂ = z₂ * t := by
        have h1 : (1 + ωK : 𝓞 K).1 = 1 + ωK.1 := rfl
        rw [h1, map_add, map_one] at ht_eq; exact ht_eq
      have h1ω₂'_eq : (1 : B37) + ω₂' = t * z₂ := by
        have h1 : z₂ * ((1 : B37) + ω₂') = z₂ * (t * z₂) := by
          rw [mul_add, mul_one, ← hz₂_comm ωK.1]
          rw [show z₂ + ω₂ * z₂ = (1 + ω₂) * z₂ by rw [add_mul, one_mul], h1ω₂_eq, mul_assoc]
        have h2 := congrArg (adjN37 x₂.1.1 x₂'.1.1 z₂ * ·) h1
        rw [← mul_assoc, ← mul_assoc, adjN37_mul_self_of_nrd hz₂_nrd, hp_odd, Algebra.smul_mul_assoc,
          one_mul, Algebra.smul_mul_assoc, one_mul] at h2
        have h3 : (2 : ℚ) • ((1 : B37) + ω₂') = (2 : ℚ) • (t * z₂) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
        have h4 := congrArg ((2 : ℚ)⁻¹ • ·) h3; simpa [smul_smul] using h4
      set m_t : ℕ := ((1 - d₀) / 2).natAbs
      have hm_t_eq : (m_t : ℤ) = (1 - d₀) / 2 := by
        have hpos : 0 ≤ (1 - d₀) / 2 := by omega
        exact Int.natAbs_of_nonneg hpos
      have hm_t_odd : Odd m_t := by
        have : ((1 - d₀) / 2) % 2 = 1 := by omega
        exact ⟨(m_t - 1) / 2, by omega⟩
      have ht_nrd : nrd t = nrdScaleN37 x₂'.1.1 x₂.1.1 * (m_t : ℚ) := by
        have h1 := congrArg nrd ht_eq
        have hn1 : nrd (x₂.1.2 (1 + ωK).1) = (1 - d₀ : ℚ) := by
          rw [nrd_algHom_B37 hD_neg x₂.1.2 (1 + ωK).1]
          change (({ re := 1, im := 0 } + { re := 0, im := (1 / 2 : ℚ) } : QuadraticAlgebra ℚ (D : ℚ) 0).re) ^ 2 -
              (D : ℚ) * (({ re := 1, im := 0 } + { re := 0, im := (1 / 2 : ℚ) } : QuadraticAlgebra ℚ (D : ℚ) 0).im) ^ 2 = (1 - d₀ : ℚ)
          simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
          rw [hd₀]; push_cast; ring
        rw [hn1, nrd_mul_B37, hz₂_nrd, hp_odd] at h1
        have h2m : (1 - d₀ : ℚ) = 2 * (m_t : ℚ) := by
          have : (1 - d₀ : ℤ) = 2 * (m_t : ℤ) := by omega
          exact_mod_cast this
        rw [h2m] at h1; push_cast at h1
        have h2 : nrdScaleN37 x₂.1.1 x₂'.1.1 * nrd t = (m_t : ℚ) := by linarith
        have h3 := congrArg (nrdScaleN37 x₂'.1.1 x₂.1.1 * ·) h2
        rw [← mul_assoc, nrdScaleN37_mul_symm, one_mul] at h3; exact h3
      -- Exact identity: `t * ((m_t : ℤ) • 1 + (((1 + d₀)/2 : ℤ) • 1 - ω₂) * r) * adj t = (m_t^2 : ℤ) • (1 + r')`!
      have hkey_4 : t * ((m_t : ℤ) • (1 : B37) + (((1 + d₀) / 2 : ℤ) • (1 : B37) - ω₂) * r) * adjN37 x₂'.1.1 x₂.1.1 t =
          ((m_t ^ 2 : ℕ) : ℤ) • ((1 : B37) + r') := by
        have h1 : t * ((1 + ω₂) + (1 - ω₂) * r) * adjN37 x₂'.1.1 x₂.1.1 t = (m_t : ℤ) • ((1 + ω₂') * (1 + r')) := by
          have ha : t * (1 + ω₂) * adjN37 x₂'.1.1 x₂.1.1 t = (m_t : ℤ) • (1 + ω₂') := by
            rw [h1ω₂_eq, ← mul_assoc, ← h1ω₂'_eq, mul_assoc, self_mul_adjN37_of_nrd ht_nrd,
              Algebra.mul_smul_comm, mul_one]
          have hb : t * ((1 - ω₂) * r) * adjN37 x₂'.1.1 x₂.1.1 t = (m_t : ℤ) • ((1 + ω₂') * r') := by
            have hcomm_r : (1 - ω₂) * r = r * (1 + ω₂) := by
              rw [sub_mul, one_mul, mul_add, mul_one, hω₂r_anti, neg_mul, sub_eq_add_neg, neg_neg]
            have h1r' : (1 + ω₂') * r' = t * r * z₂ := by
              rw [h1ω₂'_eq, hr'_eq, Algebra.mul_smul_comm, hp_odd]
              calc (2 : ℚ)⁻¹ • (t * z₂ * (adjN37 x₂.1.1 x₂'.1.1 z₂ * r * z₂))
                  = (2 : ℚ)⁻¹ • (t * (z₂ * adjN37 x₂.1.1 x₂'.1.1 z₂) * r * z₂) := by simp only [mul_assoc]
                _ = t * r * z₂ := by
                      rw [self_mul_adjN37_of_nrd hz₂_nrd, hp_odd, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast,
                        Nat.cast_ofNat, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
                        smul_smul]; norm_num
            rw [hcomm_r, h1ω₂_eq]
            calc t * (r * (z₂ * t)) * adjN37 x₂'.1.1 x₂.1.1 t
                = (t * r * z₂) * (t * adjN37 x₂'.1.1 x₂.1.1 t) := by simp only [mul_assoc]
              _ = (m_t : ℤ) • ((1 + ω₂') * r') := by
                    rw [← h1r', self_mul_adjN37_of_nrd ht_nrd, Algebra.mul_smul_comm, mul_one]
          rw [mul_add, add_mul, ha, hb, ← smul_add, mul_add (1 + ω₂'), mul_one]
        have h1m_t : (1 - ω₂') * t = t * (1 - ω₂) := by
          have h2 : (1 - ω₂') = (2 : ℤ) • (1 : B37) - (1 + ω₂') := by rw [two_zsmul]; abel
          have h3 : (1 - ω₂) = (2 : ℤ) • (1 : B37) - (1 + ω₂) := by rw [two_zsmul]; abel
          rw [h2, h3, sub_mul, mul_sub, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one,
            h1ω₂'_eq, h1ω₂_eq, mul_assoc]
        have hmul2 := congrArg ((1 - ω₂') * ·) h1
        rw [← mul_assoc, ← mul_assoc, h1m_t, Algebra.mul_smul_comm, ← mul_assoc (1 - ω₂')] at hmul2
        have hprod1 : (1 - ω₂') * (1 + ω₂') = (2 * m_t : ℤ) • (1 : B37) := by
          rw [mul_add, mul_one, sub_mul, one_mul, hω_sq x₂'.1.2]
          have : (1 - d₀ : ℤ) = 2 * (m_t : ℤ) := by omega
          rw [← this, sub_zsmul, one_zsmul]; abel
        have hprod2 : (1 - ω₂) * ((1 + ω₂) + (1 - ω₂) * r) =
            (2 : ℤ) • ((m_t : ℤ) • (1 : B37) + (((1 + d₀) / 2 : ℤ) • (1 : B37) - ω₂) * r) := by
          rw [mul_add, ← mul_assoc]
          have ha : (1 - ω₂) * (1 + ω₂) = (2 : ℤ) • ((m_t : ℤ) • (1 : B37)) := by
            rw [mul_add, mul_one, sub_mul, one_mul, hω_sq x₂.1.2, smul_smul]
            have : (1 - d₀ : ℤ) = 2 * (m_t : ℤ) := by omega
            rw [← this, sub_zsmul, one_zsmul]; abel
          have hb : (1 - ω₂) * (1 - ω₂) = (2 : ℤ) • (((1 + d₀) / 2 : ℤ) • (1 : B37) - ω₂) := by
            rw [mul_sub, mul_one, sub_mul, one_mul, hω_sq x₂.1.2, smul_sub, smul_smul]
            have : 2 * ((1 + d₀) / 2 : ℤ) = 1 + d₀ := by omega
            rw [this, add_zsmul, one_zsmul, two_zsmul]; abel
          rw [ha, hb, Algebra.smul_mul_assoc, ← smul_add]
        rw [hprod1, Algebra.smul_mul_assoc, one_mul, smul_smul, mul_assoc t (1 - ω₂), hprod2,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hmul2
        have hq1 : (2 : ℚ) • (t * ((m_t : ℤ) • (1 : B37) + (((1 + d₀) / 2 : ℤ) • (1 : B37) - ω₂) * r) * adjN37 x₂'.1.1 x₂.1.1 t) =
            (2 : ℚ) • (((m_t ^ 2 : ℕ) : ℤ) • ((1 : B37) + r')) := by
          have h2q : ∀ y : B37, (2 : ℚ) • y = (2 : ℤ) • y := fun _ ↦ by norm_cast
          rw [h2q, hmul2]
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
          congr 1; push_cast; ring
        have hq2 := congrArg ((2 : ℚ)⁻¹ • ·) hq1; simpa [smul_smul] using hq2
      -- Therefore `1 + r' ∈ 2 • O37 x₂'.1.1 ↔ 1 + ω₂ * r ∈ 2 • O37 x₂.1.1`!
      have hcop_mt : IsCoprime (m_t : ℤ) (2 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          simpa [Int.natAbs_natCast] using (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
            obtain ⟨a, ha⟩ := hm_t_odd; obtain ⟨b, hb⟩ := h2; omega).symm)
      have hiff_4 : (∃ v ∈ O37 x₂'.1.1, (1 : B37) + r' = (2 : ℤ) • v) ↔
          (∃ v ∈ O37 x₂.1.1, (1 : B37) + ω₂ * r = (2 : ℤ) • v) := by
        have hdiff_even : ∃ y ∈ O37 x₂.1.1,
            ((m_t : ℤ) • (1 : B37) + (((1 + d₀) / 2 : ℤ) • (1 : B37) - ω₂) * r) - ((1 : B37) + ω₂ * r) = (2 : ℤ) • y := by
          obtain ⟨q_m, hq_m⟩ := hm_t_odd
          have h2k : (2 : ℤ) ∣ (1 + d₀) / 2 := ⟨(1 + d₀) / 4, by omega⟩
          obtain ⟨q_k, hq_k⟩ := h2k
          refine ⟨(q_m : ℤ) • (1 : B37) + q_k • r - ω₂ * r,
            (O37 x₂.1.1).sub_mem ((O37 x₂.1.1).add_mem ((O37 x₂.1.1).zsmul_mem (O37 x₂.1.1).one_mem q_m)
              ((O37 x₂.1.1).zsmul_mem hr_O37 q_k)) ((O37 x₂.1.1).mul_mem hω₂_O hr_O37), ?_⟩
          rw [sub_mul, Algebra.smul_mul_assoc, one_mul, hq_m, hq_k]
          push_cast; rw [add_zsmul, one_zsmul, mul_zsmul, mul_zsmul, smul_sub, smul_add, two_zsmul]; abel
        obtain ⟨y, hy_O, hy_eq⟩ := hdiff_even
        set A := (m_t : ℤ) • (1 : B37) + (((1 + d₀) / 2 : ℤ) • (1 : B37) - ω₂) * r
        have hA_eq : A = ((1 : B37) + ω₂ * r) + (2 : ℤ) • y := (eq_add_of_sub_eq hy_eq).trans (add_comm _ _)
        have hA_O : A ∈ O37 x₂.1.1 := by
          rw [hA_eq]; exact (O37 x₂.1.1).add_mem
            ((O37 x₂.1.1).add_mem (O37 x₂.1.1).one_mem ((O37 x₂.1.1).mul_mem hω₂_O hr_O37))
            ((O37 x₂.1.1).zsmul_mem hy_O 2)
        have hcop_mt2 : IsCoprime ((m_t ^ 2 : ℕ) : ℤ) (2 : ℤ) := by
          rw [Nat.cast_pow, sq]; exact hcop_mt.mul_left hcop_mt
        constructor
        · rintro ⟨v', hv', hv'_eq⟩
          have h1 : ((m_t ^ 2 : ℕ) : ℤ) • A = (2 : ℤ) • (adjN37 x₂'.1.1 x₂.1.1 t * ((m_t ^ 2 : ℕ) : ℤ) • v' * t) := by
            have h2 := congrArg (fun w ↦ adjN37 x₂'.1.1 x₂.1.1 t * w * t) hkey_4
            rw [hv'_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              Algebra.smul_mul_assoc] at h2
            have hl : adjN37 x₂'.1.1 x₂.1.1 t * (t * A * adjN37 x₂'.1.1 x₂.1.1 t) * t = ((m_t ^ 2 : ℕ) : ℤ) • A := by
              calc adjN37 x₂'.1.1 x₂.1.1 t * (t * A * adjN37 x₂'.1.1 x₂.1.1 t) * t
                  = (adjN37 x₂'.1.1 x₂.1.1 t * t) * A * (adjN37 x₂'.1.1 x₂.1.1 t * t) := by simp only [mul_assoc]
                _ = ((m_t ^ 2 : ℕ) : ℤ) • A := by
                      rw [adjN37_mul_self_of_nrd ht_nrd, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm,
                        mul_one, smul_smul]; push_cast; rw [sq]
            rw [hl] at h2; rw [h2, smul_comm ((m_t ^ 2 : ℕ) : ℤ) (2 : ℤ), Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          have htv_O : adjN37 x₂'.1.1 x₂.1.1 t * ((m_t ^ 2 : ℕ) : ℤ) • v' * t ∈ O37 x₂.1.1 :=
            (bimodN37_self_eq_O37 _ _).mp (bimodN37_mul_bimodN37_le _ _ _
              (bimodN37_mul_O37 _ _ (adjN37_mem_bimodN37 _ _ ht_bim) ((O37 x₂'.1.1).zsmul_mem hv' _)) ht_bim)
          obtain ⟨a_b, b_b, hab⟩ := hcop_mt2
          refine ⟨a_b • (adjN37 x₂'.1.1 x₂.1.1 t * ((m_t ^ 2 : ℕ) : ℤ) • v' * t) + b_b • A - y,
            (O37 x₂.1.1).sub_mem ((O37 x₂.1.1).add_mem ((O37 x₂.1.1).zsmul_mem htv_O a_b)
              ((O37 x₂.1.1).zsmul_mem hA_O b_b)) hy_O, ?_⟩
          rw [smul_sub]
          have hA_div : A = (2 : ℤ) • (a_b • (adjN37 x₂'.1.1 x₂.1.1 t * ((m_t ^ 2 : ℕ) : ℤ) • v' * t) + b_b • A) := by
            calc A = (1 : ℤ) • A := (one_zsmul A).symm
              _ = (a_b * ((m_t ^ 2 : ℕ) : ℤ) + b_b * 2) • A := by rw [hab]
              _ = a_b • (((m_t ^ 2 : ℕ) : ℤ) • A) + b_b • ((2 : ℤ) • A) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
              _ = (2 : ℤ) • _ := by rw [h1, smul_comm a_b (2 : ℤ), smul_comm b_b (2 : ℤ), ← smul_add]
          rw [← hA_div, hA_eq]; abel
        · rintro ⟨v, hv, hv_eq⟩
          have h1 : ((m_t ^ 2 : ℕ) : ℤ) • ((1 : B37) + r') = (2 : ℤ) • (t * (v + y) * adjN37 x₂'.1.1 x₂.1.1 t) := by
            rw [← hkey_4, hA_eq, hv_eq, ← smul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          have htv_O : t * (v + y) * adjN37 x₂'.1.1 x₂.1.1 t ∈ O37 x₂'.1.1 :=
            (bimodN37_self_eq_O37 _ _).mp (bimodN37_mul_bimodN37_le _ _ _
              (bimodN37_mul_O37 _ _ ht_bim ((O37 x₂.1.1).add_mem hv hy_O)) (adjN37_mem_bimodN37 _ _ ht_bim))
          have h1r'_O : (1 : B37) + r' ∈ O37 x₂'.1.1 := (O37 x₂'.1.1).add_mem (O37 x₂'.1.1).one_mem hr'_O37
          obtain ⟨a_b, b_b, hab⟩ := hcop_mt2
          refine ⟨a_b • (t * (v + y) * adjN37 x₂'.1.1 x₂.1.1 t) + b_b • ((1 : B37) + r'),
            (O37 x₂'.1.1).add_mem ((O37 x₂'.1.1).zsmul_mem htv_O a_b) ((O37 x₂'.1.1).zsmul_mem h1r'_O b_b), ?_⟩
          calc (1 : B37) + r' = (1 : ℤ) • _ := (one_zsmul _).symm
            _ = (a_b * ((m_t ^ 2 : ℕ) : ℤ) + b_b * 2) • _ := by rw [hab]
            _ = a_b • (((m_t ^ 2 : ℕ) : ℤ) • _) + b_b • ((2 : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
            _ = (2 : ℤ) • _ := by rw [h1, smul_comm a_b (2 : ℤ), smul_comm b_b (2 : ℤ), ← smul_add]
      rw [hiff_4]
      -- Now prove `(1 + ω₂ * r ∈ 2 • O37 x₂.1.1) ↔ ¬ (1 + r ∈ 2 • O37 x₂.1.1)` via `zmod2_mat_comm_sq_one`!
      let ωO : O37 x₂.1.1 := ⟨ω₂, hω₂_O⟩
      let rO : O37 x₂.1.1 := ⟨r, hr_O37⟩
      let f2 : O37 x₂.1.1 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        matMod2Hom.comp (matRep37 x₂.1.1)
      have hW2 : f2 ωO * f2 ωO = 1 := by
        rw [← map_mul]
        have h1 : ωO * ωO = (d₀ : ℤ) • (1 : O37 x₂.1.1) := Subtype.ext (hω_sq x₂.1.2)
        rw [h1, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2)]
        have : (d₀ : ZMod 2) = 1 := by
          have h2 : d₀ = 2 * (d₀ / 2) + 1 := by omega
          rw [h2]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
        rw [this, one_smul]
      have hWne : f2 ωO ≠ 1 := by
        intro h1
        have h0 : f2 (ωO - 1) = 0 := by rw [map_sub, map_one, h1, sub_self]
        obtain ⟨b, hb⟩ := (matRep37_props x₂.1.1 (ωO - 1)).2.1.mp h0
        have hnb : nrd (ωO - 1).1 = 4 * nrd b.1 := by rw [hb, nrd_zsmul_B37]; norm_num
        have hn1 : nrd (ωO - 1).1 = ((1 - d₀ : ℤ) : ℚ) := by
          have hsub : (ωO - 1).1 = x₂.1.2 (ωK.1 - 1) := by rw [map_sub, map_one]; rfl
          rw [hsub, nrd_algHom_B37 hD_neg x₂.1.2 (ωK.1 - 1)]
          change (({ re := 0, im := (1 / 2 : ℚ) } - 1 : QuadraticAlgebra ℚ (D : ℚ) 0).re) ^ 2 -
              (D : ℚ) * (({ re := 0, im := (1 / 2 : ℚ) } - 1 : QuadraticAlgebra ℚ (D : ℚ) 0).im) ^ 2 = ((1 - d₀ : ℤ) : ℚ)
          simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
          rw [hd₀]; push_cast; ring
        obtain ⟨kb, hkb⟩ := nrd_O37_int x₂.1.1 b.2
        have hz : (1 - d₀ : ℤ) = 4 * kb := by
          have hq : ((1 - d₀ : ℤ) : ℚ) = ((4 * kb : ℤ) : ℚ) := by rw [← hn1, hnb, hkb]; push_cast; ring
          exact_mod_cast hq
        omega
      have hcomm2 : f2 ωO * f2 rO = f2 rO * f2 ωO := by
        rw [← map_mul, ← map_mul]
        have h1 : ωO * rO = -(rO * ωO) := Subtype.ext (by simpa [neg_mul] using hω₂r_anti)
        rw [h1, map_neg]
        have hneg : ∀ x : ZMod 2, -x = x := by decide
        ext i j; exact hneg _
      have hdet2 : (f2 rO).det = 1 := by
        have hdet4 := (matRep37_props x₂.1.1 rO).2.2.1 ((37 * n₁ * n₂ : ℕ) : ℤ) (by simpa using hr_nrd)
        have hmap_det : (f2 rO).det = ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (matRep37 x₂.1.1 rO).det := by
          simp [f2, matMod2Hom, Matrix.det_fin_two]
        rw [hmap_det, hdet4, map_intCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul,
          zmod2_odd_nat _ hn1_odd, zmod2_odd_nat _ hn2_odd]
        decide
      have h2_iff_1r : (∃ v ∈ O37 x₂.1.1, (1 : B37) + r = (2 : ℤ) • v) ↔ f2 rO = 1 := by
        constructor
        · rintro ⟨v, hv, hv_eq⟩
          have h0 : f2 (1 + rO) = 0 := (matRep37_props x₂.1.1 (1 + rO)).2.1.mpr ⟨⟨v, hv⟩, hv_eq⟩
          rw [map_add, map_one] at h0
          ext i j; have := congrFun (congrFun h0 i) j
          simp only [Matrix.add_apply, Matrix.zero_apply] at this
          revert this; generalize (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j = a; generalize f2 rO i j = b; decide +revert
        · intro hR1
          have h0 : f2 (1 + rO) = 0 := by
            rw [map_add, map_one, hR1]
            have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
            ext i j; exact hadd _
          obtain ⟨v, hv⟩ := (matRep37_props x₂.1.1 (1 + rO)).2.1.mp h0
          exact ⟨v.1, v.2, hv⟩
      have h2_iff_ωr : (∃ v ∈ O37 x₂.1.1, (1 : B37) + ω₂ * r = (2 : ℤ) • v) ↔ f2 rO = f2 ωO := by
        constructor
        · rintro ⟨v, hv, hv_eq⟩
          have h0 : f2 (1 + ωO * rO) = 0 := (matRep37_props x₂.1.1 (1 + ωO * rO)).2.1.mpr ⟨⟨v, hv⟩, hv_eq⟩
          rw [map_add, map_one, map_mul] at h0
          have h1 : f2 ωO * f2 rO = 1 := by
            ext i j; have := congrFun (congrFun h0 i) j
            simp only [Matrix.add_apply, Matrix.zero_apply] at this
            revert this; generalize (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j = a; generalize (f2 ωO * f2 rO) i j = b; decide +revert
          calc f2 rO = (f2 ωO * f2 ωO) * f2 rO := by rw [hW2, one_mul]
            _ = f2 ωO * (f2 ωO * f2 rO) := mul_assoc _ _ _
            _ = f2 ωO := by rw [h1, mul_one]
        · intro hRW
          have h0 : f2 (1 + ωO * rO) = 0 := by
            rw [map_add, map_one, map_mul, hRW, hW2]
            have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
            ext i j; exact hadd _
          obtain ⟨v, hv⟩ := (matRep37_props x₂.1.1 (1 + ωO * rO)).2.1.mp h0
          exact ⟨v.1, v.2, hv⟩
      rw [h2_iff_ωr, h2_iff_1r]
      rcases zmod2_mat_comm_sq_one (f2 ωO) (f2 rO) hW2 hWne hcomm2 hdet2 with hR1 | hRW
      · simp [hR1, hWne.symm]
      · simp [hRW, hWne]
    · -- Case `P₀ = ±8`: `P₀.natAbs = 8`, `d₀ = 2 * k₀` (`k₀` odd)!
      have hP_abs : P₀.natAbs = 8 := by rcases hP8 with rfl | rfl <;> decide
      have h8D : (8 : ℤ) ∣ D := by
        rcases hP8 with h8 | hm8
        · exact h8 ▸ hP₀_dvd_D
        · exact dvd_trans (by decide : (8 : ℤ) ∣ -8) (hm8 ▸ hP₀_dvd_D)
      have h2d₀ : (2 : ℤ) ∣ d₀ := by obtain ⟨k, hk⟩ := h8D; exact ⟨k, by omega⟩
      obtain ⟨k₀, hk₀⟩ := h2d₀
      have hk₀_odd : Odd (-k₀) := by
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, hsf, _⟩
        · omega
        · have hdiv : D / 4 = 2 * k₀ := by omega
          rw [hdiv] at hsf
          have h2ndvd : ¬ (2 : ℤ) ∣ k₀ := by
            rintro ⟨s, rfl⟩; have hu : IsUnit (2 : ℤ) := hsf 2 ⟨s, by ring⟩
            rcases Int.isUnit_iff.mp hu with h | h <;> omega
          have : k₀ % 2 ≠ 0 := fun h0 ↦ h2ndvd (Int.dvd_of_emod_eq_zero h0)
          exact ⟨(-k₀ - 1) / 2, by omega⟩
      rw [hP_abs]
      -- Reduce `(n₁ : ℤ) • δ + δ * r ∈ 8 • O37` to `(n₁ : ℤ) • ω + ω * r ∈ 4 • O37`!
      have hred_8 : ∀ (x : X37 D) (u : B37),
          ((∃ v ∈ O37 x.1.1, (n₁ : ℤ) • x.1.2 ⟨0, 1⟩ + x.1.2 ⟨0, 1⟩ * u = (8 : ℤ) • v) ↔
            ∃ v ∈ O37 x.1.1, (n₁ : ℤ) • x.1.2 ωK.1 + x.1.2 ωK.1 * u = (4 : ℤ) • v) := fun x u ↦ by
        constructor <;> rintro ⟨v, hv, hv_eq⟩ <;> refine ⟨v, hv, ?_⟩
        · have h1 : (2 : ℚ) • ((n₁ : ℤ) • x.1.2 ωK.1 + x.1.2 ωK.1 * u) = (2 : ℚ) • ((4 : ℤ) • v) := by
            rw [smul_add, smul_comm (2 : ℚ) (n₁ : ℤ), ← Algebra.smul_mul_assoc,
              show (2 : ℚ) • x.1.2 ωK.1 = x.1.2 ⟨0, 1⟩ by rw [hδ_eq_2ω]; norm_cast, hv_eq]
            simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
          have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
        · rw [hδ_eq_2ω, smul_comm (n₁ : ℤ) (2 : ℤ), Algebra.smul_mul_assoc, ← smul_add, hv_eq, smul_smul]; norm_num
      change (∃ v ∈ O37 x₂'.1.1, (n₁ : ℤ) • x₂'.1.2 ⟨0, 1⟩ + x₂'.1.2 ⟨0, 1⟩ * r' = (8 : ℤ) • v) ↔
        ¬ (∃ v ∈ O37 x₂.1.1, (n₁ : ℤ) • x₂.1.2 ⟨0, 1⟩ + x₂.1.2 ⟨0, 1⟩ * r = (8 : ℤ) • v)
      rw [hred_8 x₂' r', hred_8 x₂ r]
      have hω_mem : ωK ∈ 𝔭₀.1 := by
        have hsq : ωK * ωK ∈ 𝔭₀.1 := by
          have heq : ωK * ωK = (2 : 𝓞 K) * (k₀ : 𝓞 K) := by
            apply Subtype.ext
            change ({ re := 0, im := (1 / 2 : ℚ) } * { re := 0, im := (1 / 2 : ℚ) } : QuadraticAlgebra ℚ (D : ℚ) 0) =
              (2 : QuadraticAlgebra ℚ (D : ℚ) 0) * (k₀ : QuadraticAlgebra ℚ (D : ℚ) 0)
            ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_intCast,
                QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_intCast]
              rw [hd₀, hk₀]; push_cast; ring
            · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_intCast,
                QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_intCast]
              ring
          rw [heq]; exact 𝔭₀.1.mul_mem_right _ h2_mem_𝔭₀
        rcases h𝔭₀_prime.mem_or_mem hsq with h | h <;> exact h
      obtain ⟨t, ht_bim, ht_eq⟩ := hz₂_t ωK hω_mem
      have hω₂'_eq : ω₂' = t * z₂ := by
        have h1 : z₂ * ω₂' = z₂ * (t * z₂) := by rw [← hz₂_comm ωK.1, ht_eq, mul_assoc]
        have h2 := congrArg (adjN37 x₂.1.1 x₂'.1.1 z₂ * ·) h1
        rw [← mul_assoc, ← mul_assoc, adjN37_mul_self_of_nrd hz₂_nrd, hp_odd, Algebra.smul_mul_assoc,
          one_mul, Algebra.smul_mul_assoc, one_mul] at h2
        have h3 : (2 : ℚ) • ω₂' = (2 : ℚ) • (t * z₂) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
        have h4 := congrArg ((2 : ℚ)⁻¹ • ·) h3; simpa [smul_smul] using h4
      have hω₂'_r' : ω₂' * r' = t * r * z₂ := by
        rw [hω₂'_eq, hr'_eq, Algebra.mul_smul_comm, hp_odd]
        calc (2 : ℚ)⁻¹ • (t * z₂ * (adjN37 x₂.1.1 x₂'.1.1 z₂ * r * z₂))
            = (2 : ℚ)⁻¹ • (t * (z₂ * adjN37 x₂.1.1 x₂'.1.1 z₂) * r * z₂) := by simp only [mul_assoc]
          _ = t * r * z₂ := by
                rw [self_mul_adjN37_of_nrd hz₂_nrd, hp_odd, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast,
                  Nat.cast_ofNat, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_smul]; norm_num
      set m_t : ℕ := (-k₀).natAbs
      have hm_t_eq : (m_t : ℤ) = -k₀ := Int.natAbs_of_nonneg (by omega)
      have ht_nrd : nrd t = nrdScaleN37 x₂'.1.1 x₂.1.1 * (m_t : ℚ) := by
        have h1 := congrArg nrd ht_eq
        rw [hω_nrd x₂.1.2, nrd_mul_B37, hz₂_nrd, hp_odd] at h1
        have h2m : ((-d₀ : ℤ) : ℚ) = 2 * (m_t : ℚ) := by
          have : (-d₀ : ℤ) = 2 * (m_t : ℤ) := by omega
          exact_mod_cast this
        rw [h2m] at h1; push_cast at h1
        have h2 : nrdScaleN37 x₂.1.1 x₂'.1.1 * nrd t = (m_t : ℚ) := by linarith
        have h3 := congrArg (nrdScaleN37 x₂'.1.1 x₂.1.1 * ·) h2
        rw [← mul_assoc, nrdScaleN37_mul_symm, one_mul] at h3; exact h3
      have hcop_mt : IsCoprime (m_t : ℤ) (4 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          rw [Int.natAbs_natCast, show (4 : ℤ).natAbs = 4 by decide]
          exact Nat.Coprime.pow_right 2 (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
            obtain ⟨a, ha⟩ := hk₀_odd; obtain ⟨b, hb⟩ := h2; omega).symm)
      have hmap_sign : ∀ s : ℤ,
          (∃ u ∈ O37 x₂.1.1, (n₁ : ℤ) • ω₂ + s • (ω₂ * r) = (4 : ℤ) • u) →
          (∃ u' ∈ O37 x₂'.1.1, (n₁ : ℤ) • ω₂' + (-s) • (ω₂' * r') = (4 : ℤ) • u') := by
        rintro s ⟨u, hu, hu_eq⟩
        have htrans : t * ((n₁ : ℤ) • ω₂ + s • (ω₂ * r)) * adjN37 x₂'.1.1 x₂.1.1 t =
            (m_t : ℤ) • ((n₁ : ℤ) • ω₂' + (-s) • (ω₂' * r')) := by
          have h1 : (n₁ : ℤ) • ω₂ + s • (ω₂ * r) = (n₁ : ℤ) • (z₂ * t) - s • (r * (z₂ * t)) := by
            rw [← ht_eq, hω₂r_anti, neg_mul, smul_neg, sub_eq_add_neg]
          rw [h1, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          have ha : t * (z₂ * t) * adjN37 x₂'.1.1 x₂.1.1 t = (m_t : ℤ) • ω₂' := by
            calc t * (z₂ * t) * adjN37 x₂'.1.1 x₂.1.1 t = (t * z₂) * (t * adjN37 x₂'.1.1 x₂.1.1 t) := by simp only [mul_assoc]
              _ = (m_t : ℤ) • ω₂' := by rw [← hω₂'_eq, self_mul_adjN37_of_nrd ht_nrd, Algebra.mul_smul_comm, mul_one]
          have hb : t * (r * (z₂ * t)) * adjN37 x₂'.1.1 x₂.1.1 t = (m_t : ℤ) • (ω₂' * r') := by
            calc t * (r * (z₂ * t)) * adjN37 x₂'.1.1 x₂.1.1 t = (t * r * z₂) * (t * adjN37 x₂'.1.1 x₂.1.1 t) := by simp only [mul_assoc]
              _ = (m_t : ℤ) • (ω₂' * r') := by rw [← hω₂'_r', self_mul_adjN37_of_nrd ht_nrd, Algebra.mul_smul_comm, mul_one]
          rw [ha, hb, smul_comm (n₁ : ℤ), smul_comm s, ← smul_sub, sub_eq_add_neg, ← _root_.neg_smul]
        set W' := (n₁ : ℤ) • ω₂' + (-s) • (ω₂' * r')
        have hW'_O : W' ∈ O37 x₂'.1.1 :=
          (O37 x₂'.1.1).add_mem ((O37 x₂'.1.1).zsmul_mem hω₂'_O n₁)
            ((O37 x₂'.1.1).zsmul_mem ((O37 x₂'.1.1).mul_mem hω₂'_O hr'_O37) (-s))
        have hmul : (m_t : ℤ) • W' = (4 : ℤ) • (t * u * adjN37 x₂'.1.1 x₂.1.1 t) := by
          rw [← htrans, hu_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        have htu_O : t * u * adjN37 x₂'.1.1 x₂.1.1 t ∈ O37 x₂'.1.1 :=
          (bimodN37_self_eq_O37 _ _).mp (bimodN37_mul_bimodN37_le _ _ _ (bimodN37_mul_O37 _ _ ht_bim hu)
            (adjN37_mem_bimodN37 _ _ ht_bim))
        obtain ⟨a_b, b_b, hab⟩ := hcop_mt
        refine ⟨a_b • (t * u * adjN37 x₂'.1.1 x₂.1.1 t) + b_b • W',
          (O37 x₂'.1.1).add_mem ((O37 x₂'.1.1).zsmul_mem htu_O a_b) ((O37 x₂'.1.1).zsmul_mem hW'_O b_b), ?_⟩
        calc W' = (1 : ℤ) • W' := (one_zsmul W').symm
          _ = (a_b * (m_t : ℤ) + b_b * 4) • W' := by rw [hab]
          _ = a_b • ((m_t : ℤ) • W') + b_b • ((4 : ℤ) • W') := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = (4 : ℤ) • _ := by rw [hmul, smul_comm a_b (4 : ℤ), smul_comm b_b (4 : ℤ), ← smul_add]
      have hnot_both : ¬ ((∃ u' ∈ O37 x₂'.1.1, (n₁ : ℤ) • ω₂' + ω₂' * r' = (4 : ℤ) • u') ∧
          (∃ u' ∈ O37 x₂'.1.1, (n₁ : ℤ) • ω₂' - ω₂' * r' = (4 : ℤ) • u')) := by
        rintro ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
        have hsum_u : (n₁ : ℤ) • ω₂' = (2 : ℤ) • (u₁ + u₂) := by
          have hadd := congrArg₂ (· + ·) h1 h2
          have h2 : (2 : ℚ) • ((n₁ : ℤ) • ω₂') = (2 : ℚ) • ((2 : ℤ) • (u₁ + u₂)) := by
            have hl : (2 : ℚ) • ((n₁ : ℤ) • ω₂') = ((n₁ : ℤ) • ω₂' + ω₂' * r') + ((n₁ : ℤ) • ω₂' - ω₂' * r') := by
              rw [show (2 : ℚ) • _ = (2 : ℤ) • _ by norm_cast, two_zsmul]; abel
            rw [hl, hadd, ← smul_add]
            simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
          have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
        have hcop_2 : IsCoprime (n₁ : ℤ) (2 : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (by
            simpa [Int.natAbs_natCast] using (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
              obtain ⟨a, ha⟩ := hn1_odd; obtain ⟨b, hb⟩ := h2; omega).symm)
        obtain ⟨a_b, b_b, hab⟩ := hcop_2
        let u0 := a_b • (u₁ + u₂) + b_b • ω₂'
        have hu0_O : u0 ∈ O37 x₂'.1.1 :=
          (O37 x₂'.1.1).add_mem ((O37 x₂'.1.1).zsmul_mem ((O37 x₂'.1.1).add_mem hu₁ hu₂) a_b)
            ((O37 x₂'.1.1).zsmul_mem hω₂'_O b_b)
        have hω_div : ω₂' = (2 : ℤ) • u0 := by
          calc ω₂' = (1 : ℤ) • ω₂' := (one_zsmul ω₂').symm
            _ = (a_b * (n₁ : ℤ) + b_b * 2) • ω₂' := by rw [hab]
            _ = a_b • ((n₁ : ℤ) • ω₂') + b_b • ((2 : ℤ) • ω₂') := by rw [add_zsmul, mul_zsmul, mul_zsmul]
            _ = (2 : ℤ) • u0 := by rw [hsum_u, smul_comm a_b (2 : ℤ), smul_comm b_b (2 : ℤ), ← smul_add]
        obtain ⟨ku, hku⟩ := nrd_O37_int x₂'.1.1 hu0_O
        have hq : ((-d₀ : ℤ) : ℚ) = ((4 * ku : ℤ) : ℚ) := by
          rw [← hω_nrd x₂'.1.2]
          change nrd ω₂' = ((4 * ku : ℤ) : ℚ)
          rw [hω_div]
          have : nrd ((2 : ℤ) • u0) = 4 * nrd u0 := by rw [nrd_zsmul_B37]; norm_num
          rw [this, hku]; push_cast; ring
        have hz : -d₀ = 4 * ku := by exact_mod_cast hq
        obtain ⟨a, ha⟩ := hk₀_odd; omega
      -- Dichotomy via `zmod4_mat_det2_det3_exists_sign`!
      have hdich : (∃ u ∈ O37 x₂.1.1, (n₁ : ℤ) • ω₂ + ω₂ * r = (4 : ℤ) • u) ∨
          (∃ u ∈ O37 x₂.1.1, (n₁ : ℤ) • ω₂ - ω₂ * r = (4 : ℤ) • u) := by
        let ωO : O37 x₂.1.1 := ⟨ω₂, hω₂_O⟩
        let rO : O37 x₂.1.1 := ⟨r, hr_O37⟩
        set W := matRep37 x₂.1.1 ωO
        set R := matRep37 x₂.1.1 rO
        have hWtr : W 0 0 + W 1 1 = 0 := by simpa [Matrix.trace_fin_two] using (matRep37_props x₂.1.1 ωO).2.2.2 (hω_re x₂.1.2)
        have hRtr : R 0 0 + R 1 1 = 0 := by simpa [Matrix.trace_fin_two] using (matRep37_props x₂.1.1 rO).2.2.2 hr_re
        have hW11 : W 1 1 = -W 0 0 := eq_neg_of_add_eq_zero_right hWtr
        have hR11 : R 1 1 = -R 0 0 := eq_neg_of_add_eq_zero_right hRtr
        have hWdet : -(W 0 0 * W 0 0) - W 0 1 * W 1 0 = 2 := by
          have hd := (matRep37_props x₂.1.1 ωO).2.2.1 (-d₀) (hω_nrd x₂.1.2)
          change W.det = ((-d₀ : ℤ) : ZMod 4) at hd
          rw [Matrix.det_fin_two, hW11] at hd
          have h2m : ((-d₀ : ℤ) : ZMod 4) = 2 := by
            obtain ⟨q, hq⟩ := hk₀_odd
            change ((-d₀ : ℤ) : ZMod 4) = ((2 : ℤ) : ZMod 4)
            exact zmod4_eq_of_sub_eq_four_mul (c := q) (by rw [hk₀]; linear_combination 2 * hq)
          rw [h2m] at hd; linear_combination hd
        have hRdet : -(R 0 0 * R 0 0) - R 0 1 * R 1 0 = 3 := by
          have hd := (matRep37_props x₂.1.1 rO).2.2.1 ((37 * n₁ * n₂ : ℕ) : ℤ) (by simpa using hr_nrd)
          change R.det = (((37 * n₁ * n₂ : ℕ) : ℤ) : ZMod 4) at hd
          rw [Matrix.det_fin_two, hR11] at hd
          have h3m : (((37 * n₁ * n₂ : ℕ) : ℤ) : ZMod 4) = 3 := by
            have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (by rw [hd₀]; exact dvd_mul_right 4 d₀)
            have hsum4 : (n₁ : ZMod 4) + 37 * (n₂ : ZMod 4) = 0 := by
              have h1 : ((n₁ + 37 * n₂ : ℕ) : ZMod 4) = ((m * D.natAbs : ℕ) : ZMod 4) := by rw [hsum]
              have h0 : (D.natAbs : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ 4).mpr h4D
              simpa [h0] using h1
            have h37n2 : 37 * (n₂ : ZMod 4) = -(n₁ : ZMod 4) := eq_neg_of_add_eq_zero_right hsum4
            have hsq1 : (n₁ : ZMod 4) ^ 2 = 1 := by
              obtain ⟨q, hq⟩ := hn1_odd; rw [hq]; push_cast
              have : (2 * (q : ZMod 4) + 1) ^ 2 = 4 * (q : ZMod 4) ^ 2 + 4 * (q : ZMod 4) + 1 := by ring
              have h4z : (4 : ZMod 4) = 0 := by decide
              rw [this, h4z]; simp
            push_cast
            calc (37 : ZMod 4) * (n₁ : ZMod 4) * (n₂ : ZMod 4)
                = (n₁ : ZMod 4) * (37 * (n₂ : ZMod 4)) := by ring
              _ = -(n₁ : ZMod 4) ^ 2 := by rw [h37n2]; ring
              _ = 3 := by rw [hsq1]; decide
          rw [h3m] at hd; linear_combination hd
        have hanti4 : 2 * W 0 0 * R 0 0 + W 0 1 * R 1 0 + W 1 0 * R 0 1 = 0 := by
          have h1 : W * R + R * W = 0 := by
            rw [← map_mul, ← map_mul, ← map_add]
            have h0 : ωO * rO + rO * ωO = 0 := Subtype.ext (by
              change ω₂ * r + r * ω₂ = 0; rw [hω₂r_anti, neg_mul, neg_add_cancel])
            rw [h0, map_zero]
          have h00 := congrFun (congrFun h1 0) 0
          simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h00
          linear_combination h00
        have hWeq : W = !![W 0 0, W 0 1; W 1 0, -W 0 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [hW11]
        have hReq : R = !![R 0 0, R 0 1; R 1 0, -R 0 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [hR11]
        have hsign := zmod4_mat_det2_det3_exists_sign (W 0 0) (W 0 1) (W 1 0) (R 0 0) (R 0 1) (R 1 0)
          hWdet hRdet hanti4
        rw [← hWeq, ← hReq] at hsign
        have hn1_m4 : (n₁ : ZMod 4) = 1 ∨ (n₁ : ZMod 4) = -1 := by
          obtain ⟨q, hq⟩ := hn1_odd
          have : n₁ % 4 = 1 ∨ n₁ % 4 = 3 := by omega
          rcases this with h1 | h3
          · left; rw [← ZMod.natCast_mod n₁ 4, h1]; decide
          · right; rw [← ZMod.natCast_mod n₁ 4, h3]; decide
        have hplus_of : W * ((n₁ : ZMod 4) • 1 + R) = 0 →
            ∃ u ∈ O37 x₂.1.1, (n₁ : ℤ) • ω₂ + ω₂ * r = (4 : ℤ) • u := fun h0 ↦ by
          have h0' : matRep37 x₂.1.1 ((n₁ : ℤ) • ωO + ωO * rO) = 0 := by
            rw [map_add, map_zsmul, map_mul, ← Int.cast_smul_eq_zsmul (ZMod 4), Int.cast_natCast]
            calc (n₁ : ZMod 4) • W + W * R = W * ((n₁ : ZMod 4) • 1 + R) := by
                  rw [mul_add, Algebra.mul_smul_comm, mul_one]
              _ = 0 := h0
          obtain ⟨u, hu⟩ := (matRep37_props x₂.1.1 ((n₁ : ℤ) • ωO + ωO * rO)).1.mp h0'
          exact ⟨u.1, u.2, hu⟩
        have hminus_of : W * ((n₁ : ZMod 4) • 1 - R) = 0 →
            ∃ u ∈ O37 x₂.1.1, (n₁ : ℤ) • ω₂ - ω₂ * r = (4 : ℤ) • u := fun h0 ↦ by
          have h0' : matRep37 x₂.1.1 ((n₁ : ℤ) • ωO - ωO * rO) = 0 := by
            rw [map_sub, map_zsmul, map_mul, ← Int.cast_smul_eq_zsmul (ZMod 4), Int.cast_natCast]
            calc (n₁ : ZMod 4) • W - W * R = W * ((n₁ : ZMod 4) • 1 - R) := by
                  rw [mul_sub, Algebra.mul_smul_comm, mul_one]
              _ = 0 := h0
          obtain ⟨u, hu⟩ := (matRep37_props x₂.1.1 ((n₁ : ℤ) • ωO - ωO * rO)).1.mp h0'
          exact ⟨u.1, u.2, hu⟩
        rcases hn1_m4 with h1 | hm1
        · rcases hsign with hp | hm
          · left; exact hplus_of (by rw [h1, one_smul]; exact hp)
          · right; exact hminus_of (by rw [h1, one_smul]; exact hm)
        · rcases hsign with hp | hm
          · right; exact hminus_of (by rw [hm1, neg_smul, one_smul, ← neg_add', mul_neg, hp, neg_zero])
          · left; exact hplus_of (by rw [hm1, neg_smul, one_smul, show -(1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) + R = -(1 - R) by abel, mul_neg, hm, neg_zero])
      constructor
      · intro h' h
        have hminus := hmap_sign 1 (by simpa using h)
        exact hnot_both ⟨h', by simpa [sub_eq_add_neg] using hminus⟩
      · intro hnot
        have hminus := hdich.resolve_left hnot
        have hplus := hmap_sign (-1) (by simpa [sub_eq_add_neg] using hminus)
        simpa using hplus

/-! #### Main interior sum theorem `interior_sum_eq_classPairs_37` -/

set_option maxHeartbeats 4000000 in
open Classical in
private lemma interior_sum_eq_classPairs_37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {m n₁ : ℕ} (_hm : 0 < m)
    (hn₁ : n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁)) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let C_W := CW37 hD_neg hD_fund hχ37
    let n₂ := (m * D.natAbs - n₁) / 37
    let T := (GrossGenus.primeDiscrsOf hD_fund).filter (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
    (1 / 2 : ℂ) *
      ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
        ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
          ((GluingSet37 x₁ x₂ n₁ n₂).ncard : ℂ) =
      (2 : ℂ) ^ T.card *
        ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
          if IsSquare (C₁ * C₂ * C_W) then
            (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)
          else 0 := by
  classical
  simp_rw [ncard_GluingSet37_eq_GluingSetN37]
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let C_W := CW37 hD_neg hD_fund hχ37
  set n₂ := (m * D.natAbs - n₁) / 37
  set T := (GrossGenus.primeDiscrsOf hD_fund).filter (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
  set S_notT := GrossGenus.primeDiscrsOf hD_fund \ T
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
  have hn₁_pos : 0 < n₁ := by omega
  have hsum : n₁ + 37 * n₂ = m * D.natAbs := by
    have hmul : 37 * n₂ = m * D.natAbs - n₁ := Nat.mul_div_cancel' hn₁.2
    omega
  have hn₂_pos : 0 < n₂ := by
    by_contra h0; push Not at h0; have : n₂ = 0 := by omega
    rw [this, mul_zero, add_zero] at hsum; omega
  let eX := clK_equiv_X37Pos hD_neg hD_fund hχ37
  -- Reindex `(x₁, x₂) ∈ X37Pos × X37Pos` by `(A, B) ∈ Cl(K) × Cl(K)` and group by `(C₁, C₂) = (A * B⁻¹, A * B * C_W⁻¹)`!
  have hsum_eq : ∀ f : X37 D → ℂ,
      ∑ x ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset, f x =
        ∑ A : ClassGroup (𝓞 K), f (eX A).1 := by
    intro f
    let _ : Fintype (X37Pos hD_neg hD_fund hχ37) := (finite_X37Pos hD_neg hD_fund hχ37).fintype
    have h1 : ∑ x ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset, f x =
        ∑ x : X37Pos hD_neg hD_fund hχ37, f x.1 := by
      rw [← Finset.sum_attach (finite_X37Pos hD_neg hD_fund hχ37).toFinset]
      exact Finset.sum_bij (fun x _ ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y _ ↦ ⟨⟨y.1, (Set.Finite.mem_toFinset _).mpr y.2⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1, ← Equiv.sum_comp eX]
  have hreindex :
      ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
        ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
          ((GluingSetN37 x₁ x₂ n₁ n₂).ncard : ℂ) =
      ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
        ∑ p ∈ (Finset.univ : Finset (ClassGroup (𝓞 K) × ClassGroup (𝓞 K))).filter
            (fun p ↦ p.1 * p.2⁻¹ = C₁ ∧ p.1 * p.2 * C_W⁻¹ = C₂),
          ((GluingSetN37 (eX p.1).1 (eX p.2).1 n₁ n₂).ncard : ℂ) := by
    rw [hsum_eq]; simp_rw [hsum_eq]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦ (p.1 * p.2⁻¹, p.1 * p.2 * C_W⁻¹))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    congr 1
  rw [hreindex, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
  set Fiber := (Finset.univ : Finset (ClassGroup (𝓞 K) × ClassGroup (𝓞 K))).filter
    (fun p ↦ p.1 * p.2⁻¹ = C₁ ∧ p.1 * p.2 * C_W⁻¹ = C₂)
  by_cases hsq : IsSquare (C₁ * C₂ * C_W)
  · rw [ite_eq_left hsq]
    obtain ⟨r, hr⟩ := hsq
    let A₀ : ClassGroup (𝓞 K) := r
    let B₀ : ClassGroup (𝓞 K) := C₁⁻¹ * r
    have hA₀B₀ : A₀ * B₀⁻¹ = C₁ := by simp [A₀, B₀]
    have hA₀B₀W : A₀ * B₀ * C_W⁻¹ = C₂ := by
      have h1 : r * r = C₁ * C₂ * C_W := hr.symm
      calc A₀ * B₀ * C_W⁻¹ = C₁⁻¹ * (r * r) * C_W⁻¹ := by simp only [A₀, B₀, mul_assoc, mul_comm]
        _ = C₁⁻¹ * (C₁ * C₂ * C_W) * C_W⁻¹ := by rw [h1]
        _ = C₂ := by simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    set G2 := (Finset.univ : Finset (ClassGroup (𝓞 K))).filter (fun g ↦ g * g = 1)
    have hFiber_eq : Fiber = G2.image (fun g ↦ (g * A₀, g * B₀)) := by
      ext ⟨A, B⟩
      simp only [Fiber, G2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨A * A₀⁻¹, ?_, ?_⟩
        · have hB : B = C₁⁻¹ * A := by
            have := congrArg (C₁⁻¹ * ·) h1.symm
            rw [inv_mul_cancel] at this
            calc B = 1 * B := (one_mul B).symm
              _ = C₁⁻¹ * (A * B⁻¹) * B := by rw [this]
              _ = C₁⁻¹ * A := by simp only [mul_assoc, inv_mul_cancel, mul_one]
          have hA2 : A * A = A₀ * A₀ := by
            have h3 : A * B * C_W⁻¹ = A₀ * B₀ * C_W⁻¹ := h2.trans hA₀B₀W.symm
            rw [hB] at h3
            have hB0 : B₀ = C₁⁻¹ * A₀ := rfl
            rw [hB0] at h3
            calc A * A = (C₁ * C₁⁻¹) * (A * A) * (C_W⁻¹ * C_W) := by simp
              _ = C₁ * (A * (C₁⁻¹ * A) * C_W⁻¹) * C_W := by ac_rfl
              _ = C₁ * (A₀ * (C₁⁻¹ * A₀) * C_W⁻¹) * C_W := by rw [h3]
              _ = (C₁ * C₁⁻¹) * (A₀ * A₀) * (C_W⁻¹ * C_W) := by ac_rfl
              _ = A₀ * A₀ := by simp
          calc (A * A₀⁻¹) * (A * A₀⁻¹) = (A * A) * (A₀ * A₀)⁻¹ := by simp [mul_assoc, mul_left_comm, mul_comm]
            _ = (A₀ * A₀) * (A₀ * A₀)⁻¹ := by rw [hA2]
            _ = 1 := mul_inv_cancel _
        · ext
          · simp [mul_assoc]
          · dsimp only
            calc A * A₀⁻¹ * B₀ = A * (A₀⁻¹ * (C₁⁻¹ * A₀)) := by simp only [B₀, A₀, mul_assoc]
              _ = A * C₁⁻¹ := by simp [mul_comm]
              _ = B := by rw [← h1]; simp
      · rintro ⟨g, hg, hAB⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hAB
        constructor
        · calc g * A₀ * (g * B₀)⁻¹ = (g * g⁻¹) * (A₀ * B₀⁻¹) := by simp [mul_assoc, mul_comm]
            _ = C₁ := by rw [mul_inv_cancel, one_mul, hA₀B₀]
        · calc g * A₀ * (g * B₀) * C_W⁻¹ = (g * g) * (A₀ * B₀ * C_W⁻¹) := by simp [mul_assoc, mul_left_comm, mul_comm]
            _ = 1 * C₂ := by rw [hg, hA₀B₀W]
            _ = C₂ := one_mul _
    have hinj_G2 : Set.InjOn (fun g : ClassGroup (𝓞 K) ↦ (g * A₀, g * B₀)) (G2 : Set (ClassGroup (𝓞 K))) :=
      fun _ _ _ _ h ↦ mul_right_cancel (Prod.mk.inj h).1
    rw [hFiber_eq, Finset.sum_image hinj_G2]
    let Uset : ClassGroup (𝓞 K) → Set (B37 × B37) := fun g ↦
      let x₁ := (eX (g * A₀)).1
      let x₂ := (eX (g * B₀)).1
      {p : B37 × B37 | p.1 ∈ bimodN37 x₁.1.1 x₂.1.1 ∧ p.2 ∈ bimodN37 x₁.1.1 (w37 x₂.1.1) ∧
        x₁.1.2 ⟨0, 1⟩ * p.1 = p.1 * x₂.1.2 ⟨0, 1⟩ ∧
        x₁.1.2 ⟨0, 1⟩ * (p.2 * j37) = -(p.2 * j37) * x₂.1.2 ⟨0, 1⟩ ∧
        nrd p.1 = nrdScaleN37 x₁.1.1 x₂.1.1 * (n₁ : ℚ) ∧
        nrd p.2 = nrdScaleN37 x₁.1.1 (w37 x₂.1.1) * (n₂ : ℚ)}
    -- Show `GluingSetN37` equals `{p ∈ Uset g | ∀ P ∈ primeDiscrsOf, δ₁ * (p.1 + p.2 * j37) ∈ P.natAbs • bimod}`!
    have hGlue_eq : ∀ g ∈ G2,
        GluingSetN37 (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂ =
        {p ∈ Uset g | ∀ P ∈ GrossGenus.primeDiscrsOf hD_fund,
          ∃ z ∈ bimodN37 (eX (g * A₀)).1.1.1 (eX (g * B₀)).1.1.1,
            (eX (g * A₀)).1.1.2 ⟨0, 1⟩ * (p.1 + p.2 * j37) = (P.natAbs : ℤ) • z} := by
      intro g _
      set x₁ := (eX (g * A₀)).1
      set x₂ := (eX (g * B₀)).1
      ext ⟨c₁, c₂⟩
      simp only [GluingSetN37, Uset, Set.mem_ofPred_eq]
      have hD_abs_q : (D.natAbs : ℚ) = -(D : ℚ) := by
        have h1 : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
        have h2 : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h1]
        rw [Int.cast_natCast, Int.cast_neg] at h2; exact h2
      have hδ₁_sq : x₁.1.2 ⟨0, 1⟩ * x₁.1.2 ⟨0, 1⟩ = (-(D.natAbs : ℤ)) • (1 : B37) := by
        have h1 : ((-(D.natAbs : ℤ) : ℤ) : ℚ) = (D : ℚ) := by rw [Int.cast_neg, Int.cast_natCast, hD_abs_q, neg_neg]
        rw [phi_delta_sq x₁.1.2, ← Int.cast_smul_eq_zsmul ℚ, h1]; ext <;> simp
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, b, hb, hδb⟩
        refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, fun P hP ↦ ?_⟩
        have hP_dvd : P.natAbs ∣ D.natAbs := Int.natAbs_dvd_natAbs.mpr
          (by rw [← GrossGenus.primeDiscrsOf_prod hD_fund]; exact Finset.dvd_prod_of_mem id hP)
        obtain ⟨k, hk⟩ := hP_dvd
        refine ⟨-(k : ℤ) • b, (bimodN37 x₁.1.1 x₂.1.1).zsmul_mem hb (-(k : ℤ)), ?_⟩
        rw [hδb, ← mul_assoc, hδ₁_sq, Algebra.smul_mul_assoc, one_mul, smul_smul, hk]
        push_cast; ring_nf
      · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, hall⟩
        refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
        have hδ₁_O : x₁.1.2 ⟨0, 1⟩ ∈ O37 x₁.1.1 := by
          have h2ω : (2 : ℚ) • x₁.1.2 (omegaD D) - ((D : ℚ) : B37) = x₁.1.2 ⟨0, 1⟩ := by
            have := congrArg x₁.1.2 (two_smul_omegaD_sub_D (D := D)); rw [map_sub, map_smul] at this
            have hDm : x₁.1.2 ((D : ℚ) : K) = ((D : ℚ) : B37) := by
              change x₁.1.2 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B37); rw [AlgHom.commutes]; ext <;> simp
            rwa [hDm] at this
          rw [← h2ω, show (2 : ℚ) • x₁.1.2 (omegaD D) = (2 : ℤ) • x₁.1.2 (omegaD D) by norm_cast,
            show ((D : ℚ) : B37) = (D : B37) by norm_cast]
          exact (O37 x₁.1.1).sub_mem ((O37 x₁.1.1).zsmul_mem x₁.2 2) (intCast_mem (O37 x₁.1.1) D)
        have hW_bim : x₁.1.2 ⟨0, 1⟩ * (c₁ + c₂ * j37) ∈ bimodN37 x₁.1.1 x₂.1.1 :=
          O37_mul_bimodN37 _ _ hδ₁_O ((bimodN37 x₁.1.1 x₂.1.1).add_mem h1
            (by have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) h2; rwa [w37_invol] at this))
        obtain ⟨z, hz, hz_eq⟩ := mem_bimodN37_div_of_coprime hD_fund hW_bim hall
        refine ⟨-z, (bimodN37 x₁.1.1 x₂.1.1).neg_mem hz, ?_⟩
        have hmul : (D.natAbs : ℤ) • (x₁.1.2 ⟨0, 1⟩ * (-z)) = (D.natAbs : ℤ) • (c₁ + c₂ * j37) := by
          rw [mul_neg, smul_neg, ← Algebra.mul_smul_comm, ← hz_eq, ← mul_assoc, hδ₁_sq,
            Algebra.smul_mul_assoc, one_mul, neg_smul, neg_neg]
        have hq1 : (D.natAbs : ℚ) • (x₁.1.2 ⟨0, 1⟩ * (-z)) = (D.natAbs : ℚ) • (c₁ + c₂ * j37) := by
          simpa [← Int.cast_smul_eq_zsmul ℚ] using hmul
        have hq2 := congrArg ((D.natAbs : ℚ)⁻¹ • ·) hq1
        rw [smul_smul, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD_pos.ne'), one_smul, one_smul] at hq2
        exact hq2.symm
    -- Show `Uset g` is finite and has cardinality `4 * c(C₁, n₁) * c(C₂, n₂)`!
    have hU_card : ∀ g ∈ G2, (Uset g).Finite ∧
        (Uset g).ncard = 4 * GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂ := by
      intro g hg
      set x₁ := (eX (g * A₀)).1
      set x₂ := (eX (g * B₀)).1
      set x₂W := tau37 D (conjX37 D x₂)
      have hc2_iff : ∀ c₂ : B37,
          (x₁.1.2 ⟨0, 1⟩ * (c₂ * j37) = -(c₂ * j37) * x₂.1.2 ⟨0, 1⟩) ↔
          (x₁.1.2 ⟨0, 1⟩ * c₂ = c₂ * x₂W.1.2 ⟨0, 1⟩) := fun c₂ ↦ by
        have hconjδ : x₂W.1.2 ⟨0, 1⟩ = j37Conj (-x₂.1.2 ⟨0, 1⟩) := by
          show j37Conj (x₂.1.2 (conjK D ⟨0, 1⟩)) = j37Conj (-x₂.1.2 ⟨0, 1⟩)
          rw [show conjK D (⟨0, 1⟩ : K) = -⟨0, 1⟩ by ext <;> simp [conjK], map_neg]
        rw [hconjδ, j37Conj_neg, j37Conj_eq]
        constructor
        · intro h
          have h1 := congrArg (· * invB37 j37) h
          rw [mul_assoc (x₁.1.2 ⟨0, 1⟩), mul_assoc c₂, mul_invB37 j37_ne_zero, mul_one] at h1
          rw [h1]; simp only [neg_mul, mul_neg, mul_assoc]
        · intro h
          have h1 := congrArg (· * j37) h
          rw [mul_assoc c₂, neg_mul, mul_neg, mul_assoc _ (invB37 j37) j37, invB37_mul j37_ne_zero, mul_one] at h1
          rw [← mul_assoc, h1]; simp only [neg_mul, mul_assoc]
      have hU_prod : Uset g =
          {c₁ ∈ (bimodN37 x₁.1.1 x₂.1.1 : Set B37) |
            x₁.1.2 ⟨0, 1⟩ * c₁ = c₁ * x₂.1.2 ⟨0, 1⟩ ∧ nrd c₁ = nrdScaleN37 x₁.1.1 x₂.1.1 * (n₁ : ℚ)} ×ˢ
          {c₂ ∈ (bimodN37 x₁.1.1 x₂W.1.1 : Set B37) |
            x₁.1.2 ⟨0, 1⟩ * c₂ = c₂ * x₂W.1.2 ⟨0, 1⟩ ∧ nrd c₂ = nrdScaleN37 x₁.1.1 x₂W.1.1 * (n₂ : ℚ)} := by
        ext ⟨c₁, c₂⟩
        have hx2W : x₂W.1.1 = w37 x₂.1.1 := rfl
        change (c₁ ∈ bimodN37 x₁.1.1 x₂.1.1 ∧ c₂ ∈ bimodN37 x₁.1.1 (w37 x₂.1.1) ∧
          x₁.1.2 ⟨0, 1⟩ * c₁ = c₁ * x₂.1.2 ⟨0, 1⟩ ∧
          x₁.1.2 ⟨0, 1⟩ * (c₂ * j37) = -(c₂ * j37) * x₂.1.2 ⟨0, 1⟩ ∧
          nrd c₁ = nrdScaleN37 x₁.1.1 x₂.1.1 * (n₁ : ℚ) ∧
          nrd c₂ = nrdScaleN37 x₁.1.1 (w37 x₂.1.1) * (n₂ : ℚ)) ↔
          (c₁ ∈ bimodN37 x₁.1.1 x₂.1.1 ∧ x₁.1.2 ⟨0, 1⟩ * c₁ = c₁ * x₂.1.2 ⟨0, 1⟩ ∧
            nrd c₁ = nrdScaleN37 x₁.1.1 x₂.1.1 * (n₁ : ℚ)) ∧
          (c₂ ∈ bimodN37 x₁.1.1 x₂W.1.1 ∧ x₁.1.2 ⟨0, 1⟩ * c₂ = c₂ * x₂W.1.2 ⟨0, 1⟩ ∧
            nrd c₂ = nrdScaleN37 x₁.1.1 x₂W.1.1 * (n₂ : ℚ))
        rw [hc2_iff, hx2W]; tauto
      have hfin1 : {c₁ ∈ (bimodN37 x₁.1.1 x₂.1.1 : Set B37) |
          x₁.1.2 ⟨0, 1⟩ * c₁ = c₁ * x₂.1.2 ⟨0, 1⟩ ∧ nrd c₁ = nrdScaleN37 x₁.1.1 x₂.1.1 * (n₁ : ℚ)}.Finite :=
        (bimodN37_shell_finite x₁.1.1 x₂.1.1 n₁).subset (fun _ h ↦ ⟨h.1, h.2.2⟩)
      have hfin2 : {c₂ ∈ (bimodN37 x₁.1.1 x₂W.1.1 : Set B37) |
          x₁.1.2 ⟨0, 1⟩ * c₂ = c₂ * x₂W.1.2 ⟨0, 1⟩ ∧ nrd c₂ = nrdScaleN37 x₁.1.1 x₂W.1.1 * (n₂ : ℚ)}.Finite :=
        (bimodN37_shell_finite x₁.1.1 x₂W.1.1 n₂).subset (fun _ h ↦ ⟨h.1, h.2.2⟩)
      refine ⟨hU_prod ▸ hfin1.prod hfin2, ?_⟩
      rw [hU_prod, Set.ncard_prod]
      have hact1 : clKAct37 hD_neg hD_fund C₁⁻¹ x₁ = x₂ := by
        show clKAct37 hD_neg hD_fund C₁⁻¹ (clKAct37 hD_neg hD_fund (g * A₀) _) = clKAct37 hD_neg hD_fund (g * B₀) _
        rw [← clKAct37_mul, ← hA₀B₀]; congr 1
        rw [mul_inv_rev, inv_inv]
        calc g * A₀ * (B₀ * A₀⁻¹) = g * B₀ * (A₀ * A₀⁻¹) := by ac_rfl
          _ = g * B₀ := by simp
      have hact2 : clKAct37 hD_neg hD_fund C₂⁻¹ x₁ = x₂W := by
        show clKAct37 hD_neg hD_fund C₂⁻¹ (clKAct37 hD_neg hD_fund (g * A₀) _) =
          tau37 D (conjX37 D (clKAct37 hD_neg hD_fund (g * B₀) _))
        rw [← clKAct37_mul, tau37_conjX37_clKAct37]; congr 1
        have hg2 : g * g = 1 := (Finset.mem_filter.mp hg).2
        have hg_inv : g⁻¹ = g := (eq_inv_of_mul_eq_one_left hg2).symm
        calc g * A₀ * C₂⁻¹ = g * A₀ * (A₀ * B₀ * C_W⁻¹)⁻¹ := by rw [← hA₀B₀W]
          _ = g * A₀ * (C_W * (B₀⁻¹ * A₀⁻¹)) := by rw [mul_inv_rev, mul_inv_rev, inv_inv]
          _ = C_W * (g * B₀⁻¹) * (A₀ * A₀⁻¹) := by ac_rfl
          _ = C_W * (g * B₀)⁻¹ := by rw [mul_inv_cancel, mul_one, mul_inv_rev g B₀, hg_inv]; ac_rfl
      have hc1 := card_intertwiningN_37_eq hD_neg hD_fund hχ37 C₁⁻¹ hact1 hn₁_pos
      have hc2 := card_intertwiningN_37_eq hD_neg hD_fund hχ37 C₂⁻¹ hact2 hn₂_pos
      rw [inv_inv] at hc1 hc2
      rw [hc1, hc2]; ring
    -- Build `All := Σ g : ↥G2, ↥(Uset g.1)` and `sig : All → (↥S_notT → Bool)`!
    let All := Σ g : ↥G2, ↥(Uset g.1)
    have : ∀ g : ↥G2, Finite ↥(Uset g.1) := fun g ↦ (hU_card g.1 g.2).1.to_subtype
    have : Finite All := inferInstance
    let : Fintype All := Fintype.ofFinite All
    let sig : All → (↥S_notT → Bool) := fun a P ↦
      decide (∃ z ∈ bimodN37 (eX (a.1.1 * A₀)).1.1.1 (eX (a.1.1 * B₀)).1.1.1,
        (eX (a.1.1 * A₀)).1.1.2 ⟨0, 1⟩ * (a.2.1.1 + a.2.1.2 * j37) = (P.1.natAbs : ℤ) • z)
    have hglue_iff : ∀ a : All,
        a.2.1 ∈ GluingSetN37 (eX (a.1.1 * A₀)).1 (eX (a.1.1 * B₀)).1 n₁ n₂ ↔ sig a = fun _ ↦ true := by
      intro ⟨⟨g, hg⟩, ⟨⟨c₁, c₂⟩, hu⟩⟩
      rw [hGlue_eq g hg]
      simp only [Set.mem_ofPred_eq, sig, funext_iff, decide_eq_true_eq]
      constructor
      · intro hgl ⟨P, hPs⟩
        exact hgl.2 P (Finset.mem_sdiff.mp hPs).1
      · intro htrue
        refine ⟨hu, fun P hP ↦ ?_⟩
        by_cases hPT : P ∈ T
        · exact interior_gluing_p_dvd_n1_37 hD_neg hD_fund hχ37 hP (eX (g * A₀)).2 (eX (g * B₀)).2
            hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hn₁_pos hn₂_pos hu.2.2.2.2.1 hu.2.2.2.2.2 hsum
            (Finset.mem_filter.mp hPT).2
        · exact htrue ⟨P, Finset.mem_sdiff.mpr ⟨hP, hPT⟩⟩
    have hsum_glue_eq : ∑ g ∈ G2, (GluingSetN37 (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard =
        (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have h1 : ∀ g : ↥G2, (GluingSetN37 (eX (g.1 * A₀)).1 (eX (g.1 * B₀)).1 n₁ n₂).ncard =
          (Finset.univ.filter (fun a : All ↦ a.1 = g ∧ sig a = fun _ ↦ true)).card := by
        intro g
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr
          (fun p hp ↦ (⟨g, ⟨p, by rw [hGlue_eq g.1 g.2] at hp; exact hp.1⟩⟩ : All))
          (fun p hp ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hglue_iff ⟨g, ⟨p, _⟩⟩).mp hp)
          (fun p₁ p₂ _ _ h ↦ by cases h; rfl)
          (fun a ha ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rcases a with ⟨g', ⟨p, hp⟩⟩; dsimp only at ha; obtain ⟨hg_eq, hsig⟩ := ha; subst hg_eq
            exact ⟨p, (hglue_iff ⟨g', ⟨p, hp⟩⟩).mpr hsig, rfl⟩)
      rw [← Finset.sum_coe_sort G2]; simp_rw [h1]
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp
      · intro g₁ _ g₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro a ha₁ ha₂; exact hne ((Finset.mem_filter.mp ha₁).2.1.symm.trans (Finset.mem_filter.mp ha₂).2.1)
    -- Construct the sign-flip injection `T_map : All → All` for each `P₀ ∈ S_notT`!
    have hflip_le : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card ≤
          (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
      intro ⟨P₀, hP₀_sdiff⟩ σ
      have hP₀ : P₀ ∈ GrossGenus.primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hP₀_sdiff).1
      have hp₀_ndvd : ¬ GrossTraceLocal.primeOfPrimeDiscr P₀ ∣ n₁ := fun h ↦
        (Finset.mem_sdiff.mp hP₀_sdiff).2 (Finset.mem_filter.mpr ⟨hP₀, h⟩)
      obtain ⟨hp₀, _, _, _, _, _⟩ := primeDiscrsOf_props 37 hD_neg hD_fund hχ37 hP₀
      set p₀ := GrossTraceLocal.primeOfPrimeDiscr P₀
      have hp₀_ne : (p₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀.ne_zero
      obtain ⟨𝔭₀, _, h𝔭₀_prime, h𝔭₀_norm, h𝔭₀_sq, hconj_𝔭₀, _, _⟩ :=
        ramifiedPrimeOfDvd hD_neg hD_fund hP₀
      let g₀ : ClassGroup (𝓞 K) := ClassGroup.mk0 𝔭₀
      have hg₀_sq : g₀ * g₀ = 1 := by
        rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(p₀ : 𝓞 K), h𝔭₀_sq⟩
      have hz_ex : ∀ x : X37 D,
          let x' := clKAct37 hD_neg hD_fund g₀ x
          ∃ z ∈ bimodN37 x.1.1 x'.1.1,
            nrd z = nrdScaleN37 x.1.1 x'.1.1 * (p₀ : ℚ) ∧
            (∀ α : K, x.1.2 α * z = z * x'.1.2 α) ∧
            (∀ πK ∈ 𝔭₀.1, ∃ t ∈ bimodN37 x'.1.1 x.1.1, x.1.2 πK.1 = z * t) ∧
            (∀ (i₀ : Fin 3) (c : B37), (∀ w ∈ L37 i₀, w * c ∈ idealProd37 x.1.2 (L37 x.1.1) 𝔭₀.1) →
              ∃ c' ∈ bimodN37 i₀ x'.1.1, c * z = (p₀ : ℤ) • c') ∧
            (∀ w ∈ L37 x'.1.1, w * adjN37 x.1.1 x'.1.1 z ∈ idealProd37 x.1.2 (L37 x.1.1) 𝔭₀.1) :=
        fun x ↦ ramified_rep_37 hD_neg hD_fund hp₀ 𝔭₀ h𝔭₀_norm h𝔭₀_sq x
      choose z_of hz_bim hz_nrd hz_comm hz_t hz_div hz_L using hz_ex
      have hT_ex : ∀ a : All,
          let g' : ↥G2 := ⟨g₀ * a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hg2 : a.1.1 * a.1.1 = 1 := (Finset.mem_filter.mp a.1.2).2
            calc (g₀ * a.1.1) * (g₀ * a.1.1) = (g₀ * g₀) * (a.1.1 * a.1.1) := mul_mul_mul_comm _ _ _ _
              _ = 1 := by rw [hg₀_sq, hg2, mul_one]⟩⟩
          let x₁ := (eX (a.1.1 * A₀)).1
          let x₂ := (eX (a.1.1 * B₀)).1
          let z₁ := z_of x₁
          let z₂ := z_of x₂
          let c₁' := (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * a.2.1.1 * z₂)
          let c₂' := (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * a.2.1.2 * j37Conj z₂)
          (c₁', c₂') ∈ Uset g'.1 := by
        intro ⟨⟨g, hg⟩, ⟨⟨c₁, c₂⟩, hc₁_bim, hc₂_bim, hc₁_comm, hc₂_anti, hc₁_nrd, hc₂_nrd⟩⟩
        dsimp only
        set x₁ := (eX (g * A₀)).1; set x₂ := (eX (g * B₀)).1
        set x₁' := (eX (g₀ * g * A₀)).1; set x₂' := (eX (g₀ * g * B₀)).1
        have hx₁' : clKAct37 hD_neg hD_fund g₀ x₁ = x₁' := by
          show clKAct37 hD_neg hD_fund g₀ (clKAct37 hD_neg hD_fund (g * A₀) _) = clKAct37 hD_neg hD_fund (g₀ * g * A₀) _
          rw [← clKAct37_mul]; congr 1; ac_rfl
        have hx₂' : clKAct37 hD_neg hD_fund g₀ x₂ = x₂' := by
          show clKAct37 hD_neg hD_fund g₀ (clKAct37 hD_neg hD_fund (g * B₀) _) = clKAct37 hD_neg hD_fund (g₀ * g * B₀) _
          rw [← clKAct37_mul]; congr 1; ac_rfl
        set z₁ := z_of x₁; set z₂ := z_of x₂
        have hc₁_all : ∀ α : K, x₁.1.2 α * c₁ = c₁ * x₂.1.2 α := fun α ↦ by
          have hα : α = algebraMap ℚ K α.re + (α.im : ℚ) • ⟨0, 1⟩ := by
            rcases α with ⟨r, i⟩
            apply QuadraticAlgebra.ext
            · change r = r + i * 0; ring
            · change i = 0 + i * 1; ring
          rw [hα, map_add, map_smul, map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, hc₁_comm, AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
        have hc₂j_all : ∀ α : K, x₁.1.2 α * (c₂ * j37) = (c₂ * j37) * x₂.1.2 (conjK D α) := fun α ↦ by
          have hα : α = algebraMap ℚ K α.re + (α.im : ℚ) • ⟨0, 1⟩ := by
            rcases α with ⟨r, i⟩
            apply QuadraticAlgebra.ext
            · change r = r + i * 0; ring
            · change i = 0 + i * 1; ring
          have hconj : conjK D α = algebraMap ℚ K α.re - (α.im : ℚ) • ⟨0, 1⟩ := by
            rcases α with ⟨r, i⟩
            apply QuadraticAlgebra.ext
            · change r = r - i * 0; ring
            · change -i = 0 - i * 1; ring
          rw [hconj]; nth_rw 1 [hα]
          rw [map_add, map_sub, map_smul, map_smul, add_mul, mul_sub, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, hc₂_anti, neg_mul, smul_neg, sub_eq_add_neg,
            AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
        -- Show `c₁' ∈ bimodN37 x₁'.1.1 x₂'.1.1` via `hz_L x₁` + `hz_div x₂`!
        have hc₁'_bim : (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₁ * z₂) ∈
            bimodN37 x₁'.1.1 x₂'.1.1 := by
          have hmem_ip : ∀ w ∈ L37 (clKAct37 hD_neg hD_fund g₀ x₁).1.1,
              w * (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₁) ∈
                idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭₀.1 := by
            intro w hw
            have h1 := hz_L x₁ w hw
            rw [← mul_assoc]
            have hgen : ∀ y ∈ idealProd37 x₁.1.2 (L37 x₁.1.1) 𝔭₀.1,
                y * c₁ ∈ idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭₀.1 := fun y hy ↦ by
              induction hy using AddSubgroup.closure_induction with
              | mem _ h =>
                rcases h with ⟨u, hu, γ, hγ, rfl⟩
                rw [mul_assoc]
                change u * (x₁.1.2 γ.1 * c₁) ∈ idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭₀.1
                rw [hc₁_all γ.1, ← mul_assoc]
                exact AddSubgroup.subset_closure ⟨u * c₁, (mem_bimodN37_iff_L37_mul_le _ _ _).mp hc₁_bim u hu, γ, hγ, rfl⟩
              | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
              | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
              | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
            exact hgen _ h1
          obtain ⟨v, hv_bim, hv_eq⟩ := hz_div x₂ (clKAct37 hD_neg hD_fund g₀ x₁).1.1 _ hmem_ip
          have hv_eq' : (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₁ * z₂) = v := by
            rw [hv_eq, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, inv_mul_cancel₀ hp₀_ne, one_smul]
          rw [hv_eq', ← hx₁', ← hx₂']; exact hv_bim
        -- Show `c₂' ∈ bimodN37 x₁'.1.1 (w37 x₂'.1.1)` via `hz_L x₁` + `hz_div x₂`!
        have hc₂'_bim : (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₂ * j37Conj z₂) ∈
            bimodN37 x₁'.1.1 (w37 x₂'.1.1) := by
          have hmem_ip : ∀ w ∈ L37 (clKAct37 hD_neg hD_fund g₀ x₁).1.1,
              w * (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * (c₂ * j37)) ∈
                idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭₀.1 := by
            intro w hw
            have h1 := hz_L x₁ w hw
            rw [← mul_assoc]
            have hgen : ∀ y ∈ idealProd37 x₁.1.2 (L37 x₁.1.1) 𝔭₀.1,
                y * (c₂ * j37) ∈ idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭₀.1 := fun y hy ↦ by
              induction hy using AddSubgroup.closure_induction with
              | mem _ h =>
                rcases h with ⟨u, hu, γ, hγ, rfl⟩
                rw [mul_assoc]
                change u * (x₁.1.2 γ.1 * (c₂ * j37)) ∈ idealProd37 x₂.1.2 (L37 x₂.1.1) 𝔭₀.1
                rw [hc₂j_all γ.1, ← mul_assoc]
                have hcj_bim : c₂ * j37 ∈ bimodN37 x₁.1.1 x₂.1.1 := by
                  have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hc₂_bim; rwa [w37_invol] at this
                have hγ' : conjOK γ ∈ 𝔭₀.1 := by rw [← hconj_𝔭₀, mem_conjIdeal_iff, conjOK_invol]; exact hγ
                exact AddSubgroup.subset_closure ⟨u * (c₂ * j37),
                  (mem_bimodN37_iff_L37_mul_le _ _ _).mp hcj_bim u hu, conjOK γ, hγ', rfl⟩
              | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
              | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
              | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
            exact hgen _ h1
          obtain ⟨v, hv_bim, hv_eq⟩ := hz_div x₂ (clKAct37 hD_neg hD_fund g₀ x₁).1.1 _ hmem_ip
          have hv_rel : (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₂ * j37Conj z₂) =
              v * invB37 j37 := by
            have h1 : (p₀ : ℤ) • (v * invB37 j37) =
                adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₂ * j37Conj z₂ := by
              rw [← Algebra.smul_mul_assoc, ← hv_eq, j37Conj_eq]; simp only [mul_assoc, z₁, z₂]
            rw [← h1, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, inv_mul_cancel₀ hp₀_ne, one_smul]
          rw [hv_rel]
          -- Show `v * invB37 j37 ∈ bimodN37 x₁'.1.1 (w37 x₂'.1.1)` via `37 • (v * invB37 j37) = -v * j37` and `p₀ • (...) ∈ bimod`!
          have h37v : (37 : ℤ) • (v * invB37 j37) ∈ bimodN37 x₁'.1.1 (w37 x₂'.1.1) := by
            have heq : (37 : ℤ) • (v * invB37 j37) = -v * j37 := by
              rw [neg_mul, ← Int.cast_smul_eq_zsmul ℚ, ← Algebra.mul_smul_comm]
              have : ((37 : ℤ) : ℚ) • invB37 j37 = -j37 := by
                rw [invB37, QuadFieldConj.invQuat, nrd_j37]; ext <;> simp [j37, smul_eq_mul]
              rw [this, mul_neg]
            rw [heq, neg_mul]
            exact (bimodN37 x₁'.1.1 (w37 x₂'.1.1)).neg_mem
              (bimodN37_mul_j37 x₁'.1.1 x₂'.1.1 (by rw [← hx₁', ← hx₂']; exact hv_bim))
          have hpv : (p₀ : ℤ) • (v * invB37 j37) ∈ bimodN37 x₁'.1.1 (w37 x₂'.1.1) := by
            have h1 : (p₀ : ℤ) • (v * invB37 j37) =
                adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₂ * j37Conj z₂ := by
              rw [← hv_rel, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hp₀_ne, one_smul]
            rw [h1, ← hx₁', ← hx₂']
            exact bimodN37_mul_bimodN37_le _ _ _
              (bimodN37_mul_bimodN37_le _ _ _ (adjN37_mem_bimodN37 _ _ (hz_bim x₁)) hc₂_bim)
              (j37Conj_mem_bimodN37 _ _ (hz_bim x₂))
          have hp₀_ne37 := (primeDiscrsOf_props 37 hD_neg hD_fund hχ37 hP₀).2.2.2.2.2
          have hcop37 : IsCoprime (p₀ : ℤ) (37 : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by
              simpa [Int.natAbs_natCast] using (Nat.coprime_primes hp₀ (by decide : Nat.Prime 37)).mpr hp₀_ne37)
          obtain ⟨a_b, b_b, hab⟩ := hcop37
          have hlin : v * invB37 j37 = a_b • ((p₀ : ℤ) • (v * invB37 j37)) + b_b • ((37 : ℤ) • (v * invB37 j37)) := by
            rw [smul_smul, smul_smul, ← add_smul, hab, one_zsmul]
          rw [hlin]
          exact (bimodN37 x₁'.1.1 (w37 x₂'.1.1)).add_mem
            ((bimodN37 x₁'.1.1 (w37 x₂'.1.1)).zsmul_mem hpv a_b)
            ((bimodN37 x₁'.1.1 (w37 x₂'.1.1)).zsmul_mem h37v b_b)
        have hadj_z1_comm : x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ =
            adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * x₁.1.2 ⟨0, 1⟩ := by
          have h1 := hz_comm x₁ ⟨0, 1⟩; rw [hx₁'] at h1
          have h2 : (p₀ : ℤ) • (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁) =
              (p₀ : ℤ) • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * x₁.1.2 ⟨0, 1⟩) := by
            calc (p₀ : ℤ) • (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁)
                = adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * (z₁ * x₁'.1.2 ⟨0, 1⟩) *
                    adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ := by
                    rw [← mul_assoc (adjN37 _ _ _), adjN37_mul_self_of_nrd (hz_nrd x₁), Algebra.smul_mul_assoc,
                      one_mul]
                    exact (Algebra.smul_mul_assoc _ _ _).symm
              _ = adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * x₁.1.2 ⟨0, 1⟩ *
                    (z₁ * adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁) := by
                    dsimp only [z₁]; rw [← h1]; simp only [mul_assoc]
              _ = (p₀ : ℤ) • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * x₁.1.2 ⟨0, 1⟩) := by
                    rw [self_mul_adjN37_of_nrd (hz_nrd x₁), Algebra.mul_smul_comm, mul_one]
          have h3 : (p₀ : ℚ) • (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁) =
              (p₀ : ℚ) • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * x₁.1.2 ⟨0, 1⟩) := by
            simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
          have h4 := congrArg ((p₀ : ℚ)⁻¹ • ·) h3; simpa [smul_smul, hp₀_ne] using h4
        refine ⟨hc₁'_bim, hc₂'_bim, ?_, ?_, ?_, ?_⟩
        · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
          have hz2c := hz_comm x₂ ⟨0, 1⟩; rw [hx₂'] at hz2c
          calc x₁'.1.2 ⟨0, 1⟩ * (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₁ * z₂)
              = (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁) * c₁ * z₂ := by simp only [mul_assoc]
            _ = adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * (x₁.1.2 ⟨0, 1⟩ * c₁) * z₂ := by rw [hadj_z1_comm]; simp only [mul_assoc]
            _ = adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₁ * (x₂.1.2 ⟨0, 1⟩ * z₂) := by rw [hc₁_comm]; simp only [mul_assoc]
            _ = adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₁ * z₂ * x₂'.1.2 ⟨0, 1⟩ := by
                dsimp only [z₂]; rw [hz2c]; simp only [mul_assoc]
        · have hj_conj : j37Conj z₂ * j37 = j37 * z₂ := by
            rw [j37Conj_eq, mul_assoc, invB37_mul j37_ne_zero, mul_one]
          rw [Algebra.smul_mul_assoc ((p₀ : ℚ)⁻¹), Algebra.mul_smul_comm, neg_mul,
            Algebra.smul_mul_assoc ((p₀ : ℚ)⁻¹), ← smul_neg, ← neg_mul]; congr 1
          have hz2c := hz_comm x₂ ⟨0, 1⟩; rw [hx₂'] at hz2c
          calc x₁'.1.2 ⟨0, 1⟩ * (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₂ * j37Conj z₂ * j37)
              = (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁) * (c₂ * j37) * z₂ := by
                  rw [mul_assoc _ (j37Conj z₂) j37, hj_conj]; simp only [mul_assoc]
            _ = adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * (x₁.1.2 ⟨0, 1⟩ * (c₂ * j37)) * z₂ := by
                  rw [hadj_z1_comm]; simp only [mul_assoc]
            _ = -(adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * (c₂ * j37) * (x₂.1.2 ⟨0, 1⟩ * z₂)) := by
                  rw [hc₂_anti]; simp only [neg_mul, mul_neg, mul_assoc]
            _ = -(adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₂ * j37Conj z₂ * j37) * x₂'.1.2 ⟨0, 1⟩ := by
                  rw [mul_assoc _ (j37Conj z₂) j37, hj_conj]; dsimp only [z₂]; rw [hz2c]; simp only [neg_mul, mul_assoc]
        · have hn_smul : ∀ (a : ℚ) (x : B37), nrd (a • x) = a ^ 2 * nrd x := fun a x ↦ by simp [nrd_B37]; ring
          rw [hn_smul, nrd_mul_B37, nrd_mul_B37, nrd_adjN37, hz_nrd x₁, hc₁_nrd, hz_nrd x₂, hx₁', hx₂']
          have h2 : nrdScaleN37 x₁'.1.1 x₁.1.1 * nrdScaleN37 x₁.1.1 x₂.1.1 * nrdScaleN37 x₂.1.1 x₂'.1.1 = nrdScaleN37 x₁'.1.1 x₂'.1.1 := by
            rw [nrdScaleN37_mul_eq, nrdScaleN37_mul_eq]
          rw [← h2]; field_simp [hp₀_ne, (nrdScaleN37_pos x₁.1.1 x₁'.1.1).ne']
          linear_combination -(nrdScaleN37 x₁.1.1 x₂.1.1 * nrdScaleN37 x₂.1.1 x₂'.1.1) * nrdScaleN37_mul_symm x₁.1.1 x₁'.1.1
        · have hn_smul : ∀ (a : ℚ) (x : B37), nrd (a • x) = a ^ 2 * nrd x := fun a x ↦ by simp [nrd_B37]; ring
          rw [hn_smul, nrd_mul_B37, nrd_mul_B37, nrd_adjN37, nrd_j37Conj, hz_nrd x₁, hc₂_nrd, hz_nrd x₂,
            hx₁', hx₂', nrdScaleN37_w37_right, nrdScaleN37_w37_right]
          have h2 : nrdScaleN37 x₁'.1.1 x₁.1.1 * nrdScaleN37 x₁.1.1 x₂.1.1 * nrdScaleN37 x₂.1.1 x₂'.1.1 = nrdScaleN37 x₁'.1.1 x₂'.1.1 := by
            rw [nrdScaleN37_mul_eq, nrdScaleN37_mul_eq]
          rw [← h2]; field_simp [hp₀_ne, (nrdScaleN37_pos x₁.1.1 x₁'.1.1).ne']
          linear_combination -(nrdScaleN37 x₁.1.1 x₂.1.1 * nrdScaleN37 x₂.1.1 x₂'.1.1) * nrdScaleN37_mul_symm x₁.1.1 x₁'.1.1
      let T_map : All → All := fun a ↦
        let g' : ↥G2 := ⟨g₀ * a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hg2 : a.1.1 * a.1.1 = 1 := (Finset.mem_filter.mp a.1.2).2
          calc (g₀ * a.1.1) * (g₀ * a.1.1) = (g₀ * g₀) * (a.1.1 * a.1.1) := mul_mul_mul_comm _ _ _ _
            _ = 1 := by rw [hg₀_sq, hg2, mul_one]⟩⟩
        let x₁ := (eX (a.1.1 * A₀)).1
        let x₂ := (eX (a.1.1 * B₀)).1
        let z₁ := z_of x₁
        let z₂ := z_of x₂
        ⟨g', ⟨((p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * a.2.1.1 * z₂),
               (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * a.2.1.2 * j37Conj z₂)),
          hT_ex a⟩⟩
      have hT_inj : Function.Injective T_map := by
        intro a₁ a₂ hT
        have hg_eq : a₁.1 = a₂.1 := Subtype.ext (mul_left_cancel (congrArg (fun a : All ↦ a.1.1) hT))
        rcases a₁ with ⟨g, ⟨⟨u₁, u₂⟩, hu⟩⟩; rcases a₂ with ⟨g', ⟨⟨v₁, v₂⟩, hv⟩⟩
        dsimp only at hg_eq; subst hg_eq
        have hpair := congrArg (fun a : All ↦ a.2.1) hT
        dsimp only [T_map] at hpair
        set x₁ := (eX (g.1 * A₀)).1; set x₂ := (eX (g.1 * B₀)).1
        set z₁ := z_of x₁; set z₂ := z_of x₂
        have hcancel : ∀ (w₁ w₂ c : B37), c ≠ 0 →
            (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * w₁ * c) =
            (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * w₂ * c) → w₁ = w₂ := by
          intro w₁ w₂ c hc heq
          have h1 := congrArg ((p₀ : ℚ) • ·) heq
          simp only [smul_smul, mul_inv_cancel₀ hp₀_ne, one_smul] at h1
          have h2 := congrArg (fun q ↦ z₁ * q * invB37 c) h1
          simp only [← mul_assoc] at h2
          rw [mul_assoc (z₁ * adjN37 _ _ _ * w₁) c (invB37 c), mul_assoc (z₁ * adjN37 _ _ _ * w₂) c (invB37 c),
            mul_invB37 hc, mul_one, mul_one, self_mul_adjN37_of_nrd (hz_nrd x₁),
            Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, one_mul] at h2
          have h3 : (p₀ : ℚ) • w₁ = (p₀ : ℚ) • w₂ := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
          have h4 := congrArg ((p₀ : ℚ)⁻¹ • ·) h3; simpa [smul_smul, hp₀_ne] using h4
        have hz2_ne : z₂ ≠ 0 := fun h0 ↦ by
          have : nrd z₂ = nrdScaleN37 x₂.1.1 (clKAct37 hD_neg hD_fund g₀ x₂).1.1 * (p₀ : ℚ) := hz_nrd x₂
          rw [h0, show nrd (0 : B37) = 0 by simp [nrd_B37]] at this
          exact absurd this.symm (mul_ne_zero (nrdScaleN37_pos _ _).ne' hp₀_ne)
        have hjz2_ne : j37Conj z₂ ≠ 0 := fun h0 ↦ hz2_ne (by
          have := congrArg j37Conj h0; rw [j37Conj_invol] at this; rw [this]; ext <;> simp [j37Conj])
        have hu1 := hcancel u₁ v₁ z₂ hz2_ne (Prod.mk.inj hpair).1
        have hu2 := hcancel u₂ v₂ (j37Conj z₂) hjz2_ne (Prod.mk.inj hpair).2
        subst hu1; subst hu2; rfl
      have hT_sig : ∀ a : All, sig (T_map a) = Function.update (sig a) ⟨P₀, hP₀_sdiff⟩ !(sig a ⟨P₀, hP₀_sdiff⟩) := by
        intro a
        rcases a with ⟨⟨g, hg⟩, ⟨⟨c₁, c₂⟩, hc₁_bim, hc₂_bim, hc₁_comm, hc₂_anti, hc₁_nrd, hc₂_nrd⟩⟩
        set x₁ := (eX (g * A₀)).1; set x₂ := (eX (g * B₀)).1
        set x₁' := (eX (g₀ * g * A₀)).1; set x₂' := (eX (g₀ * g * B₀)).1
        have hx₁' : clKAct37 hD_neg hD_fund g₀ x₁ = x₁' := by
          show clKAct37 hD_neg hD_fund g₀ (clKAct37 hD_neg hD_fund (g * A₀) _) = clKAct37 hD_neg hD_fund (g₀ * g * A₀) _
          rw [← clKAct37_mul]; congr 1; ac_rfl
        have hx₂' : clKAct37 hD_neg hD_fund g₀ x₂ = x₂' := by
          show clKAct37 hD_neg hD_fund g₀ (clKAct37 hD_neg hD_fund (g * B₀) _) = clKAct37 hD_neg hD_fund (g₀ * g * B₀) _
          rw [← clKAct37_mul]; congr 1; ac_rfl
        have hU' := hT_ex ⟨⟨g, hg⟩, ⟨⟨c₁, c₂⟩, hc₁_bim, hc₂_bim, hc₁_comm, hc₂_anti, hc₁_nrd, hc₂_nrd⟩⟩
        dsimp only [Uset, Set.mem_ofPred_eq] at hU'
        funext ⟨Q, hQ_sdiff⟩
        by_cases hQP : Q = P₀
        · have hQ_eq : (⟨Q, hQ_sdiff⟩ : ↥S_notT) = ⟨P₀, hP₀_sdiff⟩ := Subtype.ext hQP
          rw [hQ_eq, Function.update_self]
          dsimp only [sig, T_map]
          have hbim_eq1 : bimodN37 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 (clKAct37 hD_neg hD_fund g₀ x₂).1.1 =
              bimodN37 x₁'.1.1 x₂'.1.1 := by rw [hx₁', hx₂']
          have hbim_eq2 : bimodN37 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 (w37 (clKAct37 hD_neg hD_fund g₀ x₂).1.1) =
              bimodN37 x₁'.1.1 (w37 x₂'.1.1) := by rw [hx₁', hx₂']
          have hflip := interior_gluing_not_dvd_flip_37 hD_neg hD_fund hχ37 hP₀ 𝔭₀ h𝔭₀_prime h𝔭₀_norm h𝔭₀_sq
            (hz_bim x₁) (hz_bim x₂) (hz_nrd x₁) (hz_nrd x₂) (hz_comm x₁) (hz_comm x₂) (hz_t x₂)
            hc₁_bim hc₂_bim hc₁_comm hc₂_anti hc₁_nrd hc₂_nrd hsum hp₀_ndvd
            (hbim_eq1.symm ▸ hU'.1) (hbim_eq2.symm ▸ hU'.2.1)
          dsimp only at hflip
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
          change (∃ z ∈ bimodN37 x₁'.1.1 x₂'.1.1,
              x₁'.1.2 ⟨0, 1⟩ * ((p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 (z_of x₁) * c₁ * z_of x₂) +
                (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 (z_of x₁) * c₂ * j37Conj (z_of x₂)) * j37) =
              (P₀.natAbs : ℤ) • z) ↔
            ¬ (∃ z ∈ bimodN37 x₁.1.1 x₂.1.1, x₁.1.2 ⟨0, 1⟩ * (c₁ + c₂ * j37) = (P₀.natAbs : ℤ) • z)
          rw [← hx₁', ← hx₂']
          exact hflip
        · have hQ_ne : (⟨Q, hQ_sdiff⟩ : ↥S_notT) ≠ ⟨P₀, hP₀_sdiff⟩ := fun h ↦ hQP (congrArg Subtype.val h)
          rw [Function.update_of_ne hQ_ne]
          have hQ : Q ∈ GrossGenus.primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hQ_sdiff).1
          dsimp only [sig, T_map]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          set z₁ := z_of x₁; set z₂ := z_of x₂
          set c₁' := (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₁ * z₂)
          set c₂' := (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * c₂ * j37Conj z₂)
          have hW_conj : x₁'.1.2 ⟨0, 1⟩ * (c₁' + c₂' * j37) =
              (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ *
                (x₁.1.2 ⟨0, 1⟩ * (c₁ + c₂ * j37)) * z₂) := by
            have hj_conj : j37Conj z₂ * j37 = j37 * z₂ := by
              rw [j37Conj_eq, mul_assoc, invB37_mul j37_ne_zero, mul_one]
            have hadj_c : x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ =
                adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * x₁.1.2 ⟨0, 1⟩ := by
              have h1 := hz_comm x₁ ⟨0, 1⟩; rw [hx₁'] at h1
              have h2 : (p₀ : ℤ) • (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁) =
                  (p₀ : ℤ) • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * x₁.1.2 ⟨0, 1⟩) := by
                calc _ = adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * (z₁ * x₁'.1.2 ⟨0, 1⟩) *
                        adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ := by
                      rw [← mul_assoc (adjN37 _ _ _), adjN37_mul_self_of_nrd (hz_nrd x₁), Algebra.smul_mul_assoc, one_mul]
                      exact (Algebra.smul_mul_assoc _ _ _).symm
                  _ = _ := by dsimp only [z₁]; rw [← h1]; simp only [mul_assoc, self_mul_adjN37_of_nrd (hz_nrd x₁), Algebra.mul_smul_comm, mul_one]
              have h3 : (p₀ : ℚ) • (x₁'.1.2 ⟨0, 1⟩ * adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁) =
                  (p₀ : ℚ) • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * x₁.1.2 ⟨0, 1⟩) := by
                simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
              have h4 := congrArg ((p₀ : ℚ)⁻¹ • ·) h3; simpa [smul_smul, hp₀_ne] using h4
            have h1 : c₁' + c₂' * j37 =
                (p₀ : ℚ)⁻¹ • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * (c₁ + c₂ * j37) * z₂) := by
              dsimp only [c₁', c₂']
              rw [Algebra.smul_mul_assoc, ← smul_add]; congr 1
              rw [mul_assoc _ (j37Conj z₂) j37, hj_conj, mul_add, add_mul]; simp only [mul_assoc]
            rw [h1, Algebra.mul_smul_comm, ← mul_assoc, ← mul_assoc, hadj_c]; simp only [mul_assoc]
          have hcop_pQ : IsCoprime (p₀ : ℤ) (Q.natAbs : ℤ) := by
            have hcop_PQ : IsCoprime P₀ Q := GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP₀ hQ (Ne.symm hQP)
            have hnat : Nat.Coprime P₀.natAbs Q.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop_PQ
            have hp0_dvd : p₀ ∣ P₀.natAbs := by
              obtain ⟨_, ⟨k, hk1, hk_eq⟩, _, _, _, _⟩ := primeDiscrsOf_props 37 hD_neg hD_fund hχ37 hP₀
              rw [hk_eq]; exact dvd_pow_self _ (by omega)
            rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
            exact hnat.coprime_dvd_left hp0_dvd
          have hδ_O : ∀ x : X37 D, x.1.2 ⟨0, 1⟩ ∈ O37 x.1.1 := fun x ↦ by
            have h2ω : (2 : ℚ) • x.1.2 (omegaD D) - ((D : ℚ) : B37) = x.1.2 ⟨0, 1⟩ := by
              have := congrArg x.1.2 (two_smul_omegaD_sub_D (D := D)); rw [map_sub, map_smul] at this
              have hDm : x.1.2 ((D : ℚ) : K) = ((D : ℚ) : B37) := by
                change x.1.2 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B37); rw [AlgHom.commutes]; ext <;> simp
              rwa [hDm] at this
            rw [← h2ω, show (2 : ℚ) • x.1.2 (omegaD D) = (2 : ℤ) • x.1.2 (omegaD D) by norm_cast,
              show ((D : ℚ) : B37) = (D : B37) by norm_cast]
            exact (O37 x.1.1).sub_mem ((O37 x.1.1).zsmul_mem x.2 2) (intCast_mem (O37 x.1.1) D)
          constructor
          · rintro ⟨w', hw', hw'_eq⟩
            set W := x₁.1.2 ⟨0, 1⟩ * (c₁ + c₂ * j37)
            have hW_bim : W ∈ bimodN37 x₁.1.1 x₂.1.1 :=
              O37_mul_bimodN37 _ _ (hδ_O x₁) ((bimodN37 x₁.1.1 x₂.1.1).add_mem hc₁_bim
                (by have := bimodN37_mul_j37 x₁.1.1 (w37 x₂.1.1) hc₂_bim; rwa [w37_invol] at this))
            have hpW : (p₀ : ℤ) • W = (Q.natAbs : ℤ) • (z₁ * w' * adjN37 x₂.1.1 (clKAct37 hD_neg hD_fund g₀ x₂).1.1 z₂) := by
              have h1 := congrArg ((p₀ : ℚ) • ·) (hw'_eq.symm.trans hW_conj)
              simp only [smul_smul, mul_inv_cancel₀ hp₀_ne, one_smul] at h1
              have h2 := congrArg (fun u ↦ z₁ * u * adjN37 x₂.1.1 (clKAct37 hD_neg hD_fund g₀ x₂).1.1 z₂) h1
              simp only [← mul_assoc] at h2
              rw [mul_assoc (z₁ * adjN37 _ _ _ * W) z₂ (adjN37 _ _ _), self_mul_adjN37_of_nrd (hz_nrd x₂),
                self_mul_adjN37_of_nrd (hz_nrd x₁), Algebra.smul_mul_assoc, one_mul,
                Algebra.mul_smul_comm (p₀ : ℤ) ((p₀ : ℤ) • W) 1, mul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h2
              have h3 : (p₀ : ℚ) • ((p₀ : ℤ) • W) =
                  (p₀ : ℚ) • ((Q.natAbs : ℤ) • (z₁ * w' * adjN37 x₂.1.1 (clKAct37 hD_neg hD_fund g₀ x₂).1.1 z₂)) := by
                rw [show (p₀ : ℚ) • ((p₀ : ℤ) • W) = ((p₀ : ℤ) • ((p₀ : ℤ) • W)) by norm_cast, ← h2]
                rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
              have h4 := congrArg ((p₀ : ℚ)⁻¹ • ·) h3; simpa [smul_smul, hp₀_ne] using h4
            have hzw_bim : z₁ * w' * adjN37 x₂.1.1 (clKAct37 hD_neg hD_fund g₀ x₂).1.1 z₂ ∈ bimodN37 x₁.1.1 x₂.1.1 :=
              bimodN37_mul_bimodN37_le _ _ _
                (bimodN37_mul_bimodN37_le _ _ _ (hz_bim x₁) (by rw [hx₁', hx₂']; exact hw'))
                (adjN37_mem_bimodN37 _ _ (hz_bim x₂))
            obtain ⟨a_b, b_b, hab⟩ := hcop_pQ
            refine ⟨a_b • (z₁ * w' * adjN37 x₂.1.1 (clKAct37 hD_neg hD_fund g₀ x₂).1.1 z₂) + b_b • W,
              (bimodN37 x₁.1.1 x₂.1.1).add_mem ((bimodN37 x₁.1.1 x₂.1.1).zsmul_mem hzw_bim a_b)
                ((bimodN37 x₁.1.1 x₂.1.1).zsmul_mem hW_bim b_b), ?_⟩
            calc W = (1 : ℤ) • W := (one_zsmul W).symm
              _ = (a_b * (p₀ : ℤ) + b_b * (Q.natAbs : ℤ)) • W := by rw [hab]
              _ = a_b • ((p₀ : ℤ) • W) + b_b • ((Q.natAbs : ℤ) • W) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
              _ = (Q.natAbs : ℤ) • _ := by rw [hpW, smul_comm a_b (Q.natAbs : ℤ), smul_comm b_b (Q.natAbs : ℤ), ← smul_add]
          · rintro ⟨w, hw, hw_eq⟩
            set W' := x₁'.1.2 ⟨0, 1⟩ * (c₁' + c₂' * j37)
            have hW'_bim : W' ∈ bimodN37 x₁'.1.1 x₂'.1.1 :=
              O37_mul_bimodN37 _ _ (hδ_O x₁') ((bimodN37 x₁'.1.1 x₂'.1.1).add_mem hU'.1
                (by have := bimodN37_mul_j37 x₁'.1.1 (w37 x₂'.1.1) hU'.2.1; rwa [w37_invol] at this))
            have hpW' : (p₀ : ℤ) • W' = (Q.natAbs : ℤ) • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * w * z₂) := by
              have h1 := congrArg ((p₀ : ℚ) • ·) hW_conj
              simp only [smul_smul, mul_inv_cancel₀ hp₀_ne, one_smul] at h1
              rw [hw_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h1
              rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, h1]
            have hzw_bim : adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * w * z₂ ∈ bimodN37 x₁'.1.1 x₂'.1.1 := by
              rw [← hx₁', ← hx₂']
              exact bimodN37_mul_bimodN37_le _ _ _ (bimodN37_mul_bimodN37_le _ _ _ (adjN37_mem_bimodN37 _ _ (hz_bim x₁)) hw) (hz_bim x₂)
            obtain ⟨a_b, b_b, hab⟩ := hcop_pQ
            refine ⟨a_b • (adjN37 x₁.1.1 (clKAct37 hD_neg hD_fund g₀ x₁).1.1 z₁ * w * z₂) + b_b • W',
              (bimodN37 x₁'.1.1 x₂'.1.1).add_mem ((bimodN37 x₁'.1.1 x₂'.1.1).zsmul_mem hzw_bim a_b)
                ((bimodN37 x₁'.1.1 x₂'.1.1).zsmul_mem hW'_bim b_b), ?_⟩
            calc W' = (1 : ℤ) • W' := (one_zsmul W').symm
              _ = (a_b * (p₀ : ℤ) + b_b * (Q.natAbs : ℤ)) • W' := by rw [hab]
              _ = a_b • ((p₀ : ℤ) • W') + b_b • ((Q.natAbs : ℤ) • W') := by rw [add_zsmul, mul_zsmul, mul_zsmul]
              _ = (Q.natAbs : ℤ) • _ := by rw [hpW', smul_comm a_b (Q.natAbs : ℤ), smul_comm b_b (Q.natAbs : ℤ), ← smul_add]
      refine Finset.card_le_card_of_injOn T_map ?_ (fun a₁ _ a₂ _ h ↦ hT_inj h)
      intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hT_sig a, ha]
    -- All sign-pattern fibers have equal cardinality!
    have hfib_eq : ∀ σ : ↥S_notT → Bool,
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
          (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have hflip_eq : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
          (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
            (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
        intro P₀ σ
        refine le_antisymm (hflip_le P₀ σ) ?_
        have h2 := hflip_le P₀ (Function.update σ P₀ !(σ P₀))
        have hinv : Function.update (Function.update σ P₀ (Bool.not (σ P₀))) P₀
            (Bool.not (Function.update σ P₀ (Bool.not (σ P₀)) P₀)) = σ := by
          funext Q; by_cases hQ : Q = P₀
          · subst hQ; simp
          · simp [Function.update_of_ne hQ]
        have h2' : (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ (Bool.not (σ P₀)))).card ≤
            (Finset.univ.filter (fun a : All ↦ sig a = Function.update (Function.update σ P₀ (Bool.not (σ P₀))) P₀
              (Bool.not (Function.update σ P₀ (Bool.not (σ P₀)) P₀)))).card := h2
        rwa [hinv] at h2'
      have hind : ∀ (s : Finset ↥S_notT) (σ : ↥S_notT → Bool),
          (∀ P, σ P = false → P ∈ s) →
          (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
            (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro σ hσ
          have htrue : σ = fun _ ↦ true := by
            funext P; cases h : σ P
            · exact absurd (hσ P h) (Finset.notMem_empty P)
            · rfl
          rw [htrue]
        | @insert P₀ s hP₀_not ih =>
          intro σ hσ
          by_cases hval : σ P₀ = true
          · refine ih σ fun P hPf ↦ ?_
            rcases Finset.mem_insert.mp (hσ P hPf) with rfl | hs
            · rw [hval] at hPf; exact absurd hPf (by decide)
            · exact hs
          · have hfalse : σ P₀ = false := Bool.eq_false_iff.mpr hval
            rw [hflip_eq P₀ σ]
            refine ih (Function.update σ P₀ !(σ P₀)) fun P hPf ↦ ?_
            by_cases hP : P = P₀
            · subst hP; simp [hfalse] at hPf
            · rw [Function.update_of_ne hP] at hPf
              exact (Finset.mem_insert.mp (hσ P hPf)).resolve_left hP
      exact fun σ ↦ hind Finset.univ σ (fun _ _ ↦ Finset.mem_univ _)
    have htotal : Fintype.card All =
        2 ^ S_notT.card * (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have hpart : Fintype.card All =
          ∑ σ : ↥S_notT → Bool, (Finset.univ.filter (fun a : All ↦ sig a = σ)).card := by
        rw [← Finset.card_univ, ← Finset.card_biUnion]
        · congr 1; ext a; simp
        · intro σ₁ _ σ₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro a ha₁ ha₂; exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
      rw [hpart, Finset.sum_congr rfl fun σ _ ↦ hfib_eq σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, smul_eq_mul]
    have hAll_card : Fintype.card All =
        G2.card * (4 * GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂) := by
      let : ∀ g : ↥G2, Fintype ↥(Uset g.1) := fun g ↦ Fintype.ofFinite ↥(Uset g.1)
      have hF : Fintype.card All = ∑ g : ↥G2, Fintype.card ↥(Uset g.1) := by convert Fintype.card_sigma
      have hterm'' : ∀ g : ↥G2, Fintype.card ↥(Uset g.1) =
          4 * GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂ := by
        intro g; rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact (hU_card g.1 g.2).2
      rw [hF, Finset.sum_congr rfl fun g _ ↦ hterm'' g, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, smul_eq_mul]
    have h2G2 : 2 * G2.card = 2 ^ (GrossGenus.primeDiscrsOf hD_fund).card :=
      two_mul_card_twoTorsion_eq_two_pow hD_neg hD_fund
    have hpow_split : (GrossGenus.primeDiscrsOf hD_fund).card = T.card + S_notT.card := by
      have hsub : T ⊆ GrossGenus.primeDiscrsOf hD_fund := Finset.filter_subset _ _
      have h := Finset.card_sdiff_add_card_eq_card hsub
      change (GrossGenus.primeDiscrsOf hD_fund).card = T.card + (GrossGenus.primeDiscrsOf hD_fund \ T).card
      omega
    have hglue_nat : ∑ g ∈ G2, (GluingSetN37 (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard =
        2 * (2 ^ T.card * (GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂)) := by
      have h1 : 2 ^ S_notT.card * (∑ g ∈ G2, (GluingSetN37 (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard) =
          2 ^ S_notT.card * (2 * (2 ^ T.card * (GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂))) := by
        calc 2 ^ S_notT.card * (∑ g ∈ G2, (GluingSetN37 (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard)
            = Fintype.card All := by rw [hsum_glue_eq, ← htotal]
          _ = 2 * (2 * G2.card) * (GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂) := by
                rw [hAll_card]; ring
          _ = 2 * 2 ^ (T.card + S_notT.card) * (GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂) := by
                rw [h2G2, hpow_split]
          _ = 2 ^ S_notT.card * (2 * (2 ^ T.card * (GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂))) := by
                rw [pow_add]; ring
      exact mul_left_cancel₀ (pow_ne_zero S_notT.card (by decide : 2 ≠ 0)) h1
    have hglue_c : ∑ g ∈ G2, ((GluingSetN37 (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard : ℂ) =
        2 * ((2 : ℂ) ^ T.card * ((GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ))) := by
      rw [← Nat.cast_sum]; exact_mod_cast hglue_nat
    rw [hglue_c]; ring
  · rw [ite_eq_right hsq, mul_zero]
    have hempty : Fiber = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨A, B⟩ hAB
      simp only [Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
      refine hsq ⟨A, ?_⟩
      calc C₁ * C₂ * C_W = (A * B⁻¹) * (A * B * C_W⁻¹) * C_W := by rw [hAB.1, hAB.2]
        _ = A * A := by simp [mul_assoc, mul_left_comm, mul_comm]
    rw [hempty, Finset.sum_empty, mul_zero]

end OptimalEmbeddings37

/-! ## Section 5: Gross (1987) Proposition 6.4 for Level 37 -/

open TauTrack.GrossZagier.GrossTraceLocal in
open TauTrack.S75.TwistFricke in
/-- **Gross (1987) Proposition 6.4 for Level 37**: for every negative fundamental discriminant
`D < 0` with `χ_D(37) = -1` and every `m : ℕ`, the `m`-th Fourier coefficient of the Gross
theta series `grossTheta ((embA D)/2) ((embC D)/2) ((embC D)/2)` equals `grossTraceRHS 37 hD_fund m`. -/
theorem coeff37_grossTheta_eq_grossTraceRHS {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1) (m : ℕ) :
    coeff37 m (grossTheta ((embA D : ℚ) / 2) ((embC D : ℚ) / 2) ((embC D : ℚ) / 2)) =
      grossTraceRHS 37 hD_fund m := by
  have : Fact (¬ IsSquare (D : ℚ)) := ⟨by
    rintro ⟨r, hr⟩
    have h1 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
    have h2 : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    linarith⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact coeff37_zero_grossTheta_eq_grossTraceRHS hD_neg hD_fund hχ37
  · rw [coeff37_eq_sum_X37Pos hD_neg hD_fund hχ37 m]
    have hsplit : ∀ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
        ∀ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
          ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
              nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) =
          ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
              x₁.1.2 ⟨0, 1⟩ * b = b * x₂.1.2 ⟨0, 1⟩ ∧
              nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) +
          ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
              x₁.1.2 ⟨0, 1⟩ * b = -b * x₂.1.2 ⟨0, 1⟩ ∧
              nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) +
          ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁),
            ((GluingSet37 x₁ x₂ n₁ ((m * D.natAbs - n₁) / 37)).ncard : ℂ) := by
      intro x₁ hx₁ x₂ hx₂
      have hnat := bimod37_ncard_eq_boundary_add_interior hD_neg hD_fund hχ37
        ((Set.Finite.mem_toFinset _).mp hx₁) ((Set.Finite.mem_toFinset _).mp hx₂) hm
      exact_mod_cast hnat
    have hsum_split :
        (1 / 2 : ℂ) * ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
          ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
            ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
                nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) =
        (1 / 2 : ℂ) * ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
          ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
            ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
                x₁.1.2 ⟨0, 1⟩ * b = b * x₂.1.2 ⟨0, 1⟩ ∧
                nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) +
        (1 / 2 : ℂ) * ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
          ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
            ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
                x₁.1.2 ⟨0, 1⟩ * b = -b * x₂.1.2 ⟨0, 1⟩ ∧
                nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) +
        ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁),
          (1 / 2 : ℂ) * ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
            ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
              ((GluingSet37 x₁ x₂ n₁ ((m * D.natAbs - n₁) / 37)).ncard : ℂ) := by
      have h1 : ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
            ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
              ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
                  nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) =
          (∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
            ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
              ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
                  x₁.1.2 ⟨0, 1⟩ * b = b * x₂.1.2 ⟨0, 1⟩ ∧
                  nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ)) +
          (∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
            ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
              ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
                  x₁.1.2 ⟨0, 1⟩ * b = -b * x₂.1.2 ⟨0, 1⟩ ∧
                  nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ)) +
          ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁),
            ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
              ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
                ((GluingSet37 x₁ x₂ n₁ ((m * D.natAbs - n₁) / 37)).ncard : ℂ) := by
        calc _ = ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
                ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
                  (({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
                      x₁.1.2 ⟨0, 1⟩ * b = b * x₂.1.2 ⟨0, 1⟩ ∧
                      nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) +
                  ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
                      x₁.1.2 ⟨0, 1⟩ * b = -b * x₂.1.2 ⟨0, 1⟩ ∧
                      nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) +
                  ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁),
                    ((GluingSet37 x₁ x₂ n₁ ((m * D.natAbs - n₁) / 37)).ncard : ℂ)) :=
              Finset.sum_congr rfl fun x₁ hx₁ ↦ Finset.sum_congr rfl fun x₂ hx₂ ↦ hsplit x₁ hx₁ x₂ hx₂
          _ = _ := by
              simp_rw [Finset.sum_add_distrib]
              congr 1
              calc ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
                    ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
                      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁),
                        ((GluingSet37 x₁ x₂ n₁ ((m * D.natAbs - n₁) / 37)).ncard : ℂ)
                  = ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
                      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁),
                        ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
                          ((GluingSet37 x₁ x₂ n₁ ((m * D.natAbs - n₁) / 37)).ncard : ℂ) :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = _ := Finset.sum_comm
      rw [h1, mul_add, mul_add]
      congr 1
      rw [Finset.mul_sum]
    have hb1 := sum_boundary_n2_zero_37 hD_neg hD_fund hχ37 hm
    have hb2 := sum_boundary_n1_zero_37 hD_neg hD_fund hχ37 hm
    simp only [SetLike.mem_coe] at hsum_split hb1 hb2
    rw [hsum_split, hb1, hb2]
    have hint : ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁),
          (1 / 2 : ℂ) * ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
            ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
              ((GluingSet37 x₁ x₂ n₁ ((m * D.natAbs - n₁) / 37)).ncard : ℂ) =
        grossTraceInterior 37 hD_fund m := by
      rw [grossTraceInterior_37_eq_sum_classPairs hD_neg hD_fund hχ37 hm]
      exact Finset.sum_congr rfl fun n₁ hn₁ ↦
        interior_sum_eq_classPairs_37 hD_neg hD_fund hχ37 hm hn₁
    rw [hint]
    simp only [grossTraceRHS, hm.ne', ↓reduceIte]

end TauTrack.GrossZagier.GrossHeight37
