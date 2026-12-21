module

public import TauTrack.GrossZagier.GrossHeight11Fiber
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.GrossZagier.GrossHeight37Fiber

/-!
# Gross's Height-Pairing Identity for Level 11 (`GrossHeightPrime`)

Part 4 of the level-11 Gross Proposition 6.4 proof:
CRT gluing across primes `p ∣ D`, the mod-16 matrix isomorphism `rho1_16` / `mu11_16`,
local gluing for both odd primes and `p = 2` (ramified `P₀ ∈ {-4, ±8}`), the interior
sum formula `interior_sum_11_eq_classPairs`, and the final theorem
`coeff11_grossTheta11_eq_grossTraceRHS`.

All earlier parts of the proof are modularized into:
- `GrossHeight11Orders` (Hasse–Minkowski re-exports, `Orders11`, `h(B₁₁) = 2`, mod-`p` matrix reps)
- `GrossHeight11ClK` (`X11 D`, `Cl(K)`-action, `eichler_count_11_allD`, `m = 0`)
- `GrossHeight11Fiber` (bimodules, orthogonal splitting, `CW11`, boundary sums, genus theory)
-/

@[expose] public section

namespace TauTrack.GrossZagier.GrossHeightPrime

open TauCeti IsDedekindDomain NumberField NumberField.InfinitePlace Quaternion
open TauTrack.GrossZagier.QuadFieldConj
open TauTrack.GrossZagier.GrossGenus
open TauTrack.GrossZagier.GrossGenusTheory
open scoped NumberField TensorProduct

section OptimalEmbeddings11

/-! ### Section 5b: CRT gluing, mod-16 isomorphism, and local gluing -/

private noncomputable def bimod11CoordEquiv (i j : Bool) : bimod11 i j ≃+ (Fin 4 → ℤ) :=
  match i, j with
  | false, false =>
      (AddEquiv.ofBijective
        ({ toFun := fun w : Fin 4 → ℤ ↦ ⟨ofCoord basisO1 w, ⟨w, rfl⟩⟩
           map_zero' := Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O1])
           map_add' := fun a b ↦ Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring) } :
          (Fin 4 → ℤ) →+ bimod11 false false)
        ⟨fun _ _ h ↦ ofCoord_O1_injective (congrArg Subtype.val h),
         fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩).symm
  | false, true =>
      (AddEquiv.ofBijective
        ({ toFun := fun w : Fin 4 → ℤ ↦ ⟨ofCoord basisI12_11 w, ⟨w, rfl⟩⟩
           map_zero' := Subtype.ext (by ext <;> simp [ofCoord_I12_11])
           map_add' := fun a b ↦ Subtype.ext (by ext <;> simp [ofCoord_I12_11] <;> ring) } :
          (Fin 4 → ℤ) →+ bimod11 false true)
        ⟨fun _ _ h ↦ ofCoord_I12_11_injective (congrArg Subtype.val h),
         fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩).symm
  | true, false =>
      (AddEquiv.ofBijective
        ({ toFun := fun w : Fin 4 → ℤ ↦ ⟨star (ofCoord basisI12_11 w), ⟨ofCoord basisI12_11 w, ⟨w, rfl⟩, rfl⟩⟩
           map_zero' := Subtype.ext (by ext <;> simp [ofCoord_I12_11])
           map_add' := fun a b ↦ Subtype.ext (by ext <;> simp [ofCoord_I12_11] <;> ring) } :
          (Fin 4 → ℤ) →+ bimod11 true false)
        ⟨fun a b h ↦ ofCoord_I12_11_injective (star_injective (congrArg Subtype.val h)),
         fun ⟨_, _, ⟨w, rfl⟩, h⟩ ↦ ⟨w, Subtype.ext h⟩⟩).symm
  | true, true =>
      (AddEquiv.ofBijective
        ({ toFun := fun w : Fin 4 → ℤ ↦ ⟨ofCoord basisO2 w, ⟨w, rfl⟩⟩
           map_zero' := Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O2])
           map_add' := fun a b ↦ Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O2] <;> ring) } :
          (Fin 4 → ℤ) →+ bimod11 true true)
        ⟨fun _ _ h ↦ ofCoord_O2_injective (congrArg Subtype.val h),
         fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩).symm

/-- Divisibility by `k : ℤ` in `bimod11 i j` is equivalent to `k ∣ coord r` for all `r : Fin 4`. -/
private lemma exists_zsmul_bimod11_iff (i j : Bool) (x : bimod11 i j) (k : ℤ) :
    (∃ z ∈ bimod11 i j, x.1 = k • z) ↔ ∀ r : Fin 4, k ∣ bimod11CoordEquiv i j x r := by
  constructor
  · rintro ⟨z, hz, hx⟩ r
    have h1 : x = k • (⟨z, hz⟩ : bimod11 i j) := Subtype.ext hx
    have h2 := congrArg (fun u ↦ bimod11CoordEquiv i j u r) h1
    rw [map_zsmul, Pi.smul_apply, smul_eq_mul] at h2
    exact ⟨bimod11CoordEquiv i j ⟨z, hz⟩ r, h2⟩
  · intro h
    choose q hq using h
    refine ⟨((bimod11CoordEquiv i j).symm q).1, ((bimod11CoordEquiv i j).symm q).2, ?_⟩
    have h1 : x = k • (bimod11CoordEquiv i j).symm q := by
      apply (bimod11CoordEquiv i j).injective
      ext r
      rw [map_zsmul, Pi.smul_apply, smul_eq_mul, AddEquiv.apply_symm_apply]
      exact hq r
    exact congrArg Subtype.val h1

/-- CRT for `bimod11 i j`: divisibility by `D` is equivalent to divisibility by every prime
discriminant `P ∈ primeDiscrsOf hD_fund`. -/
private lemma bimod11_div_D_iff_forall_primeDiscr {D : ℤ} (hD_fund : Int.IsFundamentalDiscr D)
    {i j : Bool} {x : B11} (hx : x ∈ bimod11 i j) :
    (∃ z ∈ bimod11 i j, x = D • z) ↔
      ∀ P ∈ GrossGenus.primeDiscrsOf hD_fund, ∃ z ∈ bimod11 i j, x = P • z := by
  rw [exists_zsmul_bimod11_iff i j ⟨x, hx⟩ D]
  simp_rw [exists_zsmul_bimod11_iff i j ⟨x, hx⟩]
  have hprod_dvd : ∀ (S : Finset ℤ), S ⊆ GrossGenus.primeDiscrsOf hD_fund →
      ∀ c : ℤ, (∏ P ∈ S, P) ∣ c ↔ ∀ P ∈ S, P ∣ c := by
    intro S
    induction S using Finset.induction with
    | empty => intro _ c; simp
    | @insert P S₀ hP_not ih =>
      intro hS c
      have hP : P ∈ GrossGenus.primeDiscrsOf hD_fund := hS (Finset.mem_insert_self P S₀)
      have hS₀ : S₀ ⊆ GrossGenus.primeDiscrsOf hD_fund := (Finset.subset_insert P S₀).trans hS
      have hcop : IsCoprime P (∏ Q ∈ S₀, Q) := by
        refine IsCoprime.prod_right fun Q hQ ↦ ?_
        exact GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP (hS₀ hQ) (fun heq ↦ hP_not (heq ▸ hQ))
      have hmul_dvd : P * (∏ Q ∈ S₀, Q) ∣ c ↔ P ∣ c ∧ (∏ Q ∈ S₀, Q) ∣ c :=
        ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
         fun ⟨h1, h2⟩ ↦ IsCoprime.mul_dvd hcop h1 h2⟩
      rw [Finset.prod_insert hP_not, hmul_dvd, ih hS₀]
      simp [Finset.mem_insert]
  have hD_eq : D = ∏ P ∈ GrossGenus.primeDiscrsOf hD_fund, P :=
    (GrossGenus.primeDiscrsOf_prod hD_fund).symm
  constructor
  · intro h P hP r
    exact (hprod_dvd _ (Finset.Subset.refl _) (bimod11CoordEquiv i j ⟨x, hx⟩ r)).mp (hD_eq ▸ h r) P hP
  · intro h r
    rw [hD_eq]
    exact (hprod_dvd _ (Finset.Subset.refl _) (bimod11CoordEquiv i j ⟨x, hx⟩ r)).mpr (fun P hP ↦ h P hP r)

/-- Exact bimodule scaling factor `sBimod11 i j = 2` if `i = true, j = false`, else `1`. -/
private def sBimod11 (i j : Bool) : ℚ := if i && !j then 2 else 1

private lemma sBimod11_ne_zero (i j : Bool) : sBimod11 i j ≠ 0 := by
  cases i <;> cases j <;> simp [sBimod11]

/-- For every `i, j : Bool`, `sBimod11 i j • v ∈ bimod11 i j ↔ ∀ a ∈ R11 i, a * v ∈ R11 j`. -/
private lemma mem_bimod11_iff_R11_mul (i j : Bool) (v : B11) :
    sBimod11 i j • v ∈ bimod11 i j ↔ ∀ a ∈ R11 i, a * v ∈ R11 j := by
  cases i <;> cases j
  · -- `(false, false)`: `O1 * v ⊆ O1 ↔ v ∈ O1`
    have hs : sBimod11 false false = 1 := rfl
    rw [hs, one_smul]
    constructor
    · intro hv a ha; exact O1.mul_mem ha hv
    · intro h; simpa [bimod11, R11] using h 1 O1.one_mem
  · -- `(false, true)`: `O1 * v ⊆ I12_11 ↔ v ∈ I12_11`
    have hs : sBimod11 false true = 1 := rfl
    rw [hs, one_smul]
    constructor
    · intro hv a ha; exact R11_mul_left_O1 true ha hv
    · intro h; simpa [bimod11, R11] using h 1 O1.one_mem
  · -- `(true, false)`: `I12_11 * v ⊆ O1 ↔ 2 • v ∈ star I12_11`
    have hs : sBimod11 true false = 2 := rfl
    rw [hs]
    constructor
    · rintro ⟨w, hw, h2v⟩ a ha
      have h2v' : star w = (2 : ℚ) • v := h2v
      have h1 : (2 : ℚ) • (a * v) = a * star w := by
        rw [← Algebra.mul_smul_comm, ← h2v']
      have h2 := I12_11_mul_star_I12_11_div2 ha hw
      have h3 : a * v = (1 / 2 : ℚ) • (a * star w) := by
        rw [← h1, smul_smul]; norm_num
      rwa [h3]
    · intro h
      have h0 := h (basisI12_11 0) ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
      have h1 := h (basisI12_11 1) ⟨![0, 1, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
      have h2 := h (basisI12_11 2) ⟨![0, 0, 1, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
      obtain ⟨w0, hw0⟩ := h0
      obtain ⟨w1, hw1⟩ := h1
      obtain ⟨w2, hw2⟩ := h2
      have h2v_eq : (2 : ℚ) • v = ofCoord basisO1 w0 := by
        have : basisI12_11 0 * v = (2 : ℚ) • v := by ext <;> simp [basisI12_11]
        rw [← this, ← hw0]
      have hv_eq : v = ⟨(w0 0 : ℚ) / 2 + (w0 2 : ℚ) / 4, (w0 1 : ℚ) / 2 + (w0 3 : ℚ) / 4,
          (w0 2 : ℚ) / 4, (w0 3 : ℚ) / 4⟩ := by
        have h' := congrArg ((1 / 2 : ℚ) • ·) h2v_eq
        rw [smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at h'
        rw [h', TauTrack.GrossZagier.ofCoord_O1]; ext <;> simp <;> ring
      have hmod1 : (2 : ℤ) ∣ w0 0 - w0 3 := by
        have himJ1 := congrArg QuaternionAlgebra.imJ hw1
        rw [hv_eq, TauTrack.GrossZagier.ofCoord_O1] at himJ1
        simp [basisI12_11] at himJ1
        have hcomb : ((w0 0 - w0 3 : ℤ) : ℚ) = 2 * ((-w1 2 - w0 3 : ℤ) : ℚ) := by
          push_cast; linarith
        exact ⟨-w1 2 - w0 3, by exact_mod_cast hcomb⟩
      have hmod2 : (2 : ℤ) ∣ -(w0 1 + w0 2 + w0 3) := by
        have himJ2 := congrArg QuaternionAlgebra.imJ hw2
        rw [hv_eq, TauTrack.GrossZagier.ofCoord_O1] at himJ2
        simp [basisI12_11] at himJ2
        have hcomb : ((-(w0 1 + w0 2 + w0 3) : ℤ) : ℚ) = 2 * ((w2 2 - w0 2 : ℤ) : ℚ) := by
          push_cast; linarith
        exact ⟨w2 2 - w0 2, by exact_mod_cast hcomb⟩
      obtain ⟨q0, hq0⟩ := hmod1
      obtain ⟨q3, hq3⟩ := hmod2
      refine ⟨(2 : ℚ) • star v, ?_, by
        change star ((2 : ℚ) • star v) = (2 : ℚ) • v
        ext <;> simp⟩
      refine ⟨![q0, w0 2, w0 3, q3], ?_⟩
      rw [ofCoord_I12_11, hv_eq]
      have hq0_q : (w0 0 : ℚ) - w0 3 = 2 * q0 := by exact_mod_cast hq0
      have hq3_q : -((w0 1 : ℚ) + w0 2 + w0 3) = 2 * q3 := by exact_mod_cast hq3
      ext <;> simp <;> linarith
  · -- `(true, true)`: `I12_11 * v ⊆ I12_11 ↔ v ∈ O2`
    have hs : sBimod11 true true = 1 := rfl
    rw [hs, one_smul]
    constructor
    · intro hv a ha; exact I12_11_mul_O2 ha hv
    · intro h; exact (mul_mem_R11_iff true v).mp h

/-- Explicit ring isomorphism `O1 →+* M₂(ZMod 16)` via `I = !![0, -1; 1, 0]`,
`(1+j)/2 = !![4, 1; 1, -3]`, `(i+k)/2 = !![-1, 3; 4, 1]`. -/
private noncomputable def rho1_16_fun (w : Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 16) :=
  !![((w 0 + 4 * w 2 - w 3 : ℤ) : ZMod 16), ((-w 1 + w 2 + 3 * w 3 : ℤ) : ZMod 16);
     ((w 1 + w 2 + 4 * w 3 : ℤ) : ZMod 16), ((w 0 - 3 * w 2 + w 3 : ℤ) : ZMod 16)]

private lemma bimod11CoordEquiv_O1_symm (w : Fin 4 → ℤ) :
    ((bimod11CoordEquiv false false).symm w).1 = ofCoord basisO1 w := rfl

private noncomputable def rho1_16 : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod 16) where
  toFun x := rho1_16_fun (bimod11CoordEquiv false false ⟨x.1, x.2⟩)
  map_one' := by
    change rho1_16_fun (bimod11CoordEquiv false false ⟨1, O1.one_mem⟩) = 1
    have h1 : bimod11CoordEquiv false false ⟨1, O1.one_mem⟩ = ![1, 0, 0, 0] := by
      apply (bimod11CoordEquiv false false).symm.injective
      rw [AddEquiv.symm_apply_apply]
      apply Subtype.ext
      rw [bimod11CoordEquiv_O1_symm]
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1]
    rw [h1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rho1_16_fun]
  map_zero' := by
    change rho1_16_fun (bimod11CoordEquiv false false ⟨0, O1.zero_mem⟩) = 0
    have h0 : bimod11CoordEquiv false false ⟨0, O1.zero_mem⟩ = 0 := map_zero _
    rw [h0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rho1_16_fun]
  map_add' x y := by
    have hadd : bimod11CoordEquiv false false ⟨(x + y).1, (x + y).2⟩ =
        bimod11CoordEquiv false false ⟨x.1, x.2⟩ + bimod11CoordEquiv false false ⟨y.1, y.2⟩ :=
      map_add (bimod11CoordEquiv false false) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
    change rho1_16_fun (bimod11CoordEquiv false false ⟨(x + y).1, (x + y).2⟩) = _
    rw [hadd]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rho1_16_fun] <;> ring
  map_mul' x y := by
    set a := bimod11CoordEquiv false false ⟨x.1, x.2⟩
    set b := bimod11CoordEquiv false false ⟨y.1, y.2⟩
    have hx : x.1 = ofCoord basisO1 a := by
      rw [← bimod11CoordEquiv_O1_symm a]
      exact (congrArg Subtype.val ((bimod11CoordEquiv false false).symm_apply_apply ⟨x.1, x.2⟩)).symm
    have hy : y.1 = ofCoord basisO1 b := by
      rw [← bimod11CoordEquiv_O1_symm b]
      exact (congrArg Subtype.val ((bimod11CoordEquiv false false).symm_apply_apply ⟨y.1, y.2⟩)).symm
    let c0 : ℤ := a 0 * b 0 - a 1 * b 1 - 3 * a 2 * b 2 - 3 * a 3 * b 3 - a 3 * b 1
    let c1 : ℤ := a 0 * b 1 + a 1 * b 0 + 3 * a 2 * b 3 - 3 * a 3 * b 2 + a 2 * b 1
    let c2 : ℤ := a 0 * b 2 + a 2 * b 0 + a 2 * b 2 + a 3 * b 1 - a 1 * b 3
    let c3 : ℤ := a 0 * b 3 + a 3 * b 0 + a 1 * b 2 - a 2 * b 1 + a 3 * b 2
    let c : Fin 4 → ℤ := ![c0, c1, c2, c3]
    have hxy : x.1 * y.1 = ofCoord basisO1 c := by
      rw [hx, hy]
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, c, c0, c1, c2, c3] <;> ring
    have hc : bimod11CoordEquiv false false ⟨(x * y).1, (x * y).2⟩ = c := by
      apply (bimod11CoordEquiv false false).symm.injective
      rw [AddEquiv.symm_apply_apply]
      exact Subtype.ext hxy
    change rho1_16_fun (bimod11CoordEquiv false false ⟨(x * y).1, (x * y).2⟩) = rho1_16_fun a * rho1_16_fun b
    rw [hc]
    have hc0 : c 0 = c0 := rfl; have hc1 : c 1 = c1 := rfl
    have hc2 : c 2 = c2 := rfl; have hc3 : c 3 = c3 := rfl
    have h16 : (16 : ZMod 16) = 0 := rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [rho1_16_fun, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1, hc2, hc3, c0, c1, c2, c3]; push_cast)
    · linear_combination -((a 2 : ZMod 16) * b 2 + a 3 * b 3) * h16
    · linear_combination -((a 2 : ZMod 16) * b 3 - a 3 * b 2) * h16
    · linear_combination ((a 2 : ZMod 16) * b 3 - a 3 * b 2) * h16
    · linear_combination -((a 2 : ZMod 16) * b 2 + a 3 * b 3) * h16

private lemma det_rho1_16 (x : O1) :
    (rho1_16 x).det = ((bimod11CoordEquiv false false ⟨x.1, x.2⟩ 0 ^ 2 +
      bimod11CoordEquiv false false ⟨x.1, x.2⟩ 0 * bimod11CoordEquiv false false ⟨x.1, x.2⟩ 2 +
      bimod11CoordEquiv false false ⟨x.1, x.2⟩ 1 ^ 2 +
      bimod11CoordEquiv false false ⟨x.1, x.2⟩ 1 * bimod11CoordEquiv false false ⟨x.1, x.2⟩ 3 +
      3 * bimod11CoordEquiv false false ⟨x.1, x.2⟩ 2 ^ 2 +
      3 * bimod11CoordEquiv false false ⟨x.1, x.2⟩ 3 ^ 2 : ℤ) : ZMod 16) := by
  set w := bimod11CoordEquiv false false ⟨x.1, x.2⟩
  change (rho1_16_fun w).det = _
  simp only [rho1_16_fun, Matrix.det_fin_two_of]
  push_cast
  have h16 : (16 : ZMod 16) = 0 := rfl
  linear_combination -((w 2 : ZMod 16) ^ 2 + (w 3 : ZMod 16) ^ 2) * h16

private lemma det_rho1_16_eq_nrd (x : O1) {k : ℕ} (hk : nrd x.1 = (k : ℚ)) :
    (rho1_16 x).det = (k : ZMod 16) := by
  set w := bimod11CoordEquiv false false ⟨x.1, x.2⟩
  have hx : x.1 = ofCoord basisO1 w := by
    rw [← bimod11CoordEquiv_O1_symm w]
    exact (congrArg Subtype.val ((bimod11CoordEquiv false false).symm_apply_apply ⟨x.1, x.2⟩)).symm
  have hn : (w 0 ^ 2 + w 0 * w 2 + w 1 ^ 2 + w 1 * w 3 + 3 * w 2 ^ 2 + 3 * w 3 ^ 2 : ℤ) = (k : ℤ) := by
    rw [hx, nrd, TauTrack.GrossZagier.ofCoord_O1] at hk
    exact_mod_cast (by push_cast; linarith :
      ((w 0 ^ 2 + w 0 * w 2 + w 1 ^ 2 + w 1 * w 3 + 3 * w 2 ^ 2 + 3 * w 3 ^ 2 : ℤ) : ℚ) = ((k : ℤ) : ℚ))
  rw [det_rho1_16, hn, Int.cast_natCast]

/-- Explicit inverse of `rho1_16_fun` on coordinates mod 16: `53 * 13 ≡ 1 (mod 16)`! -/
private lemma rho1_16_dvd_iff (x : O1) (d : ℕ) (hd : d ∣ 16) :
    (∃ z ∈ O1, x.1 = (d : ℤ) • z) ↔ ∀ r c : Fin 2, ((d : ℤ) : ZMod 16) ∣ rho1_16 x r c := by
  set w := bimod11CoordEquiv false false ⟨x.1, x.2⟩
  have hiff_w : (∃ z ∈ O1, x.1 = (d : ℤ) • z) ↔ ∀ i : Fin 4, (d : ℤ) ∣ w i :=
    exists_zsmul_bimod11_iff false false ⟨x.1, x.2⟩ (d : ℤ)
  rw [hiff_w]
  have hd_mod : ∀ a : ℤ, (d : ℤ) ∣ a ↔ ((d : ℤ) : ZMod 16) ∣ (a : ZMod 16) := by
    intro a
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨(q : ZMod 16), by push_cast; rfl⟩
    · rintro ⟨q, hq⟩
      have h16 : (16 : ℤ) ∣ a - (d : ℤ) * q.val := by
        rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; simp [hq]
      obtain ⟨s, hs⟩ := h16
      obtain ⟨t, ht⟩ := hd
      refine ⟨q.val + t * s, ?_⟩
      have ht' : (16 : ℤ) = (d : ℤ) * (t : ℤ) := by exact_mod_cast ht
      calc a = (a - (d : ℤ) * q.val) + (d : ℤ) * q.val := by ring
        _ = 16 * s + (d : ℤ) * q.val := by rw [hs]
        _ = (d : ℤ) * (q.val + t * s) := by rw [ht']; ring
  simp_rw [hd_mod]
  constructor
  · intro h r c
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    fin_cases r <;> fin_cases c <;>
      (change ((d : ℤ) : ZMod 16) ∣ rho1_16_fun w _ _; simp only [rho1_16_fun, Matrix.of_apply]; push_cast)
    · exact dvd_sub (dvd_add h0 (dvd_mul_of_dvd_right h2 _)) h3
    · exact dvd_add (dvd_add (dvd_neg.mpr h1) h2) (dvd_mul_of_dvd_right h3 _)
    · exact dvd_add (dvd_add h1 h2) (dvd_mul_of_dvd_right h3 _)
    · exact dvd_add (dvd_sub h0 (dvd_mul_of_dvd_right h2 _)) h3
  · intro h
    have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
    change ((d : ℤ) : ZMod 16) ∣ ((w 0 + 4 * w 2 - w 3 : ℤ) : ZMod 16) at h00
    change ((d : ℤ) : ZMod 16) ∣ ((-w 1 + w 2 + 3 * w 3 : ℤ) : ZMod 16) at h01
    change ((d : ℤ) : ZMod 16) ∣ ((w 1 + w 2 + 4 * w 3 : ℤ) : ZMod 16) at h10
    change ((d : ℤ) : ZMod 16) ∣ ((w 0 - 3 * w 2 + w 3 : ℤ) : ZMod 16) at h11
    push_cast at h00 h01 h10 h11
    have hA : ((d : ℤ) : ZMod 16) ∣ 7 * (w 2 : ZMod 16) - 2 * (w 3 : ZMod 16) := by
      have : 7 * (w 2 : ZMod 16) - 2 * (w 3 : ZMod 16) =
          ((w 0 : ZMod 16) + 4 * w 2 - w 3) - ((w 0 : ZMod 16) - 3 * w 2 + w 3) := by ring
      rw [this]; exact dvd_sub h00 h11
    have hB : ((d : ℤ) : ZMod 16) ∣ 2 * (w 2 : ZMod 16) + 7 * (w 3 : ZMod 16) := by
      have : 2 * (w 2 : ZMod 16) + 7 * (w 3 : ZMod 16) =
          (-(w 1 : ZMod 16) + w 2 + 3 * w 3) + ((w 1 : ZMod 16) + w 2 + 4 * w 3) := by ring
      rw [this]; exact dvd_add h01 h10
    have hw2 : ((d : ℤ) : ZMod 16) ∣ (w 2 : ZMod 16) := by
      have : (w 2 : ZMod 16) = 13 * (7 * (7 * (w 2 : ZMod 16) - 2 * (w 3 : ZMod 16)) +
          2 * (2 * (w 2 : ZMod 16) + 7 * (w 3 : ZMod 16))) := by
        have h1 : (13 : ZMod 16) * 53 = 1 := rfl
        linear_combination -(w 2 : ZMod 16) * h1
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _)) _
    have hw3 : ((d : ℤ) : ZMod 16) ∣ (w 3 : ZMod 16) := by
      have : (w 3 : ZMod 16) = 13 * (7 * (2 * (w 2 : ZMod 16) + 7 * (w 3 : ZMod 16)) -
          2 * (7 * (w 2 : ZMod 16) - 2 * (w 3 : ZMod 16))) := by
        have h1 : (13 : ZMod 16) * 53 = 1 := rfl
        linear_combination -(w 3 : ZMod 16) * h1
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_right hA _)) _
    have hw0 : ((d : ℤ) : ZMod 16) ∣ (w 0 : ZMod 16) := by
      have : (w 0 : ZMod 16) = ((w 0 : ZMod 16) + 4 * w 2 - w 3) - 4 * w 2 + w 3 := by ring
      rw [this]; exact dvd_add (dvd_sub h00 (dvd_mul_of_dvd_right hw2 _)) hw3
    have hw1 : ((d : ℤ) : ZMod 16) ∣ (w 1 : ZMod 16) := by
      have : (w 1 : ZMod 16) = ((w 1 : ZMod 16) + w 2 + 4 * w 3) - w 2 - 4 * w 3 := by ring
      rw [this]; exact dvd_sub (dvd_sub h10 hw2) (dvd_mul_of_dvd_right hw3 _)
    intro i; fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
    · exact hw3

/-- Explicit element `g₁₂ ∈ I12_11` of reduced norm `10 = 2 * 5` (coprime to 2!). -/
private def g12_11 : B11 := basisI12_11 1 + basisI12_11 2

private lemma g12_11_mem_I12 : g12_11 ∈ I12_11 :=
  ⟨![0, 1, 1, 0], by rw [ofCoord_I12_11]; ext <;> simp [g12_11, basisI12_11] <;> norm_num⟩

private lemma nrd_g12_11 : nrd g12_11 = 10 := by
  simp [g12_11, basisI12_11, nrd]; norm_num

private lemma g12_11_mul_star : g12_11 * star g12_11 = ⟨10, 0, 0, 0⟩ := by
  ext <;> simp [g12_11, basisI12_11] <;> norm_num

private lemma star_mul_g12_11 : star g12_11 * g12_11 = ⟨10, 0, 0, 0⟩ := by
  ext <;> simp [g12_11, basisI12_11] <;> norm_num

/-- Unified mod-16 matrix map `mu11_16 i j : bimod11 i j →+ M₂(ZMod 16)` via `g12_11`. -/
private noncomputable def mu11_16 (i j : Bool) (x : B11) (hx : x ∈ bimod11 i j) :
    Matrix (Fin 2) (Fin 2) (ZMod 16) :=
  match i, j with
  | false, false => rho1_16 ⟨x, hx⟩
  | false, true  => rho1_16 ⟨(1 / 2 : ℚ) • (x * star g12_11),
      I12_11_mul_star_I12_11_div2 hx g12_11_mem_I12⟩
  | true, false  => (13 : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * x), by
      obtain ⟨w, hw, rfl⟩ := hx
      exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw⟩
  | true, true   => (13 : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * x * star g12_11),
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hx) g12_11_mem_I12⟩

private lemma rho1_16_congr {a b : O1} (h : a.1 = b.1) : rho1_16 a = rho1_16 b :=
  congrArg rho1_16 (Subtype.ext h)

private lemma rho1_16_zsmul (n : ℤ) (u : O1) :
    rho1_16 ⟨n • u.1, O1.zsmul_mem u.2 n⟩ = (n : ZMod 16) • rho1_16 u := by
  change rho1_16_fun (bimod11CoordEquiv false false (n • (⟨u.1, u.2⟩ : bimod11 false false))) =
    (n : ZMod 16) • rho1_16_fun (bimod11CoordEquiv false false ⟨u.1, u.2⟩)
  rw [map_zsmul]
  ext r c; fin_cases r <;> fin_cases c <;> simp [rho1_16_fun] <;> ring

private lemma mu11_16_one (i : Bool) :
    mu11_16 i i 1 (by cases i <;> [exact O1.one_mem; exact O2.one_mem]) = 1 := by
  cases i
  · exact map_one rho1_16
  · simp only [mu11_16]
    have h1 : rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * 1 * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 O2.one_mem) g12_11_mem_I12⟩ =
        rho1_16 ⟨(5 : ℤ) • (1 : B11), O1.zsmul_mem O1.one_mem 5⟩ := by
      refine rho1_16_congr ?_
      change (1 / 2 : ℚ) • (g12_11 * 1 * star g12_11) = (5 : ℤ) • (1 : B11)
      rw [mul_one, g12_11_mul_star, ← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp; norm_num
    rw [h1, rho1_16_zsmul 5 ⟨1, O1.one_mem⟩]
    change (13 : ZMod 16) • ((5 : ZMod 16) • rho1_16 1) = 1
    rw [map_one, smul_smul, show (13 : ZMod 16) * 5 = 1 from rfl, one_smul]

private lemma mu11_16_add (i j : Bool) {x y : B11} (hx : x ∈ bimod11 i j) (hy : y ∈ bimod11 i j) :
    mu11_16 i j (x + y) ((bimod11 i j).add_mem hx hy) = mu11_16 i j x hx + mu11_16 i j y hy := by
  cases i <;> cases j
  · change rho1_16 ⟨x + y, _⟩ = rho1_16 ⟨x, hx⟩ + rho1_16 ⟨y, hy⟩
    rw [← map_add]; exact rho1_16_congr rfl
  · simp only [mu11_16, ← map_add]
    exact rho1_16_congr (by simp [add_mul, smul_add])
  · simp only [mu11_16, ← smul_add, ← map_add]
    congr 1; exact rho1_16_congr (by simp [mul_add, smul_add])
  · simp only [mu11_16, ← smul_add, ← map_add]
    congr 1; exact rho1_16_congr (by simp [mul_add, add_mul, smul_add])

private lemma mu11_16_zsmul (i j : Bool) (n : ℤ) {x : B11} (hx : x ∈ bimod11 i j) :
    mu11_16 i j (n • x) ((bimod11 i j).zsmul_mem hx n) = (n : ZMod 16) • mu11_16 i j x hx := by
  have hz_smul : ∀ (a : B11), n • a = (n : ℚ) • a := fun a ↦ (Int.cast_smul_eq_zsmul ℚ n a).symm
  cases i <;> cases j
  · exact rho1_16_zsmul n ⟨x, hx⟩
  · simp only [mu11_16]
    rw [← rho1_16_zsmul n ⟨(1 / 2 : ℚ) • (x * star g12_11), I12_11_mul_star_I12_11_div2 hx g12_11_mem_I12⟩]
    refine rho1_16_congr ?_
    change (1 / 2 : ℚ) • ((n • x) * star g12_11) = n • ((1 / 2 : ℚ) • (x * star g12_11))
    rw [hz_smul, hz_smul, Algebra.smul_mul_assoc, smul_comm]
  · simp only [mu11_16]
    have hx' : (1 / 2 : ℚ) • (g12_11 * x) ∈ O1 := by
      obtain ⟨w, hw, rfl⟩ := hx; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw
    rw [smul_comm, ← rho1_16_zsmul n ⟨(1 / 2 : ℚ) • (g12_11 * x), hx'⟩]
    congr 1; refine rho1_16_congr ?_
    change (1 / 2 : ℚ) • (g12_11 * (n • x)) = n • ((1 / 2 : ℚ) • (g12_11 * x))
    rw [hz_smul, hz_smul, Algebra.mul_smul_comm, smul_comm]
  · simp only [mu11_16]
    rw [smul_comm, ← rho1_16_zsmul n ⟨(1 / 2 : ℚ) • (g12_11 * x * star g12_11),
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hx) g12_11_mem_I12⟩]
    congr 1; refine rho1_16_congr ?_
    change (1 / 2 : ℚ) • (g12_11 * (n • x) * star g12_11) = n • ((1 / 2 : ℚ) • (g12_11 * x * star g12_11))
    rw [hz_smul, hz_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_comm]

private lemma mu11_16_mul_left (i j : Bool) {a b : B11} (ha : a ∈ O11 i) (hb : b ∈ bimod11 i j) :
    mu11_16 i j (a * b) (O11_mul_bimod11 i j ha hb) =
      mu11_16 i i a (by cases i <;> exact ha) * mu11_16 i j b hb := by
  have hten : ∀ x y : B11, x * (star g12_11 * g12_11) * y = (10 : ℚ) • (x * y) := fun x y ↦ by
    rw [star_mul_g12_11]; ext <;> simp <;> ring
  have h5z : ∀ x : B11, (5 : ℤ) • ((1 / 2 : ℚ) • x) = (5 / 2 : ℚ) • x := fun x ↦ by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
  cases i <;> cases j
  · change rho1_16 ⟨a * b, _⟩ = rho1_16 ⟨a, ha⟩ * rho1_16 ⟨b, hb⟩
    rw [← map_mul]; exact rho1_16_congr rfl
  · simp only [mu11_16, ← map_mul]
    exact rho1_16_congr (by simp [Algebra.mul_smul_comm, mul_assoc])
  · simp only [mu11_16]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have hb' : (1 / 2 : ℚ) • (g12_11 * (a * b)) ∈ O1 := by
      obtain ⟨w, hw, h⟩ := O11_mul_bimod11 true false ha hb
      rw [← h]; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (g12_11 * a * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 ha) g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * b), by obtain ⟨w, hw, rfl⟩ := hb; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b))), O1.zsmul_mem hb' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (g12_11 * a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * b)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b)))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (g12_11 * a * star g12_11) * (g12_11 * b) = (g12_11 * a) * (star g12_11 * g12_11) * b by
          simp only [mul_assoc], hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    rw [hprod, rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b)), hb'⟩, smul_smul,
      show (13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16) = 13 from rfl]
  · simp only [mu11_16]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have hab' : (1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11) ∈ O1 :=
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 (O2.mul_mem ha hb)) g12_11_mem_I12
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (g12_11 * a * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 ha) g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * b * star g12_11),
          I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hb) g12_11_mem_I12⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11)), O1.zsmul_mem hab' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (g12_11 * a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * b * star g12_11)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (g12_11 * a * star g12_11) * (g12_11 * b * star g12_11) =
          (g12_11 * a) * (star g12_11 * g12_11) * (b * star g12_11) by simp only [mul_assoc],
        hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    rw [hprod, rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11), hab'⟩, smul_smul,
      show (13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16) = 13 from rfl]

private lemma mu11_16_mul_right (i j : Bool) {b c : B11} (hb : b ∈ bimod11 i j) (hc : c ∈ O11 j) :
    mu11_16 i j (b * c) (bimod11_mul_O11 i j hb hc) =
      mu11_16 i j b hb * mu11_16 j j c (by cases j <;> exact hc) := by
  have hten : ∀ x y : B11, x * (star g12_11 * g12_11) * y = (10 : ℚ) • (x * y) := fun x y ↦ by
    rw [star_mul_g12_11]; ext <;> simp <;> ring
  have h5z : ∀ x : B11, (5 : ℤ) • ((1 / 2 : ℚ) • x) = (5 / 2 : ℚ) • x := fun x ↦ by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
  cases i <;> cases j
  · change rho1_16 ⟨b * c, _⟩ = rho1_16 ⟨b, hb⟩ * rho1_16 ⟨c, hc⟩
    rw [← map_mul]; exact rho1_16_congr rfl
  · simp only [mu11_16]
    rw [Matrix.mul_smul, ← map_mul]
    have hbc' : (1 / 2 : ℚ) • (b * c * star g12_11) ∈ O1 :=
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 hb hc) g12_11_mem_I12
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (b * star g12_11),
        I12_11_mul_star_I12_11_div2 hb g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * c * star g12_11),
          I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hc) g12_11_mem_I12⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (b * c * star g12_11)), O1.zsmul_mem hbc' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (b * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * c * star g12_11)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (b * c * star g12_11))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (b * star g12_11) * (g12_11 * c * star g12_11) =
          b * (star g12_11 * g12_11) * (c * star g12_11) by simp only [mul_assoc],
        hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    rw [hprod, rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (b * c * star g12_11), hbc'⟩, smul_smul,
      show (13 : ZMod 16) * ((5 : ℤ) : ZMod 16) = 1 from rfl, one_smul]
  · simp only [mu11_16]
    rw [Matrix.smul_mul, ← map_mul]
    congr 1; exact rho1_16_congr (by simp [Algebra.smul_mul_assoc, mul_assoc])
  · simp only [mu11_16]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have hbc' : (1 / 2 : ℚ) • (g12_11 * (b * c) * star g12_11) ∈ O1 :=
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 (O2.mul_mem hb hc)) g12_11_mem_I12
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (g12_11 * b * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hb) g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * c * star g12_11),
          I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hc) g12_11_mem_I12⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (b * c) * star g12_11)), O1.zsmul_mem hbc' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (g12_11 * b * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * c * star g12_11)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (b * c) * star g12_11))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (g12_11 * b * star g12_11) * (g12_11 * c * star g12_11) =
          (g12_11 * b) * (star g12_11 * g12_11) * (c * star g12_11) by simp only [mul_assoc],
        hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    rw [hprod, rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (g12_11 * (b * c) * star g12_11), hbc'⟩, smul_smul,
      show (13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16) = 13 from rfl]

private def uScale11_16 : Bool → Bool → ZMod 16
  | false, false => 1
  | false, true  => 5
  | true,  false => 13
  | true,  true  => 1

private lemma isUnit_uScale11_16 (i j : Bool) : IsUnit (uScale11_16 i j) := by
  cases i <;> cases j
  · exact isUnit_one
  · exact ⟨⟨5, 13, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨13, 5, rfl, rfl⟩, rfl⟩
  · exact isUnit_one

private lemma det_mu11_16 (i j : Bool) {x : B11} (hx : x ∈ bimod11 i j) {k : ℕ}
    (hk : nrd x = nrdScale11 i j * (k : ℚ)) :
    (mu11_16 i j x hx).det = uScale11_16 i j * (k : ZMod 16) := by
  have hn_smul : ∀ (c : ℚ) (y : B11), nrd (c • y) = c ^ 2 * nrd y := fun c y ↦ by
    simp [nrd]; ring
  cases i <;> cases j
  · simp only [nrdScale11, ite_true, one_mul] at hk
    simp only [mu11_16, uScale11_16, one_mul]
    exact det_rho1_16_eq_nrd ⟨x, hx⟩ hk
  · simp only [nrdScale11, Bool.false_eq_true, ite_false] at hk
    simp only [mu11_16, uScale11_16]
    have h1 : nrd ((1 / 2 : ℚ) • (x * star g12_11)) = ((5 * k : ℕ) : ℚ) := by
      rw [hn_smul, nrd_mul_B11, nrd_star_B11, hk, nrd_g12_11]; push_cast; ring
    have hdet := det_rho1_16_eq_nrd ⟨(1 / 2 : ℚ) • (x * star g12_11),
      I12_11_mul_star_I12_11_div2 hx g12_11_mem_I12⟩ h1
    simpa [Nat.cast_mul] using hdet
  · simp only [nrdScale11, Bool.true_eq_false, ite_false] at hk
    simp only [mu11_16, uScale11_16, Matrix.det_smul, Fintype.card_fin]
    have h1 : nrd ((1 / 2 : ℚ) • (g12_11 * x)) = ((5 * k : ℕ) : ℚ) := by
      rw [hn_smul, nrd_mul_B11, hk, nrd_g12_11]; push_cast; ring
    have hdet := det_rho1_16_eq_nrd ⟨(1 / 2 : ℚ) • (g12_11 * x), by
      obtain ⟨w, hw, rfl⟩ := hx; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw⟩ h1
    rw [hdet, Nat.cast_mul]
    have h13 : (13 : ZMod 16) ^ 2 * 5 = 13 := rfl
    linear_combination (k : ZMod 16) * h13
  · simp only [nrdScale11, ite_true, one_mul] at hk
    simp only [mu11_16, uScale11_16, one_mul, Matrix.det_smul, Fintype.card_fin]
    have h1 : nrd ((1 / 2 : ℚ) • (g12_11 * x * star g12_11)) = ((25 * k : ℕ) : ℚ) := by
      rw [hn_smul, nrd_mul_B11, nrd_mul_B11, nrd_star_B11, hk, nrd_g12_11]; push_cast; ring
    have hdet := det_rho1_16_eq_nrd ⟨(1 / 2 : ℚ) • (g12_11 * x * star g12_11),
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hx) g12_11_mem_I12⟩ h1
    rw [hdet, Nat.cast_mul]
    have h25 : (13 : ZMod 16) ^ 2 * 25 = 1 := rfl
    linear_combination (k : ZMod 16) * h25

private lemma mu11_16_dvd_iff (i j : Bool) {x : B11} (hx : x ∈ bimod11 i j) (d : ℕ) (hd : d ∣ 16) :
    (∃ z ∈ bimod11 i j, x = (d : ℤ) • z) ↔
      ∀ r c : Fin 2, ((d : ℤ) : ZMod 16) ∣ mu11_16 i j x hx r c := by
  have h13_unit : IsUnit (13 : ZMod 16) := ⟨⟨13, 5, rfl, rfl⟩, rfl⟩
  have hsmul13 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 16),
      (∀ r c, ((d : ℤ) : ZMod 16) ∣ ((13 : ZMod 16) • M) r c) ↔
        ∀ r c, ((d : ℤ) : ZMod 16) ∣ M r c := fun M ↦ by
    constructor
    · intro h r c
      have h1 := dvd_mul_of_dvd_right (h r c) (5 : ZMod 16)
      have h2 : (5 : ZMod 16) * ((13 : ZMod 16) • M) r c = M r c := by
        simp [Matrix.smul_apply, ← mul_assoc, show (5 : ZMod 16) * 13 = 1 from rfl]
      rwa [h2] at h1
    · intro h r c; exact dvd_mul_of_dvd_right (h r c) 13
  have hcop5 : IsCoprime (5 : ℤ) (d : ℤ) := by
    obtain ⟨t, ht⟩ := hd
    have ht' : (d : ℤ) * (t : ℤ) = 16 := by exact_mod_cast ht.symm
    exact ⟨-3, (t : ℤ), by linarith⟩
  have hbez_bimod : ∀ {y : B11}, y ∈ bimod11 i j →
      (∃ z ∈ bimod11 i j, (5 : ℤ) • y = (d : ℤ) • z) →
      ∃ z ∈ bimod11 i j, y = (d : ℤ) • z := by
    intro y hy ⟨z, hz, h5⟩
    obtain ⟨u, v, huv⟩ := hcop5
    refine ⟨u • z + v • y, (bimod11 i j).add_mem ((bimod11 i j).zsmul_mem hz u)
      ((bimod11 i j).zsmul_mem hy v), ?_⟩
    calc y = (1 : ℤ) • y := (one_zsmul y).symm
      _ = (u * 5 + v * d) • y := by rw [huv]
      _ = u • ((5 : ℤ) • y) + v • ((d : ℤ) • y) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = u • ((d : ℤ) • z) + v • ((d : ℤ) • y) := by rw [h5]
      _ = (d : ℤ) • (u • z + v • y) := by rw [smul_add, smul_comm u (d : ℤ), smul_comm v (d : ℤ)]
  cases i <;> cases j
  · exact rho1_16_dvd_iff ⟨x, hx⟩ d hd
  · simp only [mu11_16]
    rw [← rho1_16_dvd_iff _ d hd]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(1 / 2 : ℚ) • (z * star g12_11), I12_11_mul_star_I12_11_div2 hz g12_11_mem_I12, ?_⟩
      change (1 / 2 : ℚ) • (((d : ℤ) • z) * star g12_11) = (d : ℤ) • ((1 / 2 : ℚ) • (z * star g12_11))
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.smul_mul_assoc, smul_comm]
    · rintro ⟨w, hw, hw_eq⟩
      apply hbez_bimod hx
      refine ⟨w * g12_11, R11_mul_left_O1 true hw g12_11_mem_I12, ?_⟩
      have h1 := congrArg (· * g12_11) hw_eq
      rw [Algebra.smul_mul_assoc, mul_assoc, star_mul_g12_11] at h1
      have h2 : (1 / 2 : ℚ) • (x * (⟨10, 0, 0, 0⟩ : B11)) = (5 : ℤ) • x := by
        rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp <;> ring
      rw [h2] at h1
      calc (5 : ℤ) • x = ((d : ℤ) • w) * g12_11 := h1
        _ = (d : ℤ) • (w * g12_11) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.smul_mul_assoc]
  · simp only [mu11_16, hsmul13, ← rho1_16_dvd_iff _ d hd]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hz
      refine ⟨(1 / 2 : ℚ) • (g12_11 * star w), I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw, ?_⟩
      change (1 / 2 : ℚ) • (g12_11 * ((d : ℤ) • star w)) = (d : ℤ) • ((1 / 2 : ℚ) • (g12_11 * star w))
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm, smul_comm]
    · rintro ⟨w, hw, hw_eq⟩
      apply hbez_bimod hx
      refine ⟨star g12_11 * w, ⟨star w * g12_11, R11_mul_left_O1 true (star_mem_O11 false hw) g12_11_mem_I12, by simp⟩, ?_⟩
      have h1 := congrArg (star g12_11 * ·) hw_eq
      rw [Algebra.mul_smul_comm, ← mul_assoc, star_mul_g12_11] at h1
      have h2 : (1 / 2 : ℚ) • ((⟨10, 0, 0, 0⟩ : B11) * x) = (5 : ℤ) • x := by
        rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp <;> ring
      rw [h2] at h1
      calc (5 : ℤ) • x = star g12_11 * ((d : ℤ) • w) := h1
        _ = (d : ℤ) • (star g12_11 * w) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm]
  · simp only [mu11_16, hsmul13, ← rho1_16_dvd_iff _ d hd]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(1 / 2 : ℚ) • (g12_11 * z * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hz) g12_11_mem_I12, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_comm]
    · rintro ⟨w, hw, hw_eq⟩
      apply hbez_bimod hx
      apply hbez_bimod ((bimod11 true true).zsmul_mem hx 5)
      have hw' : (1 / 2 : ℚ) • (star g12_11 * w * g12_11) ∈ O2 := by
        change (1 / 2 : ℚ) • (star g12_11 * w * g12_11) ∈ O11 true
        rw [← mul_mem_R11_iff true]
        intro a ha
        have h1 : a * ((1 / 2 : ℚ) • (star g12_11 * w * g12_11)) =
            ((1 / 2 : ℚ) • (a * star g12_11)) * w * g12_11 := by
          simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
        rw [h1]
        exact R11_mul_left_O1 true (O1.mul_mem (I12_11_mul_star_I12_11_div2 ha g12_11_mem_I12) hw) g12_11_mem_I12
      refine ⟨(1 / 2 : ℚ) • (star g12_11 * w * g12_11), hw', ?_⟩
      have h1 := congrArg (fun u ↦ (1 / 2 : ℚ) • (star g12_11 * u * g12_11)) hw_eq
      have h2 : (1 / 2 : ℚ) • (star g12_11 * ((1 / 2 : ℚ) • (g12_11 * x * star g12_11)) * g12_11) =
          (5 : ℤ) • ((5 : ℤ) • x) := by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
          show star g12_11 * (g12_11 * x * star g12_11) * g12_11 =
            (star g12_11 * g12_11) * x * (star g12_11 * g12_11) by simp only [mul_assoc],
          star_mul_g12_11, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ]
        ext <;> simp <;> ring
      rw [h2] at h1
      calc (5 : ℤ) • ((5 : ℤ) • x) = (1 / 2 : ℚ) • (star g12_11 * ((d : ℤ) • w) * g12_11) := h1
        _ = (d : ℤ) • ((1 / 2 : ℚ) • (star g12_11 * w * g12_11)) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc, smul_comm]

/-- Normal form in `M₂(ZMod 16)` for any trace-0 matrix `Ω` with `Ω² = d₀ • 1` (`d₀ ≡ 2 or 3 mod 4`):
there exists `P ∈ GL₂(ZMod 16)` such that `P * Ω * P⁻¹ = !![0, 1; d₀, 0]`. -/
private lemma exists_conj_omega0_16 {d₀ : ℤ} (hd₀ : d₀ % 4 = 2 ∨ d₀ % 4 = 3)
    (Ω : Matrix (Fin 2) (Fin 2) (ZMod 16))
    (htr : Ω 0 0 + Ω 1 1 = 0) (hsq : Ω * Ω = (d₀ : ZMod 16) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 16))) :
    ∃ P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ,
      P.1 * Ω * P.inv = !![0, 1; (d₀ : ZMod 16), 0] := by
  set a := Ω 0 0
  set b := Ω 0 1
  set c := Ω 1 0
  have h11 : Ω 1 1 = -a := eq_neg_of_add_eq_zero_right htr
  have hdet : a * a + b * c = (d₀ : ZMod 16) := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ M 0 0) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c] using h00
  have hunit_or : IsUnit b ∨ IsUnit c := by
    by_contra h
    push Not at h
    have hb_ev : (2 : ZMod 16) ∣ b := by
      have hmod0 : b.val % 2 = 0 := by
        by_contra hodd
        have hcop : Nat.Coprime b.val 16 := by
          have : b.val % 2 = 1 := by omega
          exact (Nat.coprime_pow_right_iff (by norm_num : 0 < 4) b.val 2).mpr
            ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 ↦ by rw [Nat.dvd_iff_mod_eq_zero] at h2; omega)).symm)
        exact h.1 ((ZMod.isUnit_iff_coprime b.val 16).mpr hcop |> fun hu ↦ by rwa [ZMod.natCast_zmod_val] at hu)
      refine ⟨((b.val / 2 : ℕ) : ZMod 16), ?_⟩
      have hnat : b.val = 2 * (b.val / 2) := by omega
      have hcast : (b.val : ZMod 16) = 2 * ((b.val / 2 : ℕ) : ZMod 16) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hnat]
      rwa [ZMod.natCast_zmod_val] at hcast
    have hc_ev : (2 : ZMod 16) ∣ c := by
      have hmod0 : c.val % 2 = 0 := by
        by_contra hodd
        have hcop : Nat.Coprime c.val 16 := by
          have : c.val % 2 = 1 := by omega
          exact (Nat.coprime_pow_right_iff (by norm_num : 0 < 4) c.val 2).mpr
            ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 ↦ by rw [Nat.dvd_iff_mod_eq_zero] at h2; omega)).symm)
        exact h.2 ((ZMod.isUnit_iff_coprime c.val 16).mpr hcop |> fun hu ↦ by rwa [ZMod.natCast_zmod_val] at hu)
      refine ⟨((c.val / 2 : ℕ) : ZMod 16), ?_⟩
      have hnat : c.val = 2 * (c.val / 2) := by omega
      have hcast : (c.val : ZMod 16) = 2 * ((c.val / 2 : ℕ) : ZMod 16) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hnat]
      rwa [ZMod.natCast_zmod_val] at hcast
    obtain ⟨b', hb'⟩ := hb_ev
    obtain ⟨c', hc'⟩ := hc_ev
    have h4 : (4 : ℤ) ∣ (a.val : ℤ) ^ 2 - d₀ := by
      have h1 : (a * a - (d₀ : ZMod 16)) = -(4 * (b' * c')) := by
        rw [hb', hc'] at hdet; linear_combination hdet
      have h2 : (4 : ZMod 16) ∣ (((a.val : ℤ) ^ 2 - d₀ : ℤ) : ZMod 16) := by
        refine ⟨-(b' * c'), ?_⟩
        push_cast; simpa [sq] using h1
      obtain ⟨q, hq⟩ := h2
      have h16 : (16 : ℤ) ∣ ((a.val : ℤ) ^ 2 - d₀) - 4 * q.val := by
        rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast at hq ⊢
        rw [ZMod.natCast_zmod_val] at hq
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hq]; ring
      obtain ⟨s, hs⟩ := h16
      exact ⟨q.val + 4 * s, by linarith⟩
    obtain ⟨k, hk⟩ := h4
    have hsq4 : (a.val : ℤ) ^ 2 % 4 = 0 ∨ (a.val : ℤ) ^ 2 % 4 = 1 := by
      have := Int.emod_two_eq_zero_or_one (a.val : ℤ)
      rcases this with h0 | h1
      · left; obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero h0
        have : (a.val : ℤ) ^ 2 = 4 * r ^ 2 := by rw [hr]; ring
        omega
      · right; set t : ℤ := (a.val : ℤ) / 2
        have hodd : (a.val : ℤ) = 2 * t + 1 := by omega
        have : (a.val : ℤ) ^ 2 = 4 * (t ^ 2 + t) + 1 := by rw [hodd]; ring
        omega
    rcases hd₀ with h | h <;> rcases hsq4 with hs | hs <;> omega
  rcases hunit_or with ⟨ub, hub⟩ | ⟨uc, huc⟩
  · let P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ :=
      ⟨!![1, 0; a, b], !![1, 0; -a * ub.inv, ub.inv],
        by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← hub]
           linear_combination -a * ub.val_inv,
        by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← hub]
           ring⟩
    have hcomm : P.1 * Ω = !![0, 1; (d₀ : ZMod 16), 0] * P.1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, h11, show Ω 0 0 = a from rfl,
          show Ω 0 1 = b from rfl, show Ω 1 0 = c from rfl]
      · exact hdet
      · ring
    exact ⟨P, by rw [hcomm, Matrix.mul_assoc, P.val_inv, Matrix.mul_one]⟩
  · let P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ :=
      ⟨!![0, 1; c, -a], !![a * uc.inv, uc.inv; 1, 0],
        by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← huc]
           linear_combination a * uc.val_inv,
        by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← huc]
           ring⟩
    have hcomm : P.1 * Ω = !![0, 1; (d₀ : ZMod 16), 0] * P.1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, h11, show Ω 0 0 = a from rfl,
          show Ω 0 1 = b from rfl, show Ω 1 0 = c from rfl]
      · ring
      · linear_combination hdet
    exact ⟨P, by rw [hcomm, Matrix.mul_assoc, P.val_inv, Matrix.mul_one]⟩

/-- Local gluing at an even prime discriminant `P ∈ {-4, 8, -8}` when `2 ∣ n₁`. -/
private lemma even_gluing_p_dvd_n1_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P = 2)
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    {u₁ u₂ : B11} (hu₁ : u₁ ∈ bimod11 i₁ i₂) (hu₂ : u₂ ∈ bimod11 i₁ i₂)
    (hc₁ : φ₁.1 ⟨0, 1⟩ * u₁ = u₁ * φ₂.1 ⟨0, 1⟩)
    (hc₂ : φ₁.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * φ₂.1 ⟨0, 1⟩)
    {n₁ n₂ m : ℕ} (hn₁ : nrd u₁ = nrdScale11 i₁ i₂ * (n₁ : ℚ))
    (hn₂ : nrd u₂ = nrdScale11 i₁ i₂ * (n₂ : ℚ))
    (hsum : n₁ + 11 * n₂ = m * D.natAbs) (h2n1 : 2 ∣ n₁) :
    ∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P • z := by
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hP_even : P = -4 ∨ P = 8 ∨ P = -8 := by
    have h := (TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd)
    rcases h with h1 | h2
    · exact (TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp h1)
    · exfalso
      obtain ⟨q, hq_prime, hq_odd, rfl⟩ := h2
      have hodd : Odd (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q]; exact hq_odd
      obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
      rw [hp2] at hkP_eq
      have : 2 ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [hkP_eq]; exact dvd_pow_self 2 (by omega)
      obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := this; omega
  have hP_dvd_D : P ∣ D := dvd_of_mem_primeDiscrsOf hD_fund hP
  have h4D : (4 : ℤ) ∣ D := dvd_trans (by rcases hP_even with rfl | rfl | rfl <;> norm_num) hP_dvd_D
  obtain ⟨d₀, hd₀⟩ := h4D
  have hd₀_mod4 : d₀ % 4 = 2 ∨ d₀ % 4 = 3 := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
    · omega
    · have : D / 4 = d₀ := by omega
      rw [this] at h4; exact h4
  -- `ωₖ = φₖ ⟨0, 1/2⟩ ∈ O11 iₖ` satisfies `2 • ωₖ = δₖ`, `ωₖ.re = 0`, `ωₖ² = d₀`!
  have hω_mem : ∀ (i : Bool) (φ : Emb11 D i), φ.1 ⟨0, 1 / 2⟩ ∈ O11 i := fun i φ ↦ by
    have h1 : (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) =
        omegaD D - ⟨((2 * d₀ : ℤ) : ℚ), 0⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [omegaD, QuadraticAlgebra.re_sub, hd₀]; push_cast; ring
      · simp only [omegaD, QuadraticAlgebra.im_sub]; ring
    rw [h1, map_sub]
    have h2 : φ.1 ⟨((2 * d₀ : ℤ) : ℚ), 0⟩ = ((2 * d₀ : ℤ) : B11) := by
      change φ.1 (algebraMap ℚ _ ((2 * d₀ : ℤ) : ℚ)) = _
      rw [AlgHom.commutes]; ext <;> simp
    rw [h2]
    exact (O11 i).sub_mem φ.2 (intCast_mem (O11 i) (2 * d₀))
  set ω₁ := φ₁.1 ⟨0, 1 / 2⟩
  set ω₂ := φ₂.1 ⟨0, 1 / 2⟩
  have hω₁ : ω₁ ∈ O11 i₁ := hω_mem i₁ φ₁
  have hω₂ : ω₂ ∈ O11 i₂ := hω_mem i₂ φ₂
  have hδ₁_eq : φ₁.1 ⟨0, 1⟩ = (2 : ℤ) • ω₁ := by
    have : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = (2 : ℤ) • ⟨0, 1 / 2⟩ := by
      rw [two_zsmul]; ext <;> norm_num
    rw [this, map_zsmul]
  have hδ₂_eq : φ₂.1 ⟨0, 1⟩ = (2 : ℤ) • ω₂ := by
    have : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = (2 : ℤ) • ⟨0, 1 / 2⟩ := by
      rw [two_zsmul]; ext <;> norm_num
    rw [this, map_zsmul]
  have hω_sq : ∀ (i : Bool) (φ : Emb11 D i), φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩ = (d₀ : B11) := fun i φ ↦ by
    rw [← map_mul]
    have : (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1 / 2⟩ =
        algebraMap ℚ _ (d₀ : ℚ) := by
      change (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1 / 2⟩ = ⟨(d₀ : ℚ), 0⟩
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, hd₀]; push_cast; ring
      · simp only [QuadraticAlgebra.im_mul]; ring
    rw [this, AlgHom.commutes]; ext <;> simp
  have hω_tr : ∀ (i : Bool) (φ : Emb11 D i) (hω : φ.1 ⟨0, 1 / 2⟩ ∈ O11 i),
      mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω) 0 0 +
      mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω) 1 1 = 0 := by
    intro i φ hω
    set Ω := mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω)
    have h1_mem : (1 : B11) ∈ bimod11 i i := by cases i <;> [exact O1.one_mem; exact O2.one_mem]
    have h1_mu : mu11_16 i i 1 h1_mem = 1 := mu11_16_one i
    have hn_ω : nrd (φ.1 ⟨0, 1 / 2⟩) = nrdScale11 i i * ((-d₀).natAbs : ℚ) := by
      rw [nrd_algHom_B11 hD_neg φ.1 ⟨0, 1 / 2⟩, show nrdScale11 i i = 1 by simp [nrdScale11], one_mul]
      have hpos : 0 < -d₀ := by omega
      have h1 : ((-d₀).natAbs : ℤ) = -d₀ := Int.natAbs_of_nonneg hpos.le
      have h2 : (((-d₀).natAbs : ℤ) : ℚ) = ((-d₀ : ℤ) : ℚ) := by rw [h1]
      rw [Int.cast_natCast, Int.cast_neg] at h2
      rw [h2, hd₀]; push_cast; ring
    have hn_1ω : nrd (1 + φ.1 ⟨0, 1 / 2⟩) = nrdScale11 i i * ((1 - d₀).natAbs : ℚ) := by
      have : (1 : B11) + φ.1 ⟨0, 1 / 2⟩ = φ.1 ⟨1, 1 / 2⟩ := by
        have hsum1 : (⟨1, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = 1 + ⟨0, 1 / 2⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one]; ring
          · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_one]; ring
        rw [hsum1, map_add, map_one]
      rw [this, nrd_algHom_B11 hD_neg φ.1 ⟨1, 1 / 2⟩, show nrdScale11 i i = 1 by simp [nrdScale11], one_mul]
      have hpos : 0 < 1 - d₀ := by omega
      have h1 : ((1 - d₀).natAbs : ℤ) = 1 - d₀ := Int.natAbs_of_nonneg hpos.le
      have h2 : (((1 - d₀).natAbs : ℤ) : ℚ) = ((1 - d₀ : ℤ) : ℚ) := by rw [h1]
      rw [Int.cast_natCast, Int.cast_sub, Int.cast_one] at h2
      rw [h2, hd₀]; push_cast; ring
    have hdet_ω : Ω.det = -(d₀ : ZMod 16) := by
      have h := det_mu11_16 i i (by cases i <;> exact hω) hn_ω
      have hu : uScale11_16 i i = 1 := by cases i <;> rfl
      rw [hu, one_mul] at h
      have hpos : 0 < -d₀ := by omega
      have hnat : ((-d₀).natAbs : ℤ) = -d₀ := Int.natAbs_of_nonneg hpos.le
      rw [h, ← Int.cast_natCast, hnat, Int.cast_neg]
    have hdet_1ω : (1 + Ω).det = 1 - (d₀ : ZMod 16) := by
      have hω_bi : φ.1 ⟨0, 1 / 2⟩ ∈ bimod11 i i := by cases i <;> exact hω
      have h := det_mu11_16 i i ((bimod11 i i).add_mem h1_mem hω_bi) hn_1ω
      rw [mu11_16_add i i h1_mem hω_bi, h1_mu] at h
      have hu : uScale11_16 i i = 1 := by cases i <;> rfl
      rw [hu, one_mul] at h
      have hpos : 0 < 1 - d₀ := by omega
      have hnat : ((1 - d₀).natAbs : ℤ) = 1 - d₀ := Int.natAbs_of_nonneg hpos.le
      rw [h, ← Int.cast_natCast, hnat, Int.cast_sub, Int.cast_one]
    have hexp : (1 + Ω).det = 1 + (Ω 0 0 + Ω 1 1) + Ω.det := by
      simp [Matrix.det_fin_two]; ring
    linear_combination hdet_1ω - hexp - hdet_ω
  have hω_sq_mu : ∀ (i : Bool) (φ : Emb11 D i) (hω : φ.1 ⟨0, 1 / 2⟩ ∈ O11 i),
      mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω) *
      mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω) =
      (d₀ : ZMod 16) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 16)) := by
    intro i φ hω
    rw [← mu11_16_mul_left i i hω (by cases i <;> exact hω)]
    have h1_mem : (1 : B11) ∈ bimod11 i i := by cases i <;> [exact O1.one_mem; exact O2.one_mem]
    have h1_mu : mu11_16 i i 1 h1_mem = 1 := mu11_16_one i
    have heq : φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩ = d₀ • (1 : B11) := by
      rw [hω_sq i φ]; simp
    have hω_bi : φ.1 ⟨0, 1 / 2⟩ ∈ bimod11 i i := by cases i <;> exact hω
    have hmu : mu11_16 i i (φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩) (O11_mul_bimod11 i i hω hω_bi) =
        mu11_16 i i (d₀ • (1 : B11)) ((bimod11 i i).zsmul_mem h1_mem d₀) := by
      congr 1
    rw [hmu, mu11_16_zsmul i i d₀ h1_mem, h1_mu]
  set Ω₁ := mu11_16 i₁ i₁ ω₁ (by cases i₁ <;> exact hω₁)
  set Ω₂ := mu11_16 i₂ i₂ ω₂ (by cases i₂ <;> exact hω₂)
  obtain ⟨P₁, hP₁⟩ := exists_conj_omega0_16 hd₀_mod4 Ω₁ (hω_tr i₁ φ₁ hω₁) (hω_sq_mu i₁ φ₁ hω₁)
  obtain ⟨P₂, hP₂⟩ := exists_conj_omega0_16 hd₀_mod4 Ω₂ (hω_tr i₂ φ₂ hω₂) (hω_sq_mu i₂ φ₂ hω₂)
  set Ω₀ : Matrix (Fin 2) (Fin 2) (ZMod 16) := !![0, 1; (d₀ : ZMod 16), 0]
  have hu₂j_mem : u₂ * j11 ∈ bimod11 i₁ i₂ := bimod11_mul_O11 i₁ i₂ hu₂ (j11_mem_O11 i₂)
  set U₁ := P₁.1 * mu11_16 i₁ i₂ u₁ hu₁ * P₂.inv
  set U₂ := P₁.1 * mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem * P₂.inv
  have hω₁_u₁ : ω₁ * u₁ = u₁ * ω₂ := by
    have h1 := hc₁; rw [hδ₁_eq, hδ₂_eq, smul_mul_assoc, mul_smul_comm] at h1
    have h2 := congrArg ((1 / 2 : ℚ) • ·) h1
    have h3 : ∀ x : B11, (1 / 2 : ℚ) • ((2 : ℤ) • x) = x := fun x ↦ by
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat, smul_smul]; norm_num
    rw [h3, h3] at h2; exact h2
  have hω₁_u₂ : ω₁ * (u₂ * j11) = -(u₂ * j11) * ω₂ := by
    have h1 := hc₂; rw [hδ₁_eq, hδ₂_eq, smul_mul_assoc, neg_mul, mul_smul_comm] at h1
    have h2 := congrArg ((1 / 2 : ℚ) • ·) h1
    have h3 : ∀ x : B11, (1 / 2 : ℚ) • ((2 : ℤ) • x) = x := fun x ↦ by
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat, smul_smul]; norm_num
    rw [h3, smul_neg, h3] at h2
    rwa [neg_mul]
  have hU₁_comm : Ω₀ * U₁ = U₁ * Ω₀ := by
    have h1 : Ω₁ * mu11_16 i₁ i₂ u₁ hu₁ = mu11_16 i₁ i₂ u₁ hu₁ * Ω₂ := by
      rw [← mu11_16_mul_left i₁ i₂ hω₁ hu₁, ← mu11_16_mul_right i₁ i₂ hu₁ hω₂]; congr 1
    calc Ω₀ * U₁ = (P₁.1 * Ω₁ * P₁.inv) * (P₁.1 * mu11_16 i₁ i₂ u₁ hu₁ * P₂.inv) := by rw [hP₁]
      _ = P₁.1 * (Ω₁ * mu11_16 i₁ i₂ u₁ hu₁) * P₂.inv := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
      _ = P₁.1 * (mu11_16 i₁ i₂ u₁ hu₁ * Ω₂) * P₂.inv := by rw [h1]
      _ = U₁ * Ω₀ := by
          dsimp only [U₁]; rw [← hP₂]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₂.inv P₂.1, P₂.inv_val, Matrix.one_mul]
  have hU₂_anti : Ω₀ * U₂ = -(U₂ * Ω₀) := by
    have h1 : Ω₁ * mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem = -(mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem * Ω₂) := by
      rw [← mu11_16_mul_left i₁ i₂ hω₁ hu₂j_mem, ← mu11_16_mul_right i₁ i₂ hu₂j_mem hω₂]
      have hneg : mu11_16 i₁ i₂ (-(u₂ * j11 * ω₂)) ((bimod11 i₁ i₂).neg_mem (bimod11_mul_O11 i₁ i₂ hu₂j_mem hω₂)) =
          -mu11_16 i₁ i₂ (u₂ * j11 * ω₂) (bimod11_mul_O11 i₁ i₂ hu₂j_mem hω₂) := by
        have h1' := mu11_16_zsmul i₁ i₂ (-1) (bimod11_mul_O11 i₁ i₂ hu₂j_mem hω₂)
        have h2' : mu11_16 i₁ i₂ (-(u₂ * j11 * ω₂)) ((bimod11 i₁ i₂).neg_mem (bimod11_mul_O11 i₁ i₂ hu₂j_mem hω₂)) =
            mu11_16 i₁ i₂ ((-1 : ℤ) • (u₂ * j11 * ω₂)) ((bimod11 i₁ i₂).zsmul_mem (bimod11_mul_O11 i₁ i₂ hu₂j_mem hω₂) (-1)) := by
          congr 1; simp
        rw [h2', h1']; simp
      rw [← hneg]; congr 1; simpa [neg_mul] using hω₁_u₂
    calc Ω₀ * U₂ = (P₁.1 * Ω₁ * P₁.inv) * (P₁.1 * mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem * P₂.inv) := by rw [hP₁]
      _ = P₁.1 * (Ω₁ * mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem) * P₂.inv := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
      _ = P₁.1 * (-(mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem * Ω₂)) * P₂.inv := by rw [h1]
      _ = -(U₂ * Ω₀) := by
          dsimp only [U₂]; rw [← hP₂]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P₂.inv P₂.1, P₂.inv_val, Matrix.one_mul]
  -- Extract coordinates `U₁ = !![x, y; d₀*y, x]`, `U₂ = !![u, v; -d₀*v, -u]`!
  set x := U₁ 0 0; set y := U₁ 0 1
  set u := U₂ 0 0; set v := U₂ 0 1
  have hU₁_10 : U₁ 1 0 = (d₀ : ZMod 16) * y := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ M 0 0) hU₁_comm
    simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, x, y, mul_comm] using this
  have hU₁_11 : U₁ 1 1 = x := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ M 0 1) hU₁_comm
    simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, x, y] using this
  have hU₂_10 : U₂ 1 0 = -((d₀ : ZMod 16) * v) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ M 0 0) hU₂_anti
    simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, u, v, mul_comm] using this
  have hU₂_11 : U₂ 1 1 = -u := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ M 0 1) hU₂_anti
    simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, u, v] using this
  have hdet_U1 : U₁.det = P₁.1.det * uScale11_16 i₁ i₂ * P₂.inv.det * (n₁ : ZMod 16) := by
    simp only [U₁, Matrix.det_mul, det_mu11_16 i₁ i₂ hu₁ hn₁]; ring
  have hdet_U2 : U₂.det = P₁.1.det * uScale11_16 i₁ i₂ * P₂.inv.det * (11 * (n₂ : ZMod 16)) := by
    have hn₂j : nrd (u₂ * j11) = nrdScale11 i₁ i₂ * ((11 * n₂ : ℕ) : ℚ) := by
      rw [nrd_mul_B11, hn₂, nrd_j11]; push_cast; ring
    simp only [U₂, Matrix.det_mul, det_mu11_16 i₁ i₂ hu₂j_mem hn₂j, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hdet_U1_xy : U₁.det = x ^ 2 - (d₀ : ZMod 16) * y ^ 2 := by
    simp [Matrix.det_fin_two, x, y, hU₁_10, hU₁_11]; ring
  have hdet_U2_uv : U₂.det = -(u ^ 2 - (d₀ : ZMod 16) * v ^ 2) := by
    simp [Matrix.det_fin_two, u, v, hU₂_10, hU₂_11]; ring
  have hP_pos : P.natAbs ∣ 16 ∧ (∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P • z) ↔
      P.natAbs ∣ 16 ∧ ∀ r c : Fin 2, ((P.natAbs : ℤ) : ZMod 16) ∣ ((2 : ZMod 16) • (Ω₀ * (U₁ + U₂))) r c := by
    have hdiv16 : P.natAbs ∣ 16 := by rcases hP_even with rfl | rfl | rfl <;> norm_num
    have hsign : (∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P • z) ↔
        (∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = (P.natAbs : ℤ) • z) := by
      rcases Int.natAbs_eq P with h | h
      · exact ⟨fun ⟨z, hz, heq⟩ ↦ ⟨z, hz, by rwa [← h]⟩, fun ⟨z, hz, heq⟩ ↦ ⟨z, hz, by rwa [h]⟩⟩
      · exact ⟨fun ⟨z, hz, heq⟩ ↦ ⟨-z, (bimod11 i₁ i₂).neg_mem hz, by rw [smul_neg, ← neg_smul, ← h]; exact heq⟩,
          fun ⟨z, hz, heq⟩ ↦ ⟨-z, (bimod11 i₁ i₂).neg_mem hz, by rw [h, neg_smul, smul_neg, neg_neg]; exact heq⟩⟩
    have hmem_lhs : φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) ∈ bimod11 i₁ i₂ := by
      rw [hδ₁_eq, smul_mul_assoc]
      exact (bimod11 i₁ i₂).zsmul_mem (O11_mul_bimod11 i₁ i₂ hω₁ ((bimod11 i₁ i₂).add_mem hu₁ hu₂j_mem)) 2
    have hmu_eq : P₁.1 * mu11_16 i₁ i₂ (φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11)) hmem_lhs * P₂.inv =
        (2 : ZMod 16) • (Ω₀ * (U₁ + U₂)) := by
      have h1 : mu11_16 i₁ i₂ (φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11)) hmem_lhs =
          (2 : ZMod 16) • (Ω₁ * (mu11_16 i₁ i₂ u₁ hu₁ + mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem)) := by
        have h2 : φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = (2 : ℤ) • (ω₁ * (u₁ + u₂ * j11)) := by
          rw [hδ₁_eq, smul_mul_assoc]
        have h3 := mu11_16_zsmul i₁ i₂ 2 (x := ω₁ * (u₁ + u₂ * j11))
          (O11_mul_bimod11 i₁ i₂ hω₁ ((bimod11 i₁ i₂).add_mem hu₁ hu₂j_mem))
        have h4 : mu11_16 i₁ i₂ (φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11)) hmem_lhs =
            mu11_16 i₁ i₂ ((2 : ℤ) • (ω₁ * (u₁ + u₂ * j11)))
              ((bimod11 i₁ i₂).zsmul_mem (O11_mul_bimod11 i₁ i₂ hω₁ ((bimod11 i₁ i₂).add_mem hu₁ hu₂j_mem)) 2) := by
          congr 1
        rw [h4, h3, mu11_16_mul_left i₁ i₂ hω₁ ((bimod11 i₁ i₂).add_mem hu₁ hu₂j_mem),
          mu11_16_add]; norm_cast
      rw [h1, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc P₁.1 * (Ω₁ * (mu11_16 i₁ i₂ u₁ hu₁ + mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem)) * P₂.inv
          = (P₁.1 * Ω₁ * P₁.inv) * (P₁.1 * (mu11_16 i₁ i₂ u₁ hu₁ + mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem) * P₂.inv) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
        _ = Ω₀ * (U₁ + U₂) := by rw [hP₁, Matrix.mul_add, Matrix.add_mul]
    rw [hsign, mu11_16_dvd_iff i₁ i₂ hmem_lhs P.natAbs hdiv16]
    refine ⟨fun ⟨_, h⟩ ↦ ⟨hdiv16, ?_⟩, fun ⟨_, h⟩ ↦ ⟨hdiv16, ?_⟩⟩
    · rw [← hmu_eq]
      intro r c
      simp only [Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (h l k) _
    · have hinv : mu11_16 i₁ i₂ (φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11)) hmem_lhs =
          P₁.inv * ((2 : ZMod 16) • (Ω₀ * (U₁ + U₂))) * P₂.1 := by
        rw [← hmu_eq]
        simp only [Matrix.mul_assoc, P₂.inv_val, Matrix.mul_one]
        rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
      rw [hinv]
      intro r c
      simp only [Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (h l k) _
  -- Now prove `∀ r c, (P.natAbs : ZMod 16) ∣ (2 • (Ω₀ * (U₁ + U₂))) r c`!
  refine (hP_pos.mpr ⟨by rcases hP_even with rfl | rfl | rfl <;> norm_num, ?_⟩).2
  have hM_entries : (2 : ZMod 16) • (Ω₀ * (U₁ + U₂)) =
      !![2 * ((d₀ : ZMod 16) * (y - v)), 2 * (x - u);
         2 * ((d₀ : ZMod 16) * (x + u)), 2 * ((d₀ : ZMod 16) * (y + v))] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Ω₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        x, y, u, v, hU₁_10, hU₁_11, hU₂_10, hU₂_11] <;> ring
  rw [hM_entries]
  have hsum_P : ((P.natAbs : ℤ) : ZMod 16) ∣ (x ^ 2 - (d₀ : ZMod 16) * y ^ 2) - (u ^ 2 - (d₀ : ZMod 16) * v ^ 2) := by
    have h1 : (x ^ 2 - (d₀ : ZMod 16) * y ^ 2) - (u ^ 2 - (d₀ : ZMod 16) * v ^ 2) =
        P₁.1.det * uScale11_16 i₁ i₂ * P₂.inv.det * ((n₁ : ZMod 16) + 11 * (n₂ : ZMod 16)) := by
      have h1' : x ^ 2 - (d₀ : ZMod 16) * y ^ 2 = P₁.1.det * uScale11_16 i₁ i₂ * P₂.inv.det * (n₁ : ZMod 16) :=
        hdet_U1_xy.symm.trans hdet_U1
      have h2' : -(u ^ 2 - (d₀ : ZMod 16) * v ^ 2) = P₁.1.det * uScale11_16 i₁ i₂ * P₂.inv.det * (11 * (n₂ : ZMod 16)) :=
        hdet_U2_uv.symm.trans hdet_U2
      linear_combination h1' + h2'
    have h2 : ((P.natAbs : ℤ) : ZMod 16) ∣ ((n₁ : ZMod 16) + 11 * (n₂ : ZMod 16)) := by
      have hP_mn : P.natAbs ∣ m * D.natAbs := dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr hP_dvd_D) m
      rw [← hsum] at hP_mn
      obtain ⟨q, hq⟩ := hP_mn
      refine ⟨(q : ZMod 16), ?_⟩
      have : ((n₁ + 11 * n₂ : ℕ) : ZMod 16) = ((P.natAbs * q : ℕ) : ZMod 16) := by rw [hq]
      simpa using this
    rw [h1]; exact dvd_mul_of_dvd_right h2 _
  have h2_det1 : (2 : ZMod 16) ∣ x ^ 2 - (d₀ : ZMod 16) * y ^ 2 := by
    rw [← hdet_U1_xy, hdet_U1]
    obtain ⟨q, rfl⟩ := h2n1
    exact dvd_mul_of_dvd_right ⟨(q : ZMod 16), by push_cast; rfl⟩ _
  rcases hP_even with rfl | rfl | rfl
  · -- `P = -4`, `d₀ % 4 = 3`: check in `ZMod 4`!
    have hd₀_3 : d₀ % 4 = 3 := by
      rcases hd₀_mod4 with h2 | h3
      · exfalso
        have h8D : (8 : ℤ) ∣ D := by omega
        have hD_prod := GrossGenus.primeDiscrsOf_prod hD_fund
        have hD' : (∏ Q ∈ (GrossGenus.primeDiscrsOf hD_fund).erase (-4), Q) * (-4) = D := by
          rw [mul_comm, Finset.mul_prod_erase (GrossGenus.primeDiscrsOf hD_fund) (fun x ↦ x) hP, hD_prod]
        have hD'_odd : Odd (∏ Q ∈ (GrossGenus.primeDiscrsOf hD_fund).erase (-4), Q) := by
          have : ∀ S : Finset ℤ, (∀ Q ∈ S, Odd Q) → Odd (∏ Q ∈ S, Q) := by
            intro S; induction S using Finset.induction with
            | empty => intro _; exact odd_one
            | @insert Q S₀ hQ ih =>
              intro h; rw [Finset.prod_insert hQ]
              exact (h Q (Finset.mem_insert_self Q S₀)).mul (ih fun R hR ↦ h R (Finset.mem_insert_of_mem hR))
          refine this _ fun Q hQ ↦ ?_
          have hQ_mem := Finset.mem_of_mem_erase hQ
          have hQ_ne : Q ≠ -4 := Finset.ne_of_mem_erase hQ
          have hcop := GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP hQ_mem hQ_ne.symm
          obtain ⟨a, b, hab⟩ := hcop
          have h2nd : ¬ (2 : ℤ) ∣ Q := fun ⟨r, hr⟩ ↦ by
            have : 2 * (b * r - 2 * a) = 1 := by rw [hr] at hab; linarith
            omega
          exact ⟨(Q - 1) / 2, by omega⟩
        obtain ⟨r, hr⟩ := hD'_odd; rw [hr] at hD'; omega
      · exact h3
    have hfin : ∀ (x' y' u' v' : ZMod 4),
        (x' ^ 2 + y' ^ 2 = u' ^ 2 + v' ^ 2) → (2 : ZMod 4) ∣ (x' ^ 2 + y' ^ 2) →
        (2 : ZMod 4) ∣ (x' - u') ∧ (2 : ZMod 4) ∣ (y' - v') := by decide
    let f4 : ZMod 16 →+* ZMod 4 := ZMod.castHom (by norm_num) (ZMod 4)
    have hd₀_f4 : f4 (d₀ : ZMod 16) = -1 := by
      have : (d₀ : ZMod 4) = -1 := by
        rw [show (-1 : ZMod 4) = ((3 : ℤ) : ZMod 4) from rfl, ZMod.intCast_eq_intCast_iff, Int.ModEq]
        omega
      simpa [f4] using this
    have heq4 : f4 x ^ 2 + f4 y ^ 2 = f4 u ^ 2 + f4 v ^ 2 := by
      obtain ⟨q, hq⟩ := hsum_P
      have h1 := congrArg f4 hq
      simp only [map_sub, map_mul, map_pow, hd₀_f4] at h1
      have h40 : f4 ((((-4 : ℤ).natAbs : ℕ) : ℤ) : ZMod 16) = 0 := rfl
      rw [h40, zero_mul] at h1
      linear_combination h1
    have h2_4 : (2 : ZMod 4) ∣ f4 x ^ 2 + f4 y ^ 2 := by
      obtain ⟨q, hq⟩ := h2_det1
      have h1 := congrArg f4 hq
      simp only [map_sub, map_mul, map_pow, map_ofNat, hd₀_f4] at h1
      exact ⟨f4 q, by linear_combination h1⟩
    obtain ⟨hxu, hyv⟩ := hfin (f4 x) (f4 y) (f4 u) (f4 v) heq4 h2_4
    have h2_lift : ∀ a : ZMod 16, (2 : ZMod 4) ∣ f4 a → (2 : ZMod 16) ∣ a := by
      intro a ⟨q, hq⟩
      have hmod0 : a.val % 2 = 0 := by
        have h1 : (a.val : ZMod 4) = 2 * q := by simpa [f4] using hq
        have h2 : (4 : ℤ) ∣ (a.val : ℤ) - 2 * q.val := by
          rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [h1]
        omega
      refine ⟨((a.val / 2 : ℕ) : ZMod 16), ?_⟩
      have hnat : a.val = 2 * (a.val / 2) := by omega
      have hcast : (a.val : ZMod 16) = 2 * ((a.val / 2 : ℕ) : ZMod 16) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hnat]
      rwa [ZMod.natCast_zmod_val] at hcast
    have hxu16 : (2 : ZMod 16) ∣ x - u := h2_lift (x - u) (by simpa [map_sub] using hxu)
    have hyv16 : (2 : ZMod 16) ∣ y - v := h2_lift (y - v) (by simpa [map_sub] using hyv)
    have hxpu16 : (2 : ZMod 16) ∣ x + u := by
      have : x + u = (x - u) + 2 * u := by ring
      rw [this]; exact dvd_add hxu16 ⟨u, rfl⟩
    have hypv16 : (2 : ZMod 16) ∣ y + v := by
      have : y + v = (y - v) + 2 * v := by ring
      rw [this]; exact dvd_add hyv16 ⟨v, rfl⟩
    intro r c; fin_cases r <;> fin_cases c
    · obtain ⟨q, hq⟩ := hyv16; refine ⟨(d₀ : ZMod 16) * q, ?_⟩
      change 2 * ((d₀ : ZMod 16) * (y - v)) = 4 * ((d₀ : ZMod 16) * q); rw [hq]; ring
    · obtain ⟨q, hq⟩ := hxu16; refine ⟨q, ?_⟩
      change 2 * (x - u) = 4 * q; rw [hq]; ring
    · obtain ⟨q, hq⟩ := hxpu16; refine ⟨(d₀ : ZMod 16) * q, ?_⟩
      change 2 * ((d₀ : ZMod 16) * (x + u)) = 4 * ((d₀ : ZMod 16) * q); rw [hq]; ring
    · obtain ⟨q, hq⟩ := hypv16; refine ⟨(d₀ : ZMod 16) * q, ?_⟩
      change 2 * ((d₀ : ZMod 16) * (y + v)) = 4 * ((d₀ : ZMod 16) * q); rw [hq]; ring
  all_goals
    -- `P = 8` or `P = -8`: `d₀ % 4 = 2`, fast 3-step `ZMod 8` check!
    have hd₀_2 : d₀ % 4 = 2 := by
      have h2d₀ : (2 : ℤ) ∣ d₀ := by obtain ⟨q, hq⟩ := hP_dvd_D; omega
      rcases hd₀_mod4 with h2 | h3
      · exact h2
      · exfalso; obtain ⟨q, hq⟩ := h2d₀; omega
    let f8 : ZMod 16 →+* ZMod 8 := ZMod.castHom (by norm_num) (ZMod 8)
    have hd₀_f8 : f8 (d₀ : ZMod 16) = 2 ∨ f8 (d₀ : ZMod 16) = 6 := by
      have : d₀ % 8 = 2 ∨ d₀ % 8 = 6 := by omega
      rcases this with h | h
      · left
        have : (d₀ : ZMod 8) = ((2 : ℤ) : ZMod 8) := by
          rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
        simpa [f8] using this
      · right
        have : (d₀ : ZMod 8) = ((6 : ℤ) : ZMod 8) := by
          rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
        simpa [f8] using this
    have heq8 : f8 x ^ 2 - f8 (d₀ : ZMod 16) * f8 y ^ 2 =
        f8 u ^ 2 - f8 (d₀ : ZMod 16) * f8 v ^ 2 := by
      obtain ⟨q, hq⟩ := hsum_P
      have hP8 : f8 ((8 : ℤ) : ZMod 16) = 0 := rfl
      have h1' : f8 (x ^ 2 - (d₀ : ZMod 16) * y ^ 2 - (u ^ 2 - (d₀ : ZMod 16) * v ^ 2)) =
          f8 ((8 : ℤ) : ZMod 16) * f8 q := by
        simpa [map_mul] using congrArg f8 hq
      rw [hP8, zero_mul] at h1'
      simp only [map_sub, map_mul, map_pow] at h1'
      exact sub_eq_zero.mp h1'
    have h2_8 : (2 : ZMod 8) ∣ f8 x ^ 2 - f8 (d₀ : ZMod 16) * f8 y ^ 2 := by
      obtain ⟨q, hq⟩ := h2_det1
      have h1 := congrArg f8 hq
      simp only [map_sub, map_mul, map_pow, map_ofNat] at h1
      exact ⟨f8 q, h1⟩
    have h2x8 : (2 : ZMod 8) ∣ f8 x := by
      have haux : ∀ a b : ZMod 8, (2 : ZMod 8) ∣ a ^ 2 - 2 * b → (2 : ZMod 8) ∣ a := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at h2_8; exact haux (f8 x) (f8 y ^ 2) h2_8
      · rw [hd] at h2_8
        have h6 : (6 : ZMod 8) * f8 y ^ 2 = 2 * (3 * f8 y ^ 2) := by ring
        rw [h6] at h2_8; exact haux (f8 x) (3 * f8 y ^ 2) h2_8
    have h2u8 : (2 : ZMod 8) ∣ f8 u := by
      have h2_8' : (2 : ZMod 8) ∣ f8 u ^ 2 - f8 (d₀ : ZMod 16) * f8 v ^ 2 := heq8 ▸ h2_8
      have haux : ∀ a b : ZMod 8, (2 : ZMod 8) ∣ a ^ 2 - 2 * b → (2 : ZMod 8) ∣ a := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at h2_8'; exact haux (f8 u) (f8 v ^ 2) h2_8'
      · rw [hd] at h2_8'
        have h6 : (6 : ZMod 8) * f8 v ^ 2 = 2 * (3 * f8 v ^ 2) := by ring
        rw [h6] at h2_8'; exact haux (f8 u) (3 * f8 v ^ 2) h2_8'
    have h4sq : ∀ a : ZMod 8, (2 : ZMod 8) ∣ a → (4 : ZMod 8) ∣ a ^ 2 := by decide
    have hyv_even : (2 : ZMod 8) ∣ f8 y - f8 v := by
      have h4diff : (4 : ZMod 8) ∣ f8 (d₀ : ZMod 16) * (f8 y ^ 2 - f8 v ^ 2) := by
        have h1 : f8 (d₀ : ZMod 16) * (f8 y ^ 2 - f8 v ^ 2) = f8 x ^ 2 - f8 u ^ 2 := by linear_combination -heq8
        rw [h1]; exact dvd_sub (h4sq _ h2x8) (h4sq _ h2u8)
      have haux : ∀ y' v' : ZMod 8, (4 : ZMod 8) ∣ 2 * (y' ^ 2 - v' ^ 2) → (2 : ZMod 8) ∣ y' - v' := by decide
      have haux6 : ∀ y' v' : ZMod 8, (4 : ZMod 8) ∣ 6 * (y' ^ 2 - v' ^ 2) → (2 : ZMod 8) ∣ y' - v' := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at h4diff; exact haux _ _ h4diff
      · rw [hd] at h4diff; exact haux6 _ _ h4diff
    have hyv_sq0 : f8 (d₀ : ZMod 16) * (f8 y ^ 2 - f8 v ^ 2) = 0 := by
      have haux : ∀ y' v' : ZMod 8, (2 : ZMod 8) ∣ y' - v' → 2 * (y' ^ 2 - v' ^ 2) = 0 := by decide
      have haux6 : ∀ y' v' : ZMod 8, (2 : ZMod 8) ∣ y' - v' → 6 * (y' ^ 2 - v' ^ 2) = 0 := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd]; exact haux _ _ hyv_even
      · rw [hd]; exact haux6 _ _ hyv_even
    have hxu4 : (4 : ZMod 8) ∣ f8 x - f8 u := by
      have hsq_eq : f8 x ^ 2 = f8 u ^ 2 := by linear_combination heq8 + hyv_sq0
      have haux : ∀ a b : ZMod 8, (2 : ZMod 8) ∣ a → (2 : ZMod 8) ∣ b → a ^ 2 = b ^ 2 → (4 : ZMod 8) ∣ a - b := by decide
      exact haux _ _ h2x8 h2u8 hsq_eq
    have h4_lift : ∀ a : ZMod 16, (4 : ZMod 8) ∣ f8 a → (4 : ZMod 16) ∣ a := by
      intro a ⟨q, hq⟩
      have hmod0 : a.val % 4 = 0 := by
        have h1' : (a.val : ZMod 8) = 4 * q := by simpa [f8] using hq
        have h2' : (8 : ℤ) ∣ (a.val : ℤ) - 4 * q.val := by
          rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [h1']
        omega
      refine ⟨((a.val / 4 : ℕ) : ZMod 16), ?_⟩
      have hnat : a.val = 4 * (a.val / 4) := by omega
      have hcast : (a.val : ZMod 16) = 4 * ((a.val / 4 : ℕ) : ZMod 16) := by
        rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul, ← hnat]
      rwa [ZMod.natCast_zmod_val] at hcast
    have h2_d8 : (2 : ZMod 8) ∣ f8 (d₀ : ZMod 16) := by
      rcases hd₀_f8 with hd | hd
      · rw [hd]
      · rw [hd]; exact ⟨3, rfl⟩
    have h1 : (4 : ZMod 8) ∣ f8 (d₀ : ZMod 16) * (f8 y - f8 v) := by
      obtain ⟨a, ha⟩ := h2_d8; obtain ⟨b, hb⟩ := hyv_even
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    have h3 : (4 : ZMod 8) ∣ f8 (d₀ : ZMod 16) * (f8 x + f8 u) := by
      obtain ⟨a, ha⟩ := h2_d8; obtain ⟨b, hb⟩ := dvd_add h2x8 h2u8
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    have h4 : (4 : ZMod 8) ∣ f8 (d₀ : ZMod 16) * (f8 y + f8 v) := by
      have hyv_add : (2 : ZMod 8) ∣ f8 y + f8 v := by
        rw [show f8 y + f8 v = (f8 y - f8 v) + 2 * f8 v by ring]
        exact dvd_add hyv_even ⟨f8 v, rfl⟩
      obtain ⟨a, ha⟩ := h2_d8; obtain ⟨b, hb⟩ := hyv_add
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    intro r c; fin_cases r <;> fin_cases c
    · obtain ⟨q, hq⟩ := h4_lift ((d₀ : ZMod 16) * (y - v)) (by simpa [map_mul, map_sub] using h1)
      refine ⟨q, ?_⟩; change 2 * ((d₀ : ZMod 16) * (y - v)) = 8 * q; rw [hq]; ring
    · obtain ⟨q, hq⟩ := h4_lift (x - u) (by simpa [map_sub] using hxu4)
      refine ⟨q, ?_⟩; change 2 * (x - u) = 8 * q; rw [hq]; ring
    · obtain ⟨q, hq⟩ := h4_lift ((d₀ : ZMod 16) * (x + u)) (by simpa [map_mul, map_add] using h3)
      refine ⟨q, ?_⟩; change 2 * ((d₀ : ZMod 16) * (x + u)) = 8 * q; rw [hq]; ring
    · obtain ⟨q, hq⟩ := h4_lift ((d₀ : ZMod 16) * (y + v)) (by simpa [map_mul, map_add] using h4)
      refine ⟨q, ?_⟩; change 2 * ((d₀ : ZMod 16) * (y + v)) = 8 * q; rw [hq]; ring

/-- Local gluing at an odd prime discriminant `P` when `p ∣ n₁` (`p = primeOfPrimeDiscr P`). -/
private lemma odd_gluing_p_dvd_n1_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 2)
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    {u : B11} (hu : u ∈ bimod11 i₁ i₂)
    (hc : φ₁.1 ⟨0, 1⟩ * u = u * φ₂.1 ⟨0, 1⟩)
    {k : ℕ} (hn : nrd u = nrdScale11 i₁ i₂ * (k : ℚ))
    (hpk : GrossTraceLocal.primeOfPrimeDiscr P ∣ k) :
    ∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * u = P • z := by
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp : p.Prime := GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  have hP_abs : P.natAbs = p := by
    have h := TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd
    rcases h with h1 | h2
    · exfalso
      rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp h1 with rfl | rfl | rfl <;>
        exact hp2 (by
          obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
          have hp_dvd : p ∣ 8 := by
            have h1' : p ∣ p ^ kP := dvd_pow_self p (by omega)
            rw [← hkP_eq] at h1'
            exact dvd_trans h1' (by norm_num)
          have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp_dvd)
          exact ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
    · obtain ⟨q, hq_prime, hq_odd, rfl⟩ := h2
      have h1 := TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
      obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
      have : p ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [hkP_eq]; exact dvd_pow_self p (by omega)
      rw [h1] at this
      have hp_eq := ((Nat.dvd_prime hq_prime).mp this).resolve_left hp.ne_one
      rw [h1, hp_eq]
  -- Reduce `P • z` to `(p : ℤ) • z`!
  suffices h : ∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * u = (p : ℤ) • z by
    obtain ⟨z, hz, heq⟩ := h
    rcases Int.natAbs_eq P with hP_eq | hP_eq
    · exact ⟨z, hz, by rw [hP_eq, hP_abs]; exact heq⟩
    · exact ⟨-z, (bimod11 i₁ i₂).neg_mem hz, by rw [hP_eq, hP_abs, neg_smul, smul_neg, neg_neg]; exact heq⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hu0 : u = 0 := by
      by_contra hne
      have hpos := nrd_pos_B11 hne
      rw [hn] at hpos; simp at hpos
    exact ⟨0, (bimod11 i₁ i₂).zero_mem, by rw [hu0, mul_zero, smul_zero]⟩
  -- Use `mem_bimod11_iff_R11_mul`: show `∀ a ∈ R11 i₁, a * (δ₁ * v) ∈ p • R11 i₂` where `v = (sBimod11 i₁ i₂)⁻¹ • u`!
  have hP_dvd_D : P ∣ D := dvd_of_mem_primeDiscrsOf hD_fund hP
  have hp_dvd_D : (p : ℤ) ∣ D := by
    have : (P.natAbs : ℤ) ∣ D := Int.natAbs_dvd.mpr hP_dvd_D
    rwa [hP_abs] at this
  -- Actually, EVEN SIMPLER! Since `u ∈ bimod11 i₁ i₂` intertwines `φ₁` and `φ₂` with norm `nrdScale11 * k`,
  -- we can check `idealProd11`: `R11 i₁ * v ⊆ R11 i₂` has norm `k`, and `p ∣ k`!
  -- Consider the `O1`-left-ideal `L := (R11 i₁).map (mulRight v) ⊆ R11 i₂` — wait, `L = idealProd11 φ₂ (R11 i₂) 𝔞`
  -- for an integral ideal `𝔞` of norm `k`! Since `p ∣ k` and `p` is ramified (`𝔭^2 = (p)`), `𝔭 ∣ 𝔞`,
  -- so `R11 i₁ * v ⊆ idealProd11 φ₂ (R11 i₂) 𝔭`, hence `R11 i₁ * (v * δ₂) ⊆ idealProd11 φ₂ (R11 i₂) (𝔭 * 𝔭) = p • R11 i₂`!!
  -- WAIT A SECOND!! THAT PROOF IS 15 LINES!!
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  obtain ⟨𝔭, _, h𝔭_prime, h𝔭_norm, h𝔭_sq, _⟩ := ramifiedPrimeOfDvd hD_neg hD_fund hP
  have h𝔭_ne : 𝔭.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔭.2
  have hδ_int : IsIntegral ℤ (⟨0, 1⟩ : K) := by
    rw [mem_O_K_iff_exists_int hD_neg hD_fund]
    refine ⟨-D, 2, ?_⟩
    change (⟨0, 1⟩ : K) = ⟨((-D : ℤ) : ℚ), 0⟩ + ⟨(2 : ℚ), 0⟩ * omegaD D
    apply QuadraticAlgebra.ext
    · simp only [omegaD, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul]; push_cast; ring
    · simp only [omegaD, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul]; ring
  let δK : 𝓞 K := ⟨⟨0, 1⟩, hδ_int⟩
  have hδK_mem : δK ∈ 𝔭.1 := by
    have hsq : δK * δK = (D : 𝓞 K) := by
      apply Subtype.ext; change (⟨0, 1⟩ : K) * ⟨0, 1⟩ = ⟨(D : ℚ), 0⟩; ext <;> simp
    have hD_mem : (D : 𝓞 K) ∈ 𝔭.1 := by
      obtain ⟨q, hq⟩ := hp_dvd_D
      have h1 : (D : 𝓞 K) = (p : 𝓞 K) * (q : 𝓞 K) := by exact_mod_cast hq
      rw [h1]
      have hp_mem : (p : 𝓞 K) ∈ 𝔭.1 := by
        have : Ideal.span {(p : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq]; exact Ideal.mul_le_left
        exact this (Ideal.subset_span rfl)
      exact 𝔭.1.mul_mem_right _ hp_mem
    rcases h𝔭_prime.mem_or_mem (hsq.symm ▸ hD_mem) with h | h <;> exact h
  set v := (sBimod11 i₁ i₂)⁻¹ • u
  have hv_R11 : ∀ a ∈ R11 i₁, a * v ∈ R11 i₂ :=
    (mem_bimod11_iff_R11_mul i₁ i₂ v).mp (by
      rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul]; exact hu)
  have hv_comm : ∀ z : K, φ₁.1 z * v = v * φ₂.1 z := fun z ↦ by
    have hδ : φ₁.1 ⟨0, 1⟩ * v = v * φ₂.1 ⟨0, 1⟩ := by
      simp only [v, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hc]
    have hz : z = (⟨z.re, 0⟩ : K) + z.im • (⟨0, 1⟩ : K) := by ext <;> simp
    have hre₁ : φ₁.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
      change φ₁.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes φ₁.1 z.re
    have hre₂ : φ₂.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
      change φ₂.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes φ₂.1 z.re
    have hre_comm : algebraMap ℚ B11 z.re * v = v * algebraMap ℚ B11 z.re := Algebra.commutes z.re v
    rw [hz, map_add, map_smul, map_add, map_smul, hre₁, hre₂,
      add_mul, mul_add, hre_comm, Algebra.smul_mul_assoc z.im, hδ, Algebra.mul_smul_comm z.im]
  let L_𝔭 := idealProd11 φ₂.1 (R11 i₂) 𝔭.1
  let M : AddSubgroup B11 := (R11 i₁).map (AddMonoidHom.mulRight v) ⊔ L_𝔭
  have hL_le_R : L_𝔭 ≤ R11 i₂ :=
    idealProd11_le φ₂.1 (fun α z hz ↦ (mul_mem_R11_iff i₂ _).mpr (algHom_mem_O11 hD_neg hD_fund i₂ φ₂.1 φ₂.2 α) z hz) 𝔭.1
  have hM_le_R : M ≤ R11 i₂ := sup_le (by rintro _ ⟨a, ha, rfl⟩; exact hv_R11 a ha) hL_le_R
  have hM_le_O1 : M ≤ O1.toAddSubgroup := hM_le_R.trans (R11_le_O1 i₂)
  have hM_mul : ∀ r ∈ O1, ∀ z ∈ M, r * z ∈ M := by
    intro r hr z hz
    rw [AddSubgroup.mem_sup] at hz
    obtain ⟨x, ⟨a, ha, rfl⟩, y, hy, rfl⟩ := hz
    rw [mul_add]
    exact M.add_mem
      (AddSubgroup.mem_sup.mpr ⟨r * a * v, ⟨r * a, R11_mul_left_O1 i₁ hr ha, rfl⟩, 0, L_𝔭.zero_mem, by rw [add_zero, mul_assoc]; rfl⟩)
      (AddSubgroup.mem_sup.mpr ⟨0, AddSubgroup.zero_mem _, r * y,
        idealProd11_mul_left φ₂.1 (fun r' hr' z' hz' ↦ R11_mul_left_O1 i₂ hr' hz') 𝔭.1 r hr y hy, zero_add _⟩)
  have hL_ne : L_𝔭 ≠ ⊥ := by
    obtain ⟨j₀, g₀, hg₀, hL₀, _⟩ := idealProd11_rep hD_neg hD_fund i₂ φ₂.1 φ₂.2 𝔭.1 h𝔭_ne
    intro hbot
    change L_𝔭 = _ at hL₀
    rw [hbot] at hL₀
    cases j₀
    · exact hg₀ (by
        have h1 : (1 : B11) * g₀ ∈ (R11 false).map (AddMonoidHom.mulRight g₀) := ⟨1, O1.one_mem, rfl⟩
        rw [← hL₀, AddSubgroup.mem_bot, one_mul] at h1; exact h1)
    · exact hg₀ (by
        have h1 : basisI12_11 0 * g₀ ∈ (R11 true).map (AddMonoidHom.mulRight g₀) :=
          ⟨basisI12_11 0, ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩, rfl⟩
        rw [← hL₀, AddSubgroup.mem_bot] at h1
        have h2 : basisI12_11 0 * g₀ = (2 : ℚ) • g₀ := by ext <;> simp [basisI12_11]
        rw [h2] at h1; exact (smul_eq_zero.mp h1).resolve_left (by norm_num))
  have hM_ne : M ≠ ⊥ := fun hbot ↦ hL_ne (le_bot_iff.mp (hbot ▸ le_sup_right))
  -- Represent `M = (R11 j).map (mulRight g)` and `L_𝔭 = (R11 j₀).map (mulRight g₀)`!
  have hM_rep : ∃ (j : Bool) (g : B11), g ≠ 0 ∧ M = (R11 j).map (AddMonoidHom.mulRight g) := by
    rcases leftIdeal_O1_two_classes M hM_le_O1 hM_mul hM_ne with ⟨g, hg, hEq⟩ | ⟨g, hg, hEq⟩
    · exact ⟨false, g, hg, hEq⟩
    · exact ⟨true, g, hg, hEq⟩
  obtain ⟨j, g, hg, hM_eq⟩ := hM_rep
  obtain ⟨j₀, g₀, hg₀, hL_eq, _⟩ := idealProd11_rep hD_neg hD_fund i₂ φ₂.1 φ₂.2 𝔭.1 h𝔭_ne
  have hnrd_g₀ : nrd g₀ * (if j₀ then (2 : ℚ) else 1) = (p : ℚ) * (if i₂ then (2 : ℚ) else 1) := by
    have := nrd_idealProd11_rep hD_neg hD_fund 𝔭.1 h𝔭_ne φ₂.2 hg₀ hL_eq
    rwa [h𝔭_norm] at this
  -- Helper: if `∀ a ∈ R11 a₁, a * w ∈ R11 a₂`, then `∃ m : ℕ, nrd w * sc a₁ = m * sc a₂` and `m = 1 → (R11 a₁).map (mulRight w) = R11 a₂`!
  have hindex_nat : ∀ (a₁ a₂ : Bool) (w : B11), w ≠ 0 → (∀ a ∈ R11 a₁, a * w ∈ R11 a₂) →
      ∃ m : ℕ, nrd w * (if a₁ then (2 : ℚ) else 1) = (m : ℚ) * (if a₂ then (2 : ℚ) else 1) ∧
        (m = 1 → (R11 a₁).map (AddMonoidHom.mulRight w) = R11 a₂) := by
    intro a₁ a₂ w hw hmul
    have hw_bimod : sBimod11 a₁ a₂ • w ∈ bimod11 a₁ a₂ := (mem_bimod11_iff_R11_mul a₁ a₂ w).mpr hmul
    have hnat_nrd : ∃ m : ℕ, nrd (sBimod11 a₁ a₂ • w) = nrdScale11 a₁ a₂ * (m : ℚ) := by
      cases a₁ <;> cases a₂
      · obtain ⟨c, hc⟩ := hw_bimod
        have hn1 : nrd (ofCoord basisO1 c) =
            ((c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2 : ℤ) : ℚ) := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
        have hpos : 0 ≤ c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2 := by
          have : (0 : ℚ) ≤ nrd (ofCoord basisO1 c) := by simp [nrd]; positivity
          rw [hn1] at this; exact_mod_cast this
        refine ⟨(c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2).natAbs, ?_⟩
        rw [← hc, hn1, show nrdScale11 false false = 1 from rfl, one_mul]
        have h1 : ((c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2).natAbs : ℤ) = _ :=
          Int.natAbs_of_nonneg hpos
        have h2 : (((c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2).natAbs : ℤ) : ℚ) =
            ((c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2 : ℤ) : ℚ) := by
          rw [h1]
        simpa using h2.symm
      · obtain ⟨c, hc⟩ := hw_bimod
        have hn1 : nrd (ofCoord basisI12_11 c) =
            2 * ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 + 2 * c 1 * c 3 +
              2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by
          simp [nrd, ofCoord_I12_11]; ring
        have hpos : 0 ≤ 2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 := by
          have h0 : (0 : ℚ) ≤ nrd (ofCoord basisI12_11 c) := by simp [nrd]; positivity
          rw [hn1] at h0
          have h0' : (0 : ℚ) ≤ ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by linarith
          exact_mod_cast h0'
        refine ⟨(2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs, ?_⟩
        rw [← hc, hn1, show nrdScale11 false true = 2 from rfl]
        congr 1
        have h1 : ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs : ℤ) = _ :=
          Int.natAbs_of_nonneg hpos
        have h2 : (((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs : ℤ) : ℚ) =
            ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
              2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by
          rw [h1]
        simpa using h2.symm
      · obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hw_bimod
        have hn1 : nrd (star (ofCoord basisI12_11 c)) =
            2 * ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 + 2 * c 1 * c 3 +
              2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by
          rw [nrd_star_B11]; simp [nrd, ofCoord_I12_11]; ring
        have hpos : 0 ≤ 2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 := by
          have h0 : (0 : ℚ) ≤ nrd (star (ofCoord basisI12_11 c)) := by simp [nrd]; positivity
          rw [hn1] at h0
          have h0' : (0 : ℚ) ≤ ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by linarith
          exact_mod_cast h0'
        refine ⟨(2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs, ?_⟩
        have hc' : star (ofCoord basisI12_11 c) = sBimod11 true false • w := hc
        rw [← hc', hn1, show nrdScale11 true false = 2 from rfl]
        congr 1
        have h1 : ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs : ℤ) = _ :=
          Int.natAbs_of_nonneg hpos
        have h2 : (((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs : ℤ) : ℚ) =
            ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
              2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by
          rw [h1]
        simpa using h2.symm
      · obtain ⟨c, hc⟩ := hw_bimod
        have hn1 : nrd (ofCoord basisO2 c) =
            ((c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
              4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2 : ℤ) : ℚ) := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring
        have hpos : 0 ≤ c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
            4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2 := by
          have : (0 : ℚ) ≤ nrd (ofCoord basisO2 c) := by simp [nrd]; positivity
          rw [hn1] at this; exact_mod_cast this
        refine ⟨(c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
            4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2).natAbs, ?_⟩
        rw [← hc, hn1, show nrdScale11 true true = 1 from rfl, one_mul]
        have h1 : ((c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
            4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2).natAbs : ℤ) = _ :=
          Int.natAbs_of_nonneg hpos
        have h2 : (((c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
            4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2).natAbs : ℤ) : ℚ) =
            ((c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
              4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2 : ℤ) : ℚ) := by
          rw [h1]
        simpa using h2.symm
    obtain ⟨m, hm⟩ := hnat_nrd
    have hm_eq : nrd w * (if a₁ then (2 : ℚ) else 1) = (m : ℚ) * (if a₂ then (2 : ℚ) else 1) := by
      have h1 : nrd (sBimod11 a₁ a₂ • w) = (sBimod11 a₁ a₂) ^ 2 * nrd w := by simp [nrd]; ring
      rw [h1] at hm
      cases a₁ <;> cases a₂ <;> simp [sBimod11, nrdScale11] at hm ⊢ <;> linarith
    refine ⟨m, hm_eq, fun hm1 ↦ ?_⟩
    subst hm1
    refine le_antisymm (by rintro _ ⟨a, ha, rfl⟩; exact hmul a ha) (fun b hb ↦ ?_)
    have hinv_mem : b * invB11 w ∈ R11 a₁ := by
      have hinv_eq : invB11 w = (sBimod11 a₂ a₁)⁻¹ • star (sBimod11 a₁ a₂ • w) := by
        rw [invB11, QuadFieldConj.invQuat, StarModule.star_smul, show star (sBimod11 a₁ a₂) = sBimod11 a₁ a₂ from rfl, smul_smul]
        congr 1
        cases a₁ <;> cases a₂ <;> simp [sBimod11] at hm_eq ⊢
        · rw [hm_eq]
        · have : nrd w = 2 := by linarith
          rw [this]
        · have : nrd w = 1 / 2 := by linarith
          rw [this]; norm_num
        · have : nrd w = 1 := by linarith
          rw [this]
      rw [hinv_eq]
      exact (mem_bimod11_iff_R11_mul a₂ a₁ _).mp
        (by rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero a₂ a₁), one_smul]; exact star_mem_bimod11 a₁ a₂ hw_bimod) b hb
    exact ⟨b * invB11 w, hinv_mem, by change b * invB11 w * w = b; rw [mul_assoc, invB11_mul hw, mul_one]⟩
  obtain ⟨m₁, hm₁_eq, hm₁_top⟩ := hindex_nat j i₂ g hg (fun a ha ↦ hM_le_R (hM_eq ▸ ⟨a, ha, rfl⟩))
  have hg₀_inv : g₀ * invB11 g ≠ 0 := fun h0 ↦ hg₀ (by
    have := congrArg (· * g) h0; rwa [mul_assoc, invB11_mul hg, mul_one, zero_mul] at this)
  have hL_le_M : ∀ a ∈ R11 j₀, a * (g₀ * invB11 g) ∈ R11 j := by
    intro a ha
    have hag₀ : a * g₀ ∈ L_𝔭 := by change a * g₀ ∈ idealProd11 φ₂.1 (R11 i₂) 𝔭.1; rw [hL_eq]; exact ⟨a, ha, rfl⟩
    have h1 : a * g₀ ∈ M := AddSubgroup.mem_sup.mpr ⟨0, AddSubgroup.zero_mem _, a * g₀, hag₀, zero_add _⟩
    rw [hM_eq] at h1
    obtain ⟨b, hb, hbg⟩ := h1
    have : a * (g₀ * invB11 g) = b := by
      rw [← mul_assoc, ← show b * g = a * g₀ from hbg, mul_assoc, mul_invB11 hg, mul_one]
    rwa [this]
  obtain ⟨m₂, hm₂_eq, hm₂_top⟩ := hindex_nat j₀ j (g₀ * invB11 g) hg₀_inv hL_le_M
  have hm_prod : m₁ * m₂ = p := by
    have h1 : nrd (g₀ * invB11 g) = nrd g₀ / nrd g := by
      have hn_smul : ∀ (c : ℚ) (y : B11), nrd (c • y) = c ^ 2 * nrd y := fun c y ↦ by simp [nrd]; ring
      rw [nrd_mul_B11, invB11, QuadFieldConj.invQuat, hn_smul, nrd_star_B11]
      have hng : nrd g ≠ 0 := (nrd_pos_B11 hg).ne'
      field_simp [hng]
    rw [h1] at hm₂_eq
    have hng : nrd g ≠ 0 := (nrd_pos_B11 hg).ne'
    have hq : ((m₁ * m₂ : ℕ) : ℚ) * (if i₂ then (2 : ℚ) else 1) = (p : ℚ) * (if i₂ then (2 : ℚ) else 1) := by
      have hsc_j : (if j then (2 : ℚ) else 1) ≠ 0 := by cases j <;> norm_num
      calc ((m₁ * m₂ : ℕ) : ℚ) * (if i₂ then (2 : ℚ) else 1)
          = (m₂ : ℚ) * ((m₁ : ℚ) * (if i₂ then (2 : ℚ) else 1)) := by push_cast; ring
        _ = (m₂ : ℚ) * (nrd g * (if j then (2 : ℚ) else 1)) := by rw [← hm₁_eq]
        _ = nrd g * ((m₂ : ℚ) * (if j then (2 : ℚ) else 1)) := by ring
        _ = nrd g * ((nrd g₀ / nrd g) * (if j₀ then (2 : ℚ) else 1)) := by rw [← hm₂_eq]
        _ = nrd g₀ * (if j₀ then (2 : ℚ) else 1) := by field_simp [hng]
        _ = (p : ℚ) * (if i₂ then (2 : ℚ) else 1) := hnrd_g₀
    have hsc_i2 : (if i₂ then (2 : ℚ) else 1) ≠ 0 := by cases i₂ <;> norm_num
    exact_mod_cast mul_right_cancel₀ hsc_i2 hq
  -- Note `L_𝔭 * δ₂ ⊆ p • R11 i₂`:
  have hL_mul_δ₂ : ∀ w ∈ L_𝔭, ∃ r ∈ R11 i₂, w * φ₂.1 ⟨0, 1⟩ = (p : ℤ) • r := by
    intro w hw
    have h1 : w * φ₂.1 (δK : K) ∈ idealProd11 φ₂.1 (R11 i₂) (𝔭.1 * 𝔭.1) := by
      rw [← idealProd11_mul_ideal φ₂.1 (R11 i₂) 𝔭.1 𝔭.1]
      exact AddSubgroup.subset_closure ⟨w, hw, δK, hδK_mem, rfl⟩
    rw [h𝔭_sq, show Ideal.span {(p : 𝓞 K)} = Ideal.span {((p : ℤ) : 𝓞 K)} by simp,
      idealProd11_span_int φ₂.1 (R11 i₂)
        (fun α z hz ↦ (mul_mem_R11_iff i₂ _).mpr (algHom_mem_O11 hD_neg hD_fund i₂ φ₂.1 φ₂.2 α) z hz) (p : ℤ)] at h1
    obtain ⟨r, hr, hr_eq⟩ := h1
    refine ⟨r, hr, ?_⟩
    change w * φ₂.1 (δK : K) = (p : ℤ) • r
    rw [← hr_eq]
    change (((p : ℤ) : B11) * r) = (p : ℤ) • r
    rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp
  have hm_dichot : m₁ = 1 ∨ m₂ = 1 := by
    rcases hp.eq_one_or_self_of_dvd m₁ ⟨m₂, hm_prod.symm⟩ with h1 | hp1
    · exact Or.inl h1
    · right; rw [hp1] at hm_prod
      exact mul_left_cancel₀ hp.ne_zero (by simpa using hm_prod)
  rcases hm_dichot with rfl | rfl
  · -- Case 1 (`m₁ = 1`): `M = R11 i₂`, so every `b ∈ R11 i₂` is `a * v + w` with `w ∈ L_𝔭`!
    have hM_top : M = R11 i₂ := hM_eq.trans (hm₁_top rfl)
    -- Show `∀ b ∈ R11 i₂, b * ((sBimod11 i₂ i₁)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u)) ∈ p • R11 i₁`!
    -- Wait: show `φ₂.1 ⟨0, 1⟩ * star u ∈ p • bimod11 i₂ i₁` using `mem_bimod11_iff_R11_mul`!
    have hstar_div : ∃ z ∈ bimod11 i₂ i₁, φ₂.1 ⟨0, 1⟩ * star u = (p : ℤ) • z := by
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      refine ⟨(p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u), ?_, ?_⟩
      · have h1 : sBimod11 i₂ i₁ • ((sBimod11 i₂ i₁)⁻¹ • ((p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u))) =
            (p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u) := by
          rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₂ i₁), one_smul]
        rw [← h1, mem_bimod11_iff_R11_mul i₂ i₁]
        intro b hb
        rw [← hM_top, AddSubgroup.mem_sup] at hb
        obtain ⟨x, ⟨a, ha, rfl⟩, w, hw, rfl⟩ := hb
        obtain ⟨r, hr, hr_eq⟩ := hL_mul_δ₂ w hw
        have hpart1 : (a * v) * ((sBimod11 i₂ i₁)⁻¹ • ((p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u))) ∈ R11 i₁ := by
          obtain ⟨q, hq⟩ := hpk
          have hcalc : (a * v) * ((sBimod11 i₂ i₁)⁻¹ • ((p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u))) =
              (q : ℚ) • (a * φ₁.1 ⟨0, 1⟩) := by
            have hvu : v * (φ₂.1 ⟨0, 1⟩ * star u) =
                ((sBimod11 i₁ i₂)⁻¹ * nrdScale11 i₁ i₂ * (k : ℚ)) • φ₁.1 ⟨0, 1⟩ := by
              rw [← mul_assoc, ← hv_comm ⟨0, 1⟩, mul_assoc,
                show v * star u = (sBimod11 i₁ i₂)⁻¹ • (u * star u) by simp [v, Algebra.smul_mul_assoc],
                show u * star u = ⟨nrd u, 0, 0, 0⟩ by
                  ext <;> simp [nrd] <;> ring,
                hn, Algebra.mul_smul_comm]
              have hsc : ∀ c : ℚ, φ₁.1 ⟨0, 1⟩ * (⟨c, 0, 0, 0⟩ : B11) = c • φ₁.1 ⟨0, 1⟩ := fun c ↦ by
                ext <;> simp <;> ring
              rw [hsc, smul_smul]; congr 1; ring
            rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_assoc a v, hvu,
              Algebra.mul_smul_comm, smul_smul, smul_smul]
            congr 1
            rw [hq]; push_cast
            cases i₁ <;> cases i₂ <;> simp [sBimod11, nrdScale11] <;> field_simp [hp_ne]
          rw [hcalc]
          have hq_z : (q : ℚ) • (a * φ₁.1 ⟨0, 1⟩) = (q : ℤ) • (a * φ₁.1 ⟨0, 1⟩) := by norm_cast
          rw [hq_z]
          have hδ₁_O11 : φ₁.1 ⟨0, 1⟩ ∈ O11 i₁ := by
            have h2ω : (2 : ℤ) • φ₁.1 (omegaD D) - (D : B11) = φ₁.1 ⟨0, 1⟩ := by
              have := congrArg φ₁.1 (two_smul_omegaD_sub_D (D := D))
              rw [map_sub, map_smul] at this
              have hD_map : φ₁.1 ((D : ℚ) : K) = (D : B11) := by
                change φ₁.1 (algebraMap ℚ K (D : ℚ)) = (D : B11)
                rw [AlgHom.commutes]; ext <;> simp
              rw [hD_map] at this; exact_mod_cast this
            rw [← h2ω]; exact (O11 i₁).sub_mem ((O11 i₁).zsmul_mem φ₁.2 2) (intCast_mem (O11 i₁) D)
          exact (R11 i₁).zsmul_mem ((mul_mem_R11_iff i₁ _).mpr hδ₁_O11 a ha) q
        have hpart2 : w * ((sBimod11 i₂ i₁)⁻¹ • ((p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u))) ∈ R11 i₁ := by
          have hcalc : w * ((sBimod11 i₂ i₁)⁻¹ • ((p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u))) =
              r * ((sBimod11 i₂ i₁)⁻¹ • star u) := by
            rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← mul_assoc w, hr_eq,
              smul_mul_assoc, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, smul_smul,
              Algebra.mul_smul_comm]
            congr 1; field_simp [hp_ne]
          rw [hcalc]
          exact (mem_bimod11_iff_R11_mul i₂ i₁ _).mp
            (by rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₂ i₁), one_smul]; exact star_mem_bimod11 i₁ i₂ hu) r hr
        rw [add_mul]; exact (R11 i₁).add_mem hpart1 hpart2
      · rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]
    obtain ⟨z, hz, hz_eq⟩ := hstar_div
    refine ⟨-star z, (bimod11 i₁ i₂).neg_mem (star_mem_bimod11 i₂ i₁ hz), ?_⟩
    have h1 := congrArg star hz_eq
    have hδ₂_re : (φ₂.1 ⟨0, 1⟩).re = 0 := by
      have hsq := phi_delta_sq φ₂.1
      have hre := congrArg QuaternionAlgebra.re hsq
      have hi := congrArg QuaternionAlgebra.imI hsq
      have hj := congrArg QuaternionAlgebra.imJ hsq
      have hk := congrArg QuaternionAlgebra.imK hsq
      simp at hre hi hj hk
      by_contra hne
      have h1' := (mul_eq_zero.mp (by linarith : (φ₂.1 ⟨0, 1⟩).re * (φ₂.1 ⟨0, 1⟩).imI = 0)).resolve_left hne
      have h2' := (mul_eq_zero.mp (by linarith : (φ₂.1 ⟨0, 1⟩).re * (φ₂.1 ⟨0, 1⟩).imJ = 0)).resolve_left hne
      have h3' := (mul_eq_zero.mp (by linarith : (φ₂.1 ⟨0, 1⟩).re * (φ₂.1 ⟨0, 1⟩).imK = 0)).resolve_left hne
      rw [h1', h2', h3'] at hre
      have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
      nlinarith [sq_nonneg (φ₂.1 ⟨0, 1⟩).re]
    have hstar_δ₂ : star (φ₂.1 ⟨0, 1⟩) = -φ₂.1 ⟨0, 1⟩ := by ext <;> simp [hδ₂_re]
    rw [star_mul, star_star, hstar_δ₂, mul_neg, star_zsmul] at h1
    rw [hc, smul_neg, ← h1, neg_neg]
  · -- Case 2 (`m₂ = 1`): `M = L_𝔭`, so `(R11 i₁) * v ⊆ L_𝔭`, hence `(R11 i₁) * (v * δ₂) ⊆ p • R11 i₂`!
    have hL_eq_M : L_𝔭 = M := by
      change idealProd11 φ₂.1 (R11 i₂) 𝔭.1 = M
      rw [hL_eq, hM_eq]
      have h1 := hm₂_top rfl
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩
        have : a * (g₀ * invB11 g) ∈ R11 j := h1 ▸ ⟨a, ha, rfl⟩
        exact ⟨a * (g₀ * invB11 g), this, by change a * (g₀ * invB11 g) * g = a * g₀; rw [mul_assoc a, mul_assoc g₀, invB11_mul hg, mul_one]⟩
      · rintro ⟨b, hb, rfl⟩
        rw [← h1] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        exact ⟨a, ha, by change a * g₀ = a * (g₀ * invB11 g) * g; rw [mul_assoc a, mul_assoc g₀, invB11_mul hg, mul_one]⟩
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    refine ⟨(p : ℚ)⁻¹ • (φ₁.1 ⟨0, 1⟩ * u), ?_, ?_⟩
    · have h1 : sBimod11 i₁ i₂ • ((p : ℚ)⁻¹ • (v * φ₂.1 ⟨0, 1⟩)) = (p : ℚ)⁻¹ • (φ₁.1 ⟨0, 1⟩ * u) := by
        dsimp only [v]
        rw [hc, Algebra.smul_mul_assoc, smul_smul, smul_smul]
        congr 1; field_simp [sBimod11_ne_zero i₁ i₂]
      rw [← h1, mem_bimod11_iff_R11_mul i₁ i₂]
      intro a ha
      have hav_L : a * v ∈ L_𝔭 := hL_eq_M.symm ▸
        AddSubgroup.mem_sup.mpr ⟨a * v, ⟨a, ha, rfl⟩, 0, L_𝔭.zero_mem, add_zero _⟩
      obtain ⟨r, hr, hr_eq⟩ := hL_mul_δ₂ (a * v) hav_L
      have hcalc : a * ((p : ℚ)⁻¹ • (v * φ₂.1 ⟨0, 1⟩)) = r := by
        rw [Algebra.mul_smul_comm, ← mul_assoc a v, hr_eq, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast,
          smul_smul, inv_mul_cancel₀ hp_ne, one_smul]
      rwa [hcalc]
    · rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]

/-- For an odd prime discriminant `P` with `p ∤ n₁`, at least one sign `ε ∈ {1, -1}` glues
`u₁ + ε • u₂ * j11` at `P` (and both cannot glue simultaneously). -/
private lemma odd_gluing_exists_sign_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 2)
    (hp11 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 11)
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    {u₁ u₂ : B11} (hu₁ : u₁ ∈ bimod11 i₁ i₂) (hu₂ : u₂ ∈ bimod11 i₁ i₂)
    (hc₁ : φ₁.1 ⟨0, 1⟩ * u₁ = u₁ * φ₂.1 ⟨0, 1⟩)
    (hc₂ : φ₁.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * φ₂.1 ⟨0, 1⟩)
    {n₁ n₂ m : ℕ} (hn₁ : nrd u₁ = nrdScale11 i₁ i₂ * (n₁ : ℚ))
    (hn₂ : nrd u₂ = nrdScale11 i₁ i₂ * (n₂ : ℚ))
    (hsum : n₁ + 11 * n₂ = m * D.natAbs)
    (hp_ndvd : ¬ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁) :
    ∃! ε : Bool, ∃ z ∈ bimod11 i₁ i₂,
      φ₁.1 ⟨0, 1⟩ * (u₁ + (if ε then (1 : ℤ) else -1) • (u₂ * j11)) = P • z := by
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp : p.Prime := GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  have : Fact p.Prime := ⟨hp⟩
  have hP_abs : P.natAbs = p := by
    have h := TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd
    rcases h with h1 | h2
    · exfalso
      rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp h1 with rfl | rfl | rfl <;>
        exact hp2 (by
          obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
          have hp_dvd : p ∣ 8 := by
            have h1' : p ∣ p ^ kP := dvd_pow_self p (by omega)
            rw [← hkP_eq] at h1'
            exact dvd_trans h1' (by norm_num)
          exact ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp_dvd))).resolve_left hp.ne_one)
    · obtain ⟨q, hq_prime, hq_odd, rfl⟩ := h2
      have h1 := TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
      obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
      have : p ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [hkP_eq]; exact dvd_pow_self p (by omega)
      rw [h1] at this
      rw [h1, ((Nat.dvd_prime hq_prime).mp this).resolve_left hp.ne_one]
  have hP_dvd_D : P ∣ D := dvd_of_mem_primeDiscrsOf hD_fund hP
  have hp_dvd_D : p ∣ D.natAbs := by rw [← hP_abs]; exact Int.natAbs_dvd_natAbs.mpr hP_dvd_D
  have hp2_ndvd_D : ¬ p * p ∣ D.natAbs := by
    intro hpp
    have hpp_z : (p : ℤ) * (p : ℤ) ∣ D := by
      have h1 : ((p * p : ℕ) : ℤ) ∣ (D.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hpp
      have hD_neg' : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
      rw [hD_neg', Nat.cast_mul] at h1
      exact dvd_neg.mp h1
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, hsf⟩ | ⟨h4, hsf, _⟩
    · rcases Int.isUnit_iff.mp (hsf p hpp_z) with h | h <;> have := hp.two_le <;> omega
    · have h4_cop : Nat.Coprime (p * p) 4 := by
        have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (fun h ↦ hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one))
        exact (hcop2.mul_left hcop2).mul_right (hcop2.mul_left hcop2)
      have h1 : (p : ℤ) * (p : ℤ) ∣ D / 4 := by
        have hD4 : D = 4 * (D / 4) := by omega
        rw [hD4] at hpp_z
        have hcop_z : IsCoprime ((p : ℤ) * (p : ℤ)) 4 := by
          have := Int.isCoprime_iff_nat_coprime.mpr (show Nat.Coprime ((p : ℤ) * (p : ℤ)).natAbs (4 : ℤ).natAbs by
            simpa [Int.natAbs_mul] using h4_cop)
          exact this
        exact hcop_z.dvd_of_dvd_mul_left hpp_z
      rcases Int.isUnit_iff.mp (hsf p h1) with h | h <;> have := hp.two_le <;> omega
  have h4_O11 : ∀ (i : Bool) (x : B11), x ∈ O11 i →
      ∃ a₀ a₁ a₂ a₃ : ℤ, (4 : ℚ) • x = ⟨a₀, a₁, a₂, a₃⟩ := by
    intro i x hx
    cases i
    · obtain ⟨w, rfl⟩ := hx
      refine ⟨4 * w 0 + 2 * w 2, 4 * w 1 + 2 * w 3, 2 * w 2, 2 * w 3, ?_⟩
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
    · obtain ⟨w, rfl⟩ := hx
      refine ⟨4 * w 0 - 2 * w 1 - 2 * w 2, -w 1 - 4 * w 2 + 3 * w 3, 2 * w 2 + 2 * w 3, w 1 + w 3, ?_⟩
      rw [TauTrack.GrossZagier.ofCoord_O2]; ext <;> simp <;> ring
  set δ₁ := φ₁.1 ⟨0, 1⟩
  set δ₂ := φ₂.1 ⟨0, 1⟩
  have hδ_re : ∀ (i : Bool) (φ : Emb11 D i), (φ.1 ⟨0, 1⟩).re = 0 := fun i φ ↦ by
    have hsq := phi_delta_sq φ.1
    have hre := congrArg QuaternionAlgebra.re hsq
    have hi := congrArg QuaternionAlgebra.imI hsq
    have hj := congrArg QuaternionAlgebra.imJ hsq
    have hk := congrArg QuaternionAlgebra.imK hsq
    simp at hre hi hj hk
    by_contra hne
    have h1 := (mul_eq_zero.mp (by linarith : (φ.1 ⟨0, 1⟩).re * (φ.1 ⟨0, 1⟩).imI = 0)).resolve_left hne
    have h2 := (mul_eq_zero.mp (by linarith : (φ.1 ⟨0, 1⟩).re * (φ.1 ⟨0, 1⟩).imJ = 0)).resolve_left hne
    have h3 := (mul_eq_zero.mp (by linarith : (φ.1 ⟨0, 1⟩).re * (φ.1 ⟨0, 1⟩).imK = 0)).resolve_left hne
    rw [h1, h2, h3] at hre
    have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    nlinarith [sq_nonneg (φ.1 ⟨0, 1⟩).re]
  have hδ₁_re : δ₁.re = 0 := hδ_re i₁ φ₁
  have hδ₂_re : δ₂.re = 0 := hδ_re i₂ φ₂
  have hδ_O11 : ∀ (i : Bool) (φ : Emb11 D i), φ.1 ⟨0, 1⟩ ∈ O11 i := fun i φ ↦ by
    have h2ω : (2 : ℤ) • φ.1 (omegaD D) - (D : B11) = φ.1 ⟨0, 1⟩ := by
      have := congrArg φ.1 (two_smul_omegaD_sub_D (D := D))
      rw [map_sub, map_smul] at this
      have hD_map : φ.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (D : B11) := by
        change φ.1 (algebraMap ℚ _ (D : ℚ)) = (D : B11)
        rw [AlgHom.commutes]; ext <;> simp
      rw [hD_map] at this; exact_mod_cast this
    rw [← h2ω]; exact (O11 i).sub_mem ((O11 i).zsmul_mem φ.2 2) (intCast_mem (O11 i) D)
  have hD_abs_q : (D.natAbs : ℚ) = -(D : ℚ) := by
    have h1 : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
    have h2 : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h1]
    simpa using h2
  have hδ₂_nrd : nrd δ₂ = (D.natAbs : ℚ) := by
    rw [nrd_algHom_B11 hD_neg φ₂.1 ⟨0, 1⟩]; simp [hD_abs_q]
  obtain ⟨a₀, a, b, c, h4δ₂⟩ := h4_O11 i₂ δ₂ (hδ_O11 i₂ φ₂)
  have ha₀ : a₀ = 0 := by
    have := congrArg QuaternionAlgebra.re h4δ₂; simp [hδ₂_re] at this; exact_mod_cast this.symm
  subst ha₀
  have habc_sq : a ^ 2 + 11 * b ^ 2 + 11 * c ^ 2 = 16 * (D.natAbs : ℤ) := by
    have h1 : nrd ((4 : ℚ) • δ₂) = 16 * (D.natAbs : ℚ) := by
      rw [show nrd ((4 : ℚ) • δ₂) = 16 * nrd δ₂ by simp [nrd]; ring, hδ₂_nrd]
    rw [h4δ₂, nrd] at h1; dsimp only at h1
    have h2 : ((a ^ 2 + 11 * b ^ 2 + 11 * c ^ 2 : ℤ) : ℚ) = ((16 * (D.natAbs : ℤ) : ℤ) : ℚ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      linear_combination h1
    exact_mod_cast h2
  have h2_ne_p : (2 : ZMod p) ≠ 0 := fun h0 ↦
    hp2 (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))).resolve_left hp.ne_one)
  have h11_ne_p : (11 : ZMod p) ≠ 0 := fun h0 ↦
    hp11 (((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp ((ZMod.natCast_eq_zero_iff 11 p).mp (by simpa using h0))).resolve_left hp.ne_one)
  have habc_nz : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 ∨ (c : ZMod p) ≠ 0 := by
    by_contra hall; push Not at hall; obtain ⟨ha0, hb0, hc0⟩ := hall
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    obtain ⟨c', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0
    have hpp16 : p * p ∣ 16 * D.natAbs := by
      have : ((p : ℤ) * p) ∣ 16 * (D.natAbs : ℤ) := ⟨a' ^ 2 + 11 * b' ^ 2 + 11 * c' ^ 2, by rw [← habc_sq]; ring⟩
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast this)
    have hcop : Nat.Coprime (p * p) 16 := by
      have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
        hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
      exact (Nat.coprime_pow_right_iff (by norm_num : 0 < 4) (p * p) 2).mpr (hcop2.mul_left hcop2)
    exact hp2_ndvd_D (hcop.dvd_of_dvd_mul_left hpp16)
  -- Define `r := (sBimod11 i₁ i₂)⁻¹ • (star u₁ * (u₂ * j11))` — actually `star u₁ * (u₂ * j11) ∈ O11 i₂` directly!
  -- Check: `star u₁ ∈ bimod11 i₂ i₁` and `u₂ * j11 ∈ bimod11 i₁ i₂`, so `star u₁ * (u₂ * j11) ∈ bimod11 i₂ i₂ = O11 i₂`!
  set r := star u₁ * (u₂ * j11)
  have hr_O11 : r ∈ O11 i₂ := by
    have h1 := bimod11_mul_bimod11_le i₂ i₁ i₂ (star_mem_bimod11 i₁ i₂ hu₁) (bimod11_mul_O11 i₁ i₂ hu₂ (j11_mem_O11 i₂))
    cases i₂ <;> exact h1
  have hsu₁_δ₁ : star u₁ * δ₁ = δ₂ * star u₁ := by
    have h1 := congrArg star hc₁
    simp only [star_mul, show star δ₁ = -δ₁ by ext <;> simp [hδ₁_re],
      show star δ₂ = -δ₂ by ext <;> simp [hδ₂_re], mul_neg, neg_mul] at h1
    exact neg_inj.mp h1
  have hδ₂_r_anti : δ₂ * r = -(r * δ₂) := by
    calc δ₂ * r = (δ₂ * star u₁) * (u₂ * j11) := (mul_assoc _ _ _).symm
      _ = (star u₁ * δ₁) * (u₂ * j11) := by rw [← hsu₁_δ₁]
      _ = star u₁ * (δ₁ * (u₂ * j11)) := mul_assoc _ _ _
      _ = star u₁ * (-(u₂ * j11) * δ₂) := by rw [hc₂]
      _ = -(r * δ₂) := by simp only [r, neg_mul, mul_neg, mul_assoc]
  have hr_re : r.re = 0 := by
    have hsum0 : δ₂ * r + r * δ₂ = 0 := by rw [hδ₂_r_anti, neg_add_cancel]
    have h1 := congrArg QuaternionAlgebra.imI hsum0
    have h2 := congrArg QuaternionAlgebra.imJ hsum0
    have h3 := congrArg QuaternionAlgebra.imK hsum0
    simp [hδ₂_re] at h1 h2 h3
    have htot : (δ₂.imI ^ 2 + 11 * δ₂.imJ ^ 2 + 11 * δ₂.imK ^ 2) * r.re = 0 := by
      linear_combination (δ₂.imI / 2) * h1 + (11 * δ₂.imJ / 2) * h2 + (11 * δ₂.imK / 2) * h3
    have hdn : δ₂.imI ^ 2 + 11 * δ₂.imJ ^ 2 + 11 * δ₂.imK ^ 2 = (D.natAbs : ℚ) := by
      rw [nrd, hδ₂_re] at hδ₂_nrd; linarith
    rw [hdn] at htot
    exact (mul_eq_zero.mp htot).resolve_left (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne))
  obtain ⟨d₀, d, e, f, h4r⟩ := h4_O11 i₂ r hr_O11
  have hd₀ : d₀ = 0 := by
    have := congrArg QuaternionAlgebra.re h4r; simp [hr_re] at this; exact_mod_cast this.symm
  subst hd₀
  have hdot : a * d + 11 * b * e + 11 * c * f = 0 := by
    have hsum0 : ((4 : ℚ) • δ₂) * ((4 : ℚ) • r) + ((4 : ℚ) • r) * ((4 : ℚ) • δ₂) = 0 := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hδ₂_r_anti]; simp
    have hre0 := congrArg QuaternionAlgebra.re hsum0
    rw [h4δ₂, h4r] at hre0; simp at hre0
    exact_mod_cast (by push_cast; linarith : ((a * d + 11 * b * e + 11 * c * f : ℤ) : ℚ) = 0)
  set sc : ℕ := if i₁ = i₂ then 1 else 2
  have hsc_q : (sc : ℚ) = nrdScale11 i₁ i₂ := by cases i₁ <;> cases i₂ <;> simp [sc, nrdScale11]
  have hdef_sq : d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2 = 16 * (sc : ℤ) ^ 2 * 11 * (n₁ : ℤ) * (n₂ : ℤ) := by
    have h1 : nrd ((4 : ℚ) • r) = 16 * nrdScale11 i₁ i₂ ^ 2 * 11 * (n₁ : ℚ) * (n₂ : ℚ) := by
      rw [show nrd ((4 : ℚ) • r) = 16 * nrd r by simp [nrd]; ring]
      simp only [r, nrd_mul_B11, nrd_star_B11, hn₁, hn₂, nrd_j11]; ring
    rw [h4r, nrd, ← hsc_q] at h1; dsimp only at h1
    exact_mod_cast (by push_cast at h1 ⊢; linarith :
      ((d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2 : ℤ) : ℚ) = ((16 * (sc : ℤ) ^ 2 * 11 * (n₁ : ℤ) * (n₂ : ℤ) : ℤ) : ℚ))
  -- Work in `ZMod p` with the `(1, 11, 11)` cross product!
  have habc_mod : (a : ZMod p) ^ 2 + 11 * (b : ZMod p) ^ 2 + 11 * (c : ZMod p) ^ 2 = 0 := by
    have h1 : ((a ^ 2 + 11 * b ^ 2 + 11 * c ^ 2 : ℤ) : ZMod p) = ((16 * (D.natAbs : ℤ) : ℤ) : ZMod p) := by rw [habc_sq]
    have hD0 : (D.natAbs : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D.natAbs p).mpr hp_dvd_D
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hD0, mul_zero] at h1
    simpa using h1
  have hdot_mod : (a : ZMod p) * d + 11 * b * e + 11 * c * f = 0 := by
    have h1 : ((a * d + 11 * b * e + 11 * c * f : ℤ) : ZMod p) = 0 := by rw [hdot]; simp
    simpa using h1
  have hdef_mod : (d : ZMod p) ^ 2 + 11 * (e : ZMod p) ^ 2 + 11 * (f : ZMod p) ^ 2 =
      -((4 * (sc : ZMod p) * (n₁ : ZMod p)) ^ 2) := by
    have h1 : ((d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2 : ℤ) : ZMod p) =
        ((16 * (sc : ℤ) ^ 2 * 11 * (n₁ : ℤ) * (n₂ : ℤ) : ℤ) : ZMod p) := by rw [hdef_sq]
    have hsum_m : (n₁ : ZMod p) + 11 * (n₂ : ZMod p) = 0 := by
      have : ((n₁ + 11 * n₂ : ℕ) : ZMod p) = ((m * D.natAbs : ℕ) : ZMod p) := by rw [hsum]
      have hD0 : (D.natAbs : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D.natAbs p).mpr hp_dvd_D
      simpa [hD0] using this
    have h11n2 : (11 : ZMod p) * (n₂ : ZMod p) = -(n₁ : ZMod p) := eq_neg_of_add_eq_zero_right hsum_m
    push_cast at h1; rw [h1]
    linear_combination (16 * (sc : ZMod p) ^ 2 * (n₁ : ZMod p)) * h11n2
  -- Compute `(4 • δ₂) * (4 • r) = ⟨0, 11*(b*f - c*e), c*d - a*f, a*e - b*d⟩`!
  set wx : ZMod p := 11 * ((b : ZMod p) * f - c * e)
  set wy : ZMod p := (c : ZMod p) * d - a * f
  set wz : ZMod p := (a : ZMod p) * e - b * d
  have hprop1 : (a : ZMod p) * wy - b * wx = 0 := by
    linear_combination (c : ZMod p) * hdot_mod - (f : ZMod p) * habc_mod
  have hprop2 : (a : ZMod p) * wz - c * wx = 0 := by
    linear_combination -(b : ZMod p) * hdot_mod + (e : ZMod p) * habc_mod
  have hprop3 : (b : ZMod p) * wz - c * wy = 0 := by
    have : 11 * ((b : ZMod p) * wz - c * wy) = 0 := by
      linear_combination (a : ZMod p) * hdot_mod - (d : ZMod p) * habc_mod
    exact (mul_eq_zero.mp this).resolve_left h11_ne_p
  have hlam_ex : ∃ lam : ZMod p, wx = lam * a ∧ wy = lam * b ∧ wz = lam * c := by
    rcases habc_nz with ha | hb | hc
    · refine ⟨wx * (a : ZMod p)⁻¹, by field_simp [ha], ?_, ?_⟩
      · apply mul_left_cancel₀ ha; rw [sub_eq_zero.mp hprop1]; field_simp [ha]
      · apply mul_left_cancel₀ ha; rw [sub_eq_zero.mp hprop2]; field_simp [ha]
    · refine ⟨wy * (b : ZMod p)⁻¹, ?_, by field_simp [hb], ?_⟩
      · apply mul_left_cancel₀ hb; rw [← sub_eq_zero.mp hprop1]; field_simp [hb]
      · apply mul_left_cancel₀ hb; rw [sub_eq_zero.mp hprop3]; field_simp [hb]
    · refine ⟨wz * (c : ZMod p)⁻¹, ?_, ?_, by field_simp [hc]⟩
      · apply mul_left_cancel₀ hc; rw [← sub_eq_zero.mp hprop2]; field_simp [hc]
      · apply mul_left_cancel₀ hc; rw [← sub_eq_zero.mp hprop3]; field_simp [hc]
  obtain ⟨lam, hwx, hwy, hwz⟩ := hlam_ex
  -- `lam ^ 2 = (16 * sc * n₁) ^ 2`? Wait: `4 * sc * n₁` vs `16`:
  -- `11 * (wy * f - wz * e) = 11 * (c*d*f - a*f² - a*e² + b*d*e) = d*(11*b*e + 11*c*f) - a*(11*e² + 11*f²)`
  -- `= -a*(d² + 11*e² + 11*f²) = (4*sc*n₁)² * a`!
  -- And `11 * (wy * f - wz * e) = 11 * lam * (b*f - c*e) = lam * wx = lam² * a`!!
  have hlam_sq : lam ^ 2 = (4 * (sc : ZMod p) * (n₁ : ZMod p)) ^ 2 := by
    have hcx : 11 * (wy * f - wz * e) = (4 * (sc : ZMod p) * (n₁ : ZMod p)) ^ 2 * a := by
      linear_combination (d : ZMod p) * hdot_mod - (a : ZMod p) * hdef_mod
    have hcy : wz * d - wx * f = (4 * (sc : ZMod p) * (n₁ : ZMod p)) ^ 2 * b := by
      linear_combination (e : ZMod p) * hdot_mod - (b : ZMod p) * hdef_mod
    have hcz : wx * e - wy * d = (4 * (sc : ZMod p) * (n₁ : ZMod p)) ^ 2 * c := by
      linear_combination (f : ZMod p) * hdot_mod - (c : ZMod p) * hdef_mod
    have hcx' : 11 * (wy * f - wz * e) = lam ^ 2 * a := by rw [hwy, hwz]; linear_combination lam * hwx
    have hcy' : wz * d - wx * f = lam ^ 2 * b := by rw [hwz, hwx]; linear_combination lam * hwy
    have hcz' : wx * e - wy * d = lam ^ 2 * c := by rw [hwx, hwy]; linear_combination lam * hwz
    rcases habc_nz with ha | hb | hc
    · exact mul_right_cancel₀ ha (hcx'.symm.trans hcx)
    · exact mul_right_cancel₀ hb (hcy'.symm.trans hcy)
    · exact mul_right_cancel₀ hc (hcz'.symm.trans hcz)
  have hsc_ne_p : (sc : ZMod p) ≠ 0 := by
    cases i₁ <;> cases i₂ <;> simp [sc]
    · exact h2_ne_p
    · exact h2_ne_p
  have hn1_ne_p : (n₁ : ZMod p) ≠ 0 := fun h0 ↦ hp_ndvd ((ZMod.natCast_eq_zero_iff n₁ p).mp h0)
  have h4scn1_ne : 4 * (sc : ZMod p) * (n₁ : ZMod p) ≠ 0 := by
    have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne_p h2_ne_p
    exact mul_ne_zero (mul_ne_zero h4 hsc_ne_p) hn1_ne_p
  -- Equivalence: `δ₁ * (u₁ + s • (u₂ * j11)) ∈ P • bimod11 ↔ 4 * sc * n₁ + s * lam = 0`!
  have hiff : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ((∃ z ∈ bimod11 i₁ i₂, δ₁ * (u₁ + s • (u₂ * j11)) = P • z) ↔
        4 * (sc : ZMod p) * (n₁ : ZMod p) + (s : ZMod p) * lam = 0) := by
    intro s hs
    have hkey : (16 : ℚ) • (star u₁ * (δ₁ * (u₁ + s • (u₂ * j11)))) =
        ⟨0, (((4 * (sc : ℤ) * (n₁ : ℤ) * a + s * (11 * (b * f - c * e)) : ℤ) : ℚ)),
          (((4 * (sc : ℤ) * (n₁ : ℤ) * b + s * (c * d - a * f) : ℤ) : ℚ)),
          (((4 * (sc : ℤ) * (n₁ : ℤ) * c + s * (a * e - b * d) : ℤ) : ℚ))⟩ := by
      have h1 : star u₁ * (δ₁ * (u₁ + s • (u₂ * j11))) = (nrdScale11 i₁ i₂ * (n₁ : ℚ)) • δ₂ + s • (δ₂ * r) := by
        calc star u₁ * (δ₁ * (u₁ + s • (u₂ * j11)))
            = (star u₁ * δ₁) * (u₁ + s • (u₂ * j11)) := (mul_assoc _ _ _).symm
          _ = δ₂ * (star u₁ * u₁ + s • r) := by
              rw [hsu₁_δ₁, mul_assoc, mul_add, Algebra.mul_smul_comm]
          _ = (nrdScale11 i₁ i₂ * (n₁ : ℚ)) • δ₂ + s • (δ₂ * r) := by
              have hsu : star u₁ * u₁ = ⟨nrdScale11 i₁ i₂ * (n₁ : ℚ), 0, 0, 0⟩ := by
                rw [← hn₁]; ext <;> simp [nrd] <;> ring
              rw [hsu, mul_add, Algebra.mul_smul_comm]
              congr 1; ext <;> simp <;> ring
      have h16_dr : (16 : ℚ) • (δ₂ * r) = ((4 : ℚ) • δ₂) * ((4 : ℚ) • r) := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
      have hdot_q : (a : ℚ) * d + 11 * b * e + 11 * c * f = 0 := by exact_mod_cast hdot
      rw [h1, smul_add, smul_comm (16 : ℚ) s, h16_dr, h4δ₂, h4r, ← hsc_q]
      have h16_d2 : (16 : ℚ) • ((sc : ℚ) * (n₁ : ℚ)) • δ₂ =
          (4 * (sc : ℚ) * (n₁ : ℚ)) • ((4 : ℚ) • δ₂) := by
        rw [smul_smul, smul_smul]; congr 1; ring
      rw [h16_d2, h4δ₂, ← Int.cast_smul_eq_zsmul ℚ]
      ext
      · simp; exact Or.inr (by linear_combination -hdot_q)
      · simp; exact Or.inl (by ring)
      · simp; exact Or.inl (by ring)
      · simp
    constructor
    · rintro ⟨z, hz, hz_eq⟩
      have hsz_O11 : star u₁ * z ∈ O11 i₂ := by
        have := bimod11_mul_bimod11_le i₂ i₁ i₂ (star_mem_bimod11 i₁ i₂ hu₁) hz
        cases i₂ <;> exact this
      obtain ⟨z₀, z₁, z₂, z₃, h4sz⟩ := h4_O11 i₂ (star u₁ * z) hsz_O11
      have heq_p : (16 : ℚ) • (star u₁ * (δ₁ * (u₁ + s • (u₂ * j11)))) =
          (P : ℚ) • ((4 : ℚ) • ((4 : ℚ) • (star u₁ * z))) := by
        rw [hz_eq, Algebra.mul_smul_comm, ← Int.cast_smul_eq_zsmul ℚ, smul_comm (16 : ℚ) (P : ℚ),
          smul_smul, smul_smul, smul_smul]; congr 1; ring
      rw [hkey, h4sz] at heq_p
      have hP_mod : ∀ (X Z : ℤ), (X : ℚ) = (P : ℚ) * (4 * (Z : ℚ)) → (X : ZMod p) = 0 := by
        intro X Z hXZ
        have h1 : X = P * (4 * Z) := by exact_mod_cast hXZ
        have h2 : (p : ℤ) ∣ P := by rw [← hP_abs]; exact Int.natAbs_dvd.mpr dvd_rfl
        obtain ⟨q, hq⟩ := h2
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd X p).mpr ⟨q * (4 * Z), by rw [h1, hq]; ring⟩
      have hx : (4 * (sc : ZMod p) * (n₁ : ZMod p) * a + s * wx) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imI heq_p
        simp only [QuaternionAlgebra.imI_smul, smul_eq_mul] at h1
        simpa [wx] using hP_mod _ z₁ h1
      have hy : (4 * (sc : ZMod p) * (n₁ : ZMod p) * b + s * wy) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imJ heq_p
        simp only [QuaternionAlgebra.imJ_smul, smul_eq_mul] at h1
        simpa [wy] using hP_mod _ z₂ h1
      have hz' : (4 * (sc : ZMod p) * (n₁ : ZMod p) * c + s * wz) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imK heq_p
        simp only [QuaternionAlgebra.imK_smul, smul_eq_mul] at h1
        simpa [wz] using hP_mod _ z₃ h1
      rcases habc_nz with ha | hb | hc
      · apply mul_right_cancel₀ ha; simpa [hwx, add_mul, mul_assoc] using hx
      · apply mul_right_cancel₀ hb; simpa [hwy, add_mul, mul_assoc] using hy
      · apply mul_right_cancel₀ hc; simpa [hwz, add_mul, mul_assoc] using hz'
    · intro h0
      -- `16 • (star u₁ * (δ₁ * (u₁ + s • u₂ * j11)))` has all 4 coords divisible by `p`!
      have hx : (p : ℤ) ∣ 4 * (sc : ℤ) * (n₁ : ℤ) * a + s * (11 * (b * f - c * e)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        have : (4 * (sc : ZMod p) * (n₁ : ZMod p) * a + (s : ZMod p) * wx) =
            (4 * (sc : ZMod p) * (n₁ : ZMod p) + (s : ZMod p) * lam) * a := by rw [hwx]; ring
        simpa [wx, h0] using this
      have hy : (p : ℤ) ∣ 4 * (sc : ℤ) * (n₁ : ℤ) * b + s * (c * d - a * f) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        have : (4 * (sc : ZMod p) * (n₁ : ZMod p) * b + (s : ZMod p) * wy) =
            (4 * (sc : ZMod p) * (n₁ : ZMod p) + (s : ZMod p) * lam) * b := by rw [hwy]; ring
        simpa [wy, h0] using this
      have hz' : (p : ℤ) ∣ 4 * (sc : ℤ) * (n₁ : ℤ) * c + s * (a * e - b * d) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        have : (4 * (sc : ZMod p) * (n₁ : ZMod p) * c + (s : ZMod p) * wz) =
            (4 * (sc : ZMod p) * (n₁ : ZMod p) + (s : ZMod p) * lam) * c := by rw [hwz]; ring
        simpa [wz, h0] using this
      obtain ⟨qx, hqx⟩ := hx; obtain ⟨qy, hqy⟩ := hy; obtain ⟨qz, hqz⟩ := hz'
      -- So `16 • (star u₁ * (δ₁ * (u₁ + s • u₂ * j11))) = p • y` with `y = ⟨0, qx, qy, qz⟩`,
      -- and `4 • y ∈ 4 • O11 i₂` (since `4 • ⟨0, qx, qy, qz⟩ = ⟨0, 4*qx, 4*qy, 4*qz⟩` and `p` is odd, `y ∈ O11 i₂`?
      -- Even simpler: `4 • ⟨0, qx, qy, qz⟩ ∈ O11 i₂` ALWAYS because `O11 i₂` contains `4 • ℤ⁴`? Wait:
      -- `1, i, j, k` are ALL in `O1` AND `4 • (1, i, j, k)` are ALL in `O2`! Check: `j = 2 * ((1+j)/2) - 1 ∈ O1`,
      -- and `4*1, 4*i, 4*j, 4*k ∈ O2` (`basisO2 = ![1, (i+j)/2, (1+i+j+k)/4?]` — check!).
      -- Actually, `star u₁ * (δ₁ * (u₁ + s • u₂ * j11)) ∈ O11 i₂`, and `64 • (...) = p • (4 • ⟨0, qx, qy, qz⟩)`!
      -- Even better: `4 • ⟨0, qx, qy, qz⟩` is in `O11 i₂`? Wait: `(1 : B11), ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩`:
      -- Let `w := δ₁ * (u₁ + s • (u₂ * j11)) ∈ bimod11 i₁ i₂`.
      -- Multiply `16 • (star u₁ * w) = (p : ℤ) • ⟨0, qx, qy, qz⟩` on the left by `4 • u₁`!
      -- Wait: `(4 • u₁) * ⟨0, qx, qy, qz⟩ ∈ bimod11 i₁ i₂`? Let's check `4 • ⟨0, qx, qy, qz⟩ ∈ O11 i₂`!
      have h4_int_O11 : ∀ (i : Bool) (x₀ x₁ x₂ x₃ : ℤ), (⟨4 * x₀, 4 * x₁, 4 * x₂, 4 * x₃⟩ : B11) ∈ O11 i := by
        intro i x₀ x₁ x₂ x₃
        cases i
        · refine ⟨![4 * x₀ - 4 * x₂, 4 * x₁ - 4 * x₃, 8 * x₂, 8 * x₃], ?_⟩
          ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
        · refine ⟨![4 * x₀ - 2 * x₁ + 6 * x₃, 14 * x₃ - 2 * x₁ - 4 * x₂, 4 * x₂ - 2 * x₁ - 2 * x₃, 2 * x₁ + 4 * x₂ + 2 * x₃], ?_⟩
          ext <;> simp [TauTrack.GrossZagier.ofCoord_O2] <;> ring
      have hw_mem : δ₁ * (u₁ + s • (u₂ * j11)) ∈ bimod11 i₁ i₂ :=
        O11_mul_bimod11 i₁ i₂ (hδ_O11 i₁ φ₁)
          ((bimod11 i₁ i₂).add_mem hu₁ ((bimod11 i₁ i₂).zsmul_mem (bimod11_mul_O11 i₁ i₂ hu₂ (j11_mem_O11 i₂)) s))
      have h64_eq : (64 * (sc : ℤ) * (n₁ : ℤ)) • (δ₁ * (u₁ + s • (u₂ * j11))) =
          (p : ℤ) • (u₁ * ⟨0, 4 * qx, 4 * qy, 4 * qz⟩) := by
        have h1 : (16 : ℚ) • (star u₁ * (δ₁ * (u₁ + s • (u₂ * j11)))) =
            (p : ℤ) • (⟨0, (qx : ℚ), (qy : ℚ), (qz : ℚ)⟩ : B11) := by
          rw [hkey, hqx, hqy, hqz]; ext <;> simp
        have h2 := congrArg (fun x ↦ (4 : ℚ) • (u₁ * x)) h1
        rw [Algebra.mul_smul_comm, smul_smul, ← mul_assoc,
          show u₁ * star u₁ = ⟨(sc : ℚ) * (n₁ : ℚ), 0, 0, 0⟩ by
            rw [hsc_q, ← hn₁]; ext <;> simp [nrd] <;> ring] at h2
        have h3 : (4 * 16 : ℚ) • ((⟨(sc : ℚ) * (n₁ : ℚ), 0, 0, 0⟩ : B11) * (δ₁ * (u₁ + s • (u₂ * j11)))) =
            (64 * (sc : ℤ) * (n₁ : ℤ)) • (δ₁ * (u₁ + s • (u₂ * j11))) := by
          set w := δ₁ * (u₁ + s • (u₂ * j11))
          rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp <;> ring
        rw [h3] at h2
        rw [h2, Algebra.mul_smul_comm, ← Int.cast_smul_eq_zsmul ℚ, smul_comm (4 : ℚ) (((p : ℤ) : ℚ)),
          Int.cast_smul_eq_zsmul ℚ]
        congr 1; rw [← Algebra.mul_smul_comm]; congr 1; ext <;> simp
      have hcop_tot : IsCoprime (64 * (sc : ℤ) * (n₁ : ℤ)) (p : ℤ) := by
        have hcop2 : IsCoprime (2 : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
          ((hp.coprime_iff_not_dvd.mpr fun h ↦ hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)).symm)
        have hcop64 : IsCoprime (64 : ℤ) (p : ℤ) := by
          rw [show (64 : ℤ) = 2 ^ 6 by norm_num]; exact hcop2.pow_left
        have hcop_sc : IsCoprime (sc : ℤ) (p : ℤ) := by
          cases i₁ <;> cases i₂
          · exact isCoprime_one_left
          · exact hcop2
          · exact hcop2
          · exact isCoprime_one_left
        have hcop_n1 : IsCoprime (n₁ : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
          ((hp.coprime_iff_not_dvd.mpr hp_ndvd).symm)
        exact (hcop64.mul_left hcop_sc).mul_left hcop_n1
      obtain ⟨α, β, hαβ⟩ := hcop_tot
      have hdiv_p : ∃ z ∈ bimod11 i₁ i₂, δ₁ * (u₁ + s • (u₂ * j11)) = (p : ℤ) • z := by
        refine ⟨α • (u₁ * ⟨0, 4 * qx, 4 * qy, 4 * qz⟩) + β • (δ₁ * (u₁ + s • (u₂ * j11))),
          (bimod11 i₁ i₂).add_mem
            ((bimod11 i₁ i₂).zsmul_mem (bimod11_mul_O11 i₁ i₂ hu₁ (by simpa using h4_int_O11 i₂ 0 qx qy qz)) α)
            ((bimod11 i₁ i₂).zsmul_mem hw_mem β), ?_⟩
        calc δ₁ * (u₁ + s • (u₂ * j11))
            = (1 : ℤ) • (δ₁ * (u₁ + s • (u₂ * j11))) := (one_zsmul _).symm
          _ = (α * (64 * (sc : ℤ) * (n₁ : ℤ)) + β * (p : ℤ)) • (δ₁ * (u₁ + s • (u₂ * j11))) := by rw [hαβ]
          _ = α • ((64 * (sc : ℤ) * (n₁ : ℤ)) • (δ₁ * (u₁ + s • (u₂ * j11)))) +
              β • ((p : ℤ) • (δ₁ * (u₁ + s • (u₂ * j11)))) := by
              rw [add_zsmul, mul_zsmul (δ₁ * (u₁ + s • (u₂ * j11))) α (64 * (sc : ℤ) * (n₁ : ℤ)),
                mul_zsmul (δ₁ * (u₁ + s • (u₂ * j11))) β (p : ℤ)]
          _ = α • ((p : ℤ) • (u₁ * ⟨0, 4 * qx, 4 * qy, 4 * qz⟩)) +
              β • ((p : ℤ) • (δ₁ * (u₁ + s • (u₂ * j11)))) := by rw [h64_eq]
          _ = (p : ℤ) • (α • (u₁ * ⟨0, 4 * qx, 4 * qy, 4 * qz⟩) + β • (δ₁ * (u₁ + s • (u₂ * j11)))) := by
              rw [smul_add, smul_comm α (p : ℤ), smul_comm β (p : ℤ)]
      obtain ⟨z, hz, hz_eq⟩ := hdiv_p
      rcases Int.natAbs_eq P with hP_eq | hP_eq
      · exact ⟨z, hz, by rw [hP_eq, hP_abs]; exact hz_eq⟩
      · exact ⟨-z, (bimod11 i₁ i₂).neg_mem hz, by rw [hP_eq, hP_abs, neg_smul, smul_neg, neg_neg]; exact hz_eq⟩
  -- Since `lam ^ 2 = (4 * sc * n₁) ^ 2` in the field `ZMod p` and `4 * sc * n₁ ≠ 0`,
  -- `lam = 4 * sc * n₁ ∨ lam = -(4 * sc * n₁)` (mutually exclusive)!
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlam_sq with hpos | hneg
  · refine ⟨false, (hiff (-1) (Or.inr rfl)).mpr (by rw [hpos]; push_cast; ring), fun ε hε ↦ ?_⟩
    cases ε
    · rfl
    · exfalso
      have h1 := (hiff 1 (Or.inl rfl)).mp hε
      rw [hpos] at h1; push_cast at h1
      have h2 : (2 : ZMod p) * (4 * (sc : ZMod p) * (n₁ : ZMod p)) = 0 := by linear_combination h1
      exact mul_ne_zero h2_ne_p h4scn1_ne h2
  · refine ⟨true, (hiff 1 (Or.inl rfl)).mpr (by rw [hneg]; push_cast; ring), fun ε hε ↦ ?_⟩
    cases ε
    · exfalso
      have h1 := (hiff (-1) (Or.inr rfl)).mp hε
      rw [hneg] at h1; push_cast at h1
      have h2 : (2 : ZMod p) * (4 * (sc : ZMod p) * (n₁ : ZMod p)) = 0 := by linear_combination h1
      exact mul_ne_zero h2_ne_p h4scn1_ne h2
    · rfl

set_option maxHeartbeats 800000 in
/-- Exact multiplicativity of `mu11_16` on `sBimod11`-scaled products for all 8 triples `(i, j, k)`. -/
private lemma mu11_16_mul_sBimod (i j k : Bool) {a b : B11}
    (ha : sBimod11 i j • a ∈ bimod11 i j) (hb : sBimod11 j k • b ∈ bimod11 j k) :
    let hab : sBimod11 i k • (a * b) ∈ bimod11 i k :=
      (mem_bimod11_iff_R11_mul i k (a * b)).mpr fun r hr ↦ by
        rw [← mul_assoc]
        exact (mem_bimod11_iff_R11_mul j k b).mp hb (r * a)
          ((mem_bimod11_iff_R11_mul i j a).mp ha r hr)
    mu11_16 i k (sBimod11 i k • (a * b)) hab =
      mu11_16 i j (sBimod11 i j • a) ha * mu11_16 j k (sBimod11 j k • b) hb := by
  intro hab
  have hten : ∀ x y : B11, x * (star g12_11 * g12_11) * y = (10 : ℚ) • (x * y) := fun x y ↦ by
    rw [star_mul_g12_11]; ext <;> simp <;> ring
  have h5z : ∀ (c : ℚ) (x : B11), (5 : ℤ) • (c • x) = (5 * c) • x := fun c x ↦ by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_cast
  cases i <;> cases j <;> cases k
  · -- `(f, f, f)`
    change rho1_16 ⟨(1 : ℚ) • (a * b), _⟩ = rho1_16 ⟨(1 : ℚ) • a, _⟩ * rho1_16 ⟨(1 : ℚ) • b, _⟩
    rw [← map_mul]; exact rho1_16_congr (by simp)
  · -- `(f, f, t)`
    simp only [mu11_16, sBimod11, Bool.false_and, ← map_mul]
    exact rho1_16_congr (by simp [Algebra.mul_smul_comm, mul_assoc])
  · -- `(f, t, f)`
    simp only [mu11_16, sBimod11, Bool.false_and, Bool.not_false, Bool.and_self,
      Bool.false_eq_true, ite_false, ite_true, one_smul] at ha hb hab ⊢
    rw [Matrix.mul_smul, ← map_mul]
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (a * star g12_11), I12_11_mul_star_I12_11_div2 ha g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • b)), by
          obtain ⟨w, hw, h⟩ := hb; rw [← h]; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw⟩) =
        rho1_16 ⟨(5 : ℤ) • (a * b), O1.zsmul_mem hab 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • b))) = (5 : ℤ) • (a * b)
      rw [Algebra.mul_smul_comm (2 : ℚ) g12_11, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.mul_smul_comm, smul_smul, smul_smul,
        show (a * star g12_11) * (g12_11 * b) = a * (star g12_11 * g12_11) * b by simp only [mul_assoc],
        hten, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; norm_num
    have h13 : (13 : ZMod 16) * ((5 : ℤ) : ZMod 16) = 1 := by decide
    calc rho1_16 ⟨a * b, hab⟩
        = (1 : ZMod 16) • rho1_16 ⟨a * b, hab⟩ := (one_smul _ _).symm
      _ = ((13 : ZMod 16) * ((5 : ℤ) : ZMod 16)) • rho1_16 ⟨a * b, hab⟩ := by rw [h13]
      _ = (13 : ZMod 16) • (((5 : ℤ) : ZMod 16) • rho1_16 ⟨a * b, hab⟩) := (smul_smul _ _ _).symm
      _ = (13 : ZMod 16) • rho1_16 ⟨(5 : ℤ) • (a * b), O1.zsmul_mem hab 5⟩ := by rw [← rho1_16_zsmul 5 ⟨a * b, hab⟩]
      _ = (13 : ZMod 16) • _ := by rw [hprod]
  · -- `(f, t, t)`
    simp only [mu11_16, sBimod11, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, one_smul] at ha hb hab ⊢
    rw [Matrix.mul_smul, ← map_mul]
    have hab' : (1 / 2 : ℚ) • (a * b * star g12_11) ∈ O1 := I12_11_mul_star_I12_11_div2 hab g12_11_mem_I12
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (a * star g12_11), I12_11_mul_star_I12_11_div2 ha g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * b * star g12_11),
          I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hb) g12_11_mem_I12⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (a * b * star g12_11)), O1.zsmul_mem hab' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * b * star g12_11)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (a * b * star g12_11))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (a * star g12_11) * (g12_11 * b * star g12_11) =
          a * (star g12_11 * g12_11) * (b * star g12_11) by simp only [mul_assoc],
        hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    have h13 : (13 : ZMod 16) * ((5 : ℤ) : ZMod 16) = 1 := by decide
    calc rho1_16 ⟨(1 / 2 : ℚ) • (a * b * star g12_11), hab'⟩
        = (1 : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (a * b * star g12_11), hab'⟩ := (one_smul _ _).symm
      _ = ((13 : ZMod 16) * ((5 : ℤ) : ZMod 16)) • rho1_16 ⟨(1 / 2 : ℚ) • (a * b * star g12_11), hab'⟩ := by rw [h13]
      _ = (13 : ZMod 16) • (((5 : ℤ) : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (a * b * star g12_11), hab'⟩) := (smul_smul _ _ _).symm
      _ = (13 : ZMod 16) • rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (a * b * star g12_11)), O1.zsmul_mem hab' 5⟩ := by
          rw [← rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (a * b * star g12_11), hab'⟩]
      _ = (13 : ZMod 16) • _ := by rw [hprod]
  · -- `(t, f, f)`
    simp only [mu11_16, sBimod11, Bool.not_false, Bool.and_self, Bool.false_and,
      Bool.false_eq_true, ite_true, ite_false, one_smul] at ha hb hab ⊢
    rw [Matrix.smul_mul, ← map_mul]
    congr 1; exact rho1_16_congr (by simp [Algebra.mul_smul_comm, mul_assoc])
  · -- `(t, f, t)`
    simp only [mu11_16, sBimod11, Bool.not_false, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_true, ite_false, one_smul] at ha hb hab ⊢
    rw [Matrix.smul_mul, ← map_mul]
    congr 1; refine rho1_16_congr ?_
    change (1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11) =
      ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • a))) * ((1 / 2 : ℚ) • (b * star g12_11))
    rw [Algebra.mul_smul_comm (2 : ℚ) g12_11, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, smul_smul]
    congr 1; norm_num; simp only [mul_assoc]
  · -- `(t, t, f)`
    simp only [mu11_16, sBimod11, Bool.not_true, Bool.and_false, Bool.not_false, Bool.and_self,
      Bool.false_eq_true, ite_false, ite_true, one_smul] at ha hb hab ⊢
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have hab' : (1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))) ∈ O1 := by
      obtain ⟨w, hw, h⟩ := hab; rw [← h]; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (g12_11 * a * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 ha) g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • b)), by
          obtain ⟨w, hw, h⟩ := hb; rw [← h]; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b)))), O1.zsmul_mem hab' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (g12_11 * a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • b))) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))))
      rw [h5z, Algebra.mul_smul_comm (2 : ℚ) g12_11, Algebra.mul_smul_comm (2 : ℚ) g12_11,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul, smul_smul, smul_smul,
        show (g12_11 * a * star g12_11) * (g12_11 * b) =
          (g12_11 * a) * (star g12_11 * g12_11) * b by simp only [mul_assoc], hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    have h13 : (13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16) = 13 := by decide
    calc (13 : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))), hab'⟩
        = ((13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16)) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))), hab'⟩ := by rw [h13]
      _ = ((13 : ZMod 16) * 13) • (((5 : ℤ) : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))), hab'⟩) := (smul_smul _ _ _).symm
      _ = ((13 : ZMod 16) * 13) • rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b)))), O1.zsmul_mem hab' 5⟩ := by
          rw [← rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))), hab'⟩]
      _ = ((13 : ZMod 16) * 13) • _ := by rw [hprod]
  · -- `(t, t, t)`
    simp only [mu11_16, sBimod11, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, one_smul] at ha hb hab ⊢
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have hab' : (1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11) ∈ O1 :=
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hab) g12_11_mem_I12
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (g12_11 * a * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 ha) g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * b * star g12_11),
          I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hb) g12_11_mem_I12⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11)), O1.zsmul_mem hab' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (g12_11 * a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * b * star g12_11)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (g12_11 * a * star g12_11) * (g12_11 * b * star g12_11) =
          (g12_11 * a) * (star g12_11 * g12_11) * (b * star g12_11) by simp only [mul_assoc],
        hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    have h13 : (13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16) = 13 := by decide
    calc (13 : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11), hab'⟩
        = ((13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16)) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11), hab'⟩ := by rw [h13]
      _ = ((13 : ZMod 16) * 13) • (((5 : ℤ) : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11), hab'⟩) := (smul_smul _ _ _).symm
      _ = ((13 : ZMod 16) * 13) • rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11)), O1.zsmul_mem hab' 5⟩ := by
          rw [← rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11), hab'⟩]
      _ = ((13 : ZMod 16) * 13) • _ := by rw [hprod]

/-- Given a nonzero ideal `𝔞` of `𝓞 K` and `x : X11 D`, with `x' := clKAct11 (ClassGroup.mk0 𝔞) x`,
there exists `h ≠ 0` such that `idealProd11 x.out.2.1 (R11 x.out.1) 𝔞.1 = (R11 x'.out.1).map (mulRight h)`,
`x'.out.2.1 z = h * x.out.2.1 z * invB11 h`, and `nrd h * sc(x'.out.1) = absNorm 𝔞.1 * sc(x.out.1)`. -/
private lemma idealAct_rep_of_X11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) (x : X11 D) :
    let x' := clKAct11 hD_neg hD_fund (ClassGroup.mk0 𝔞) x
    ∃ (h : B11) (_ : h ≠ 0),
      idealProd11 x.out.2.1 (R11 x.out.1) 𝔞.1 = (R11 x'.out.1).map (AddMonoidHom.mulRight h) ∧
      (∀ z, x'.out.2.1 z = h * x.out.2.1 z * invB11 h) ∧
      nrd h * (if x'.out.1 then (2 : ℚ) else 1) =
        (Ideal.absNorm 𝔞.1 : ℚ) * (if x.out.1 then (2 : ℚ) else 1) := by
  set x' := clKAct11 hD_neg hD_fund (ClassGroup.mk0 𝔞) x
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd11_rep hD_neg hD_fund x.out.1 x.out.2.1 x.out.2.2 𝔞.1 h𝔞_ne
  have hact : (⟦⟨j, ⟨(conjB11 hg).toAlgHom.comp x.out.2.1, hφ'⟩⟩⟧ : X11 D) = ⟦x'.out⟧ := by
    rw [Quotient.out_eq]
    have h1 := idealAct11_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne x.out.2.2 hg hL_eq hφ'
    rw [← h1]
    show idealAct11 hD_neg hD_fund 𝔞.1 h𝔞_ne ⟦x.out⟧ = clKAct11 hD_neg hD_fund (ClassGroup.mk0 𝔞) x
    rw [Quotient.out_eq, clKAct11_mk0]
  obtain ⟨hj, u, hu⟩ := Quotient.exact hact
  dsimp only at hj u hu
  let h : B11 := (u.1 : B11) * g
  have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero j u
  have hh_ne : h ≠ 0 := fun h0 ↦ hg (by
    have := congrArg (invB11 (u.1 : B11) * ·) h0
    rwa [← mul_assoc, invB11_mul hu_ne, one_mul, mul_zero] at this)
  have hinv_h : invB11 h = invB11 g * invB11 (u.1 : B11) := by
    have hmul : h * (invB11 g * invB11 (u.1 : B11)) = 1 := by
      dsimp only [h]; rw [mul_assoc, ← mul_assoc g, mul_invB11 hg, one_mul, mul_invB11 hu_ne]
    have := congrArg (invB11 h * ·) hmul
    rw [← mul_assoc, invB11_mul hh_ne, one_mul, mul_one] at this
    exact this.symm
  have hφ'_eq : ∀ z, x'.out.2.1 z = h * x.out.2.1 z * invB11 h := fun z ↦ by
    have hz := hu z
    change x'.out.2.1 z = (u.1 : B11) * (g * x.out.2.1 z * invB11 g) * invB11 (u.1 : B11) at hz
    rw [hz, hinv_h]; dsimp only [h]; simp only [mul_assoc]
  have hL_h : idealProd11 x.out.2.1 (R11 x.out.1) 𝔞.1 = (R11 x'.out.1).map (AddMonoidHom.mulRight h) := by
    rw [hL_eq, ← hj]
    ext z; constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a * (u.inv : B11), (mul_mem_R11_iff j _).mpr u.inv.2 a ha, ?_⟩
      change a * (u.inv : B11) * ((u.1 : B11) * g) = a * g
      rw [← mul_assoc, mul_assoc a, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, mul_one]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a * (u.1 : B11), (mul_mem_R11_iff j _).mpr u.1.2 a ha, mul_assoc a (u.1 : B11) g⟩
  exact ⟨h, hh_ne, hL_h, hφ'_eq, nrd_idealProd11_rep hD_neg hD_fund 𝔞.1 h𝔞_ne x.out.2.2 hh_ne hL_h⟩

set_option maxHeartbeats 600000 in
/-- Sign-flip at an even prime discriminant `P₀ ∈ {-4, 8, -8}` when `2 ∤ n₁`:
under `T_{P₀}` (`v₁' = h₁ * v₁ * invB11 h₂`, `v₂' = h₁ * v₂ * invB11 (j11Conj h₂)`),
the gluing condition at `P₀` is flipped! -/
private lemma even_flip_at_P0_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P₀ : ℤ} (hP₀ : P₀ ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P₀ = 2)
    {i₁ i₂ i₁' i₂' : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    {φ₁' : Emb11 D i₁'} {φ₂' : Emb11 D i₂'}
    {h₁ h₂ : B11} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hh₁_bi : sBimod11 i₁' i₁ • h₁ ∈ bimod11 i₁' i₁)
    (hh₂_bi : sBimod11 i₂' i₂ • h₂ ∈ bimod11 i₂' i₂)
    (hh₁_nrd : nrd h₁ * (if i₁' then (2 : ℚ) else 1) = 2 * (if i₁ then (2 : ℚ) else 1))
    (hh₂_nrd : nrd h₂ * (if i₂' then (2 : ℚ) else 1) = 2 * (if i₂ then (2 : ℚ) else 1))
    (hh₁_conj : ∀ z, φ₁'.1 z = h₁ * φ₁.1 z * invB11 h₁)
    (hh₂_conj : ∀ z, φ₂'.1 z = h₂ * φ₂.1 z * invB11 h₂)
    {u₁ u₂ u₁' u₂' : B11}
    (hu₁ : u₁ ∈ bimod11 i₁ i₂) (hu₂ : u₂ ∈ bimod11 i₁ i₂)
    (hu₁' : u₁' ∈ bimod11 i₁' i₂') (hu₂' : u₂' ∈ bimod11 i₁' i₂')
    (hc₁ : φ₁.1 ⟨0, 1⟩ * u₁ = u₁ * φ₂.1 ⟨0, 1⟩)
    (hc₂ : φ₁.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * φ₂.1 ⟨0, 1⟩)
    (hc₁' : φ₁'.1 ⟨0, 1⟩ * u₁' = u₁' * φ₂'.1 ⟨0, 1⟩)
    (hc₂' : φ₁'.1 ⟨0, 1⟩ * (u₂' * j11) = -(u₂' * j11) * φ₂'.1 ⟨0, 1⟩)
    (hu₁'_eq : (sBimod11 i₁' i₂')⁻¹ • u₁' * h₂ = h₁ * ((sBimod11 i₁ i₂)⁻¹ • u₁))
    (hu₂'_eq : (sBimod11 i₁' i₂')⁻¹ • (u₂' * j11) * h₂ = h₁ * ((sBimod11 i₁ i₂)⁻¹ • (u₂ * j11)))
    {n₁ n₂ m : ℕ} (hn₁ : nrd u₁ = nrdScale11 i₁ i₂ * (n₁ : ℚ))
    (hn₂ : nrd u₂ = nrdScale11 i₁ i₂ * (n₂ : ℚ))
    (hn₁' : nrd u₁' = nrdScale11 i₁' i₂' * (n₁ : ℚ))
    (hn₂' : nrd u₂' = nrdScale11 i₁' i₂' * (n₂ : ℚ))
    (hsum : n₁ + 11 * n₂ = m * D.natAbs) (h2_ndvd : ¬ 2 ∣ n₁) :
    (∃ z ∈ bimod11 i₁' i₂', φ₁'.1 ⟨0, 1⟩ * (u₁' + u₂' * j11) = P₀ • z) ↔
      ¬ (∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P₀ • z) := by
  have hP₀_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP₀
  have hP₀_even : P₀ = -4 ∨ P₀ = 8 ∨ P₀ = -8 := by
    rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP₀_pd with h1 | h2
    · exact TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp h1
    · exfalso
      obtain ⟨q, _, hq_odd, rfl⟩ := h2
      have hodd : Odd (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q]; exact hq_odd
      obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP₀_pd
      rw [hp2] at hkP_eq
      have : 2 ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [hkP_eq]; exact dvd_pow_self 2 (by omega)
      obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := this; omega
  have hP₀_dvd_D : P₀ ∣ D := dvd_of_mem_primeDiscrsOf hD_fund hP₀
  have h4D : (4 : ℤ) ∣ D := dvd_trans (by rcases hP₀_even with rfl | rfl | rfl <;> norm_num) hP₀_dvd_D
  obtain ⟨d₀, hd₀⟩ := h4D
  have hd₀_mod4 : d₀ % 4 = 2 ∨ d₀ % 4 = 3 := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
    · omega
    · have : D / 4 = d₀ := by omega
      rw [this] at h4; exact h4
  -- Common `ω` setup for any `(i, φ)`:
  have hω_setup : ∀ (i : Bool) (φ : Emb11 D i),
      ∃ (hω : φ.1 ⟨0, 1 / 2⟩ ∈ O11 i) (P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ),
        P.1 * mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω) * P.inv =
          !![0, 1; (d₀ : ZMod 16), 0] := by
    intro i φ
    have hω : φ.1 ⟨0, 1 / 2⟩ ∈ O11 i := by
      have h1 : (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = omegaD D - ⟨((2 * d₀ : ℤ) : ℚ), 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [omegaD, QuadraticAlgebra.re_sub, hd₀]; push_cast; ring
        · simp only [omegaD, QuadraticAlgebra.im_sub]; ring
      rw [h1, map_sub]
      have h2 : φ.1 ⟨((2 * d₀ : ℤ) : ℚ), 0⟩ = ((2 * d₀ : ℤ) : B11) := by
        change φ.1 (algebraMap ℚ _ ((2 * d₀ : ℤ) : ℚ)) = _; rw [AlgHom.commutes]; ext <;> simp
      rw [h2]; exact (O11 i).sub_mem φ.2 (intCast_mem (O11 i) (2 * d₀))
    have hω_sq : φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩ = (d₀ : B11) := by
      rw [← map_mul]
      have : (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1 / 2⟩ = algebraMap ℚ _ (d₀ : ℚ) := by
        change (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1 / 2⟩ = ⟨(d₀ : ℚ), 0⟩
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, hd₀]; push_cast; ring
        · simp only [QuadraticAlgebra.im_mul]; ring
      rw [this, AlgHom.commutes]; ext <;> simp
    have h1_mem : (1 : B11) ∈ bimod11 i i := by cases i <;> [exact O1.one_mem; exact O2.one_mem]
    have hω_bi : φ.1 ⟨0, 1 / 2⟩ ∈ bimod11 i i := by cases i <;> exact hω
    have htr : mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi 0 0 + mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi 1 1 = 0 := by
      have hn_ω : nrd (φ.1 ⟨0, 1 / 2⟩) = nrdScale11 i i * ((-d₀).natAbs : ℚ) := by
        rw [nrd_algHom_B11 hD_neg φ.1 ⟨0, 1 / 2⟩, show nrdScale11 i i = 1 by simp [nrdScale11], one_mul]
        have hpos : 0 < -d₀ := by omega
        have h1 : ((-d₀).natAbs : ℤ) = -d₀ := Int.natAbs_of_nonneg hpos.le
        have h2 : (((-d₀).natAbs : ℤ) : ℚ) = ((-d₀ : ℤ) : ℚ) := by rw [h1]
        rw [Int.cast_natCast, Int.cast_neg] at h2; rw [h2, hd₀]; push_cast; ring
      have hn_1ω : nrd (1 + φ.1 ⟨0, 1 / 2⟩) = nrdScale11 i i * ((1 - d₀).natAbs : ℚ) := by
        have hsum1 : (1 : B11) + φ.1 ⟨0, 1 / 2⟩ = φ.1 ⟨1, 1 / 2⟩ := by
          have : (⟨1, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = 1 + ⟨0, 1 / 2⟩ := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one]; ring
            · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_one]; ring
          rw [this, map_add, map_one]
        rw [hsum1, nrd_algHom_B11 hD_neg φ.1 ⟨1, 1 / 2⟩, show nrdScale11 i i = 1 by simp [nrdScale11], one_mul]
        have hpos : 0 < 1 - d₀ := by omega
        have h1 : ((1 - d₀).natAbs : ℤ) = 1 - d₀ := Int.natAbs_of_nonneg hpos.le
        have h2 : (((1 - d₀).natAbs : ℤ) : ℚ) = ((1 - d₀ : ℤ) : ℚ) := by rw [h1]
        rw [Int.cast_natCast, Int.cast_sub, Int.cast_one] at h2; rw [h2, hd₀]; push_cast; ring
      have hu : uScale11_16 i i = 1 := by cases i <;> rfl
      have hdet_ω : (mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi).det = -(d₀ : ZMod 16) := by
        have h := det_mu11_16 i i hω_bi hn_ω; rw [hu, one_mul] at h
        have hpos : 0 < -d₀ := by omega
        have hnat : ((-d₀).natAbs : ℤ) = -d₀ := Int.natAbs_of_nonneg hpos.le
        rw [h, ← Int.cast_natCast, hnat, Int.cast_neg]
      have hdet_1ω : (1 + mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi).det = 1 - (d₀ : ZMod 16) := by
        have h := det_mu11_16 i i ((bimod11 i i).add_mem h1_mem hω_bi) hn_1ω
        rw [mu11_16_add i i h1_mem hω_bi, mu11_16_one i, hu, one_mul] at h
        have hpos : 0 < 1 - d₀ := by omega
        have hnat : ((1 - d₀).natAbs : ℤ) = 1 - d₀ := Int.natAbs_of_nonneg hpos.le
        rw [h, ← Int.cast_natCast, hnat, Int.cast_sub, Int.cast_one]
      have hexp : (1 + mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi).det =
          1 + (mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi 0 0 + mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi 1 1) +
          (mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi).det := by simp [Matrix.det_fin_two]; ring
      linear_combination hdet_1ω - hexp - hdet_ω
    have hsq : mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi * mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi =
        (d₀ : ZMod 16) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 16)) := by
      rw [← mu11_16_mul_left i i hω hω_bi]
      have heq : φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩ = d₀ • (1 : B11) := by rw [hω_sq]; simp
      have hmu : mu11_16 i i (φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩) (O11_mul_bimod11 i i hω hω_bi) =
          mu11_16 i i (d₀ • (1 : B11)) ((bimod11 i i).zsmul_mem h1_mem d₀) := by congr 1
      rw [hmu, mu11_16_zsmul i i d₀ h1_mem, mu11_16_one i]
    obtain ⟨P, hP⟩ := exists_conj_omega0_16 hd₀_mod4 _ htr hsq
    exact ⟨hω, P, hP⟩
  obtain ⟨hω₁, P₁, hP₁⟩ := hω_setup i₁ φ₁
  obtain ⟨hω₂, P₂, hP₂⟩ := hω_setup i₂ φ₂
  obtain ⟨hω₁', P₁', hP₁'⟩ := hω_setup i₁' φ₁'
  obtain ⟨hω₂', P₂', hP₂'⟩ := hω_setup i₂' φ₂'
  set Ω₀ : Matrix (Fin 2) (Fin 2) (ZMod 16) := !![0, 1; (d₀ : ZMod 16), 0]
  have hu₂j : u₂ * j11 ∈ bimod11 i₁ i₂ := bimod11_mul_O11 i₁ i₂ hu₂ (j11_mem_O11 i₂)
  have hu₂'j : u₂' * j11 ∈ bimod11 i₁' i₂' := bimod11_mul_O11 i₁' i₂' hu₂' (j11_mem_O11 i₂')
  set U₁ := P₁.1 * mu11_16 i₁ i₂ u₁ hu₁ * P₂.inv
  set U₂ := P₁.1 * mu11_16 i₁ i₂ (u₂ * j11) hu₂j * P₂.inv
  set U₁' := P₁'.1 * mu11_16 i₁' i₂' u₁' hu₁' * P₂'.inv
  set U₂' := P₁'.1 * mu11_16 i₁' i₂' (u₂' * j11) hu₂'j * P₂'.inv
  set H₁ := P₁'.1 * mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * P₁.inv
  set H₂ := P₂'.1 * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi * P₂.inv
  -- Intertwining in `M₂(ZMod 16)`:
  have h2ω : ∀ (i : Bool) (φ : Emb11 D i), φ.1 ⟨0, 1⟩ = (2 : ℤ) • φ.1 ⟨0, 1 / 2⟩ := fun i φ ↦ by
    have : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = (2 : ℤ) • ⟨0, 1 / 2⟩ := by rw [two_zsmul]; ext <;> norm_num
    rw [this, map_zsmul]
  have hcomm_of : ∀ {a b : Bool} {ψ₁ : Emb11 D a} {ψ₂ : Emb11 D b}
      (hωa : ψ₁.1 ⟨0, 1 / 2⟩ ∈ O11 a) (hωb : ψ₂.1 ⟨0, 1 / 2⟩ ∈ O11 b)
      {Pa Pb : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ}
      (hPa : Pa.1 * mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * Pa.inv = Ω₀)
      (hPb : Pb.1 * mu11_16 b b (ψ₂.1 ⟨0, 1 / 2⟩) (by cases b <;> exact hωb) * Pb.inv = Ω₀)
      {w : B11} (hw : w ∈ bimod11 a b),
      (ψ₁.1 ⟨0, 1⟩ * w = w * ψ₂.1 ⟨0, 1⟩ →
        Ω₀ * (Pa.1 * mu11_16 a b w hw * Pb.inv) = (Pa.1 * mu11_16 a b w hw * Pb.inv) * Ω₀) ∧
      (ψ₁.1 ⟨0, 1⟩ * w = -w * ψ₂.1 ⟨0, 1⟩ →
        Ω₀ * (Pa.1 * mu11_16 a b w hw * Pb.inv) = -((Pa.1 * mu11_16 a b w hw * Pb.inv) * Ω₀)) := by
    intro a b ψ₁ ψ₂ hωa hωb Pa Pb hPa hPb w hw
    have hhalf : ∀ x : B11, (1 / 2 : ℚ) • ((2 : ℤ) • x) = x := fun x ↦ by
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat, smul_smul]; norm_num
    constructor
    · intro hc
      have hωc : ψ₁.1 ⟨0, 1 / 2⟩ * w = w * ψ₂.1 ⟨0, 1 / 2⟩ := by
        rw [h2ω, h2ω, smul_mul_assoc, mul_smul_comm] at hc
        have h1 := congrArg ((1 / 2 : ℚ) • ·) hc; rwa [hhalf, hhalf] at h1
      have h1 : mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * mu11_16 a b w hw =
          mu11_16 a b w hw * mu11_16 b b (ψ₂.1 ⟨0, 1 / 2⟩) (by cases b <;> exact hωb) := by
        rw [← mu11_16_mul_left a b hωa hw, ← mu11_16_mul_right a b hw hωb]; congr 1
      calc Ω₀ * (Pa.1 * mu11_16 a b w hw * Pb.inv)
          = (Pa.1 * mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * Pa.inv) *
              (Pa.1 * mu11_16 a b w hw * Pb.inv) := by rw [hPa]
        _ = Pa.1 * (mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * mu11_16 a b w hw) * Pb.inv := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pa.inv Pa.1, Pa.inv_val, Matrix.one_mul]
        _ = Pa.1 * (mu11_16 a b w hw * mu11_16 b b (ψ₂.1 ⟨0, 1 / 2⟩) (by cases b <;> exact hωb)) * Pb.inv := by rw [h1]
        _ = (Pa.1 * mu11_16 a b w hw * Pb.inv) * Ω₀ := by
            conv_rhs => rw [← hPb]
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pb.inv Pb.1, Pb.inv_val, Matrix.one_mul]
    · intro hc
      have hωc : ψ₁.1 ⟨0, 1 / 2⟩ * w = -(w * ψ₂.1 ⟨0, 1 / 2⟩) := by
        rw [h2ω, h2ω, smul_mul_assoc, neg_mul, mul_smul_comm] at hc
        have h1 := congrArg ((1 / 2 : ℚ) • ·) hc; rwa [hhalf, smul_neg, hhalf] at h1
      have h1 : mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * mu11_16 a b w hw =
          -(mu11_16 a b w hw * mu11_16 b b (ψ₂.1 ⟨0, 1 / 2⟩) (by cases b <;> exact hωb)) := by
        rw [← mu11_16_mul_left a b hωa hw, ← mu11_16_mul_right a b hw hωb]
        have hneg : mu11_16 a b (-(w * ψ₂.1 ⟨0, 1 / 2⟩)) ((bimod11 a b).neg_mem (bimod11_mul_O11 a b hw hωb)) =
            -mu11_16 a b (w * ψ₂.1 ⟨0, 1 / 2⟩) (bimod11_mul_O11 a b hw hωb) := by
          have h1' := mu11_16_zsmul a b (-1) (bimod11_mul_O11 a b hw hωb)
          have h2' : mu11_16 a b (-(w * ψ₂.1 ⟨0, 1 / 2⟩)) ((bimod11 a b).neg_mem (bimod11_mul_O11 a b hw hωb)) =
              mu11_16 a b ((-1 : ℤ) • (w * ψ₂.1 ⟨0, 1 / 2⟩)) ((bimod11 a b).zsmul_mem (bimod11_mul_O11 a b hw hωb) (-1)) := by
            congr 1; simp
          rw [h2', h1']; simp
        rw [← hneg]; congr 1
      calc Ω₀ * (Pa.1 * mu11_16 a b w hw * Pb.inv)
          = (Pa.1 * mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * Pa.inv) *
              (Pa.1 * mu11_16 a b w hw * Pb.inv) := by rw [hPa]
        _ = Pa.1 * (mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * mu11_16 a b w hw) * Pb.inv := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pa.inv Pa.1, Pa.inv_val, Matrix.one_mul]
        _ = Pa.1 * (-(mu11_16 a b w hw * mu11_16 b b (ψ₂.1 ⟨0, 1 / 2⟩) (by cases b <;> exact hωb))) * Pb.inv := by rw [h1]
        _ = -((Pa.1 * mu11_16 a b w hw * Pb.inv) * Ω₀) := by
            conv_rhs => rw [← hPb]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Pb.inv Pb.1, Pb.inv_val, Matrix.one_mul]
  have hU₁_comm : Ω₀ * U₁ = U₁ * Ω₀ := (hcomm_of hω₁ hω₂ hP₁ hP₂ hu₁).1 hc₁
  have hU₂_anti : Ω₀ * U₂ = -(U₂ * Ω₀) := (hcomm_of hω₁ hω₂ hP₁ hP₂ hu₂j).2 hc₂
  have hU₁'_comm : Ω₀ * U₁' = U₁' * Ω₀ := (hcomm_of hω₁' hω₂' hP₁' hP₂' hu₁').1 hc₁'
  have hU₂'_anti : Ω₀ * U₂' = -(U₂' * Ω₀) := (hcomm_of hω₁' hω₂' hP₁' hP₂' hu₂'j).2 hc₂'
  have hH₁_comm : Ω₀ * H₁ = H₁ * Ω₀ := (hcomm_of hω₁' hω₁ hP₁' hP₁ hh₁_bi).1 (by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
    rw [hh₁_conj ⟨0, 1⟩, mul_assoc, invB11_mul hh₁, mul_one])
  have hH₂_comm : Ω₀ * H₂ = H₂ * Ω₀ := (hcomm_of hω₂' hω₂ hP₂' hP₂ hh₂_bi).1 (by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
    rw [hh₂_conj ⟨0, 1⟩, mul_assoc, invB11_mul hh₂, mul_one])
  -- Key matrix identities `U₁' * H₂ = H₁ * U₁` and `U₂' * H₂ = H₁ * U₂` from `mu11_16_mul_sBimod`!
  have hU₁'_H₂ : U₁' * H₂ = H₁ * U₁ := by
    have hmulL := mu11_16_mul_sBimod i₁' i₂' i₂ (a := (sBimod11 i₁' i₂')⁻¹ • u₁') (b := h₂)
      (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]) hh₂_bi
    have hmulR := mu11_16_mul_sBimod i₁' i₁ i₂ (a := h₁) (b := (sBimod11 i₁ i₂)⁻¹ • u₁)
      hh₁_bi (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul])
    have heq_mu : mu11_16 i₁' i₂' u₁' hu₁' * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi =
        mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * mu11_16 i₁ i₂ u₁ hu₁ := by
      have hL : mu11_16 i₁' i₂' (sBimod11 i₁' i₂' • ((sBimod11 i₁' i₂')⁻¹ • u₁'))
          (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]) = mu11_16 i₁' i₂' u₁' hu₁' := by
        congr 1; rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]
      have hR : mu11_16 i₁ i₂ (sBimod11 i₁ i₂ • ((sBimod11 i₁ i₂)⁻¹ • u₁))
          (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul]) = mu11_16 i₁ i₂ u₁ hu₁ := by
        congr 1; rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul]
      rw [← hL, ← hmulL, ← hR, ← hmulR]; congr 1; rw [hu₁'_eq]
    dsimp only [U₁', H₂, H₁, U₁]
    calc (P₁'.1 * mu11_16 i₁' i₂' u₁' hu₁' * P₂'.inv) * (P₂'.1 * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi * P₂.inv)
        = P₁'.1 * (mu11_16 i₁' i₂' u₁' hu₁' * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi) * P₂.inv := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₂'.inv P₂'.1, P₂'.inv_val, Matrix.one_mul]
      _ = P₁'.1 * (mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * mu11_16 i₁ i₂ u₁ hu₁) * P₂.inv := by rw [heq_mu]
      _ = (P₁'.1 * mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * P₁.inv) * (P₁.1 * mu11_16 i₁ i₂ u₁ hu₁ * P₂.inv) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
  have hU₂'_H₂ : U₂' * H₂ = H₁ * U₂ := by
    have hmulL := mu11_16_mul_sBimod i₁' i₂' i₂ (a := (sBimod11 i₁' i₂')⁻¹ • (u₂' * j11)) (b := h₂)
      (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]) hh₂_bi
    have hmulR := mu11_16_mul_sBimod i₁' i₁ i₂ (a := h₁) (b := (sBimod11 i₁ i₂)⁻¹ • (u₂ * j11))
      hh₁_bi (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul])
    have heq_mu : mu11_16 i₁' i₂' (u₂' * j11) hu₂'j * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi =
        mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * mu11_16 i₁ i₂ (u₂ * j11) hu₂j := by
      have hL : mu11_16 i₁' i₂' (sBimod11 i₁' i₂' • ((sBimod11 i₁' i₂')⁻¹ • (u₂' * j11)))
          (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]) =
          mu11_16 i₁' i₂' (u₂' * j11) hu₂'j := by
        congr 1; rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]
      have hR : mu11_16 i₁ i₂ (sBimod11 i₁ i₂ • ((sBimod11 i₁ i₂)⁻¹ • (u₂ * j11)))
          (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul]) =
          mu11_16 i₁ i₂ (u₂ * j11) hu₂j := by
        congr 1; rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul]
      rw [← hL, ← hmulL, ← hR, ← hmulR]; congr 1; rw [hu₂'_eq]
    dsimp only [U₂', H₂, H₁, U₂]
    calc (P₁'.1 * mu11_16 i₁' i₂' (u₂' * j11) hu₂'j * P₂'.inv) * (P₂'.1 * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi * P₂.inv)
        = P₁'.1 * (mu11_16 i₁' i₂' (u₂' * j11) hu₂'j * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi) * P₂.inv := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₂'.inv P₂'.1, P₂'.inv_val, Matrix.one_mul]
      _ = P₁'.1 * (mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * mu11_16 i₁ i₂ (u₂ * j11) hu₂j) * P₂.inv := by rw [heq_mu]
      _ = (P₁'.1 * mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * P₁.inv) * (P₁.1 * mu11_16 i₁ i₂ (u₂ * j11) hu₂j * P₂.inv) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
  -- Extract coordinates of `U₁, U₂, U₁', U₂', H₁, H₂`:
  have hcomm_coords : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 16), Ω₀ * M = M * Ω₀ →
      M 1 0 = (d₀ : ZMod 16) * M 0 1 ∧ M 1 1 = M 0 0 := fun M hM ↦
    ⟨by have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 0) hM
        simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using this,
     by have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 1) hM
        simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two] using this⟩
  have hanti_coords : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 16), Ω₀ * M = -(M * Ω₀) →
      M 1 0 = -((d₀ : ZMod 16) * M 0 1) ∧ M 1 1 = -M 0 0 := fun M hM ↦
    ⟨by have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 0) hM
        simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using this,
     by have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 1) hM
        simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two] using this⟩
  set x := U₁ 0 0; set y := U₁ 0 1; obtain ⟨hU₁_10, hU₁_11⟩ := hcomm_coords U₁ hU₁_comm
  set u := U₂ 0 0; set v := U₂ 0 1; obtain ⟨hU₂_10, hU₂_11⟩ := hanti_coords U₂ hU₂_anti
  set x' := U₁' 0 0; set y' := U₁' 0 1; obtain ⟨hU₁'_10, hU₁'_11⟩ := hcomm_coords U₁' hU₁'_comm
  set u' := U₂' 0 0; set v' := U₂' 0 1; obtain ⟨hU₂'_10, hU₂'_11⟩ := hanti_coords U₂' hU₂'_anti
  set a₁ := H₁ 0 0; set b₁ := H₁ 0 1; obtain ⟨hH₁_10, hH₁_11⟩ := hcomm_coords H₁ hH₁_comm
  set a₂ := H₂ 0 0; set b₂ := H₂ 0 1; obtain ⟨hH₂_10, hH₂_11⟩ := hcomm_coords H₂ hH₂_comm
  -- Scalar equations from `U₁' * H₂ = H₁ * U₁` and `U₂' * H₂ = H₁ * U₂`:
  have heq1_0 : x' * a₂ + (d₀ : ZMod 16) * y' * b₂ = a₁ * x + (d₀ : ZMod 16) * b₁ * y := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 0) hU₁'_H₂
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH₂_10, hU₁_10] at this
    linear_combination this
  have heq1_1 : x' * b₂ + y' * a₂ = a₁ * y + b₁ * x := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 1) hU₁'_H₂
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH₂_11, hU₁_11] at this
    linear_combination this
  have heq2_0 : u' * a₂ + (d₀ : ZMod 16) * v' * b₂ = a₁ * u - (d₀ : ZMod 16) * b₁ * v := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 0) hU₂'_H₂
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH₂_10, hU₂_10] at this
    linear_combination this
  have heq2_1 : u' * b₂ + v' * a₂ = a₁ * v - b₁ * u := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 1) hU₂'_H₂
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH₂_11, hU₂_11] at this
    linear_combination this
  -- Norms / determinants mod 16:
  have hunit_det : ∀ P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ, IsUnit P.1.det := fun P ↦ by
    have h1 : P.1.det * P.inv.det = 1 := by rw [← Matrix.det_mul, P.val_inv, Matrix.det_one]
    exact ⟨⟨P.1.det, P.inv.det, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  have hunit_det_inv : ∀ P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ, IsUnit P.inv.det := fun P ↦ by
    have h1 : P.inv.det * P.1.det = 1 := by rw [← Matrix.det_mul, P.inv_val, Matrix.det_one]
    exact ⟨⟨P.inv.det, P.1.det, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  have hodd_zmod16 : ∀ k : ℕ, ¬ 2 ∣ k → IsUnit (k : ZMod 16) := fun k hk ↦ by
    have hcop : Nat.Coprime k 16 :=
      (Nat.coprime_pow_right_iff (by norm_num : 0 < 4) k 2).mpr ((Nat.prime_two.coprime_iff_not_dvd.mpr hk).symm)
    exact (ZMod.isUnit_iff_coprime k 16).mpr hcop
  have hdet_U1_unit : IsUnit (x ^ 2 - (d₀ : ZMod 16) * y ^ 2) := by
    have h1 : x ^ 2 - (d₀ : ZMod 16) * y ^ 2 = U₁.det := by simp [Matrix.det_fin_two, x, y, hU₁_10, hU₁_11]; ring
    rw [h1]; simp only [U₁, Matrix.det_mul, det_mu11_16 i₁ i₂ hu₁ hn₁]
    exact ((hunit_det P₁).mul ((isUnit_uScale11_16 i₁ i₂).mul (hodd_zmod16 n₁ h2_ndvd))).mul (hunit_det_inv P₂)
  have hdet_U1'_unit : IsUnit (x' ^ 2 - (d₀ : ZMod 16) * y' ^ 2) := by
    have h1 : x' ^ 2 - (d₀ : ZMod 16) * y' ^ 2 = U₁'.det := by simp [Matrix.det_fin_two, x', y', hU₁'_10, hU₁'_11]; ring
    rw [h1]; simp only [U₁', Matrix.det_mul, det_mu11_16 i₁' i₂' hu₁' hn₁']
    exact ((hunit_det P₁').mul ((isUnit_uScale11_16 i₁' i₂').mul (hodd_zmod16 n₁ h2_ndvd))).mul (hunit_det_inv P₂')
  have h2_ndvd_n2 : ¬ 2 ∣ n₂ := by
    intro h2n2
    have h2D : 2 ∣ D.natAbs := by
      have : 4 ∣ D.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨d₀, hd₀⟩
      exact dvd_trans (by norm_num) this
    have h2m : 2 ∣ m * D.natAbs := dvd_mul_of_dvd_right h2D m
    rw [← hsum] at h2m
    exact h2_ndvd ((Nat.dvd_add_left (dvd_mul_of_dvd_right h2n2 11)).mp h2m)
  have hdet_U2_unit : IsUnit (u ^ 2 - (d₀ : ZMod 16) * v ^ 2) := by
    have h1 : -(u ^ 2 - (d₀ : ZMod 16) * v ^ 2) = U₂.det := by simp [Matrix.det_fin_two, u, v, hU₂_10, hU₂_11]; ring
    have hn₂j : nrd (u₂ * j11) = nrdScale11 i₁ i₂ * ((11 * n₂ : ℕ) : ℚ) := by
      rw [nrd_mul_B11, hn₂, nrd_j11]; push_cast; ring
    have hneg : IsUnit (-(u ^ 2 - (d₀ : ZMod 16) * v ^ 2)) := by
      rw [h1]; simp only [U₂, Matrix.det_mul, det_mu11_16 i₁ i₂ hu₂j hn₂j]
      have h11 : ¬ 2 ∣ 11 * n₂ := fun h ↦ by
        rcases Nat.prime_two.dvd_mul.mp h with h1' | h2'
        · omega
        · exact h2_ndvd_n2 h2'
      exact ((hunit_det P₁).mul ((isUnit_uScale11_16 i₁ i₂).mul (hodd_zmod16 (11 * n₂) h11))).mul (hunit_det_inv P₂)
    simpa using hneg.neg
  have hdet_U2'_unit : IsUnit (u' ^ 2 - (d₀ : ZMod 16) * v' ^ 2) := by
    have h1 : -(u' ^ 2 - (d₀ : ZMod 16) * v' ^ 2) = U₂'.det := by simp [Matrix.det_fin_two, u', v', hU₂'_10, hU₂'_11]; ring
    have hn₂'j : nrd (u₂' * j11) = nrdScale11 i₁' i₂' * ((11 * n₂ : ℕ) : ℚ) := by
      rw [nrd_mul_B11, hn₂', nrd_j11]; push_cast; ring
    have hneg : IsUnit (-(u' ^ 2 - (d₀ : ZMod 16) * v' ^ 2)) := by
      rw [h1]; simp only [U₂', Matrix.det_mul, det_mu11_16 i₁' i₂' hu₂'j hn₂'j]
      have h11 : ¬ 2 ∣ 11 * n₂ := fun h ↦ by
        rcases Nat.prime_two.dvd_mul.mp h with h1' | h2'
        · omega
        · exact h2_ndvd_n2 h2'
      exact ((hunit_det P₁').mul ((isUnit_uScale11_16 i₁' i₂').mul (hodd_zmod16 (11 * n₂) h11))).mul (hunit_det_inv P₂')
    simpa using hneg.neg
  -- `det Hₖ = unit * 2` in `ZMod 16`:
  have hdet_H : ∀ (a b : Bool) (h : B11) (hh_bi : sBimod11 a b • h ∈ bimod11 a b)
      (hh_nrd : nrd h * (if a then (2 : ℚ) else 1) = 2 * (if b then (2 : ℚ) else 1))
      (Pa Pb : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ),
      ∃ w : (ZMod 16)ˣ, (Pa.1 * mu11_16 a b (sBimod11 a b • h) hh_bi * Pb.inv).det = w.1 * 2 := by
    intro a b h hh_bi hh_nrd Pa Pb
    have hn : nrd (sBimod11 a b • h) = nrdScale11 a b * ((2 : ℕ) : ℚ) := by
      have h1 : nrd (sBimod11 a b • h) = (sBimod11 a b) ^ 2 * nrd h := by simp [nrd]; ring
      rw [h1]; cases a <;> cases b <;> simp [sBimod11, nrdScale11] at hh_nrd ⊢ <;> linarith
    have hu : IsUnit (Pa.1.det * uScale11_16 a b * Pb.inv.det) :=
      ((hunit_det Pa).mul (isUnit_uScale11_16 a b)).mul (hunit_det_inv Pb)
    obtain ⟨w, hw⟩ := hu
    refine ⟨w, ?_⟩
    simp only [Matrix.det_mul, det_mu11_16 a b hh_bi hn, Nat.cast_ofNat]
    calc Pa.1.det * (uScale11_16 a b * 2) * Pb.inv.det
        = (Pa.1.det * uScale11_16 a b * Pb.inv.det) * 2 := by ring
      _ = w.1 * 2 := by rw [hw]
  obtain ⟨w₁, hw₁⟩ := hdet_H i₁' i₁ h₁ hh₁_bi hh₁_nrd P₁' P₁
  obtain ⟨w₂, hw₂⟩ := hdet_H i₂' i₂ h₂ hh₂_bi hh₂_nrd P₂' P₂
  have hdet_H1 : a₁ ^ 2 - (d₀ : ZMod 16) * b₁ ^ 2 = w₁.1 * 2 := by
    have : a₁ ^ 2 - (d₀ : ZMod 16) * b₁ ^ 2 = H₁.det := by simp [Matrix.det_fin_two, a₁, b₁, hH₁_10, hH₁_11]; ring
    exact this.trans hw₁
  have hdet_H2 : a₂ ^ 2 - (d₀ : ZMod 16) * b₂ ^ 2 = w₂.1 * 2 := by
    have : a₂ ^ 2 - (d₀ : ZMod 16) * b₂ ^ 2 = H₂.det := by simp [Matrix.det_fin_two, a₂, b₂, hH₂_10, hH₂_11]; ring
    exact this.trans hw₂
  -- Gluing iff `P₀.natAbs ∣ 2 • (Ω₀ * (U₁ + U₂))` for BOTH `(u₁, u₂)` and `(u₁', u₂')`:
  have hglue_iff : ∀ {a b : Bool} {ψ₁ : Emb11 D a} {ψ₂ : Emb11 D b}
      (hωa : ψ₁.1 ⟨0, 1 / 2⟩ ∈ O11 a)
      {Pa Pb : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ}
      (hPa : Pa.1 * mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * Pa.inv = Ω₀)
      {v₁ v₂ : B11} (hv₁ : v₁ ∈ bimod11 a b) (hv₂ : v₂ ∈ bimod11 a b)
      (hv₂j : v₂ * j11 ∈ bimod11 a b),
      let M₁ := Pa.1 * mu11_16 a b v₁ hv₁ * Pb.inv
      let M₂ := Pa.1 * mu11_16 a b (v₂ * j11) hv₂j * Pb.inv
      (∃ z ∈ bimod11 a b, ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11) = P₀ • z) ↔
        ∀ r c : Fin 2, ((P₀.natAbs : ℤ) : ZMod 16) ∣ ((2 : ZMod 16) • (Ω₀ * (M₁ + M₂))) r c := by
    intro a b ψ₁ ψ₂ hωa Pa Pb hPa v₁ v₂ hv₁ hv₂ hv₂j M₁ M₂
    have hdiv16 : P₀.natAbs ∣ 16 := by rcases hP₀_even with rfl | rfl | rfl <;> norm_num
    have hsign : (∃ z ∈ bimod11 a b, ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11) = P₀ • z) ↔
        (∃ z ∈ bimod11 a b, ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11) = (P₀.natAbs : ℤ) • z) := by
      rcases Int.natAbs_eq P₀ with h | h
      · exact ⟨fun ⟨z, hz, heq⟩ ↦ ⟨z, hz, by rwa [← h]⟩, fun ⟨z, hz, heq⟩ ↦ ⟨z, hz, by rwa [h]⟩⟩
      · exact ⟨fun ⟨z, hz, heq⟩ ↦ ⟨-z, (bimod11 a b).neg_mem hz, by rw [smul_neg, ← neg_smul, ← h]; exact heq⟩,
          fun ⟨z, hz, heq⟩ ↦ ⟨-z, (bimod11 a b).neg_mem hz, by rw [h, neg_smul, smul_neg, neg_neg]; exact heq⟩⟩
    have hmem_lhs : ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11) ∈ bimod11 a b := by
      rw [h2ω, smul_mul_assoc]
      exact (bimod11 a b).zsmul_mem (O11_mul_bimod11 a b hωa ((bimod11 a b).add_mem hv₁ hv₂j)) 2
    have hmu_eq : Pa.1 * mu11_16 a b (ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11)) hmem_lhs * Pb.inv =
        (2 : ZMod 16) • (Ω₀ * (M₁ + M₂)) := by
      have h1 : mu11_16 a b (ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11)) hmem_lhs =
          (2 : ZMod 16) • (mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) *
            (mu11_16 a b v₁ hv₁ + mu11_16 a b (v₂ * j11) hv₂j)) := by
        have h2 : ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11) = (2 : ℤ) • (ψ₁.1 ⟨0, 1 / 2⟩ * (v₁ + v₂ * j11)) := by
          rw [h2ω, smul_mul_assoc]
        have hmem_add : v₁ + v₂ * j11 ∈ bimod11 a b := (bimod11 a b).add_mem hv₁ hv₂j
        have hmem_prod : ψ₁.1 ⟨0, 1 / 2⟩ * (v₁ + v₂ * j11) ∈ bimod11 a b := O11_mul_bimod11 a b hωa hmem_add
        have hmem2 : (2 : ℤ) • (ψ₁.1 ⟨0, 1 / 2⟩ * (v₁ + v₂ * j11)) ∈ bimod11 a b :=
          (bimod11 a b).zsmul_mem hmem_prod 2
        have h3 := mu11_16_zsmul a b 2 hmem_prod
        have hmu_congr : ∀ {x y : B11} {hx : x ∈ bimod11 a b} {hy : y ∈ bimod11 a b},
            x = y → mu11_16 a b x hx = mu11_16 a b y hy := fun h ↦ by subst h; rfl
        have h4 : mu11_16 a b (ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11)) hmem_lhs =
            mu11_16 a b ((2 : ℤ) • (ψ₁.1 ⟨0, 1 / 2⟩ * (v₁ + v₂ * j11))) hmem2 := hmu_congr h2
        rw [h4, h3, mu11_16_mul_left a b hωa hmem_add, mu11_16_add, Int.cast_ofNat]
      rw [h1, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc Pa.1 * (mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) *
              (mu11_16 a b v₁ hv₁ + mu11_16 a b (v₂ * j11) hv₂j)) * Pb.inv
          = (Pa.1 * mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * Pa.inv) *
              (Pa.1 * (mu11_16 a b v₁ hv₁ + mu11_16 a b (v₂ * j11) hv₂j) * Pb.inv) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pa.inv Pa.1, Pa.inv_val, Matrix.one_mul]
        _ = Ω₀ * (M₁ + M₂) := by rw [hPa, Matrix.mul_add, Matrix.add_mul]
    rw [hsign, mu11_16_dvd_iff a b hmem_lhs P₀.natAbs hdiv16]
    constructor
    · intro h r c
      rw [← hmu_eq]; simp only [Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (h l k) _
    · intro h r c
      have hinv : mu11_16 a b (ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11)) hmem_lhs =
          Pa.inv * ((2 : ZMod 16) • (Ω₀ * (M₁ + M₂))) * Pb.1 := by
        rw [← hmu_eq]; simp only [Matrix.mul_assoc, Pb.inv_val, Matrix.mul_one]
        rw [← Matrix.mul_assoc Pa.inv Pa.1, Pa.inv_val, Matrix.one_mul]
      rw [hinv]; simp only [Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (h l k) _
  have hgi' := hglue_iff (ψ₂ := φ₂') (Pb := P₂') hω₁' hP₁' hu₁' hu₂' hu₂'j
  dsimp only at hgi'
  have hgi := hglue_iff (ψ₂ := φ₂) (Pb := P₂) hω₁ hP₁ hu₁ hu₂ hu₂j
  dsimp only at hgi
  rw [hgi', hgi]
  have hM_eq : (2 : ZMod 16) • (Ω₀ * (U₁ + U₂)) =
      !![2 * ((d₀ : ZMod 16) * (y - v)), 2 * (x - u);
         2 * ((d₀ : ZMod 16) * (x + u)), 2 * ((d₀ : ZMod 16) * (y + v))] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Ω₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two, x, y, u, v, hU₁_10, hU₁_11, hU₂_10, hU₂_11] <;> ring
  have hM'_eq : (2 : ZMod 16) • (Ω₀ * (U₁' + U₂')) =
      !![2 * ((d₀ : ZMod 16) * (y' - v')), 2 * (x' - u');
         2 * ((d₀ : ZMod 16) * (x' + u')), 2 * ((d₀ : ZMod 16) * (y' + v'))] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Ω₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two, x', y', u', v', hU₁'_10, hU₁'_11, hU₂'_10, hU₂'_11] <;> ring
  rw [hM_eq, hM'_eq]
  -- Now split `P₀ = -4` vs `P₀ = ±8`!
  rcases hP₀_even with rfl | rfl | rfl
  · -- Case `P₀ = -4` (`d₀ % 4 = 3`): reduce to `ZMod 4`!
    have hd₀_3 : d₀ % 4 = 3 := by
      rcases hd₀_mod4 with h2 | h3
      · exfalso
        have hD_prod := GrossGenus.primeDiscrsOf_prod hD_fund
        have hD' : (∏ Q ∈ (GrossGenus.primeDiscrsOf hD_fund).erase (-4), Q) * (-4) = D := by
          rw [mul_comm, Finset.mul_prod_erase (GrossGenus.primeDiscrsOf hD_fund) (fun x ↦ x) hP₀, hD_prod]
        have hD'_odd : Odd (∏ Q ∈ (GrossGenus.primeDiscrsOf hD_fund).erase (-4), Q) := by
          have : ∀ S : Finset ℤ, (∀ Q ∈ S, Odd Q) → Odd (∏ Q ∈ S, Q) := by
            intro S; induction S using Finset.induction with
            | empty => intro _; exact odd_one
            | @insert Q S₀ hQ ih =>
              intro h; rw [Finset.prod_insert hQ]
              exact (h Q (Finset.mem_insert_self Q S₀)).mul (ih fun R hR ↦ h R (Finset.mem_insert_of_mem hR))
          refine this _ fun Q hQ ↦ ?_
          have hcop := GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP₀
            (Finset.mem_of_mem_erase hQ) (Finset.ne_of_mem_erase hQ).symm
          obtain ⟨a, b, hab⟩ := hcop
          have h2nd : ¬ (2 : ℤ) ∣ Q := fun ⟨r, hr⟩ ↦ by
            have : 2 * (b * r - 2 * a) = 1 := by rw [hr] at hab; linarith
            omega
          exact ⟨(Q - 1) / 2, by omega⟩
        obtain ⟨r, hr⟩ := hD'_odd; rw [hr] at hD'; omega
      · exact h3
    let f4 : ZMod 16 →+* ZMod 4 := ZMod.castHom (by norm_num) (ZMod 4)
    have hd₀_f4 : f4 (d₀ : ZMod 16) = -1 := by
      have : (d₀ : ZMod 4) = ((-1 : ℤ) : ZMod 4) := by
        rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
      simpa [f4] using this
    have h4_iff : ∀ (X Y U V : ZMod 16),
        (∀ r c : Fin 2, (((-4 : ℤ).natAbs : ℤ) : ZMod 16) ∣
          (!![2 * ((d₀ : ZMod 16) * (Y - V)), 2 * (X - U);
              2 * ((d₀ : ZMod 16) * (X + U)), 2 * ((d₀ : ZMod 16) * (Y + V))] : Matrix (Fin 2) (Fin 2) (ZMod 16)) r c) ↔
        ((2 : ZMod 4) ∣ f4 X - f4 U ∧ (2 : ZMod 4) ∣ f4 Y - f4 V) := by
      intro X Y U V
      have h2_iff : ∀ a : ZMod 16, (4 : ZMod 16) ∣ 2 * a ↔ (2 : ZMod 4) ∣ f4 a := fun a ↦ by
        constructor
        · rintro ⟨q, hq⟩
          have h2a : (2 : ZMod 4) ∣ f4 a := by
            have h1 : (16 : ℤ) ∣ 2 * (a.val : ℤ) - 4 * q.val := by
              rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hq]; ring
            have : a.val % 2 = 0 := by omega
            refine ⟨((a.val / 2 : ℕ) : ZMod 4), ?_⟩
            have hnat : a.val = 2 * (a.val / 2) := by omega
            have hcast : (a.val : ZMod 4) = 2 * ((a.val / 2 : ℕ) : ZMod 4) := by
              rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hnat]
            simpa [f4] using hcast
          exact h2a
        · rintro ⟨q, hq⟩
          have hmod0 : a.val % 2 = 0 := by
            have h1 : (a.val : ZMod 4) = 2 * q := by simpa [f4] using hq
            have h2 : (4 : ℤ) ∣ (a.val : ℤ) - 2 * q.val := by
              rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [ZMod.natCast_zmod_val, h1]; ring
            omega
          refine ⟨((a.val / 2 : ℕ) : ZMod 16), ?_⟩
          have hnat : a.val = 2 * (a.val / 2) := by omega
          have hcast : (a.val : ZMod 16) = 2 * ((a.val / 2 : ℕ) : ZMod 16) := by
            rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hnat]
          rw [ZMod.natCast_zmod_val] at hcast
          conv_lhs => rw [hcast]
          ring
      constructor
      · intro h
        have h00 := h 0 0; have h01 := h 0 1
        change (4 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (Y - V)) at h00
        change (4 : ZMod 16) ∣ 2 * (X - U) at h01
        have hxu := (h2_iff (X - U)).mp h01
        have hyv := (h2_iff ((d₀ : ZMod 16) * (Y - V))).mp h00
        rw [map_sub] at hxu
        rw [map_mul, hd₀_f4, map_sub] at hyv
        refine ⟨hxu, ?_⟩
        rw [neg_one_mul] at hyv
        exact dvd_neg.mp hyv
      · rintro ⟨hxu, hyv⟩ r c
        have hxu' : (2 : ZMod 4) ∣ f4 (X - U) := by simpa [map_sub] using hxu
        have hyv' : (2 : ZMod 4) ∣ f4 (Y - V) := by simpa [map_sub] using hyv
        have hxpu' : (2 : ZMod 4) ∣ f4 (X + U) := by
          rw [map_add, show f4 X + f4 U = (f4 X - f4 U) + 2 * f4 U by ring]; exact dvd_add hxu ⟨f4 U, rfl⟩
        have hypv' : (2 : ZMod 4) ∣ f4 (Y + V) := by
          rw [map_add, show f4 Y + f4 V = (f4 Y - f4 V) + 2 * f4 V by ring]; exact dvd_add hyv ⟨f4 V, rfl⟩
        fin_cases r <;> fin_cases c
        · change (4 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (Y - V))
          exact (h2_iff _).mpr (by rw [map_mul]; exact dvd_mul_of_dvd_right hyv' _)
        · change (4 : ZMod 16) ∣ 2 * (X - U); exact (h2_iff _).mpr hxu'
        · change (4 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (X + U))
          exact (h2_iff _).mpr (by rw [map_mul]; exact dvd_mul_of_dvd_right hxpu' _)
        · change (4 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (Y + V))
          exact (h2_iff _).mpr (by rw [map_mul]; exact dvd_mul_of_dvd_right hypv' _)
    rw [h4_iff x' y' u' v', h4_iff x y u v]
    -- Solve in `ZMod 4` using the 4 equations from `U₁' * H₂ = H₁ * U₁` and `U₂' * H₂ = H₁ * U₂`!
    have hodd_H : ∀ (A B : ZMod 16) (w : (ZMod 16)ˣ), A ^ 2 - (d₀ : ZMod 16) * B ^ 2 = w.1 * 2 →
        IsUnit (f4 A) ∧ IsUnit (f4 B) := by
      intro A B w hw
      have h1 := congrArg f4 hw
      simp only [map_sub, map_mul, map_pow, map_ofNat, hd₀_f4] at h1
      have hw4 : IsUnit (f4 w.1) := (isUnit_iff_exists_inv.mpr ⟨f4 w.inv, by rw [← map_mul, w.val_inv, map_one]⟩)
      have h2eq : f4 A ^ 2 + f4 B ^ 2 = 2 := by
        have haux : ∀ u : ZMod 4, IsUnit u → u * 2 = 2 := by decide
        rw [haux (f4 w.1) hw4] at h1; linear_combination h1
      have haux2 : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 = 2 → IsUnit a ∧ IsUnit b := by decide
      exact haux2 (f4 A) (f4 B) h2eq
    obtain ⟨ha₁_u, hb₁_u⟩ := hodd_H a₁ b₁ w₁ hdet_H1
    obtain ⟨ha₂_u, hb₂_u⟩ := hodd_H a₂ b₂ w₂ hdet_H2
    have h4_x' : (2 : ZMod 4) * f4 x' = (f4 a₁ * f4 a₂ + f4 b₁ * f4 b₂) * f4 x + (f4 a₁ * f4 b₂ - f4 b₁ * f4 a₂) * f4 y := by
      have e0 := congrArg f4 heq1_0; have e1 := congrArg f4 heq1_1
      simp only [map_add, map_mul, hd₀_f4] at e0 e1
      have h2a2 : f4 a₂ ^ 2 + f4 b₂ ^ 2 = 2 := by
        have haux : ∀ a b : ZMod 4, IsUnit a → IsUnit b → a ^ 2 + b ^ 2 = 2 := by decide
        exact haux _ _ ha₂_u hb₂_u
      linear_combination f4 a₂ * e0 + f4 b₂ * e1 - f4 x' * h2a2
    have h4_y' : (2 : ZMod 4) * f4 y' = (f4 b₁ * f4 a₂ - f4 a₁ * f4 b₂) * f4 x + (f4 a₁ * f4 a₂ + f4 b₁ * f4 b₂) * f4 y := by
      have e0 := congrArg f4 heq1_0; have e1 := congrArg f4 heq1_1
      simp only [map_add, map_mul, hd₀_f4] at e0 e1
      have h2a2 : f4 a₂ ^ 2 + f4 b₂ ^ 2 = 2 := by
        have haux : ∀ a b : ZMod 4, IsUnit a → IsUnit b → a ^ 2 + b ^ 2 = 2 := by decide
        exact haux _ _ ha₂_u hb₂_u
      linear_combination -f4 b₂ * e0 + f4 a₂ * e1 - f4 y' * h2a2
    have h4_u' : (2 : ZMod 4) * f4 u' = (f4 a₁ * f4 a₂ - f4 b₁ * f4 b₂) * f4 u + (-(f4 a₁ * f4 b₂) - f4 b₁ * f4 a₂) * f4 v := by
      have e0 := congrArg f4 heq2_0; have e1 := congrArg f4 heq2_1
      simp only [map_add, map_sub, map_mul, hd₀_f4] at e0 e1
      have h2a2 : f4 a₂ ^ 2 + f4 b₂ ^ 2 = 2 := by
        have haux : ∀ a b : ZMod 4, IsUnit a → IsUnit b → a ^ 2 + b ^ 2 = 2 := by decide
        exact haux _ _ ha₂_u hb₂_u
      have h1 : (2 : ZMod 4) * f4 u' = (f4 a₁ * f4 a₂ - f4 b₁ * f4 b₂) * f4 u +
          (f4 a₁ * f4 b₂ + f4 b₁ * f4 a₂) * f4 v := by
        linear_combination f4 a₂ * e0 + f4 b₂ * e1 - f4 u' * h2a2
      have h2 : f4 a₁ * f4 b₂ + f4 b₁ * f4 a₂ = -(f4 a₁ * f4 b₂) - f4 b₁ * f4 a₂ := by
        have haux : ∀ A₁ B₁ A₂ B₂ : ZMod 4,
            A₁ * B₂ + B₁ * A₂ = 0 ∨ A₁ * B₂ + B₁ * A₂ = 2 →
            A₁ * B₂ + B₁ * A₂ = -(A₁ * B₂) - B₁ * A₂ := by decide
        have hunit4' : ∀ a : ZMod 4, IsUnit a → a = 1 ∨ a = 3 := fun a ha ↦ by
          obtain ⟨u, hu⟩ := ha
          have hu' : u.1 = 1 ∨ u.1 = 3 := by
            have := u.val_inv; revert this; generalize u.1 = x; generalize u.inv = y; decide +revert
          rwa [hu] at hu'
        apply haux
        rcases hunit4' _ ha₁_u with c1 | c1 <;> rcases hunit4' _ hb₁_u with c2 | c2 <;>
          rcases hunit4' _ ha₂_u with c3 | c3 <;> rcases hunit4' _ hb₂_u with c4 | c4 <;>
          rw [c1, c2, c3, c4] <;> decide
      rw [h1, h2]
    have h4_v' : (2 : ZMod 4) * f4 v' = (-(f4 b₁ * f4 a₂) - f4 a₁ * f4 b₂) * f4 u + (f4 a₁ * f4 a₂ - f4 b₁ * f4 b₂) * f4 v := by
      have e0 := congrArg f4 heq2_0; have e1 := congrArg f4 heq2_1
      simp only [map_add, map_sub, map_mul, hd₀_f4] at e0 e1
      have h2a2 : f4 a₂ ^ 2 + f4 b₂ ^ 2 = 2 := by
        have haux : ∀ a b : ZMod 4, IsUnit a → IsUnit b → a ^ 2 + b ^ 2 = 2 := by decide
        exact haux _ _ ha₂_u hb₂_u
      linear_combination -f4 b₂ * e0 + f4 a₂ * e1 - f4 v' * h2a2
    -- Note `f4 x ^ 2 + f4 y ^ 2` and `f4 u ^ 2 + f4 v ^ 2` are units in `ZMod 4`!
    have hxy_u : IsUnit (f4 x ^ 2 + f4 y ^ 2) := by
      have h1 : f4 (x ^ 2 - (d₀ : ZMod 16) * y ^ 2) = f4 x ^ 2 + f4 y ^ 2 := by
        simp only [map_sub, map_mul, map_pow, hd₀_f4]; ring
      rw [← h1]; exact hdet_U1_unit.map f4
    have huv_u : IsUnit (f4 u ^ 2 + f4 v ^ 2) := by
      have h1 : f4 (u ^ 2 - (d₀ : ZMod 16) * v ^ 2) = f4 u ^ 2 + f4 v ^ 2 := by
        simp only [map_sub, map_mul, map_pow, hd₀_f4]; ring
      rw [← h1]; exact hdet_U2_unit.map f4
    -- Either `a₁ a₂ + b₁ b₂ = 2` (so `a₁ a₂ - b₁ b₂ = 0`, `a₁ b₂ - b₁ a₂ = 0`, `a₁ b₂ + b₁ a₂ = 2`)
    -- OR `a₁ a₂ + b₁ b₂ = 0` (so `a₁ a₂ - b₁ b₂ = 2`, `a₁ b₂ - b₁ a₂ = 2`, `a₁ b₂ + b₁ a₂ = 0`)!
    have hcase_ab : (f4 a₁ * f4 a₂ + f4 b₁ * f4 b₂ = 2 ∧ f4 a₁ * f4 b₂ - f4 b₁ * f4 a₂ = 0 ∧
          f4 a₁ * f4 a₂ - f4 b₁ * f4 b₂ = 0 ∧ -(f4 a₁ * f4 b₂) - f4 b₁ * f4 a₂ = 2) ∨
        (f4 a₁ * f4 a₂ + f4 b₁ * f4 b₂ = 0 ∧ f4 a₁ * f4 b₂ - f4 b₁ * f4 a₂ = 2 ∧
          f4 a₁ * f4 a₂ - f4 b₁ * f4 b₂ = 2 ∧ -(f4 a₁ * f4 b₂) - f4 b₁ * f4 a₂ = 0) := by
      have hunit4 : ∀ a : ZMod 4, IsUnit a → a = 1 ∨ a = 3 := fun a ha ↦ by
        obtain ⟨u, hu⟩ := ha
        have hu' : u.1 = 1 ∨ u.1 = 3 := by
          have := u.val_inv; revert this; generalize u.1 = x; generalize u.inv = y; decide +revert
        rwa [hu] at hu'
      rcases hunit4 _ ha₁_u with h1 | h1 <;> rcases hunit4 _ hb₁_u with h2 | h2 <;>
        rcases hunit4 _ ha₂_u with h3 | h3 <;> rcases hunit4 _ hb₂_u with h4 | h4 <;>
        rw [h1, h2, h3, h4] <;> decide
    have h2_eq_iff : ∀ a b : ZMod 4, (2 : ZMod 4) * a = 2 * b → (2 : ZMod 4) ∣ a - b := by decide
    have hflip_mod2 : ∀ X Y U V : ZMod 4, IsUnit (X ^ 2 + Y ^ 2) → IsUnit (U ^ 2 + V ^ 2) →
        (((2 : ZMod 4) ∣ X - V ∧ (2 : ZMod 4) ∣ Y - U) ↔ ¬ ((2 : ZMod 4) ∣ X - U ∧ (2 : ZMod 4) ∣ Y - V)) := by decide
    have htrans_mod2 : ∀ A B C : ZMod 4, (2 : ZMod 4) ∣ A - B → ((2 : ZMod 4) ∣ A - C ↔ (2 : ZMod 4) ∣ B - C) := by decide
    rcases hcase_ab with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · have hxx' : (2 : ZMod 4) ∣ f4 x' - f4 x := h2_eq_iff _ _ (by rw [h4_x', c1, c2]; ring)
      have hyy' : (2 : ZMod 4) ∣ f4 y' - f4 y := h2_eq_iff _ _ (by rw [h4_y', c1, show f4 b₁ * f4 a₂ - f4 a₁ * f4 b₂ = 0 by linear_combination -c2]; ring)
      have hu'v : (2 : ZMod 4) ∣ f4 u' - f4 v := h2_eq_iff _ _ (by rw [h4_u', c3, c4]; ring)
      have hv'u : (2 : ZMod 4) ∣ f4 v' - f4 u := h2_eq_iff _ _ (by rw [h4_v', c3, show -(f4 b₁ * f4 a₂) - f4 a₁ * f4 b₂ = 2 by linear_combination c4]; ring)
      have h1 : ((2 : ZMod 4) ∣ f4 x' - f4 u') ↔ ((2 : ZMod 4) ∣ f4 x - f4 v) := by
        rw [htrans_mod2 _ _ _ hxx']
        have : f4 x - f4 u' = (f4 x - f4 v) - (f4 u' - f4 v) := by ring
        have haux : ∀ A B C : ZMod 4, (2 : ZMod 4) ∣ B - C → ((2 : ZMod 4) ∣ A - B ↔ (2 : ZMod 4) ∣ A - C) := by decide
        exact haux _ _ _ hu'v
      have h2 : ((2 : ZMod 4) ∣ f4 y' - f4 v') ↔ ((2 : ZMod 4) ∣ f4 y - f4 u) := by
        rw [htrans_mod2 _ _ _ hyy']
        have haux : ∀ A B C : ZMod 4, (2 : ZMod 4) ∣ B - C → ((2 : ZMod 4) ∣ A - B ↔ (2 : ZMod 4) ∣ A - C) := by decide
        exact haux _ _ _ hv'u
      rw [h1, h2]; exact hflip_mod2 _ _ _ _ hxy_u huv_u
    · have hx'y : (2 : ZMod 4) ∣ f4 x' - f4 y := h2_eq_iff _ _ (by rw [h4_x', c1, c2]; ring)
      have hc2_neg : f4 b₁ * f4 a₂ - f4 a₁ * f4 b₂ = 2 := by
        have haux : ∀ z : ZMod 4, z = 2 → -z = 2 := by decide
        have hneg := haux _ c2
        linear_combination hneg
      have hy'x : (2 : ZMod 4) ∣ f4 y' - f4 x := h2_eq_iff _ _ (by rw [h4_y', c1, hc2_neg]; ring)
      have hu'u : (2 : ZMod 4) ∣ f4 u' - f4 u := h2_eq_iff _ _ (by rw [h4_u', c3, c4]; ring)
      have hv'v : (2 : ZMod 4) ∣ f4 v' - f4 v := h2_eq_iff _ _ (by rw [h4_v', c3, show -(f4 b₁ * f4 a₂) - f4 a₁ * f4 b₂ = 0 by linear_combination c4]; ring)
      have h1 : ((2 : ZMod 4) ∣ f4 x' - f4 u') ↔ ((2 : ZMod 4) ∣ f4 y - f4 u) := by
        rw [htrans_mod2 _ _ _ hx'y]
        have haux : ∀ A B C : ZMod 4, (2 : ZMod 4) ∣ B - C → ((2 : ZMod 4) ∣ A - B ↔ (2 : ZMod 4) ∣ A - C) := by decide
        exact haux _ _ _ hu'u
      have h2 : ((2 : ZMod 4) ∣ f4 y' - f4 v') ↔ ((2 : ZMod 4) ∣ f4 x - f4 v) := by
        rw [htrans_mod2 _ _ _ hy'x]
        have haux : ∀ A B C : ZMod 4, (2 : ZMod 4) ∣ B - C → ((2 : ZMod 4) ∣ A - B ↔ (2 : ZMod 4) ∣ A - C) := by decide
        exact haux _ _ _ hv'v
      rw [h1, h2, and_comm]; exact hflip_mod2 _ _ _ _ hxy_u huv_u
  all_goals
    -- Case `P₀ = 8` or `P₀ = -8` (`d₀ % 4 = 2`): reduce to `ZMod 8`!
    have hd₀_2 : d₀ % 4 = 2 := by
      have h2d₀ : (2 : ℤ) ∣ d₀ := by obtain ⟨q, hq⟩ := hP₀_dvd_D; omega
      rcases hd₀_mod4 with h2 | h3
      · exact h2
      · exfalso; obtain ⟨q, hq⟩ := h2d₀; omega
    let f8 : ZMod 16 →+* ZMod 8 := ZMod.castHom (by norm_num) (ZMod 8)
    have hd₀_f8 : f8 (d₀ : ZMod 16) = 2 ∨ f8 (d₀ : ZMod 16) = 6 := by
      have : d₀ % 8 = 2 ∨ d₀ % 8 = 6 := by omega
      rcases this with h | h
      · left; have : (d₀ : ZMod 8) = ((2 : ℤ) : ZMod 8) := by rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
        simpa [f8] using this
      · right; have : (d₀ : ZMod 8) = ((6 : ℤ) : ZMod 8) := by rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
        simpa [f8] using this
    -- Show `f8 x, f8 u, f8 x', f8 u'` are units (odd) and `f8 y ≡ f8 v (mod 2)`, `f8 y' ≡ f8 v' (mod 2)`!
    have hunit_x : ∀ (X Y : ZMod 16), IsUnit (X ^ 2 - (d₀ : ZMod 16) * Y ^ 2) → IsUnit (f8 X) := by
      intro X Y hU
      have h1 := hU.map f8
      simp only [map_sub, map_mul, map_pow] at h1
      have haux2 : ∀ a b : ZMod 8, IsUnit (a ^ 2 - 2 * b) → IsUnit a := by decide
      have haux6 : ∀ a b : ZMod 8, IsUnit (a ^ 2 - 6 * b) → IsUnit a := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at h1; exact haux2 _ _ h1
      · rw [hd] at h1; exact haux6 _ _ h1
    have hx_u : IsUnit (f8 x) := hunit_x x y hdet_U1_unit
    have hu_u : IsUnit (f8 u) := hunit_x u v hdet_U2_unit
    have hx'_u : IsUnit (f8 x') := hunit_x x' y' hdet_U1'_unit
    have hu'_u : IsUnit (f8 u') := hunit_x u' v' hdet_U2'_unit
    have hyv_mod2 : ∀ {a b : Bool} {v₁ v₂ : B11} (hv₁ : v₁ ∈ bimod11 a b) (hv₂ : v₂ ∈ bimod11 a b)
        (hv₂j : v₂ * j11 ∈ bimod11 a b)
        (Pa Pb : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ)
        (hn1 : nrd v₁ = nrdScale11 a b * (n₁ : ℚ)) (hn2 : nrd v₂ = nrdScale11 a b * (n₂ : ℚ))
        {X Y U V : ZMod 16}
        (hd1 : (Pa.1 * mu11_16 a b v₁ hv₁ * Pb.inv).det = X ^ 2 - (d₀ : ZMod 16) * Y ^ 2)
        (hd2 : (Pa.1 * mu11_16 a b (v₂ * j11) hv₂j * Pb.inv).det = -(U ^ 2 - (d₀ : ZMod 16) * V ^ 2))
        (hXu : IsUnit (f8 X)) (hUu : IsUnit (f8 U)),
        (2 : ZMod 8) ∣ f8 Y - f8 V := by
      intro a b v₁ v₂ hv₁ hv₂ hv₂j Pa Pb hn1 hn2 X Y U V hd1 hd2 hXu hUu
      have hn2j : nrd (v₂ * j11) = nrdScale11 a b * ((11 * n₂ : ℕ) : ℚ) := by
        rw [nrd_mul_B11, hn2, nrd_j11]; push_cast; ring
      have h8_mn : (8 : ZMod 16) ∣ (n₁ : ZMod 16) + 11 * (n₂ : ZMod 16) := by
        have hP_mn : 8 ∣ m * D.natAbs := dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr hP₀_dvd_D) m
        rw [← hsum] at hP_mn; obtain ⟨q, hq⟩ := hP_mn
        refine ⟨(q : ZMod 16), ?_⟩
        have : ((n₁ + 11 * n₂ : ℕ) : ZMod 16) = ((8 * q : ℕ) : ZMod 16) := by rw [hq]
        simpa using this
      have hsum8 : f8 X ^ 2 - f8 (d₀ : ZMod 16) * f8 Y ^ 2 = f8 U ^ 2 - f8 (d₀ : ZMod 16) * f8 V ^ 2 := by
        have h1 : (X ^ 2 - (d₀ : ZMod 16) * Y ^ 2) - (U ^ 2 - (d₀ : ZMod 16) * V ^ 2) =
            Pa.1.det * uScale11_16 a b * Pb.inv.det * ((n₁ : ZMod 16) + 11 * (n₂ : ZMod 16)) := by
          have hA : X ^ 2 - (d₀ : ZMod 16) * Y ^ 2 = Pa.1.det * uScale11_16 a b * Pb.inv.det * (n₁ : ZMod 16) := by
            rw [← hd1]; simp only [Matrix.det_mul, det_mu11_16 a b hv₁ hn1]; ring
          have hB : -(U ^ 2 - (d₀ : ZMod 16) * V ^ 2) = Pa.1.det * uScale11_16 a b * Pb.inv.det * (11 * (n₂ : ZMod 16)) := by
            rw [← hd2]; simp only [Matrix.det_mul, det_mu11_16 a b hv₂j hn2j, Nat.cast_mul, Nat.cast_ofNat]; ring
          linear_combination hA + hB
        obtain ⟨q, hq⟩ := h8_mn
        rw [hq] at h1
        have h2 := congrArg f8 h1
        simp only [map_sub, map_mul, map_pow] at h2
        have h80 : f8 (8 : ZMod 16) = 0 := rfl
        rw [h80, zero_mul, mul_zero] at h2
        exact sub_eq_zero.mp h2
      have hsq1 : ∀ t : ZMod 8, IsUnit t → t ^ 2 = 1 := by decide
      rw [hsq1 _ hXu, hsq1 _ hUu] at hsum8
      have hdiff : f8 (d₀ : ZMod 16) * (f8 Y ^ 2 - f8 V ^ 2) = 0 := by linear_combination -hsum8
      have haux2 : ∀ y' v' : ZMod 8, 2 * (y' ^ 2 - v' ^ 2) = 0 → (2 : ZMod 8) ∣ y' - v' := by decide
      have haux6 : ∀ y' v' : ZMod 8, 6 * (y' ^ 2 - v' ^ 2) = 0 → (2 : ZMod 8) ∣ y' - v' := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at hdiff; exact haux2 _ _ hdiff
      · rw [hd] at hdiff; exact haux6 _ _ hdiff
    have hyv2 : (2 : ZMod 8) ∣ f8 y - f8 v :=
      hyv_mod2 hu₁ hu₂ hu₂j P₁ P₂ hn₁ hn₂
        (by change U₁.det = _; simp only [Matrix.det_fin_two, hU₁_10, hU₁_11, x, y]; ring)
        (by change U₂.det = _; simp only [Matrix.det_fin_two, hU₂_10, hU₂_11, u, v]; ring) hx_u hu_u
    have hyv'2 : (2 : ZMod 8) ∣ f8 y' - f8 v' :=
      hyv_mod2 hu₁' hu₂' hu₂'j P₁' P₂' hn₁' hn₂'
        (by change U₁'.det = _; simp only [Matrix.det_fin_two, hU₁'_10, hU₁'_11, x', y']; ring)
        (by change U₂'.det = _; simp only [Matrix.det_fin_two, hU₂'_10, hU₂'_11, u', v']; ring) hx'_u hu'_u
    -- Gluing mod 8 is equivalent to `4 ∣ f8 X - f8 U`!
    have h8_iff : ∀ (X Y U V : ZMod 16), IsUnit (f8 X) → IsUnit (f8 U) → (2 : ZMod 8) ∣ f8 Y - f8 V →
        ((∀ r c : Fin 2, (8 : ZMod 16) ∣
          (!![2 * ((d₀ : ZMod 16) * (Y - V)), 2 * (X - U);
              2 * ((d₀ : ZMod 16) * (X + U)), 2 * ((d₀ : ZMod 16) * (Y + V))] : Matrix (Fin 2) (Fin 2) (ZMod 16)) r c) ↔
        (4 : ZMod 8) ∣ f8 X - f8 U) := by
      intro X Y U V hXu hUu hYV
      have h4_iff : ∀ a : ZMod 16, (8 : ZMod 16) ∣ 2 * a ↔ (4 : ZMod 8) ∣ f8 a := fun a ↦ by
        constructor
        · rintro ⟨q, hq⟩
          have h1 : (16 : ℤ) ∣ 2 * (a.val : ℤ) - 8 * q.val := by
            rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hq]; ring
          have : a.val % 4 = 0 := by omega
          refine ⟨((a.val / 4 : ℕ) : ZMod 8), ?_⟩
          have hnat : a.val = 4 * (a.val / 4) := by omega
          have hcast : (a.val : ZMod 8) = 4 * ((a.val / 4 : ℕ) : ZMod 8) := by
            rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul, ← hnat]
          simpa [f8] using hcast
        · rintro ⟨q, hq⟩
          have hmod0 : a.val % 4 = 0 := by
            have h1 : (a.val : ZMod 8) = 4 * q := by simpa [f8] using hq
            have h2 : (8 : ℤ) ∣ (a.val : ℤ) - 4 * q.val := by
              rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [h1]
            omega
          refine ⟨((a.val / 4 : ℕ) : ZMod 16), ?_⟩
          have hnat : a.val = 4 * (a.val / 4) := by omega
          have hcast : (a.val : ZMod 16) = 4 * ((a.val / 4 : ℕ) : ZMod 16) := by
            rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul, ← hnat]
          rw [ZMod.natCast_zmod_val] at hcast
          conv_lhs => rw [hcast]
          ring
      constructor
      · intro h
        have h01 := h 0 1
        change (8 : ZMod 16) ∣ 2 * (X - U) at h01
        simpa [map_sub] using (h4_iff (X - U)).mp h01
      · intro hXU r c
        have h2d8 : (2 : ZMod 8) ∣ f8 (d₀ : ZMod 16) := by
          rcases hd₀_f8 with hd | hd
          · rw [hd]
          · rw [hd]; exact ⟨3, rfl⟩
        have h2xu : (2 : ZMod 8) ∣ f8 X + f8 U := by
          have haux : ∀ a b : ZMod 8, IsUnit a → IsUnit b → (2 : ZMod 8) ∣ a + b := by decide
          exact haux _ _ hXu hUu
        have h2yv_add : (2 : ZMod 8) ∣ f8 Y + f8 V := by
          rw [show f8 Y + f8 V = (f8 Y - f8 V) + 2 * f8 V by ring]; exact dvd_add hYV ⟨f8 V, rfl⟩
        fin_cases r <;> fin_cases c
        · change (8 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (Y - V))
          apply (h4_iff _).mpr; rw [map_mul, map_sub]
          obtain ⟨p1, hp1⟩ := h2d8; obtain ⟨p2, hp2⟩ := hYV
          exact ⟨p1 * p2, by rw [hp1, hp2]; ring⟩
        · change (8 : ZMod 16) ∣ 2 * (X - U)
          exact (h4_iff _).mpr (by simpa [map_sub] using hXU)
        · change (8 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (X + U))
          apply (h4_iff _).mpr; rw [map_mul, map_add]
          obtain ⟨p1, hp1⟩ := h2d8; obtain ⟨p2, hp2⟩ := h2xu
          exact ⟨p1 * p2, by rw [hp1, hp2]; ring⟩
        · change (8 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (Y + V))
          apply (h4_iff _).mpr; rw [map_mul, map_add]
          obtain ⟨p1, hp1⟩ := h2d8; obtain ⟨p2, hp2⟩ := h2yv_add
          exact ⟨p1 * p2, by rw [hp1, hp2]; ring⟩
    change (∀ r c : Fin 2, (8 : ZMod 16) ∣ _) ↔ ¬ (∀ r c : Fin 2, (8 : ZMod 16) ∣ _)
    rw [h8_iff x' y' u' v' hx'_u hu'_u hyv'2, h8_iff x y u v hx_u hu_u hyv2]
    -- Show `f8 a₁, f8 a₂` are even and `f8 b₁, f8 b₂` are units in `ZMod 8`!
    have hH_parity : ∀ (A B : ZMod 16) (w : (ZMod 16)ˣ), A ^ 2 - (d₀ : ZMod 16) * B ^ 2 = w.1 * 2 →
        (2 : ZMod 8) ∣ f8 A ∧ IsUnit (f8 B) := by
      intro A B w hw
      have h1 := congrArg f8 hw
      simp only [map_sub, map_mul, map_pow, map_ofNat] at h1
      have hw8 : IsUnit (f8 w.1) := isUnit_iff_exists_inv.mpr ⟨f8 w.inv, by rw [← map_mul, w.val_inv, map_one]⟩
      have haux2 : ∀ a b u : ZMod 8, IsUnit u → a ^ 2 - 2 * b ^ 2 = u * 2 → (2 : ZMod 8) ∣ a ∧ IsUnit b := by decide
      have haux6 : ∀ a b u : ZMod 8, IsUnit u → a ^ 2 - 6 * b ^ 2 = u * 2 → (2 : ZMod 8) ∣ a ∧ IsUnit b := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at h1; exact haux2 _ _ _ hw8 h1
      · rw [hd] at h1; exact haux6 _ _ _ hw8 h1
    obtain ⟨ha₁_ev, hb₁_u⟩ := hH_parity a₁ b₁ w₁ hdet_H1
    obtain ⟨ha₂_ev, hb₂_u⟩ := hH_parity a₂ b₂ w₂ hdet_H2
    -- THE 4-LINE POLYNOMIAL IDENTITY IN `ZMod 8`!
    have hkey8 : (f8 a₂ ^ 2 - f8 (d₀ : ZMod 16) * f8 b₂ ^ 2) * (f8 x' + f8 u') =
        -(f8 (d₀ : ZMod 16) * f8 b₁ * f8 b₂) * (f8 x - f8 u) := by
      have e10 := congrArg f8 heq1_0; have e11 := congrArg f8 heq1_1
      have e20 := congrArg f8 heq2_0; have e21 := congrArg f8 heq2_1
      simp only [map_add, map_sub, map_mul] at e10 e11 e20 e21
      have hpoly : (f8 a₂ ^ 2 - f8 (d₀ : ZMod 16) * f8 b₂ ^ 2) * (f8 x' + f8 u') =
          f8 a₁ * f8 a₂ * (f8 x + f8 u) - f8 (d₀ : ZMod 16) * f8 b₁ * f8 b₂ * (f8 x - f8 u) +
          f8 (d₀ : ZMod 16) * f8 b₁ * f8 a₂ * (f8 y - f8 v) -
          f8 (d₀ : ZMod 16) * f8 a₁ * f8 b₂ * (f8 y + f8 v) := by
        linear_combination f8 a₂ * e10 - f8 (d₀ : ZMod 16) * f8 b₂ * e11 +
          f8 a₂ * e20 - f8 (d₀ : ZMod 16) * f8 b₂ * e21
      -- Every term except `-d₀ b₁ b₂ (x - u)` is `0` in `ZMod 8`!
      have h2d8 : (2 : ZMod 8) ∣ f8 (d₀ : ZMod 16) := by
        rcases hd₀_f8 with hd | hd
        · rw [hd]
        · rw [hd]; exact ⟨3, rfl⟩
      have h2xu : (2 : ZMod 8) ∣ f8 x + f8 u := by
        have haux : ∀ a b : ZMod 8, IsUnit a → IsUnit b → (2 : ZMod 8) ∣ a + b := by decide
        exact haux _ _ hx_u hu_u
      have h2yv_add : (2 : ZMod 8) ∣ f8 y + f8 v := by
        rw [show f8 y + f8 v = (f8 y - f8 v) + 2 * f8 v by ring]; exact dvd_add hyv2 ⟨f8 v, rfl⟩
      have ht1 : f8 a₁ * f8 a₂ * (f8 x + f8 u) = 0 := by
        obtain ⟨p1, hp1⟩ := ha₁_ev; obtain ⟨p2, hp2⟩ := ha₂_ev; obtain ⟨p3, hp3⟩ := h2xu
        rw [hp1, hp2, hp3]; have h8 : (8 : ZMod 8) = 0 := rfl; linear_combination (p1 * p2 * p3) * h8
      have ht3 : f8 (d₀ : ZMod 16) * f8 b₁ * f8 a₂ * (f8 y - f8 v) = 0 := by
        obtain ⟨p1, hp1⟩ := h2d8; obtain ⟨p2, hp2⟩ := ha₂_ev; obtain ⟨p3, hp3⟩ := hyv2
        rw [hp1, hp2, hp3]; have h8 : (8 : ZMod 8) = 0 := rfl; linear_combination (p1 * f8 b₁ * p2 * p3) * h8
      have ht4 : f8 (d₀ : ZMod 16) * f8 a₁ * f8 b₂ * (f8 y + f8 v) = 0 := by
        obtain ⟨p1, hp1⟩ := h2d8; obtain ⟨p2, hp2⟩ := ha₁_ev; obtain ⟨p3, hp3⟩ := h2yv_add
        rw [hp1, hp2, hp3]; have h8 : (8 : ZMod 8) = 0 := rfl; linear_combination (p1 * p2 * f8 b₂ * p3) * h8
      rw [hpoly, ht1, ht3, ht4]; ring
    -- Both `f8 a₂^2 - f8 d₀ * f8 b₂^2` and `-(f8 d₀ * f8 b₁ * f8 b₂)` are `2 * (unit)` in `ZMod 8`!
    have hcoeff_L : ∃ uL : ZMod 8, IsUnit uL ∧ f8 a₂ ^ 2 - f8 (d₀ : ZMod 16) * f8 b₂ ^ 2 = 2 * uL := by
      refine ⟨f8 w₂.1, isUnit_iff_exists_inv.mpr ⟨f8 w₂.inv, by rw [← map_mul, w₂.val_inv, map_one]⟩, ?_⟩
      have h1 := congrArg f8 hdet_H2; simp only [map_sub, map_mul, map_pow, map_ofNat] at h1
      rw [h1, mul_comm]
    have hcoeff_R : ∃ uR : ZMod 8, IsUnit uR ∧ -(f8 (d₀ : ZMod 16) * f8 b₁ * f8 b₂) = 2 * uR := by
      rcases hd₀_f8 with hd | hd
      · refine ⟨-(f8 b₁ * f8 b₂), (hb₁_u.mul hb₂_u).neg, ?_⟩; rw [hd]; ring
      · refine ⟨-(3 * f8 b₁ * f8 b₂), (((by decide : IsUnit (3 : ZMod 8)).mul hb₁_u).mul hb₂_u).neg, ?_⟩
        rw [hd]; ring
    obtain ⟨uL, huL, hL⟩ := hcoeff_L
    obtain ⟨uR, huR, hR⟩ := hcoeff_R
    rw [hL, hR] at hkey8
    have h4_plus_iff : (4 : ZMod 8) ∣ f8 x' + f8 u' ↔ (4 : ZMod 8) ∣ f8 x - f8 u := by
      have haux : ∀ u1 u2 a b : ZMod 8, IsUnit u1 → IsUnit u2 → 2 * u1 * a = 2 * u2 * b →
          ((4 : ZMod 8) ∣ a ↔ (4 : ZMod 8) ∣ b) := by decide
      exact haux uL uR (f8 x' + f8 u') (f8 x - f8 u) huL huR hkey8
    have hflip_odd : ∀ a b : ZMod 8, IsUnit a → IsUnit b →
        ((4 : ZMod 8) ∣ a - b ↔ ¬ (4 : ZMod 8) ∣ a + b) := by decide
    rw [hflip_odd (f8 x') (f8 u') hx'_u hu'_u, h4_plus_iff]


set_option maxHeartbeats 2400000 in
open Classical in
/-- For each interior `n₁` (with `1 ≤ n₁ ≤ m * |D| - 1` and `11 ∣ m * |D| - n₁`), the double sum
over `X11Pos × X11Pos` of `(GluingSet11 ...).ncard` equals the genus-theory class-pair sum! -/
private lemma interior_sum_11_eq_classPairs {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    [Fintype (X11Pos hD_neg hD_fund hχ11)]
    {m n₁ : ℕ} (_hm : 0 < m)
    (hn₁ : n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁)) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let C_W := CW11 hD_neg hD_fund hχ11
    let n₂ := (m * D.natAbs - n₁) / 11
    let T := (GrossGenus.primeDiscrsOf hD_fund).filter (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
    (2 / (Nat.card (𝓞 K)ˣ : ℂ) ^ 2) *
      ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
        ((GluingSet11 x₁.1.out.2 x₂.1.out.2 n₁ n₂).ncard : ℂ) =
      (2 : ℂ) ^ T.card *
        ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
          (if IsSquare (C₁ * C₂ * C_W) then
            (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)
          else 0) := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let C_W := CW11 hD_neg hD_fund hχ11
  set n₂ := (m * D.natAbs - n₁) / 11
  set T := (GrossGenus.primeDiscrsOf hD_fund).filter (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
  have hn₁_Icc := (Finset.mem_filter.mp hn₁).1
  have hn₁_div := (Finset.mem_filter.mp hn₁).2
  have hn₁_pos : 0 < n₁ := by have := (Finset.mem_Icc.mp hn₁_Icc).1; omega
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
  have hmD_pos : 0 < m * D.natAbs := Nat.mul_pos _hm hD_pos
  have hn₁_lt : n₁ < m * D.natAbs := by have := (Finset.mem_Icc.mp hn₁_Icc).2; omega
  have hn₁_sum : n₁ + 11 * n₂ = m * D.natAbs := by
    have h1 : 11 * n₂ = m * D.natAbs - n₁ := Nat.mul_div_cancel' hn₁_div
    omega
  have hn₂_pos : 0 < n₂ := by
    by_contra h0; push Not at h0; have : n₂ = 0 := by omega
    rw [this, mul_zero, add_zero] at hn₁_sum; omega
  let e := clK_equiv_X11Pos hD_neg hD_fund hχ11
  set G2 : Finset (ClassGroup (𝓞 K)) := Finset.univ.filter (fun g ↦ g * g = 1)
  have hG2_card : G2.card = 2 ^ ((GrossGenus.primeDiscrsOf hD_fund).card - 1) :=
    card_clK_two_torsion hD_neg hD_fund
  have hwK_pos : 0 < Nat.card (𝓞 K)ˣ := by
    dsimp only [K]
    have := GrossGenus.card_units_O_D hD_neg hD_fund; split_ifs at this <;> omega
  have hwK_ne : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwK_pos.ne'
  -- Reindex `(x₁, x₂) ∈ X11Pos × X11Pos` as `(A, B) ∈ Cl(K) × Cl(K)` and fiber by `(C₁, C₂) = (B⁻¹ * A, A * B * C_W⁻¹)`!
  -- Then `C₁ * C₂ * C_W = (B⁻¹ * A) * (A * B * C_W⁻¹) * C_W = A²` is ALWAYS a square!
  -- And the fiber over `(C₁, C₂)` with `C₁ * C₂ * C_W = A₀²` is `{(g * A₀, g * B₀) | g ∈ G2}` where `B₀ = A₀ * C₁⁻¹`!
  have hsum_reidx :
      ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
        ((GluingSet11 x₁.1.out.2 x₂.1.out.2 n₁ n₂).ncard : ℂ) =
      ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
        ∑ p ∈ Finset.univ.filter (fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦
            p.2⁻¹ * p.1 = C₁ ∧ p.1 * p.2 * C_W⁻¹ = C₂),
          ((GluingSet11 (e p.1).1.out.2 (e p.2).1.out.2 n₁ n₂).ncard : ℂ) := by
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e]
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_product']
    symm
    simp only [← Prod.mk.injEq]
    exact Finset.sum_fiberwise_of_maps_to
      (f := fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦
        ((GluingSet11 (e p.1).1.out.2 (e p.2).1.out.2 n₁ n₂).ncard : ℂ))
      (g := fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦
        (p.2⁻¹ * p.1, p.1 * p.2 * C_W⁻¹))
      (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  dsimp only
  rw [hsum_reidx, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₁ _ ↦ Finset.sum_congr rfl fun C₂ _ ↦ ?_
  set fib := Finset.univ.filter (fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦
    p.2⁻¹ * p.1 = C₁ ∧ p.1 * p.2 * C_W⁻¹ = C₂)
  by_cases hsq : IsSquare (C₁ * C₂ * C_W)
  · rw [ite_eq_left hsq]
    obtain ⟨A₀, hA₀⟩ := hsq
    set B₀ := A₀ * C₁⁻¹
    -- `fib = G2.image (fun g ↦ (g * A₀, g * B₀))` (injective)!
    have hfib_eq : fib = G2.image (fun g ↦ (g * A₀, g * B₀)) := by
      ext ⟨A, B⟩
      simp only [fib, G2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨A * A₀⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel, mul_one], ?_⟩
        · have hA2 : A * A = A₀ * A₀ := by
            calc A * A = (B⁻¹ * A) * (A * B * C_W⁻¹) * C_W := by
                  rw [mul_assoc (B⁻¹ * A), mul_assoc (A * B), inv_mul_cancel, mul_one,
                    mul_comm A B, ← mul_assoc (B⁻¹ * A), mul_comm B⁻¹ A, mul_assoc A B⁻¹ B, inv_mul_cancel, mul_one]
              _ = C₁ * C₂ * C_W := by rw [h1, h2]
              _ = A₀ * A₀ := hA₀
          calc (A * A₀⁻¹) * (A * A₀⁻¹) = (A * A) * (A₀ * A₀)⁻¹ := by
                rw [mul_inv, mul_mul_mul_comm]
            _ = (A₀ * A₀) * (A₀ * A₀)⁻¹ := by rw [hA2]
            _ = 1 := mul_inv_cancel _
        · dsimp only [B₀]; rw [← h1, mul_inv, inv_inv, mul_assoc A A₀⁻¹, ← mul_assoc A₀⁻¹ A₀,
            inv_mul_cancel, one_mul, mul_comm B A⁻¹, ← mul_assoc A A⁻¹, mul_inv_cancel, one_mul]
      · rintro ⟨g, hg2, rfl, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [B₀, mul_inv, inv_inv]
          rw [mul_mul_mul_comm g⁻¹ (A₀⁻¹ * C₁) g A₀, inv_mul_cancel, one_mul,
            mul_comm A₀⁻¹ C₁, mul_assoc, inv_mul_cancel, mul_one]
        · calc g * A₀ * (g * B₀) * C_W⁻¹
              = (g * g) * (A₀ * A₀) * C₁⁻¹ * C_W⁻¹ := by
                simp only [B₀]; rw [mul_mul_mul_comm g A₀ g (A₀ * C₁⁻¹), ← mul_assoc A₀ A₀, ← mul_assoc]
            _ = 1 * (C₁ * C₂ * C_W) * C₁⁻¹ * C_W⁻¹ := by rw [hg2, ← hA₀]
            _ = C₂ := by
                rw [one_mul, mul_right_comm (C₁ * C₂) C_W C₁⁻¹,
                  mul_assoc, mul_inv_cancel, mul_one, mul_comm C₁ C₂, mul_assoc, mul_inv_cancel, mul_one]
    rw [hfib_eq, Finset.sum_image (fun g₁ _ g₂ _ h ↦ mul_right_cancel (Prod.mk.inj h).2)]
    -- Now prove the key fiber-counting identity:
    -- `∑ g ∈ G2, (GluingSet11 (e (g * A₀)) (e (g * B₀)) n₁ n₂).ncard = 2^(|T| - |S|) * |G2| * w_K² * idealClassCount C₁ n₁ * idealClassCount C₂ n₂`!
    -- Wait: define `Uset g` = pairs `(u₁, u₂)` of intertwiners at `(e (g * A₀), e (g * B₀))`,
    -- and `All = Σ g : ↥G2, ↥(Uset g)`!
    let Uset (g : ClassGroup (𝓞 K)) : Set (B11 × B11) :=
      { p | p.1 ∈ bimod11 (e (g * A₀)).1.out.1 (e (g * B₀)).1.out.1 ∧
            p.2 ∈ bimod11 (e (g * A₀)).1.out.1 (e (g * B₀)).1.out.1 ∧
            (e (g * A₀)).1.out.2.1 ⟨0, 1⟩ * p.1 = p.1 * (e (g * B₀)).1.out.2.1 ⟨0, 1⟩ ∧
            (e (g * A₀)).1.out.2.1 ⟨0, 1⟩ * (p.2 * j11) = -(p.2 * j11) * (e (g * B₀)).1.out.2.1 ⟨0, 1⟩ ∧
            nrd p.1 = nrdScale11 (e (g * A₀)).1.out.1 (e (g * B₀)).1.out.1 * (n₁ : ℚ) ∧
            nrd p.2 = nrdScale11 (e (g * A₀)).1.out.1 (e (g * B₀)).1.out.1 * (n₂ : ℚ) }
    have hUset_fin : ∀ g, (Uset g).Finite := fun g ↦
      ((bimod11_shell_finite _ _ n₁).prod (bimod11_shell_finite _ _ n₂)).subset fun p hp ↦
        ⟨⟨hp.1, hp.2.2.2.2.1⟩, ⟨hp.2.1, hp.2.2.2.2.2⟩⟩
    have hUset_card : ∀ g ∈ G2, (Uset g).ncard =
        (Nat.card (𝓞 K)ˣ) ^ 2 * GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂ := by
      intro g hg
      have hg2 : g * g = 1 := (Finset.mem_filter.mp hg).2
      -- `Uset g` is the product of the `u₁`-intertwiner set and the `u₂`-intertwiner set!
      set x₁ := (e (g * A₀)).1
      set x₂ := (e (g * B₀)).1
      have hU_prod : Uset g =
          {u₁ ∈ (bimod11 x₁.out.1 x₂.out.1 : Set B11) |
            x₁.out.2.1 ⟨0, 1⟩ * u₁ = u₁ * x₂.out.2.1 ⟨0, 1⟩ ∧
            nrd u₁ = nrdScale11 x₁.out.1 x₂.out.1 * (n₁ : ℚ)} ×ˢ
          {u₂ ∈ (bimod11 x₁.out.1 x₂.out.1 : Set B11) |
            x₁.out.2.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ ∧
            nrd u₂ = nrdScale11 x₁.out.1 x₂.out.1 * (n₂ : ℚ)} := by
        ext ⟨u₁, u₂⟩; simp only [Uset, Set.mem_ofPred_eq, Set.mem_prod]; tauto
      rw [hU_prod, Set.ncard_prod]
      -- First factor: `card_intertwining_11_eq` with `C = C₁⁻¹`:
      have hC1 : clKAct11 hD_neg hD_fund C₁⁻¹ (⟦⟨x₁.out.1, x₁.out.2⟩⟧ : X11 D) = ⟦⟨x₂.out.1, x₂.out.2⟩⟧ := by
        rw [show (⟨x₁.out.1, x₁.out.2⟩ : Σ b, Emb11 D b) = x₁.out from rfl,
          show (⟨x₂.out.1, x₂.out.2⟩ : Σ b, Emb11 D b) = x₂.out from rfl,
          Quotient.out_eq, Quotient.out_eq]
        change clKAct11 hD_neg hD_fund C₁⁻¹ (clKAct11 hD_neg hD_fund (g * A₀) (baseX11 hD_neg hD_fund hχ11)) =
          clKAct11 hD_neg hD_fund (g * B₀) (baseX11 hD_neg hD_fund hχ11)
        rw [← clKAct11_mul]; congr 1; simp only [B₀, mul_assoc]
      have hcard1 := card_intertwining_11_eq hD_neg hD_fund C₁⁻¹ hC1 hn₁_pos
      rw [inv_inv] at hcard1
      -- Second factor: `u₂ * j11` anti-intertwines `(x₁, x₂)` ↔ `u₂` intertwines `(x₁, tau11 (conjX11 x₂))`!
      let φ₂W : Emb11 D x₂.out.1 :=
        ⟨j11Conj.toAlgHom.comp (x₂.out.2.1.comp (conjK D)), by
          have hconj_ω : conjK D (omegaD D) = ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) - omegaD D := by
            ext <;> simp [conjK, omegaD]; ring
          change j11Conj (x₂.out.2.1 (conjK D (omegaD D))) ∈ O11 x₂.out.1
          rw [hconj_ω, map_sub]
          have hD_map : x₂.out.2.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (D : B11) := by
            change x₂.out.2.1 (algebraMap ℚ _ (D : ℚ)) = (D : B11)
            rw [AlgHom.commutes]; ext <;> simp
          rw [hD_map]
          have hsub : (D : B11) - x₂.out.2.1 (omegaD D) ∈ O11 x₂.out.1 :=
            (O11 x₂.out.1).sub_mem (intCast_mem (O11 x₂.out.1) D) x₂.out.2.2
          have hj11 : ∀ (b : Bool) {y : B11}, y ∈ O11 b → j11Conj y ∈ O11 b := fun b y hy ↦ by
            cases b
            · exact j11Conj_O1 hy
            · exact j11Conj_O2 hy
          exact hj11 x₂.out.1 hsub⟩
      have hset2 : {u₂ ∈ (bimod11 x₁.out.1 x₂.out.1 : Set B11) |
            x₁.out.2.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ ∧
            nrd u₂ = nrdScale11 x₁.out.1 x₂.out.1 * (n₂ : ℚ)} =
          {u₂ ∈ (bimod11 x₁.out.1 x₂.out.1 : Set B11) |
            x₁.out.2.1 ⟨0, 1⟩ * u₂ = u₂ * φ₂W.1 ⟨0, 1⟩ ∧
            nrd u₂ = nrdScale11 x₁.out.1 x₂.out.1 * (n₂ : ℚ)} := by
        ext u₂; simp only [Set.mem_ofPred_eq]
        have hφW_δ : φ₂W.1 ⟨0, 1⟩ = j11Conj (-x₂.out.2.1 ⟨0, 1⟩) := by
          show j11Conj (x₂.out.2.1 ⟨0, -1⟩) = j11Conj (-x₂.out.2.1 ⟨0, 1⟩)
          have hneg : (⟨0, -1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = -⟨0, 1⟩ := by ext <;> simp
          rw [hneg, map_neg]
        have hj_conj : ∀ y : B11, j11Conj y * j11 = j11 * y := fun y ↦ by
          change ((-1 / 11 : ℚ) • (j11 * y * j11)) * j11 = j11 * y
          rw [Algebra.smul_mul_assoc, mul_assoc (j11 * y), j11_sq]
          have h1 : (j11 * y) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * y) := by ext <;> simp <;> ring
          rw [h1, smul_smul]; norm_num
        have hiff : x₁.out.2.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ ↔
            x₁.out.2.1 ⟨0, 1⟩ * u₂ = u₂ * φ₂W.1 ⟨0, 1⟩ := by
          rw [hφW_δ]
          constructor
          · intro h
            have h1 := congrArg (· * invB11 j11) h
            rw [← mul_assoc (x₁.out.2.1 ⟨0, 1⟩), mul_assoc (x₁.out.2.1 ⟨0, 1⟩ * u₂),
              mul_invB11 j11_ne_zero, mul_one] at h1
            rw [h1]
            have h2 : -(u₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ * invB11 j11 =
                u₂ * (j11 * (-x₂.out.2.1 ⟨0, 1⟩) * invB11 j11) := by simp only [neg_mul, mul_neg, mul_assoc]
            rw [h2]; congr 1
            have h3 := congrArg (· * invB11 j11) (hj_conj (-x₂.out.2.1 ⟨0, 1⟩))
            rw [mul_assoc, mul_invB11 j11_ne_zero, mul_one] at h3
            exact h3.symm
          · intro h
            calc x₁.out.2.1 ⟨0, 1⟩ * (u₂ * j11) = (x₁.out.2.1 ⟨0, 1⟩ * u₂) * j11 := (mul_assoc _ _ _).symm
              _ = u₂ * (j11Conj (-x₂.out.2.1 ⟨0, 1⟩) * j11) := by rw [h, mul_assoc]
              _ = -(u₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ := by rw [hj_conj]; simp only [mul_neg, neg_mul, mul_assoc]
        tauto
      have hC2 : clKAct11 hD_neg hD_fund C₂⁻¹ (⟦⟨x₁.out.1, x₁.out.2⟩⟧ : X11 D) = ⟦⟨x₂.out.1, φ₂W⟩⟧ := by
        have hmk : (⟦⟨x₂.out.1, φ₂W⟩⟧ : X11 D) = tau11 D (conjX11 D x₂) := by
          conv_rhs => rw [← Quotient.out_eq x₂]
          rfl
        rw [hmk, show (⟨x₁.out.1, x₁.out.2⟩ : Σ b, Emb11 D b) = x₁.out from rfl, Quotient.out_eq]
        change clKAct11 hD_neg hD_fund C₂⁻¹ (clKAct11 hD_neg hD_fund (g * A₀) (baseX11 hD_neg hD_fund hχ11)) =
          tau11 D (conjX11 D (clKAct11 hD_neg hD_fund (g * B₀) (baseX11 hD_neg hD_fund hχ11)))
        rw [← clKAct11_mul, conjX11_clKAct11, clKAct11_tau11, ← clKAct11_CW11, ← clKAct11_mul]
        congr 1
        have hg_inv : g⁻¹ = g := (eq_inv_of_mul_eq_one_right hg2).symm
        calc g * A₀ * C₂⁻¹ = (C₁ * C₂ * C_W)⁻¹ * C₁ * C_W * g * A₀ := by
              rw [mul_inv, mul_inv, mul_assoc (C₁⁻¹ * C₂⁻¹) C_W⁻¹ C₁, mul_comm C_W⁻¹ C₁,
                ← mul_assoc (C₁⁻¹ * C₂⁻¹) C₁, mul_comm C₁⁻¹ C₂⁻¹, mul_assoc C₂⁻¹ C₁⁻¹ C₁,
                inv_mul_cancel, mul_one, mul_assoc C₂⁻¹ C_W⁻¹ C_W, inv_mul_cancel, mul_one,
                mul_comm C₂⁻¹ g, mul_assoc g C₂⁻¹ A₀, mul_comm C₂⁻¹ A₀, mul_assoc]
          _ = (A₀ * A₀)⁻¹ * C₁ * C_W * g * A₀ := by rw [hA₀]
          _ = C_W * (g * B₀)⁻¹ := by
              rw [mul_inv, mul_inv, hg_inv]
              simp only [B₀, mul_inv, inv_inv]
              rw [mul_comm A₀⁻¹ C₁, mul_assoc A₀⁻¹ A₀⁻¹ C₁, mul_right_comm (A₀⁻¹ * (A₀⁻¹ * C₁)) C_W g,
                mul_right_comm _ C_W A₀, mul_right_comm _ g A₀, mul_assoc A₀⁻¹ (A₀⁻¹ * C₁) A₀,
                mul_comm (A₀⁻¹ * C₁) A₀, ← mul_assoc A₀⁻¹ A₀, inv_mul_cancel, one_mul,
                mul_comm (A₀⁻¹ * C₁) g, mul_assoc g, mul_comm (A₀⁻¹ * C₁) C_W,
                mul_left_comm g C_W, mul_comm A₀⁻¹ C₁]
      have hcard2 := card_intertwining_11_eq hD_neg hD_fund C₂⁻¹ hC2 hn₂_pos
      rw [inv_inv] at hcard2
      rw [hcard1, hset2, hcard2]; ring
    -- Define `All = Σ g : ↥G2, ↥(Uset g)`!
    let : ∀ g : ↥G2, Fintype ↥(Uset g.1) := fun g ↦ (hUset_fin g.1).fintype
    let All := Σ g : ↥G2, ↥(Uset g.1)
    set S_all := GrossGenus.primeDiscrsOf hD_fund
    set S_notT := S_all \ T
    -- Define `sig : All → (↥S_notT → Bool)`:
    let sig (a : All) (P : ↥S_notT) : Bool :=
      decide (∃ z ∈ bimod11 (e (a.1.1 * A₀)).1.out.1 (e (a.1.1 * B₀)).1.out.1,
        (e (a.1.1 * A₀)).1.out.2.1 ⟨0, 1⟩ * (a.2.1.1 + a.2.1.2 * j11) = P.1 • z)
    -- Show `a` glues globally (belongs to `GluingSet11`) iff `sig a = fun _ ↦ true`!
    have hglue_iff_sig : ∀ a : All,
        a.2.1 ∈ GluingSet11 (e (a.1.1 * A₀)).1.out.2 (e (a.1.1 * B₀)).1.out.2 n₁ n₂ ↔
          sig a = fun _ ↦ true := by
      intro ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
      let φ₁ := (e (g * A₀)).1.out.2
      let φ₂ := (e (g * B₀)).1.out.2
      let i₁ := (e (g * A₀)).1.out.1
      let i₂ := (e (g * B₀)).1.out.1
      have hu₂j : u₂ * j11 ∈ bimod11 i₁ i₂ := bimod11_mul_O11 i₁ i₂ hu₂ (j11_mem_O11 i₂)
      have hδ₁_O11 : φ₁.1 ⟨0, 1⟩ ∈ O11 i₁ := by
        have h2ω : (2 : ℤ) • φ₁.1 (omegaD D) - (D : B11) = φ₁.1 ⟨0, 1⟩ := by
          have := congrArg φ₁.1 (two_smul_omegaD_sub_D (D := D))
          rw [map_sub, map_smul] at this
          have hD_map : φ₁.1 ((D : ℚ) : K) = (D : B11) := by
            change φ₁.1 (algebraMap ℚ K (D : ℚ)) = (D : B11); rw [AlgHom.commutes]; ext <;> simp
          rw [hD_map] at this; exact_mod_cast this
        rw [← h2ω]; exact (O11 i₁).sub_mem ((O11 i₁).zsmul_mem φ₁.2 2) (intCast_mem (O11 i₁) D)
      have hmem_prod : φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) ∈ bimod11 i₁ i₂ :=
        O11_mul_bimod11 i₁ i₂ hδ₁_O11 ((bimod11 i₁ i₂).add_mem hu₁ hu₂j)
      have hD_iff : (∃ b ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * b = u₁ + u₂ * j11) ↔
          (∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = D • z) := by
        have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_neg.ne
        constructor
        · rintro ⟨b, hb, hbeq⟩
          refine ⟨b, hb, ?_⟩
          rw [← hbeq, ← mul_assoc, phi_delta_sq φ₁.1]
          rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp
        · rintro ⟨z, hz, hzeq⟩
          refine ⟨z, hz, ?_⟩
          have h1 := congrArg (φ₁.1 ⟨0, 1⟩ * ·) hzeq
          rw [← mul_assoc, phi_delta_sq φ₁.1, Algebra.mul_smul_comm] at h1
          have h2 : ((D : ℚ) : B11) * (u₁ + u₂ * j11) = D • (u₁ + u₂ * j11) := by
            rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp <;> ring
          rw [h2] at h1
          have h3 := congrArg ((D : ℚ)⁻¹ • ·) h1
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul,
            inv_mul_cancel₀ hD_ne, one_smul, one_smul] at h3
          exact h3.symm
      rw [GluingSet11, Set.mem_ofPred_eq]
      have hiff_all : (u₁ ∈ bimod11 i₁ i₂ ∧ u₂ ∈ bimod11 i₁ i₂ ∧
            φ₁.1 ⟨0, 1⟩ * u₁ = u₁ * φ₂.1 ⟨0, 1⟩ ∧
            φ₁.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * φ₂.1 ⟨0, 1⟩ ∧
            nrd u₁ = nrdScale11 i₁ i₂ * (n₁ : ℚ) ∧
            nrd u₂ = nrdScale11 i₁ i₂ * (n₂ : ℚ) ∧
            ∃ b ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * b = u₁ + u₂ * j11) ↔
          ∀ P ∈ S_all, ∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P • z := by
        rw [hD_iff, bimod11_div_D_iff_forall_primeDiscr hD_fund hmem_prod]
        exact ⟨fun h ↦ h.2.2.2.2.2.2, fun h ↦ ⟨hu₁, hu₂, hc₁, hc₂, hn₁', hn₂', h⟩⟩
      rw [hiff_all]
      constructor
      · intro h; ext ⟨P, hP_sdiff⟩
        simp only [sig, decide_eq_true_eq]
        exact h P (Finset.mem_sdiff.mp hP_sdiff).1
      · intro h P hP
        by_cases hPT : P ∈ T
        · have hp_dvd : GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁ := (Finset.mem_filter.mp hPT).2
          by_cases hp2 : GrossTraceLocal.primeOfPrimeDiscr P = 2
          · exact even_gluing_p_dvd_n1_11 hD_neg hD_fund hP hp2 hu₁ hu₂ hc₁ hc₂ hn₁' hn₂' hn₁_sum (hp2 ▸ hp_dvd)
          · -- Odd `P ∈ T`: `p ∣ n₁` AND `p ∣ n₂`!
            obtain ⟨hp_prime, _, _, hp_dvd_D, _, hp_ne11⟩ := primeDiscrsOf_props 11 hD_neg hD_fund hχ11 hP
            have hp_dvd_n2 : GrossTraceLocal.primeOfPrimeDiscr P ∣ n₂ := by
              have h1 : GrossTraceLocal.primeOfPrimeDiscr P ∣ m * D.natAbs := dvd_mul_of_dvd_right hp_dvd_D m
              rw [← hn₁_sum] at h1
              have h2 : GrossTraceLocal.primeOfPrimeDiscr P ∣ 11 * n₂ := (Nat.dvd_add_right hp_dvd).mp h1
              exact (hp_prime.dvd_mul.mp h2).resolve_left (fun h11 ↦
                hp_ne11 (((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h11).resolve_left hp_prime.ne_one))
            obtain ⟨z₁, hz₁, heq₁⟩ := odd_gluing_p_dvd_n1_11 hD_neg hD_fund hP hp2 hu₁ hc₁ hn₁' hp_dvd
            -- For `u₂ * j11`: `φ₁ ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * φ₂ ⟨0, 1⟩` = `(u₂ * j11) * (φ₂ ∘ conjK) ⟨0, 1⟩`!
            let φ₂c : Emb11 D i₂ := ⟨φ₂.1.comp (conjK D), by
              have hconj_ω : conjK D (omegaD D) = ((D : ℚ) : K) - omegaD D := by
                change (⟨(D : ℚ) / 2, -(1 / 2)⟩ : K) = ⟨(D : ℚ), 0⟩ - ⟨(D : ℚ) / 2, 1 / 2⟩
                apply QuadraticAlgebra.ext <;> simp; ring
              change φ₂.1 (conjK D (omegaD D)) ∈ O11 i₂
              rw [hconj_ω, map_sub]
              have hD_map : φ₂.1 ((D : ℚ) : K) = (D : B11) := by
                change φ₂.1 (algebraMap ℚ K (D : ℚ)) = (D : B11); rw [AlgHom.commutes]; ext <;> simp
              rw [hD_map]; exact (O11 i₂).sub_mem (intCast_mem (O11 i₂) D) φ₂.2⟩
            have hc₂' : φ₁.1 ⟨0, 1⟩ * (u₂ * j11) = (u₂ * j11) * φ₂c.1 ⟨0, 1⟩ := by
              have hneg : φ₂c.1 ⟨0, 1⟩ = -φ₂.1 ⟨0, 1⟩ := by
                change φ₂.1 ⟨0, -1⟩ = -φ₂.1 ⟨0, 1⟩
                rw [show (⟨0, -1⟩ : K) = -⟨0, 1⟩ by ext <;> simp, map_neg]
              rw [hneg, mul_neg, ← neg_mul]; exact hc₂
            have hn₂j : nrd (u₂ * j11) = nrdScale11 i₁ i₂ * ((11 * n₂ : ℕ) : ℚ) := by
              rw [nrd_mul_B11, hn₂', nrd_j11]; push_cast; ring
            obtain ⟨z₂, hz₂, heq₂⟩ := odd_gluing_p_dvd_n1_11 hD_neg hD_fund hP hp2 hu₂j hc₂' hn₂j
              (dvd_mul_of_dvd_right hp_dvd_n2 11)
            refine ⟨z₁ + z₂, (bimod11 i₁ i₂).add_mem hz₁ hz₂, ?_⟩
            rw [mul_add, heq₁, heq₂, smul_add]
        · have hP_sdiff : P ∈ S_notT := Finset.mem_sdiff.mpr ⟨hP, hPT⟩
          have h1 := congrFun h ⟨P, hP_sdiff⟩
          simpa only [sig, decide_eq_true_eq] using h1
    -- Relate `∑ g ∈ G2, (GluingSet11 ...).ncard` to `(Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card`!
    have hsum_eq_filter :
        ∑ g ∈ G2, (GluingSet11 (e (g * A₀)).1.out.2 (e (g * B₀)).1.out.2 n₁ n₂).ncard =
          (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have h1 : ∀ g : ↥G2,
          (GluingSet11 (e (g.1 * A₀)).1.out.2 (e (g.1 * B₀)).1.out.2 n₁ n₂).ncard =
            (Finset.univ.filter (fun u : ↥(Uset g.1) ↦ sig ⟨g, u⟩ = fun _ ↦ true)).card := by
        intro g
        have hsub : GluingSet11 (e (g.1 * A₀)).1.out.2 (e (g.1 * B₀)).1.out.2 n₁ n₂ ⊆ Uset g.1 :=
          fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
        have hfin : (GluingSet11 (e (g.1 * A₀)).1.out.2 (e (g.1 * B₀)).1.out.2 n₁ n₂).Finite :=
          (hUset_fin g.1).subset hsub
        rw [Set.ncard_eq_toFinset_card _ hfin]
        refine Finset.card_bij (fun p hp ↦ ⟨p, hsub (hfin.mem_toFinset.mp hp)⟩) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hglue_iff_sig ⟨g, ⟨p, hsub (hfin.mem_toFinset.mp hp)⟩⟩).mp
            (hfin.mem_toFinset.mp hp)⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro u hu
          have hmem := (hglue_iff_sig ⟨g, u⟩).mpr (Finset.mem_filter.mp hu).2
          exact ⟨u.1, hfin.mem_toFinset.mpr hmem, Subtype.ext rfl⟩
      rw [← Finset.sum_coe_sort G2]
      simp_rw [h1]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun a _ ↦ a) ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_sigma] at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha.2).2⟩
      · intro _ _ _ _ h; exact h
      · intro a ha
        exact ⟨a, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩⟩, rfl⟩
    -- Sign-flip bijection `T_{P₀}` for every `P₀ ∈ S_notT`!
    have hflip_le : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card ≤
          (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
      intro ⟨P₀, hP₀_sdiff⟩ σ
      have hP₀ : P₀ ∈ S_all := (Finset.mem_sdiff.mp hP₀_sdiff).1
      have hP₀_notT : P₀ ∉ T := (Finset.mem_sdiff.mp hP₀_sdiff).2
      set p₀ := GrossTraceLocal.primeOfPrimeDiscr P₀
      obtain ⟨hp₀_prime, _, hP₀_dvd_D, hp₀_dvd_D, _, hp₀_ne11⟩ := primeDiscrsOf_props 11 hD_neg hD_fund hχ11 hP₀
      have hp₀_ndvd : ¬ p₀ ∣ n₁ := fun h ↦ hP₀_notT (Finset.mem_filter.mpr ⟨hP₀, h⟩)
      obtain ⟨𝔭₀, _, h𝔭₀_prime, h𝔭₀_norm, h𝔭₀_sq, h𝔭₀_conj, _, _⟩ := ramifiedPrimeOfDvd hD_neg hD_fund hP₀
      let g₀ : ClassGroup (𝓞 K) := ClassGroup.mk0 𝔭₀
      have hg₀_sq : g₀ * g₀ = 1 := by
        rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(p₀ : 𝓞 K), h𝔭₀_sq⟩
      -- Choose `h_of x` representing `𝔭₀` at every `x : X11 D`!
      have hh_ex : ∀ x : X11 D,
          let x' := clKAct11 hD_neg hD_fund g₀ x
          ∃ (h : B11), h ≠ 0 ∧
            idealProd11 x.out.2.1 (R11 x.out.1) 𝔭₀.1 = (R11 x'.out.1).map (AddMonoidHom.mulRight h) ∧
            (∀ z, x'.out.2.1 z = h * x.out.2.1 z * invB11 h) ∧
            nrd h * (if x'.out.1 then (2 : ℚ) else 1) = (p₀ : ℚ) * (if x.out.1 then (2 : ℚ) else 1) :=
        fun x ↦ by
          obtain ⟨h, hh, hL, hconj, hnrd⟩ := idealAct_rep_of_X11 hD_neg hD_fund 𝔭₀ x
          exact ⟨h, hh, hL, hconj, by rwa [h𝔭₀_norm] at hnrd⟩
      choose h_of hh_ne hh_L hh_conj hh_nrd using hh_ex
      -- `T_map : All → All` sends `(g, (u₁, u₂))` to `(g₀ * g, (u₁', u₂'))`:
      have hT_mem : ∀ a : All,
          let g' : ↥G2 := ⟨g₀ * a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hg2 : a.1.1 * a.1.1 = 1 := (Finset.mem_filter.mp a.1.2).2
            calc (g₀ * a.1.1) * (g₀ * a.1.1) = (g₀ * g₀) * (a.1.1 * a.1.1) := mul_mul_mul_comm _ _ _ _
              _ = 1 := by rw [hg₀_sq, hg2, mul_one]⟩⟩
          let x₁ := (e (a.1.1 * A₀)).1
          let x₂ := (e (a.1.1 * B₀)).1
          let x₁' := (e (g'.1 * A₀)).1
          let x₂' := (e (g'.1 * B₀)).1
          let h₁ := h_of x₁
          let h₂ := h_of x₂
          let u₁' := sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * ((sBimod11 x₁.out.1 x₂.out.1)⁻¹ • a.2.1.1) * invB11 h₂)
          let u₂' := sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * ((sBimod11 x₁.out.1 x₂.out.1)⁻¹ • a.2.1.2) * invB11 (j11Conj h₂))
          (u₁', u₂') ∈ Uset g'.1 := by
        intro ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
        dsimp only
        set x₁ := (e (g * A₀)).1; set x₂ := (e (g * B₀)).1
        set x₁' := (e (g₀ * g * A₀)).1; set x₂' := (e (g₀ * g * B₀)).1
        have hx₁' : clKAct11 hD_neg hD_fund g₀ x₁ = x₁' := by
          change clKAct11 hD_neg hD_fund g₀ (clKAct11 hD_neg hD_fund (g * A₀) (baseX11 hD_neg hD_fund hχ11)) =
            clKAct11 hD_neg hD_fund (g₀ * g * A₀) (baseX11 hD_neg hD_fund hχ11)
          rw [← clKAct11_mul]; congr 1; rw [mul_comm (g * A₀) g₀, mul_assoc]
        have hx₂' : clKAct11 hD_neg hD_fund g₀ x₂ = x₂' := by
          change clKAct11 hD_neg hD_fund g₀ (clKAct11 hD_neg hD_fund (g * B₀) (baseX11 hD_neg hD_fund hχ11)) =
            clKAct11 hD_neg hD_fund (g₀ * g * B₀) (baseX11 hD_neg hD_fund hχ11)
          rw [← clKAct11_mul]; congr 1; rw [mul_comm (g * B₀) g₀, mul_assoc]
        set h₁ := h_of x₁; set h₂ := h_of x₂
        have hh₁_ne : h₁ ≠ 0 := hh_ne x₁; have hh₂_ne : h₂ ≠ 0 := hh_ne x₂
        have hh₁_L : idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1 = (R11 x₁'.out.1).map (AddMonoidHom.mulRight h₁) :=
          hx₁' ▸ hh_L x₁
        have hh₂_L : idealProd11 x₂.out.2.1 (R11 x₂.out.1) 𝔭₀.1 = (R11 x₂'.out.1).map (AddMonoidHom.mulRight h₂) :=
          hx₂' ▸ hh_L x₂
        have hh₁_c : ∀ z, x₁'.out.2.1 z = h₁ * x₁.out.2.1 z * invB11 h₁ := hx₁' ▸ hh_conj x₁
        have hh₂_c : ∀ z, x₂'.out.2.1 z = h₂ * x₂.out.2.1 z * invB11 h₂ := hx₂' ▸ hh_conj x₂
        have hh₁_n : nrd h₁ * (if x₁'.out.1 then (2 : ℚ) else 1) = (p₀ : ℚ) * (if x₁.out.1 then (2 : ℚ) else 1) :=
          hx₁' ▸ hh_nrd x₁
        have hh₂_n : nrd h₂ * (if x₂'.out.1 then (2 : ℚ) else 1) = (p₀ : ℚ) * (if x₂.out.1 then (2 : ℚ) else 1) :=
          hx₂' ▸ hh_nrd x₂
        set v₁ := (sBimod11 x₁.out.1 x₂.out.1)⁻¹ • u₁
        set v₂ := (sBimod11 x₁.out.1 x₂.out.1)⁻¹ • u₂
        have hv₁_R : ∀ r ∈ R11 x₁.out.1, r * v₁ ∈ R11 x₂.out.1 :=
          (mem_bimod11_iff_R11_mul _ _ v₁).mp (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul])
        have hv₂_R : ∀ r ∈ R11 x₁.out.1, r * v₂ ∈ R11 x₂.out.1 :=
          (mem_bimod11_iff_R11_mul _ _ v₂).mp (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul])
        -- `v₁` intertwines `x₁` and `x₂` on all of `K`:
        have hv₁_comm : ∀ z : K, x₁.out.2.1 z * v₁ = v₁ * x₂.out.2.1 z := fun z ↦ by
          have hδ : x₁.out.2.1 ⟨0, 1⟩ * v₁ = v₁ * x₂.out.2.1 ⟨0, 1⟩ := by
            simp only [v₁, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hc₁]
          have hz : z = (⟨z.re, 0⟩ : K) + z.im • (⟨0, 1⟩ : K) := by ext <;> simp
          have hre₁ : x₁.out.2.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
            change x₁.out.2.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes _ z.re
          have hre₂ : x₂.out.2.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
            change x₂.out.2.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes _ z.re
          have hre_comm : algebraMap ℚ B11 z.re * v₁ = v₁ * algebraMap ℚ B11 z.re := Algebra.commutes z.re v₁
          rw [hz, map_add, map_smul, map_add, map_smul, hre₁, hre₂,
            add_mul, mul_add, hre_comm, Algebra.smul_mul_assoc z.im, hδ, Algebra.mul_smul_comm z.im]
        -- `u₁' ∈ bimod11 x₁'.out.1 x₂'.out.1`:
        have hu₁'_bi : sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * v₁ * invB11 h₂) ∈ bimod11 x₁'.out.1 x₂'.out.1 := by
          rw [mem_bimod11_iff_R11_mul]
          intro r hr
          have hrh₁ : r * h₁ ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1 := hh₁_L ▸ ⟨r, hr, rfl⟩
          have hrh₁v : (r * h₁) * v₁ ∈ idealProd11 x₂.out.2.1 (R11 x₂.out.1) 𝔭₀.1 := by
            have hind : ∀ y ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1,
                y * v₁ ∈ idealProd11 x₂.out.2.1 (R11 x₂.out.1) 𝔭₀.1 := by
              intro y hy
              induction hy using AddSubgroup.closure_induction with
              | mem _ hx =>
                obtain ⟨a, ha, α, hα, rfl⟩ := hx
                rw [mul_assoc, hv₁_comm (α : K), ← mul_assoc]
                exact AddSubgroup.subset_closure ⟨a * v₁, hv₁_R a ha, α, hα, rfl⟩
              | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
              | add x y _ _ ihx ihy => rw [add_mul]; exact AddSubgroup.add_mem _ ihx ihy
              | neg x _ ihx => rw [neg_mul]; exact AddSubgroup.neg_mem _ ihx
            exact hind (r * h₁) hrh₁
          rw [hh₂_L] at hrh₁v
          obtain ⟨s, hs, hsh₂⟩ := hrh₁v
          have heq : r * (h₁ * v₁ * invB11 h₂) = s := by
            have : (r * h₁) * v₁ = s * h₂ := hsh₂.symm
            calc r * (h₁ * v₁ * invB11 h₂) = ((r * h₁) * v₁) * invB11 h₂ := by simp only [mul_assoc]
              _ = (s * h₂) * invB11 h₂ := by rw [this]
              _ = s := by rw [mul_assoc, mul_invB11 hh₂_ne, mul_one]
          rwa [heq]
        -- Helper: `j11Conj h₂ * j11 = j11 * h₂` and `invB11 (j11Conj h₂) * j11 = j11 * invB11 h₂`!
        have hj_h₂ : j11Conj h₂ * j11 = j11 * h₂ := by
          change ((-1 / 11 : ℚ) • (j11 * h₂ * j11)) * j11 = j11 * h₂
          rw [Algebra.smul_mul_assoc, mul_assoc (j11 * h₂), j11_sq]
          have h1 : (j11 * h₂) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * h₂) := by ext <;> simp <;> ring
          rw [h1, smul_smul]; norm_num
        have hch₂_ne : j11Conj h₂ ≠ 0 := fun h0 ↦ hh₂_ne (by
          have := congrArg j11Conj h0; rwa [j11Conj_invol, map_zero] at this)
        have hinv_ch₂ : invB11 (j11Conj h₂) = j11Conj (invB11 h₂) := by
          have hmul : j11Conj h₂ * j11Conj (invB11 h₂) = 1 := by
            rw [← map_mul, mul_invB11 hh₂_ne, map_one]
          have := congrArg (invB11 (j11Conj h₂) * ·) hmul
          rw [← mul_assoc, invB11_mul hch₂_ne, one_mul, mul_one] at this
          exact this.symm
        have hinv_ch₂_j : invB11 (j11Conj h₂) * j11 = j11 * invB11 h₂ := by
          rw [hinv_ch₂]
          change ((-1 / 11 : ℚ) • (j11 * invB11 h₂ * j11)) * j11 = j11 * invB11 h₂
          rw [Algebra.smul_mul_assoc, mul_assoc (j11 * invB11 h₂), j11_sq]
          have h1 : (j11 * invB11 h₂) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * invB11 h₂) := by ext <;> simp <;> ring
          rw [h1, smul_smul]; norm_num
        -- `v₂ * j11` anti-intertwines `x₁` and `x₂`, i.e., `x₁ z * (v₂ * j11) = (v₂ * j11) * x₂ (conjK z)`!
        have hv₂j_comm : ∀ z : K, x₁.out.2.1 z * (v₂ * j11) = (v₂ * j11) * x₂.out.2.1 (conjK D z) := fun z ↦ by
          have hδ : x₁.out.2.1 ⟨0, 1⟩ * (v₂ * j11) = -(v₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ := by
            simp only [v₂, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, smul_neg, hc₂]
          have hz : z = (⟨z.re, 0⟩ : K) + z.im • (⟨0, 1⟩ : K) := by ext <;> simp
          have hzc : conjK D z = (⟨z.re, 0⟩ : K) - z.im • (⟨0, 1⟩ : K) := by ext <;> simp [conjK]
          have hre₁ : x₁.out.2.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
            change x₁.out.2.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes _ z.re
          have hre₂ : x₂.out.2.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
            change x₂.out.2.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes _ z.re
          have hre_comm : algebraMap ℚ B11 z.re * (v₂ * j11) = (v₂ * j11) * algebraMap ℚ B11 z.re :=
            Algebra.commutes z.re (v₂ * j11)
          conv_lhs => rw [hz]
          conv_rhs => rw [hzc]
          rw [map_add, map_sub, map_smul, map_smul, hre₁, hre₂,
            add_mul, mul_sub, hre_comm, Algebra.smul_mul_assoc z.im, hδ, Algebra.mul_smul_comm z.im]
          simp only [neg_mul, sub_eq_add_neg, smul_neg]
        -- `u₂' ∈ bimod11 x₁'.out.1 x₂'.out.1`:
        have hu₂'_bi : sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * v₂ * invB11 (j11Conj h₂)) ∈ bimod11 x₁'.out.1 x₂'.out.1 := by
          rw [mem_bimod11_iff_R11_mul]
          intro r hr
          have hrh₁ : r * h₁ ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1 := hh₁_L ▸ ⟨r, hr, rfl⟩
          -- `j11Conj (R11 i) = R11 i` and `conjIdeal 𝔭₀ = 𝔭₀`!
          have hrh₁v : (r * h₁) * v₂ ∈ (R11 x₂'.out.1).map (AddMonoidHom.mulRight (j11Conj h₂)) := by
            -- Apply `j11Conj` to `hh₂_L`: `((r * h₁) * v₂) * j11 = (r * h₁) * (v₂ * j11) ∈ idealProd11 x₂ (R11 x₂) 𝔭₀ = (R11 x₂') * h₂`!
            -- Wait: `r * h₁ * v₂ * j11 ∈ (R11 x₂') * h₂` ⇒ `r * h₁ * v₂ ∈ (R11 x₂') * (h₂ * invB11 j11)`?
            -- NO! `j11` is on the RIGHT, not conjugated!
            -- Instead: `x₁ z * v₂ = v₂ * j11Conj (x₂ (conjK z))`!
            -- Apply `j11Conj` to `hh₂_L`:
            have hL_conj : idealProd11 (j11Conj.toAlgHom.comp (x₂.out.2.1.comp (conjK D))) (R11 x₂.out.1) 𝔭₀.1 =
                (R11 x₂'.out.1).map (AddMonoidHom.mulRight (j11Conj h₂)) := by
              ext w
              have h1 : w ∈ (R11 x₂'.out.1).map (AddMonoidHom.mulRight (j11Conj h₂)) ↔
                  j11Conj w ∈ (R11 x₂'.out.1).map (AddMonoidHom.mulRight h₂) := by
                constructor
                · rintro ⟨a, ha, rfl⟩
                  exact ⟨j11Conj a, j11Conj_R11 x₂'.out.1 ha, by change j11Conj a * h₂ = j11Conj (a * j11Conj h₂); rw [map_mul, j11Conj_invol]⟩
                · rintro ⟨a, ha, hw⟩
                  change a * h₂ = j11Conj w at hw
                  exact ⟨j11Conj a, j11Conj_R11 x₂'.out.1 ha, by
                    change j11Conj a * j11Conj h₂ = w; rw [← map_mul, hw, j11Conj_invol]⟩
              rw [h1, ← hh₂_L]
              clear h1
              constructor
              · intro hw
                induction hw using AddSubgroup.closure_induction with
                | mem _ hx =>
                  obtain ⟨a, ha, α, hα, rfl⟩ := hx
                  rw [map_mul]
                  have hα' : conjOK α ∈ 𝔭₀.1 := by rw [← h𝔭₀_conj, mem_conjIdeal_iff, conjOK_invol]; exact hα
                  have heq : j11Conj (j11Conj (x₂.out.2.1 (conjK D (α : K)))) = x₂.out.2.1 ((conjOK α : 𝓞 K) : K) := by
                    rw [j11Conj_invol]; rfl
                  exact AddSubgroup.subset_closure ⟨j11Conj a, j11Conj_R11 x₂.out.1 ha, conjOK α, hα', heq.symm ▸ rfl⟩
                | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
                | add x y _ _ ihx ihy => rw [map_add]; exact AddSubgroup.add_mem _ ihx ihy
                | neg x _ ihx => rw [map_neg]; exact AddSubgroup.neg_mem _ ihx
              · intro hw
                have hind : ∀ y ∈ idealProd11 x₂.out.2.1 (R11 x₂.out.1) 𝔭₀.1,
                    j11Conj y ∈ idealProd11 (j11Conj.toAlgHom.comp (x₂.out.2.1.comp (conjK D))) (R11 x₂.out.1) 𝔭₀.1 := by
                  intro y hy
                  induction hy using AddSubgroup.closure_induction with
                  | mem _ hx =>
                    obtain ⟨a, ha, α, hα, rfl⟩ := hx
                    rw [map_mul]
                    have hα' : conjOK α ∈ 𝔭₀.1 := by rw [← h𝔭₀_conj, mem_conjIdeal_iff, conjOK_invol]; exact hα
                    have heq : j11Conj (x₂.out.2.1 (α : K)) = j11Conj (x₂.out.2.1 (conjK D ((conjOK α : 𝓞 K) : K))) := by
                      congr 2; change (α : K) = conjK D (conjK D (α : K)); ext <;> simp [conjK]
                    exact AddSubgroup.subset_closure ⟨j11Conj a, j11Conj_R11 x₂.out.1 ha, conjOK α, hα', heq.symm ▸ rfl⟩
                  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
                  | add x y _ _ ihx ihy => rw [map_add]; exact AddSubgroup.add_mem _ ihx ihy
                  | neg x _ ihx => rw [map_neg]; exact AddSubgroup.neg_mem _ ihx
                have h2 := hind (j11Conj w) hw
                rwa [j11Conj_invol] at h2
            rw [← hL_conj]
            have hv₂_c : ∀ z : K, x₁.out.2.1 z * v₂ = v₂ * j11Conj (x₂.out.2.1 (conjK D z)) := fun z ↦ by
              have h1 := congrArg (· * invB11 j11) (hv₂j_comm z)
              rw [← mul_assoc (x₁.out.2.1 z), mul_assoc (x₁.out.2.1 z * v₂), mul_invB11 j11_ne_zero, mul_one] at h1
              rw [h1, mul_assoc v₂, mul_assoc v₂]; congr 1
              have hj_y : j11Conj (x₂.out.2.1 (conjK D z)) * j11 = j11 * x₂.out.2.1 (conjK D z) := by
                change ((-1 / 11 : ℚ) • (j11 * x₂.out.2.1 (conjK D z) * j11)) * j11 = _
                rw [Algebra.smul_mul_assoc, mul_assoc (j11 * _), j11_sq]
                have h2 : (j11 * x₂.out.2.1 (conjK D z)) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * x₂.out.2.1 (conjK D z)) := by
                  ext <;> simp <;> ring
                rw [h2, smul_smul]; norm_num
              have h3 := congrArg (· * invB11 j11) hj_y
              rw [mul_assoc, mul_invB11 j11_ne_zero, mul_one] at h3
              exact h3.symm
            have hind2 : ∀ y ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1,
                y * v₂ ∈ idealProd11 (j11Conj.toAlgHom.comp (x₂.out.2.1.comp (conjK D))) (R11 x₂.out.1) 𝔭₀.1 := by
              intro y hy
              induction hy using AddSubgroup.closure_induction with
              | mem _ hx =>
                obtain ⟨a, ha, α, hα, rfl⟩ := hx
                rw [mul_assoc, hv₂_c (α : K), ← mul_assoc]
                exact AddSubgroup.subset_closure ⟨a * v₂, hv₂_R a ha, α, hα, rfl⟩
              | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
              | add x y _ _ ihx ihy => rw [add_mul]; exact AddSubgroup.add_mem _ ihx ihy
              | neg x _ ihx => rw [neg_mul]; exact AddSubgroup.neg_mem _ ihx
            exact hind2 (r * h₁) hrh₁
          obtain ⟨s, hs, hsh₂⟩ := hrh₁v
          have heq : r * (h₁ * v₂ * invB11 (j11Conj h₂)) = s := by
            have : (r * h₁) * v₂ = s * j11Conj h₂ := hsh₂.symm
            calc r * (h₁ * v₂ * invB11 (j11Conj h₂)) = ((r * h₁) * v₂) * invB11 (j11Conj h₂) := by simp only [mul_assoc]
              _ = (s * j11Conj h₂) * invB11 (j11Conj h₂) := by rw [this]
              _ = s := by rw [mul_assoc, mul_invB11 hch₂_ne, mul_one]
          rwa [heq]
        -- Norms of `u₁'` and `u₂'`:
        have hn_inv : ∀ y : B11, y ≠ 0 → nrd (invB11 y) = (nrd y)⁻¹ := fun y hy ↦ by
          have h1 := congrArg nrd (mul_invB11 hy)
          rw [nrd_mul_B11, show nrd (1 : B11) = 1 by simp [nrd]] at h1
          exact eq_inv_of_mul_eq_one_right h1
        have hn_jconj : nrd (j11Conj h₂) = nrd h₂ := by
          have h1 := congrArg nrd hj_h₂
          rw [nrd_mul_B11, nrd_mul_B11, nrd_j11] at h1; linarith
        have hsc_ratio : ∀ (a b a' b' : Bool),
            (sBimod11 a' b') ^ 2 * ((sBimod11 a b)⁻¹ ^ 2 * nrdScale11 a b) *
              ((if a then (2 : ℚ) else 1) / (if a' then (2 : ℚ) else 1)) /
              ((if b then (2 : ℚ) else 1) / (if b' then (2 : ℚ) else 1)) = nrdScale11 a' b' := by
          intro a b a' b'; cases a <;> cases b <;> cases a' <;> cases b' <;>
            simp [sBimod11, nrdScale11] <;> norm_num
        have hn_smul : ∀ (c : ℚ) (y : B11), nrd (c • y) = c ^ 2 * nrd y := fun c y ↦ by simp [nrd]; ring
        have hp₀_ne : (p₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀_prime.ne_zero
        have hh₁_n' : nrd h₁ = (p₀ : ℚ) * ((if x₁.out.1 then (2 : ℚ) else 1) / (if x₁'.out.1 then (2 : ℚ) else 1)) := by
          have hne : (if x₁'.out.1 then (2 : ℚ) else 1) ≠ 0 := by cases x₁'.out.1 <;> norm_num
          field_simp [hne]; linarith
        have hh₂_n' : nrd h₂ = (p₀ : ℚ) * ((if x₂.out.1 then (2 : ℚ) else 1) / (if x₂'.out.1 then (2 : ℚ) else 1)) := by
          have hne : (if x₂'.out.1 then (2 : ℚ) else 1) ≠ 0 := by cases x₂'.out.1 <;> norm_num
          field_simp [hne]; linarith
        refine ⟨hu₁'_bi, hu₂'_bi, ?_, ?_, ?_, ?_⟩
        · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
          rw [hh₁_c ⟨0, 1⟩, hh₂_c ⟨0, 1⟩]
          have h1 : x₁.out.2.1 ⟨0, 1⟩ * v₁ = v₁ * x₂.out.2.1 ⟨0, 1⟩ := hv₁_comm ⟨0, 1⟩
          calc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁) * (h₁ * v₁ * invB11 h₂)
              = h₁ * (x₁.out.2.1 ⟨0, 1⟩ * (invB11 h₁ * h₁) * v₁) * invB11 h₂ := by simp only [mul_assoc]
            _ = h₁ * (v₁ * x₂.out.2.1 ⟨0, 1⟩) * invB11 h₂ := by rw [invB11_mul hh₁_ne, mul_one, h1]
            _ = (h₁ * v₁ * invB11 h₂) * (h₂ * x₂.out.2.1 ⟨0, 1⟩ * invB11 h₂) := by
                simp only [mul_assoc]; rw [← mul_assoc (invB11 h₂) h₂, invB11_mul hh₂_ne, one_mul]
        · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, Algebra.smul_mul_assoc, ← smul_neg]
          congr 1; rw [← neg_mul]
          rw [mul_assoc (h₁ * v₂), hinv_ch₂_j, hh₁_c ⟨0, 1⟩, hh₂_c ⟨0, 1⟩]
          have h1 : x₁.out.2.1 ⟨0, 1⟩ * (v₂ * j11) = -(v₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ := by
            simp only [v₂, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, smul_neg, hc₂]
          calc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁) * (h₁ * v₂ * (j11 * invB11 h₂))
              = h₁ * (x₁.out.2.1 ⟨0, 1⟩ * (invB11 h₁ * h₁) * (v₂ * j11)) * invB11 h₂ := by simp only [mul_assoc]
            _ = h₁ * (-(v₂ * j11) * x₂.out.2.1 ⟨0, 1⟩) * invB11 h₂ := by rw [invB11_mul hh₁_ne, mul_one, h1]
            _ = -(h₁ * v₂ * (j11 * invB11 h₂)) * (h₂ * x₂.out.2.1 ⟨0, 1⟩ * invB11 h₂) := by
                simp only [neg_mul, mul_neg, mul_assoc]
                rw [← mul_assoc (invB11 h₂) h₂, invB11_mul hh₂_ne, one_mul]
        · rw [hn_smul, nrd_mul_B11, nrd_mul_B11, hn_inv h₂ hh₂_ne, hn_smul, hn₁', hh₁_n', hh₂_n']
          cases x₁.out.1 <;> cases x₂.out.1 <;> cases x₁'.out.1 <;> cases x₂'.out.1 <;>
            simp [sBimod11, nrdScale11] <;> field_simp [hp₀_ne]
        · rw [hn_smul, nrd_mul_B11, nrd_mul_B11, hn_inv _ hch₂_ne, hn_jconj, hn_smul, hn₂', hh₁_n', hh₂_n']
          cases x₁.out.1 <;> cases x₂.out.1 <;> cases x₁'.out.1 <;> cases x₂'.out.1 <;>
            simp [sBimod11, nrdScale11] <;> field_simp [hp₀_ne]
      let T_map (a : All) : All :=
        ⟨⟨g₀ * a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hg2 : a.1.1 * a.1.1 = 1 := (Finset.mem_filter.mp a.1.2).2
            calc (g₀ * a.1.1) * (g₀ * a.1.1) = (g₀ * g₀) * (a.1.1 * a.1.1) := mul_mul_mul_comm _ _ _ _
              _ = 1 := by rw [hg₀_sq, hg2, mul_one]⟩⟩,
         ⟨(sBimod11 (e (g₀ * a.1.1 * A₀)).1.out.1 (e (g₀ * a.1.1 * B₀)).1.out.1 •
             (h_of (e (a.1.1 * A₀)).1 * ((sBimod11 (e (a.1.1 * A₀)).1.out.1 (e (a.1.1 * B₀)).1.out.1)⁻¹ • a.2.1.1) *
               invB11 (h_of (e (a.1.1 * B₀)).1)),
           sBimod11 (e (g₀ * a.1.1 * A₀)).1.out.1 (e (g₀ * a.1.1 * B₀)).1.out.1 •
             (h_of (e (a.1.1 * A₀)).1 * ((sBimod11 (e (a.1.1 * A₀)).1.out.1 (e (a.1.1 * B₀)).1.out.1)⁻¹ • a.2.1.2) *
               invB11 (j11Conj (h_of (e (a.1.1 * B₀)).1)))),
          hT_mem a⟩⟩
      -- `T_map` is injective!
      have hT_inj : Function.Injective T_map := by
        intro ⟨⟨g₁, hg₁⟩, ⟨⟨u₁, u₂⟩, hu⟩⟩ ⟨⟨g₂, hg₂⟩, ⟨⟨v₁, v₂⟩, hv⟩⟩ heq
        have hg_eq : g₁ = g₂ := mul_left_cancel (congrArg (fun a : All ↦ a.1.1) heq)
        subst hg_eq
        have hp_eq := congrArg (fun a : All ↦ a.2.1) heq
        have h1_eq := congrArg Prod.fst hp_eq
        have h2_eq := congrArg Prod.snd hp_eq
        dsimp only [T_map] at h1_eq h2_eq
        have hsmul_inj : ∀ {c : ℚ}, c ≠ 0 → ∀ {x y : B11}, c • x = c • y → x = y := fun {c} hc {x y} h ↦ by
          have := congrArg (c⁻¹ • ·) h; rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_smul] at this
        have hmul_inj : ∀ {x y : B11}, x ≠ 0 → y ≠ 0 → ∀ {a b : B11}, x * a * y = x * b * y → a = b :=
          fun {x y} hx hy {a b} h ↦ by
            have h1 := congrArg (fun w ↦ invB11 x * w * invB11 y) h
            simp only [mul_assoc, mul_invB11 hy] at h1
            rw [mul_one, mul_one] at h1
            rwa [← mul_assoc (invB11 x), ← mul_assoc (invB11 x), invB11_mul hx, one_mul, one_mul] at h1
        have hch₂_ne : j11Conj (h_of (e (g₁ * B₀)).1) ≠ 0 := fun h0 ↦ hh_ne (e (g₁ * B₀)).1 (by
          have := congrArg j11Conj h0; rwa [j11Conj_invol, map_zero] at this)
        have hinv2_ne : invB11 (h_of (e (g₁ * B₀)).1) ≠ 0 := fun h0 ↦ one_ne_zero (by
          have := congrArg (h_of (e (g₁ * B₀)).1 * ·) h0
          rw [mul_invB11 (hh_ne (e (g₁ * B₀)).1), mul_zero] at this; exact this)
        have hinv2c_ne : invB11 (j11Conj (h_of (e (g₁ * B₀)).1)) ≠ 0 := fun h0 ↦ one_ne_zero (by
          have := congrArg (j11Conj (h_of (e (g₁ * B₀)).1) * ·) h0
          rw [mul_invB11 hch₂_ne, mul_zero] at this; exact this)
        have hu1 : u₁ = v₁ := hsmul_inj (inv_ne_zero (sBimod11_ne_zero _ _))
          (hmul_inj (hh_ne _) hinv2_ne (hsmul_inj (sBimod11_ne_zero _ _) h1_eq))
        have hu2 : u₂ = v₂ := hsmul_inj (inv_ne_zero (sBimod11_ne_zero _ _))
          (hmul_inj (hh_ne _) hinv2c_ne (hsmul_inj (sBimod11_ne_zero _ _) h2_eq))
        subst hu1; subst hu2; rfl
      -- `sig (T_map a) = Function.update (sig a) ⟨P₀, hP₀_sdiff⟩ !(sig a ⟨P₀, hP₀_sdiff⟩)`!
      have hT_sig : ∀ a : All, sig (T_map a) = Function.update (sig a) ⟨P₀, hP₀_sdiff⟩ !(sig a ⟨P₀, hP₀_sdiff⟩) := by
        intro a
        rcases a with ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
        set x₁ := (e (g * A₀)).1; set x₂ := (e (g * B₀)).1
        set x₁' := (e (g₀ * g * A₀)).1; set x₂' := (e (g₀ * g * B₀)).1
        have hx₁' : clKAct11 hD_neg hD_fund g₀ x₁ = x₁' := by
          change clKAct11 hD_neg hD_fund g₀ (clKAct11 hD_neg hD_fund (g * A₀) (baseX11 hD_neg hD_fund hχ11)) =
            clKAct11 hD_neg hD_fund (g₀ * g * A₀) (baseX11 hD_neg hD_fund hχ11)
          rw [← clKAct11_mul]; congr 1; rw [mul_comm (g * A₀) g₀, mul_assoc]
        have hx₂' : clKAct11 hD_neg hD_fund g₀ x₂ = x₂' := by
          change clKAct11 hD_neg hD_fund g₀ (clKAct11 hD_neg hD_fund (g * B₀) (baseX11 hD_neg hD_fund hχ11)) =
            clKAct11 hD_neg hD_fund (g₀ * g * B₀) (baseX11 hD_neg hD_fund hχ11)
          rw [← clKAct11_mul]; congr 1; rw [mul_comm (g * B₀) g₀, mul_assoc]
        set h₁ := h_of x₁; set h₂ := h_of x₂
        have hh₁_ne : h₁ ≠ 0 := hh_ne x₁; have hh₂_ne : h₂ ≠ 0 := hh_ne x₂
        have hh₁_L : idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1 = (R11 x₁'.out.1).map (AddMonoidHom.mulRight h₁) :=
          hx₁' ▸ hh_L x₁
        have hh₂_L : idealProd11 x₂.out.2.1 (R11 x₂.out.1) 𝔭₀.1 = (R11 x₂'.out.1).map (AddMonoidHom.mulRight h₂) :=
          hx₂' ▸ hh_L x₂
        have hh₁_c : ∀ z, x₁'.out.2.1 z = h₁ * x₁.out.2.1 z * invB11 h₁ := hx₁' ▸ hh_conj x₁
        have hh₂_c : ∀ z, x₂'.out.2.1 z = h₂ * x₂.out.2.1 z * invB11 h₂ := hx₂' ▸ hh_conj x₂
        have hh₁_n : nrd h₁ * (if x₁'.out.1 then (2 : ℚ) else 1) = (p₀ : ℚ) * (if x₁.out.1 then (2 : ℚ) else 1) :=
          hx₁' ▸ hh_nrd x₁
        have hh₂_n : nrd h₂ * (if x₂'.out.1 then (2 : ℚ) else 1) = (p₀ : ℚ) * (if x₂.out.1 then (2 : ℚ) else 1) :=
          hx₂' ▸ hh_nrd x₂
        set v₁ := (sBimod11 x₁.out.1 x₂.out.1)⁻¹ • u₁
        set v₂ := (sBimod11 x₁.out.1 x₂.out.1)⁻¹ • u₂
        set u₁' := sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * v₁ * invB11 h₂)
        set u₂' := sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * v₂ * invB11 (j11Conj h₂))
        set w := x₁.out.2.1 ⟨0, 1⟩ * (v₁ + v₂ * j11)
        set w' := x₁'.out.2.1 ⟨0, 1⟩ * ((sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₁' +
          (sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₂' * j11)
        have hch₂_ne : j11Conj h₂ ≠ 0 := fun h0 ↦ hh₂_ne (by
          have := congrArg j11Conj h0; rwa [j11Conj_invol, map_zero] at this)
        have hinv_ch₂_j : invB11 (j11Conj h₂) * j11 = j11 * invB11 h₂ := by
          have hinv_ch₂ : invB11 (j11Conj h₂) = j11Conj (invB11 h₂) := by
            have hmul : j11Conj h₂ * j11Conj (invB11 h₂) = 1 := by rw [← map_mul, mul_invB11 hh₂_ne, map_one]
            have := congrArg (invB11 (j11Conj h₂) * ·) hmul
            rw [← mul_assoc, invB11_mul hch₂_ne, one_mul, mul_one] at this
            exact this.symm
          rw [hinv_ch₂]
          change ((-1 / 11 : ℚ) • (j11 * invB11 h₂ * j11)) * j11 = j11 * invB11 h₂
          rw [Algebra.smul_mul_assoc, mul_assoc (j11 * invB11 h₂), j11_sq]
          have h1 : (j11 * invB11 h₂) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * invB11 h₂) := by ext <;> simp <;> ring
          rw [h1, smul_smul]; norm_num
        have hw'_eq : w' = h₁ * w * invB11 h₂ := by
          have hv1' : (sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₁' = h₁ * v₁ * invB11 h₂ := by
            dsimp only [u₁']; rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul]
          have hv2'j : (sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₂' * j11 = h₁ * (v₂ * j11) * invB11 h₂ := by
            dsimp only [u₂']; rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul,
              mul_assoc (h₁ * v₂), hinv_ch₂_j]; simp only [mul_assoc]
          dsimp only [w', w]; rw [hv1', hv2'j, hh₁_c ⟨0, 1⟩]
          rw [← add_mul, ← mul_add, ← mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁),
            ← mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁),
            mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩) (invB11 h₁) h₁, invB11_mul hh₁_ne, mul_one]
          simp only [mul_assoc]
        -- Helper: `p₀ • R11 x.out.1 ⊆ (R11 x'.out.1) * h`!
        have hp₀_sub : ∀ (x : X11 D) (x' : X11 D) (h : B11),
            idealProd11 x.out.2.1 (R11 x.out.1) 𝔭₀.1 = (R11 x'.out.1).map (AddMonoidHom.mulRight h) →
            ∀ r ∈ R11 x.out.1, ∃ s ∈ R11 x'.out.1, (p₀ : ℤ) • r = s * h := by
          intro x x' h hL r hr
          have hp_mem : (p₀ : 𝓞 K) ∈ 𝔭₀.1 := by
            have : Ideal.span {(p₀ : 𝓞 K)} ≤ 𝔭₀.1 := by rw [← h𝔭₀_sq]; exact Ideal.mul_le_left
            exact this (Ideal.subset_span rfl)
          have hmem : r * x.out.2.1 ((p₀ : 𝓞 K) : K) ∈ idealProd11 x.out.2.1 (R11 x.out.1) 𝔭₀.1 :=
            AddSubgroup.subset_closure ⟨r, hr, (p₀ : 𝓞 K), hp_mem, rfl⟩
          rw [hL] at hmem
          obtain ⟨s, hs, hsh⟩ := hmem
          refine ⟨s, hs, ?_⟩
          have hpr : r * x.out.2.1 ((p₀ : 𝓞 K) : K) = (p₀ : ℤ) • r := by
            have hcast : ((p₀ : 𝓞 K) : K) = algebraMap ℚ K (p₀ : ℚ) := by
              change ((p₀ : ℕ) : K) = algebraMap ℚ K (p₀ : ℚ); ext <;> simp
            rw [hcast, AlgHom.commutes, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
            ext <;> simp <;> ring
          rw [← hpr]; exact hsh.symm
        -- Divisibility characterization via `R11`:
        have hdiv_R11 : ∀ (a b : Bool) (y : B11) (Q : ℤ), Q ≠ 0 →
            ((∃ z ∈ bimod11 a b, sBimod11 a b • y = Q • z) ↔
              ∀ r ∈ R11 a, ∃ t ∈ R11 b, r * y = Q • t) := by
          intro a b y Q hQ
          have hQ_q : (Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQ
          constructor
          · rintro ⟨z, hz, hy⟩ r hr
            have hzR : r * ((sBimod11 a b)⁻¹ • z) ∈ R11 b :=
              (mem_bimod11_iff_R11_mul a b _).mp (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero a b), one_smul]) r hr
            refine ⟨r * ((sBimod11 a b)⁻¹ • z), hzR, ?_⟩
            have hy' : y = (Q : ℚ) • ((sBimod11 a b)⁻¹ • z) := by
              have h1 := congrArg ((sBimod11 a b)⁻¹ • ·) hy
              rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero a b), one_smul,
                ← Int.cast_smul_eq_zsmul ℚ, smul_comm] at h1
              exact h1
            rw [hy', Algebra.mul_smul_comm, Int.cast_smul_eq_zsmul ℚ]
          · intro h
            refine ⟨(Q : ℚ)⁻¹ • (sBimod11 a b • y), ?_, by
              rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ hQ_q, one_smul]⟩
            rw [smul_comm, mem_bimod11_iff_R11_mul]
            intro r hr
            obtain ⟨t, ht, hrt⟩ := h r hr
            rw [Algebra.mul_smul_comm, hrt, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
              inv_mul_cancel₀ hQ_q, one_smul]
            exact ht
        ext ⟨Q, hQ_sdiff⟩
        have hQ : Q ∈ S_all := (Finset.mem_sdiff.mp hQ_sdiff).1
        have hQ_ne0 : Q ≠ 0 := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hQ).isFundamentalDiscr.ne_zero
        by_cases hQP : Q = P₀
        · -- `Q = P₀`: SIGN FLIP!
          rcases hQP.symm with rfl
          rw [Function.update_self]
          simp only [sig, T_map]
          have hiff_flip : (∃ z ∈ bimod11 x₁'.out.1 x₂'.out.1, x₁'.out.2.1 ⟨0, 1⟩ * (u₁' + u₂' * j11) = P₀ • z) ↔
              ¬ (∃ z ∈ bimod11 x₁.out.1 x₂.out.1, x₁.out.2.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P₀ • z) := by
            by_cases hp₀2 : p₀ = 2
            · -- Even `P₀ ∈ {-4, 8, -8}`: apply `even_flip_at_P0_11`!
              have hT_a := hT_mem ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
              have hh₁_bi : sBimod11 x₁'.out.1 x₁.out.1 • h₁ ∈ bimod11 x₁'.out.1 x₁.out.1 :=
                (mem_bimod11_iff_R11_mul _ _ h₁).mpr fun r hr ↦
                  idealProd11_le x₁.out.2.1 (fun α z hz ↦ (mul_mem_R11_iff _ _).mpr
                    (algHom_mem_O11 hD_neg hD_fund _ x₁.out.2.1 x₁.out.2.2 α) z hz) 𝔭₀.1 (hh₁_L ▸ ⟨r, hr, rfl⟩)
              have hh₂_bi : sBimod11 x₂'.out.1 x₂.out.1 • h₂ ∈ bimod11 x₂'.out.1 x₂.out.1 :=
                (mem_bimod11_iff_R11_mul _ _ h₂).mpr fun r hr ↦
                  idealProd11_le x₂.out.2.1 (fun α z hz ↦ (mul_mem_R11_iff _ _).mpr
                    (algHom_mem_O11 hD_neg hD_fund _ x₂.out.2.1 x₂.out.2.2 α) z hz) 𝔭₀.1 (hh₂_L ▸ ⟨r, hr, rfl⟩)
              exact even_flip_at_P0_11 hD_neg hD_fund hP₀ hp₀2 hh₁_ne hh₂_ne hh₁_bi hh₂_bi
                (by simpa [hp₀2] using hh₁_n) (by simpa [hp₀2] using hh₂_n) hh₁_c hh₂_c
                hu₁ hu₂ hT_a.1 hT_a.2.1 hc₁ hc₂ hT_a.2.2.1 hT_a.2.2.2.1
                (by dsimp only [u₁', v₁]; rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul,
                    mul_assoc, invB11_mul hh₂_ne, mul_one])
                (by dsimp only [u₂', v₂]; rw [← Algebra.smul_mul_assoc, smul_smul,
                    inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul, mul_assoc (h₁ * _), hinv_ch₂_j,
                    mul_assoc, mul_assoc j11, invB11_mul hh₂_ne, mul_one, mul_assoc h₁, Algebra.smul_mul_assoc])
                hn₁' hn₂' hT_a.2.2.2.2.1 hT_a.2.2.2.2.2 hn₁_sum (hp₀2 ▸ hp₀_ndvd)
            · -- Odd `P₀`: our 6-line `D' • (r * (δ₁' * (v₁' - v₂' * j11))) ∈ p₀ • R11` proof + `odd_gluing_exists_sign_11`!
              have hP₀_abs : P₀.natAbs = p₀ := by
                have hP₀_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP₀
                rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP₀_pd with h1 | h2
                · exfalso
                  rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp h1 with rfl | rfl | rfl <;>
                    exact hp₀2 (by
                      obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP₀_pd
                      have hp_dvd : p₀ ∣ 8 := by
                        have h1' : p₀ ∣ p₀ ^ kP := dvd_pow_self p₀ (by omega)
                        rw [← hkP_eq] at h1'; exact dvd_trans h1' (by norm_num)
                      exact ((Nat.dvd_prime Nat.prime_two).mp (hp₀_prime.dvd_of_dvd_pow (show p₀ ∣ 2 ^ 3 from hp_dvd))).resolve_left hp₀_prime.ne_one)
                · obtain ⟨q, hq_prime, _, rfl⟩ := h2
                  have h1 := TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
                  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP₀_pd
                  have : p₀ ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
                    rw [hkP_eq]; exact dvd_pow_self p₀ (by omega)
                  rw [h1] at this
                  rw [h1, ((Nat.dvd_prime hq_prime).mp this).resolve_left hp₀_prime.ne_one]
              -- Core 6-line lemma: if `u₁ + s • (u₂ * j11)` glues at `P₀`, then `u₁' + (-s) • (u₂' * j11)` glues at `P₀`!
              have hflip_step : ∀ (s : ℤ),
                  (∃ z ∈ bimod11 x₁.out.1 x₂.out.1, x₁.out.2.1 ⟨0, 1⟩ * (u₁ + s • (u₂ * j11)) = P₀ • z) →
                  (∃ z ∈ bimod11 x₁'.out.1 x₂'.out.1, x₁'.out.2.1 ⟨0, 1⟩ * (u₁' + (-s) • (u₂' * j11)) = P₀ • z) := by
                intro s hs_glue
                -- `D = P₀ * D'` with `IsCoprime D' P₀`!
                set D' := ∏ R ∈ S_all.erase P₀, R
                have hPD' : P₀ * D' = D := by
                  rw [Finset.mul_prod_erase S_all (fun x ↦ x) hP₀, GrossGenus.primeDiscrsOf_prod hD_fund]
                have hcop_D' : IsCoprime D' P₀ := by
                  refine IsCoprime.prod_left fun R hR ↦ ?_
                  exact GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund
                    (Finset.mem_of_mem_erase hR) hP₀ (Finset.ne_of_mem_erase hR)
                -- Note `δK ∈ 𝔭₀.1`:
                have hδ_int : IsIntegral ℤ (⟨0, 1⟩ : K) := by
                  rw [mem_O_K_iff_exists_int hD_neg hD_fund]
                  refine ⟨-D, 2, ?_⟩
                  change (⟨0, 1⟩ : K) = ⟨((-D : ℤ) : ℚ), 0⟩ + ⟨(2 : ℚ), 0⟩ * omegaD D
                  apply QuadraticAlgebra.ext
                  · simp only [omegaD, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul]; push_cast; ring
                  · simp only [omegaD, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul]; ring
                let δK : 𝓞 K := ⟨⟨0, 1⟩, hδ_int⟩
                have hδK_mem : δK ∈ 𝔭₀.1 := by
                  have hsq : δK * δK = (D : 𝓞 K) := by
                    apply Subtype.ext; change (⟨0, 1⟩ : K) * ⟨0, 1⟩ = ⟨(D : ℚ), 0⟩; ext <;> simp
                  have hD_mem : (D : 𝓞 K) ∈ 𝔭₀.1 := by
                    have hp_dvd_D' : (p₀ : ℤ) ∣ D := by rw [← hP₀_abs]; exact Int.natAbs_dvd.mpr hP₀_dvd_D
                    obtain ⟨q, hq⟩ := hp_dvd_D'
                    have h1 : (D : 𝓞 K) = (p₀ : 𝓞 K) * (q : 𝓞 K) := by exact_mod_cast hq
                    rw [h1]
                    have hp_mem : (p₀ : 𝓞 K) ∈ 𝔭₀.1 := by
                      have : Ideal.span {(p₀ : 𝓞 K)} ≤ 𝔭₀.1 := by rw [← h𝔭₀_sq]; exact Ideal.mul_le_left
                      exact this (Ideal.subset_span rfl)
                    exact 𝔭₀.1.mul_mem_right _ hp_mem
                  rcases h𝔭₀_prime.mem_or_mem (hsq.symm ▸ hD_mem) with h | h <;> exact h
                obtain ⟨z, hz, hz_eq⟩ := hs_glue
                set zs := (sBimod11 x₁.out.1 x₂.out.1)⁻¹ • z
                have hzs_R : ∀ r ∈ R11 x₁.out.1, r * zs ∈ R11 x₂.out.1 :=
                  (mem_bimod11_iff_R11_mul _ _ zs).mp (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul])
                -- `D' • (v₁ + s • (v₂ * j11)) = δ₁ * zs`:
                have hD'_eq : D' • (v₁ + s • (v₂ * j11)) = x₁.out.2.1 ⟨0, 1⟩ * zs := by
                  have h1 : x₁.out.2.1 ⟨0, 1⟩ * (v₁ + s • (v₂ * j11)) = P₀ • zs := by
                    have h2 := congrArg ((sBimod11 x₁.out.1 x₂.out.1)⁻¹ • ·) hz_eq
                    rw [← Algebra.mul_smul_comm, smul_add,
                      smul_comm ((sBimod11 x₁.out.1 x₂.out.1)⁻¹ : ℚ) s,
                      smul_comm ((sBimod11 x₁.out.1 x₂.out.1)⁻¹ : ℚ) P₀,
                      ← Algebra.smul_mul_assoc] at h2
                    exact h2
                  have h2 := congrArg (x₁.out.2.1 ⟨0, 1⟩ * ·) h1
                  rw [← mul_assoc, phi_delta_sq x₁.out.2.1, ← Int.cast_smul_eq_zsmul ℚ P₀,
                    Algebra.mul_smul_comm] at h2
                  have h3 : ((D : ℚ) : B11) * (v₁ + s • (v₂ * j11)) = (P₀ : ℚ) • (D' • (v₁ + s • (v₂ * j11))) := by
                    rw [Int.cast_smul_eq_zsmul ℚ, ← mul_zsmul, hPD', ← Int.cast_smul_eq_zsmul ℚ]
                    ext <;> simp <;> ring
                  rw [h3] at h2
                  have hP₀_q : (P₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQ_ne0
                  have h4 := congrArg ((P₀ : ℚ)⁻¹ • ·) h2
                  rw [smul_smul, smul_smul, inv_mul_cancel₀ hP₀_q, one_smul, one_smul] at h4
                  exact h4
                -- Now use `hdiv_R11`: show `∀ r ∈ R11 x₁'.out.1, ∃ t ∈ R11 x₂'.out.1, r * w'_flip = P₀ • t`!
                set v₁' := (sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₁'
                set v₂' := (sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₂'
                set w'_flip := x₁'.out.2.1 ⟨0, 1⟩ * (v₁' + (-s) • (v₂' * j11))
                have hw'_flip_s : sBimod11 x₁'.out.1 x₂'.out.1 • w'_flip =
                    x₁'.out.2.1 ⟨0, 1⟩ * (u₁' + (-s) • (u₂' * j11)) := by
                  dsimp only [w'_flip, v₁', v₂']
                  rw [← Algebra.mul_smul_comm, smul_add, smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul,
                    smul_comm (sBimod11 x₁'.out.1 x₂'.out.1 : ℚ) (-s), ← Algebra.smul_mul_assoc, smul_smul,
                    mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul]
                rw [← hw'_flip_s, hdiv_R11 _ _ w'_flip P₀ hQ_ne0]
                intro r hr
                -- First, `r * w'_flip ∈ R11 x₂'.out.1`:
                have hT_a := hT_mem ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
                have hrw'_mem : r * w'_flip ∈ R11 x₂'.out.1 := by
                  have hδ₁'_O11 : x₁'.out.2.1 ⟨0, 1⟩ ∈ O11 x₁'.out.1 := by
                    have h2ω : (2 : ℤ) • x₁'.out.2.1 (omegaD D) - (D : B11) = x₁'.out.2.1 ⟨0, 1⟩ := by
                      have := congrArg x₁'.out.2.1 (two_smul_omegaD_sub_D (D := D))
                      rw [map_sub, map_smul] at this
                      have hD_map : x₁'.out.2.1 ((D : ℚ) : K) = (D : B11) := by
                        change x₁'.out.2.1 (algebraMap ℚ K (D : ℚ)) = (D : B11); rw [AlgHom.commutes]; ext <;> simp
                      rw [hD_map] at this; exact_mod_cast this
                    rw [← h2ω]; exact (O11 x₁'.out.1).sub_mem ((O11 x₁'.out.1).zsmul_mem x₁'.out.2.2 2) (intCast_mem _ D)
                  have hbi : sBimod11 x₁'.out.1 x₂'.out.1 • w'_flip ∈ bimod11 x₁'.out.1 x₂'.out.1 := by
                    rw [hw'_flip_s]
                    exact O11_mul_bimod11 _ _ hδ₁'_O11 ((bimod11 _ _).add_mem hT_a.1
                      ((bimod11 _ _).zsmul_mem (bimod11_mul_O11 _ _ hT_a.2.1 (j11_mem_O11 _)) (-s)))
                  exact (mem_bimod11_iff_R11_mul _ _ w'_flip).mp hbi r hr
                -- Second, `D' • (r * w'_flip) ∈ P₀ • R11 x₂'.out.1`!
                have hD'_div : ∃ t' ∈ R11 x₂'.out.1, D' • (r * w'_flip) = P₀ • t' := by
                  -- `(r * h₁) * δ₁ ∈ idealProd11 x₁ (R11 x₁) (𝔭₀ * 𝔭₀) = p₀ • R11 x₁`!
                  have hrh₁ : r * h₁ ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1 := hh₁_L ▸ ⟨r, hr, rfl⟩
                  have hrh₁δ : (r * h₁) * x₁.out.2.1 ⟨0, 1⟩ ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) (𝔭₀.1 * 𝔭₀.1) := by
                    rw [← idealProd11_mul_ideal]
                    exact AddSubgroup.subset_closure ⟨r * h₁, hrh₁, δK, hδK_mem, rfl⟩
                  rw [h𝔭₀_sq, show Ideal.span {(p₀ : 𝓞 K)} = Ideal.span {((p₀ : ℤ) : 𝓞 K)} by simp,
                    idealProd11_span_int x₁.out.2.1 (R11 x₁.out.1)
                      (fun α z hz ↦ (mul_mem_R11_iff _ _).mpr (algHom_mem_O11 hD_neg hD_fund _ x₁.out.2.1 x₁.out.2.2 α) z hz) (p₀ : ℤ)] at hrh₁δ
                  obtain ⟨r₀, hr₀, hr₀_eq⟩ := hrh₁δ
                  have hrh₁δ_eq : (r * h₁) * x₁.out.2.1 ⟨0, 1⟩ = (p₀ : ℤ) • r₀ := by
                    rw [← hr₀_eq]; change (((p₀ : ℤ) : B11) * r₀) = (p₀ : ℤ) • r₀
                    rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp
                  -- `(r₀ * zs) * δ₂ ∈ idealProd11 x₂ (R11 x₂) 𝔭₀ = (R11 x₂') * h₂`!
                  have hr₀zδ : (r₀ * zs) * x₂.out.2.1 ⟨0, 1⟩ ∈ (R11 x₂'.out.1).map (AddMonoidHom.mulRight h₂) := by
                    rw [← hh₂_L]
                    exact AddSubgroup.subset_closure ⟨r₀ * zs, hzs_R r₀ hr₀, δK, hδK_mem, rfl⟩
                  obtain ⟨s', hs', hs'_eq⟩ := hr₀zδ
                  -- Compute `D' • (r * w'_flip) = (p₀ : ℤ) • s'`!
                  have hw'_calc : w'_flip = h₁ * ((v₁ + s • (v₂ * j11)) * x₂.out.2.1 ⟨0, 1⟩) * invB11 h₂ := by
                    have hv1' : v₁' = h₁ * v₁ * invB11 h₂ := by
                      dsimp only [v₁', u₁']; rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul]
                    have hv2'j : v₂' * j11 = h₁ * (v₂ * j11) * invB11 h₂ := by
                      dsimp only [v₂', u₂']; rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul,
                        mul_assoc (h₁ * v₂), hinv_ch₂_j]; simp only [mul_assoc]
                    have h1 : x₁.out.2.1 ⟨0, 1⟩ * (v₁ + (-s) • (v₂ * j11)) =
                        (v₁ + s • (v₂ * j11)) * x₂.out.2.1 ⟨0, 1⟩ := by
                      have hc1v : x₁.out.2.1 ⟨0, 1⟩ * v₁ = v₁ * x₂.out.2.1 ⟨0, 1⟩ := by
                        simp only [v₁, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hc₁]
                      have hc2v : x₁.out.2.1 ⟨0, 1⟩ * (v₂ * j11) = -(v₂ * j11 * x₂.out.2.1 ⟨0, 1⟩) := by
                        simp only [v₂, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, smul_neg, hc₂]
                      rw [mul_add, add_mul, ← Int.cast_smul_eq_zsmul ℚ (-s), ← Int.cast_smul_eq_zsmul ℚ s,
                        Algebra.mul_smul_comm ((-s : ℤ) : ℚ), Algebra.smul_mul_assoc (s : ℚ), hc1v, hc2v]
                      simp only [Int.cast_neg, neg_smul, smul_neg, neg_neg]
                    dsimp only [w'_flip]
                    rw [hv1', hv2'j, hh₁_c ⟨0, 1⟩, ← h1]
                    rw [← Int.cast_smul_eq_zsmul ℚ (-s), ← Int.cast_smul_eq_zsmul ℚ (-s),
                      ← Algebra.smul_mul_assoc ((-s : ℤ) : ℚ) _ (invB11 h₂),
                      ← Algebra.mul_smul_comm ((-s : ℤ) : ℚ) h₁,
                      ← add_mul, ← mul_add, ← mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁),
                      ← mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁),
                      mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩) (invB11 h₁) h₁, invB11_mul hh₁_ne, mul_one]
                    simp only [mul_assoc]
                  have htot : D' • (r * w'_flip) = (p₀ : ℤ) • s' := by
                    calc D' • (r * w'_flip)
                        = r * (h₁ * (D' • (v₁ + s • (v₂ * j11))) * x₂.out.2.1 ⟨0, 1⟩ * invB11 h₂) := by
                            rw [hw'_calc, ← Int.cast_smul_eq_zsmul ℚ D', ← Int.cast_smul_eq_zsmul ℚ D',
                              ← Algebra.mul_smul_comm (D' : ℚ) r,
                              ← Algebra.smul_mul_assoc (D' : ℚ) _ (invB11 h₂),
                              ← Algebra.mul_smul_comm (D' : ℚ) h₁,
                              ← Algebra.smul_mul_assoc (D' : ℚ) _ (x₂.out.2.1 ⟨0, 1⟩)]
                            simp only [mul_assoc]
                      _ = ((r * h₁) * x₁.out.2.1 ⟨0, 1⟩) * zs * x₂.out.2.1 ⟨0, 1⟩ * invB11 h₂ := by
                            rw [hD'_eq]; simp only [mul_assoc]
                      _ = (p₀ : ℤ) • (((r₀ * zs) * x₂.out.2.1 ⟨0, 1⟩) * invB11 h₂) := by
                            rw [hrh₁δ_eq]; simp only [smul_mul_assoc, mul_assoc]
                      _ = (p₀ : ℤ) • s' := by
                            rw [← show s' * h₂ = (r₀ * zs) * x₂.out.2.1 ⟨0, 1⟩ from hs'_eq,
                              mul_assoc, mul_invB11 hh₂_ne, mul_one]
                  rcases Int.natAbs_eq P₀ with hP_eq | hP_eq
                  · exact ⟨s', hs', by rw [hP_eq, hP₀_abs]; exact htot⟩
                  · exact ⟨-s', (R11 x₂'.out.1).neg_mem hs', by rw [hP_eq, hP₀_abs, neg_smul, smul_neg, neg_neg]; exact htot⟩
                obtain ⟨t', ht', ht'_eq⟩ := hD'_div
                obtain ⟨α, β, hαβ⟩ := hcop_D'
                refine ⟨α • t' + β • (r * w'_flip), (R11 x₂'.out.1).add_mem
                  ((R11 x₂'.out.1).zsmul_mem ht' α) ((R11 x₂'.out.1).zsmul_mem hrw'_mem β), ?_⟩
                calc r * w'_flip = (1 : ℤ) • (r * w'_flip) := (one_zsmul _).symm
                  _ = (α * D' + β * P₀) • (r * w'_flip) := by rw [hαβ]
                  _ = α • (D' • (r * w'_flip)) + β • (P₀ • (r * w'_flip)) := by
                      rw [add_zsmul, mul_zsmul (r * w'_flip) α D', mul_zsmul (r * w'_flip) β P₀]
                  _ = α • (P₀ • t') + β • (P₀ • (r * w'_flip)) := by rw [ht'_eq]
                  _ = P₀ • (α • t' + β • (r * w'_flip)) := by rw [smul_add, smul_comm α P₀, smul_comm β P₀]
              -- Combine `hflip_step` with `odd_gluing_exists_sign_11`!
              have hT_a := hT_mem ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
              obtain ⟨ε, hε, hε_uniq⟩ := odd_gluing_exists_sign_11 hD_neg hD_fund hP₀ hp₀2 hp₀_ne11
                hu₁ hu₂ hc₁ hc₂ hn₁' hn₂' hn₁_sum hp₀_ndvd
              obtain ⟨ε', hε', hε'_uniq⟩ := odd_gluing_exists_sign_11 hD_neg hD_fund hP₀ hp₀2 hp₀_ne11
                hT_a.1 hT_a.2.1 hT_a.2.2.1 hT_a.2.2.2.1 hT_a.2.2.2.2.1 hT_a.2.2.2.2.2 hn₁_sum hp₀_ndvd
              constructor
              · intro h1' h1
                have hneg1' := hflip_step 1 (by simpa using h1)
                have hT_true : true = ε' := hε'_uniq true (by simpa [u₁', u₂', v₁, v₂] using h1')
                have hT_false : false = ε' := hε'_uniq false (by simpa [u₁', u₂', v₁, v₂] using hneg1')
                exact Bool.noConfusion (hT_true.trans hT_false.symm)
              · intro hnot1
                have hε_false : ε = false := by
                  cases ε
                  · rfl
                  · exact absurd (by simpa using hε) hnot1
                have hneg1 : ∃ z ∈ bimod11 x₁.out.1 x₂.out.1,
                    x₁.out.2.1 ⟨0, 1⟩ * (u₁ + (-1 : ℤ) • (u₂ * j11)) = P₀ • z := by
                  rw [hε_false] at hε; simpa using hε
                simpa using hflip_step (-1) hneg1
          rw [Bool.eq_not_iff, ne_eq, decide_eq_decide]
          have hnot : ∀ {P Q : Prop}, (P ↔ ¬ Q) → ¬ (P ↔ Q) := fun {P Q} h hPQ ↦ by
            have hnq : ¬ Q := fun hq ↦ h.mp (hPQ.mpr hq) hq
            exact hnq (hPQ.mp (h.mpr hnq))
          exact hnot hiff_flip
        · -- `Q ≠ P₀`: UNIFORM 10-LINE PRESERVATION PROOF!
          have hne_sub : (⟨Q, hQ_sdiff⟩ : ↥S_notT) ≠ ⟨P₀, hP₀_sdiff⟩ := fun h ↦ hQP (congrArg Subtype.val h)
          rw [Function.update_of_ne hne_sub]
          simp only [sig, T_map]
          have hcop_p₀Q : IsCoprime (p₀ : ℤ) Q := by
            have hcop_PQ : IsCoprime P₀ Q := GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP₀ hQ (Ne.symm hQP)
            obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant
              (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP₀)
            have hp_dvd_P : (p₀ : ℤ) ∣ P₀ := by
              have h1 : p₀ ∣ P₀.natAbs := by rw [hkP_eq]; exact dvd_pow_self p₀ (by omega)
              exact Int.natCast_dvd.mpr h1
            obtain ⟨a, b, hab⟩ := hcop_PQ
            obtain ⟨c, hc⟩ := hp_dvd_P
            exact ⟨a * c, b, by rw [hc] at hab; linear_combination hab⟩
          -- Rewrite both sides via `hdiv_R11`:
          have hw_s : sBimod11 x₁.out.1 x₂.out.1 • w = x₁.out.2.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) := by
            dsimp only [w, v₁, v₂]
            rw [← Algebra.mul_smul_comm, smul_add, smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul,
              ← Algebra.smul_mul_assoc, smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul]
          have hw'_s : sBimod11 x₁'.out.1 x₂'.out.1 • w' = x₁'.out.2.1 ⟨0, 1⟩ * (u₁' + u₂' * j11) := by
            dsimp only [w']
            rw [← Algebra.mul_smul_comm, smul_add, smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul,
              ← Algebra.smul_mul_assoc, smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul]
          have hT_a := hT_mem ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
          have hδ_O11 : ∀ (i : Bool) (φ : Emb11 D i), φ.1 ⟨0, 1⟩ ∈ O11 i := fun i φ ↦ by
            have h2ω : (2 : ℤ) • φ.1 (omegaD D) - (D : B11) = φ.1 ⟨0, 1⟩ := by
              have := congrArg φ.1 (two_smul_omegaD_sub_D (D := D))
              rw [map_sub, map_smul] at this
              have hD_map : φ.1 ((D : ℚ) : K) = (D : B11) := by
                change φ.1 (algebraMap ℚ K (D : ℚ)) = (D : B11); rw [AlgHom.commutes]; ext <;> simp
              rw [hD_map] at this; exact_mod_cast this
            rw [← h2ω]; exact (O11 i).sub_mem ((O11 i).zsmul_mem φ.2 2) (intCast_mem _ D)
          have hw_R : ∀ r ∈ R11 x₁.out.1, r * w ∈ R11 x₂.out.1 :=
            (mem_bimod11_iff_R11_mul _ _ w).mp (by
              rw [hw_s]; exact O11_mul_bimod11 _ _ (hδ_O11 _ _)
                ((bimod11 _ _).add_mem hu₁ (bimod11_mul_O11 _ _ hu₂ (j11_mem_O11 _))))
          have hw'_R : ∀ r ∈ R11 x₁'.out.1, r * w' ∈ R11 x₂'.out.1 :=
            (mem_bimod11_iff_R11_mul _ _ w').mp (by
              rw [hw'_s]; exact O11_mul_bimod11 _ _ (hδ_O11 _ _)
                ((bimod11 _ _).add_mem hT_a.1 (bimod11_mul_O11 _ _ hT_a.2.1 (j11_mem_O11 _))))
          have hiff_Q : (∃ z ∈ bimod11 x₁'.out.1 x₂'.out.1, x₁'.out.2.1 ⟨0, 1⟩ * (u₁' + u₂' * j11) = Q • z) ↔
              (∃ z ∈ bimod11 x₁.out.1 x₂.out.1, x₁.out.2.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = Q • z) := by
            rw [← hw'_s, ← hw_s, hdiv_R11 _ _ w' Q hQ_ne0, hdiv_R11 _ _ w Q hQ_ne0]
            obtain ⟨α, β, hαβ⟩ := hcop_p₀Q
            constructor
            · intro h' r₀ hr₀
              obtain ⟨r, hr, hpr₀⟩ := hp₀_sub x₁ x₁' h₁ hh₁_L r₀ hr₀
              obtain ⟨t', ht', hrt'⟩ := h' r hr
              have ht'h₂ : t' * h₂ ∈ R11 x₂.out.1 :=
                idealProd11_le x₂.out.2.1 (fun α z hz ↦ (mul_mem_R11_iff _ _).mpr
                  (algHom_mem_O11 hD_neg hD_fund _ x₂.out.2.1 x₂.out.2.2 α) z hz) 𝔭₀.1 (hh₂_L ▸ ⟨t', ht', rfl⟩)
              have hp_eq : (p₀ : ℤ) • (r₀ * w) = Q • (t' * h₂) := by
                calc (p₀ : ℤ) • (r₀ * w) = ((p₀ : ℤ) • r₀) * w := (smul_mul_assoc _ _ _).symm
                  _ = (r * h₁) * w := by rw [hpr₀]
                  _ = (r * (h₁ * w * invB11 h₂)) * h₂ := by
                      simp only [mul_assoc, invB11_mul hh₂_ne, mul_one]
                  _ = (r * w') * h₂ := by rw [hw'_eq]
                  _ = (Q • t') * h₂ := by rw [hrt']
                  _ = Q • (t' * h₂) := smul_mul_assoc _ _ _
              refine ⟨α • (t' * h₂) + β • (r₀ * w), (R11 x₂.out.1).add_mem
                ((R11 x₂.out.1).zsmul_mem ht'h₂ α) ((R11 x₂.out.1).zsmul_mem (hw_R r₀ hr₀) β), ?_⟩
              calc r₀ * w = (1 : ℤ) • (r₀ * w) := (one_zsmul _).symm
                _ = (α * (p₀ : ℤ) + β * Q) • (r₀ * w) := by rw [hαβ]
                _ = α • ((p₀ : ℤ) • (r₀ * w)) + β • (Q • (r₀ * w)) := by
                    rw [add_zsmul, mul_zsmul (r₀ * w) α (p₀ : ℤ), mul_zsmul (r₀ * w) β Q]
                _ = α • (Q • (t' * h₂)) + β • (Q • (r₀ * w)) := by rw [hp_eq]
                _ = Q • (α • (t' * h₂) + β • (r₀ * w)) := by rw [smul_add, smul_comm α Q, smul_comm β Q]
            · intro h r hr
              have hrh₁ : r * h₁ ∈ R11 x₁.out.1 :=
                idealProd11_le x₁.out.2.1 (fun α z hz ↦ (mul_mem_R11_iff _ _).mpr
                  (algHom_mem_O11 hD_neg hD_fund _ x₁.out.2.1 x₁.out.2.2 α) z hz) 𝔭₀.1 (hh₁_L ▸ ⟨r, hr, rfl⟩)
              obtain ⟨t, ht, hrt⟩ := h (r * h₁) hrh₁
              obtain ⟨s, hs, hpt⟩ := hp₀_sub x₂ x₂' h₂ hh₂_L t ht
              have hp_eq : (p₀ : ℤ) • (r * w') = Q • s := by
                have h1 : ((p₀ : ℤ) • (r * w')) * h₂ = (Q • s) * h₂ := by
                  calc ((p₀ : ℤ) • (r * w')) * h₂ = (p₀ : ℤ) • ((r * w') * h₂) := smul_mul_assoc _ _ _
                    _ = (p₀ : ℤ) • ((r * h₁) * w) := by rw [hw'_eq]; simp only [mul_assoc, invB11_mul hh₂_ne, mul_one]
                    _ = (p₀ : ℤ) • (Q • t) := by rw [hrt]
                    _ = Q • ((p₀ : ℤ) • t) := smul_comm _ _ _
                    _ = Q • (s * h₂) := by rw [hpt]
                    _ = (Q • s) * h₂ := (smul_mul_assoc _ _ _).symm
                have h2 := congrArg (· * invB11 h₂) h1
                rwa [mul_assoc, mul_assoc, mul_invB11 hh₂_ne, mul_one, mul_one] at h2
              refine ⟨α • s + β • (r * w'), (R11 x₂'.out.1).add_mem
                ((R11 x₂'.out.1).zsmul_mem hs α) ((R11 x₂'.out.1).zsmul_mem (hw'_R r hr) β), ?_⟩
              calc r * w' = (1 : ℤ) • (r * w') := (one_zsmul _).symm
                _ = (α * (p₀ : ℤ) + β * Q) • (r * w') := by rw [hαβ]
                _ = α • ((p₀ : ℤ) • (r * w')) + β • (Q • (r * w')) := by
                    rw [add_zsmul, mul_zsmul (r * w') α (p₀ : ℤ), mul_zsmul (r * w') β Q]
                _ = α • (Q • s) + β • (Q • (r * w')) := by rw [hp_eq]
                _ = Q • (α • s + β • (r * w')) := by rw [smul_add, smul_comm α Q, smul_comm β Q]
          simp only [decide_eq_decide]
          exact hiff_Q
      -- Apply `Finset.card_le_card_of_injOn T_map`!
      refine Finset.card_le_card_of_injOn T_map (fun a ha ↦ ?_) (fun a _ b _ h ↦ hT_inj h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hT_sig a, ha]
    -- From `hflip_le`, EVERY signature `σ : ↥S_notT → Bool` has the SAME fiber cardinality!
    have hflip_eq : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
          (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
      intro P₀ σ
      refine le_antisymm (hflip_le P₀ σ) ?_
      have h2 := hflip_le P₀ (Function.update σ P₀ !(σ P₀))
      have hupd : Function.update (Function.update σ P₀ !(σ P₀)) P₀ (Bool.not ((Function.update σ P₀ !(σ P₀)) P₀)) = σ := by
        ext Q; by_cases hQ : Q = P₀
        · subst hQ; simp
        · simp [hQ]
      rwa [hupd] at h2
    have hall_eq : ∀ σ : ↥S_notT → Bool,
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
          (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      intro σ
      have hind : ∀ (n : ℕ) (σ : ↥S_notT → Bool),
          (Finset.univ.filter (fun P : ↥S_notT ↦ σ P = false)).card = n →
          (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
            (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
        intro n
        induction n with
        | zero =>
          intro σ h0
          have hσ : σ = fun _ ↦ true := by
            ext P; cases hP : σ P
            · exfalso
              have hpos : 0 < (Finset.univ.filter (fun P : ↥S_notT ↦ σ P = false)).card :=
                Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
              omega
            · rfl
          rw [hσ]
        | succ k ih =>
          intro σ hk
          obtain ⟨P₀, hP₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun P : ↥S_notT ↦ σ P = false)).card)
          have hP₀_f : σ P₀ = false := (Finset.mem_filter.mp hP₀_mem).2
          rw [hflip_eq P₀ σ]
          refine ih (Function.update σ P₀ !(σ P₀)) ?_
          have hfilt : Finset.univ.filter (fun P : ↥S_notT ↦ (Function.update σ P₀ !(σ P₀)) P = false) =
              (Finset.univ.filter (fun P : ↥S_notT ↦ σ P = false)).erase P₀ := by
            ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hP : P = P₀
            · subst hP; simp [hP₀_f]
            · simp [hP]
          rw [hfilt, Finset.card_erase_of_mem hP₀_mem, hk]; omega
      exact hind _ σ rfl
    -- Total cardinality `Fintype.card All = 2^|S_notT| * |{sig = all true}|`:
    have hcard_All_1 : Fintype.card All =
        2 ^ S_notT.card * (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have hpart : Fintype.card All = ∑ σ : ↥S_notT → Bool, (Finset.univ.filter (fun a : All ↦ sig a = σ)).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_ones,
          ← Finset.sum_fiberwise_of_maps_to (f := fun _ : All ↦ (1 : ℕ)) (g := sig) (fun _ _ ↦ Finset.mem_univ _)]
        simp only [Finset.card_eq_sum_ones]
      rw [hpart]
      simp_rw [hall_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, smul_eq_mul]
    have hcard_All_2 : Fintype.card All =
        G2.card * ((Nat.card (𝓞 K)ˣ) ^ 2 * GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂) := by
      rw [Fintype.card_sigma]
      have h1 : ∀ g : ↥G2, Fintype.card ↥(Uset g.1) =
          (Nat.card (𝓞 K)ˣ) ^ 2 * GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂ := by
        intro g
        rw [← hUset_card g.1 g.2, Set.ncard_eq_toFinset_card _ (hUset_fin g.1), ← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (hUset_fin g.1).mem_toFinset.symm)
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    -- Put it together in `ℂ`!
    have hT_le_S : T.card ≤ S_all.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hS_pos : 1 ≤ S_all.card := by
      by_contra h0
      have hempty : S_all = ∅ := Finset.card_eq_zero.mp (by omega)
      have hprod1 := GrossGenus.primeDiscrsOf_prod hD_fund
      rw [show GrossGenus.primeDiscrsOf hD_fund = ∅ from hempty, Finset.prod_empty] at hprod1
      omega
    have hS_notT_card : S_notT.card = S_all.card - T.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hnat_eq : 2 ^ S_notT.card *
        (∑ g ∈ G2, (GluingSet11 (e (g * A₀)).1.out.2 (e (g * B₀)).1.out.2 n₁ n₂).ncard) =
        2 ^ (S_all.card - 1) * ((Nat.card (𝓞 K)ˣ) ^ 2 *
          GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂) := by
      rw [hsum_eq_filter, ← hcard_All_1, hcard_All_2, hG2_card]
    have hc_eq : (2 : ℂ) ^ (S_notT.card : ℤ) *
        (∑ g ∈ G2, ((GluingSet11 (e (g * A₀)).1.out.2 (e (g * B₀)).1.out.2 n₁ n₂).ncard : ℂ)) =
        (2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) *
          ((Nat.card (𝓞 K)ˣ : ℂ) ^ 2 *
            (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)) := by
      simp only [zpow_natCast]
      exact_mod_cast hnat_eq
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    have hpow_eq : (2 : ℂ) * (2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) / (2 : ℂ) ^ (S_notT.card : ℤ) =
        (2 : ℂ) ^ T.card := by
      have h21 : (2 : ℂ) * (2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) =
          (2 : ℂ) ^ (1 + ((S_all.card - 1 : ℕ) : ℤ)) := by
        rw [zpow_add₀ h2_ne, zpow_one]
      rw [h21, ← zpow_sub₀ h2_ne, ← zpow_natCast]
      congr 1; rw [hS_notT_card]
      have h1 : ((S_all.card - 1 : ℕ) : ℤ) = (S_all.card : ℤ) - 1 := Int.ofNat_sub hS_pos
      have h2 : ((S_all.card - T.card : ℕ) : ℤ) = (S_all.card : ℤ) - (T.card : ℤ) := Int.ofNat_sub hT_le_S
      rw [h1, h2]; ring
    have hsum_val : ∑ g ∈ G2, ((GluingSet11 (e (g * A₀)).1.out.2 (e (g * B₀)).1.out.2 n₁ n₂).ncard : ℂ) =
        (2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) / (2 : ℂ) ^ (S_notT.card : ℤ) *
          ((Nat.card (𝓞 K)ˣ : ℂ) ^ 2 *
            (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)) := by
      have h2p_ne : (2 : ℂ) ^ (S_notT.card : ℤ) ≠ 0 := zpow_ne_zero _ h2_ne
      rw [div_mul_eq_mul_div, eq_div_iff h2p_ne, mul_comm]
      exact hc_eq
    rw [← Finset.mul_sum, hsum_val]
    have h1 : (2 / (Nat.card (𝓞 K)ˣ : ℂ) ^ 2) *
        ((2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) / (2 : ℂ) ^ (S_notT.card : ℤ) *
          ((Nat.card (𝓞 K)ˣ : ℂ) ^ 2 * (GrossGenus.idealClassCount C₁ n₁ : ℂ) *
            (GrossGenus.idealClassCount C₂ n₂ : ℂ))) =
        ((2 : ℂ) * (2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) / (2 : ℂ) ^ (S_notT.card : ℤ)) *
          ((GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)) := by
      field_simp [hwK_ne]
    rw [h1, hpow_eq]
  · -- `¬ IsSquare (C₁ * C₂ * C_W)`: fiber `fib` is empty!
    rw [ite_eq_right hsq, mul_zero]
    have hempty : fib = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨A, B⟩ hmem
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hmem
      dsimp only at h1 h2
      refine hsq ⟨A, ?_⟩
      rw [← h1, ← h2, mul_assoc (B⁻¹ * A), mul_assoc (A * B), inv_mul_cancel, mul_one,
        mul_comm A B, ← mul_assoc (B⁻¹ * A), mul_comm B⁻¹ A, mul_assoc A B⁻¹ B, inv_mul_cancel, mul_one]
    simp [hempty]

set_option maxHeartbeats 800000 in
open Classical in
/-- **Gross (1987), Proposition 6.4 for `N = 11`** (internal version with `[Fact (¬ IsSquare (D : ℚ))]`). -/
private theorem coeff11_grossTheta11_eq_grossTraceRHS_aux {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) (m : ℕ) :
    TauTrack.GrossZagier.coeff11 m
        (TauTrack.GrossZagier.grossTheta11
          ((TauTrack.GrossZagier.emb1 D : ℚ) / 4)
          ((TauTrack.GrossZagier.emb2 D : ℚ) / 6)) =
      TauTrack.GrossZagier.GrossTraceLocal.grossTraceRHS 11 hD_fund m := by
  by_cases hm0 : m = 0
  · subst hm0
    exact coeff11_zero_grossTheta11_eq_grossTraceRHS hD_neg hD_fund hχ11
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
  let : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
  rw [coeff11_eq_sum_X11Pos hD_neg hD_fund hχ11 m]
  rw [GrossTraceLocal.grossTraceRHS, ite_eq_right hm0]
  -- Replace `x.1.ord` with `x.1.out.1` and split each term via `bimod11_ncard_eq_boundary_add_interior`:
  have hord_eq : ∀ x : X11Pos hD_neg hD_fund hχ11, x.1.ord = x.1.out.1 := fun x ↦ by
    conv_lhs => rw [← Quotient.out_eq x.1]
    rfl
  have hterm_split : ∀ x₁ x₂ : X11Pos hD_neg hD_fund hχ11,
      ({b ∈ (bimod11 x₁.1.ord x₂.1.ord : Set B11) |
        nrd b = nrdScale11 x₁.1.ord x₂.1.ord * (m : ℚ)}.ncard : ℂ) =
      ({b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
        x₁.1.out.2.1 ⟨0, 1⟩ * b = b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
        nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)}.ncard : ℂ) +
      ({b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
        x₁.1.out.2.1 ⟨0, 1⟩ * b = -b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
        nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)}.ncard : ℂ) +
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁),
        ((GluingSet11 x₁.1.out.2 x₂.1.out.2 n₁ ((m * D.natAbs - n₁) / 11)).ncard : ℂ) := by
    intro x₁ x₂
    rw [hord_eq x₁, hord_eq x₂]
    have hsplit := bimod11_ncard_eq_boundary_add_interior hD_neg hD_fund hχ11
      (by rw [Quotient.out_eq]; exact x₁.2) (by rw [Quotient.out_eq]; exact x₂.2) hm_pos
    exact_mod_cast hsplit
  simp_rw [hterm_split, Finset.sum_add_distrib, mul_add]
  rw [sum_boundary_n2_zero_11 hD_neg hD_fund hχ11 hm_pos,
    sum_boundary_n1_zero_11 hD_neg hD_fund hχ11 hm_pos]
  congr 1
  -- Interior sum: swap summation order and match `grossTraceInterior_11_eq_sum_classPairs`!
  have hswap : ∀ {α β : Type} (s₁ s₂ : Finset α) (t : Finset β) (f : α → α → β → ℂ),
      ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, ∑ n₁ ∈ t, f x₁ x₂ n₁ =
      ∑ n₁ ∈ t, ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, f x₁ x₂ n₁ := fun s₁ s₂ t f ↦ by
    calc ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, ∑ n₁ ∈ t, f x₁ x₂ n₁
        = ∑ x₁ ∈ s₁, ∑ n₁ ∈ t, ∑ x₂ ∈ s₂, f x₁ x₂ n₁ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ n₁ ∈ t, ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, f x₁ x₂ n₁ := Finset.sum_comm
  trans (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ^ 2) *
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁),
        ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
          ((GluingSet11 x₁.1.out.2 x₂.1.out.2 n₁ ((m * D.natAbs - n₁) / 11)).ncard : ℂ)
  · congr 1
    refine (hswap _ _ _ _).trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr (by ext x; simp) fun _ _ ↦
      Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  rw [Finset.mul_sum, grossTraceInterior_11_eq_sum_classPairs hD_neg hD_fund hχ11 hm_pos]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have h1 := interior_sum_11_eq_classPairs hD_neg hD_fund hχ11 hm_pos hn₁
  dsimp only at h1 ⊢
  exact h1

end OptimalEmbeddings11

/-- **Gross (1987), Proposition 6.4 for `N = 11`**: for every negative fundamental discriminant
`D < 0` with `χ_D(11) = -1` and every `m : ℕ`, the `q^m`-coefficient of the Gross height-pairing
modular form `grossTheta11` at `(emb1 D / 4, emb2 D / 6)` equals `grossTraceRHS 11 hD_fund m`. -/
theorem coeff11_grossTheta11_eq_grossTraceRHS {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) (m : ℕ) :
    TauTrack.GrossZagier.coeff11 m
        (TauTrack.GrossZagier.grossTheta11
          ((TauTrack.GrossZagier.emb1 D : ℚ) / 4)
          ((TauTrack.GrossZagier.emb2 D : ℚ) / 6)) =
      TauTrack.GrossZagier.GrossTraceLocal.grossTraceRHS 11 hD_fund m := by
  have : Fact (¬ IsSquare (D : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by
    have h0 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
    have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    linarith⟩
  exact coeff11_grossTheta11_eq_grossTraceRHS_aux hD_neg hD_fund hχ11 m

end TauTrack.GrossZagier.GrossHeightPrime
