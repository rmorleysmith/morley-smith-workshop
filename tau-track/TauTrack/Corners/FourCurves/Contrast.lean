import TauTrack.Corners.FourCurves.Stabilisers

/-!
# Contrast: the four curves away from the corners

At every principal CM point `τ² + bτ + c = 0` (`D = b² − 4c < 0`) the four curves `E × 0`, `0 × E`,
`Δ`, `Γ_τ` are a `ℤ`-basis of `NS(E_τ × E_τ)`, of rank 4. What singles out the corners is the fourth
curve: it can be taken to be the graph of an automorphism only when `D = −3` or `D = −4`.

* `prinPoint b c = (−b + √(4c − b²) i)/2`, `prinPoint_root`, `prinPoint_im_pos`: the principal CM
  point exists for every `b² < 4c`.
* `fourCurvesBasis`, `coe_fourCurvesBasis`, `finrank_nsPrin`: **the four curves are a `ℤ`-basis of
  `NS`; the Picard number is 4 at every CM point.**
* `degree_of_mem`, `four_mul_degree`: for `α = m + nτ ∈ End(E_τ)`, **`deg α = m² − bmn + cn²` and
  `4 deg α = (2m − bn)² + |D| n²`**; `degree_ge`: **`4 deg α ≥ |D|` for `α ∉ ℤ`**.
* `aut_iff`: **for `|D| > 4`, `Aut(E_τ) = {±1}`.**
* `span_graph_eq_iff`: **for `α ∈ End(E_τ)`, `E × 0`, `0 × E`, `Δ`, `Γ_α` span `NS` iff `α ≡ ±τ` modulo
  `ℤ`** (the `τ`-coefficient `n` is `±1`); then `deg α ≥ |D|/4`.
* `exists_aut_graph_basis_iff`: **the fourth curve can be the graph of an automorphism iff
  `D ∈ {−3, −4}`.**
* `orbit_corner_iff`: **`τ ∈ ℍ` lies on the `SL₂(ℤ)`-orbit of `i` or `ρ` iff `D ∈ {−3, −4}`**, through
  `Stab(τ) ≅ Aut(E_τ)` (`Stabilisers.lean`) and TauCeti's stabiliser orders.
* `gram_fourCurves_seven`, `det_gram_fourCurves_seven`, `aut_seven`: at `D = −7`
  (`τ² + τ + 2 = 0`) the Gram matrix is `[[0,1,1,2],[1,0,1,1],[1,1,0,4],[2,1,4,0]]` of determinant
  `−7`, `Γ_τ` is the graph of an isogeny of degree 2, `Δ·Γ_τ = deg(1 − τ) = 4`, and
  `Aut(E_τ) = {±1}`.
-/

namespace TauTrack.Corners.FourCurves

open TauTrack.S42 TauTrack.S43 TauTrack.S51 TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Sum Complex
  UpperHalfPlane MulAction
open scoped MatrixGroups

variable {b c : ℤ} {τ : ℂ}

/-! ### The principal CM point -/

/-- `(−b + √(4c − b²) i)/2`, the root of `x² + bx + c` in `ℍ`. -/
noncomputable def prinPoint (b c : ℤ) : ℂ :=
  -(b : ℂ) / 2 + ((Real.sqrt (4 * c - b ^ 2) : ℝ) : ℂ) / 2 * Complex.I

theorem prinPoint_root (hD : b ^ 2 < 4 * c) :
    prinPoint b c ^ 2 + b * prinPoint b c + c = 0 := by
  have hs : Real.sqrt (4 * c - b ^ 2) ^ 2 = 4 * c - b ^ 2 := by
    rw [Real.sq_sqrt]
    have : ((b : ℝ)) ^ 2 < 4 * c := by exact_mod_cast hD
    linarith
  have hs' : ((Real.sqrt (4 * c - b ^ 2) : ℝ) : ℂ) ^ 2 = 4 * c - b ^ 2 := by
    exact_mod_cast hs
  simp only [prinPoint]
  linear_combination ((Real.sqrt (4 * c - b ^ 2) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4 : ℂ) * hs'

theorem prinPoint_im (b c : ℤ) : (prinPoint b c).im = Real.sqrt (4 * c - b ^ 2) / 2 := by
  simp [prinPoint]

theorem prinPoint_im_pos (hD : b ^ 2 < 4 * c) : 0 < (prinPoint b c).im := by
  rw [prinPoint_im]
  have : (0 : ℝ) < 4 * c - b ^ 2 := by
    have : ((b : ℝ)) ^ 2 < 4 * c := by exact_mod_cast hD
    linarith
  positivity

/-! ### The four curves are a basis -/

theorem fourCurves_mem (i : Fin 4) : fourCurves b c i ∈ nsPrin b c := by
  rw [← span_fourCurves, algPrin]
  apply Submodule.subset_span
  fin_cases i <;> simp [fourCurves]

/-- The coefficients of `fourCurves_coeffs`. -/
def nsCoeff (_b c : ℤ) (x : L6) : Fin 4 → ℤ :=
  ![x (inl 1) - x (inl 2) + x (inl 0), x (inr 1) - x (inl 2) + c * x (inl 0), x (inl 2), -x (inl 0)]

/-- The coordinates of `NS` in the four curves. -/
def nsCoord (b c : ℤ) : nsPrin b c ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun x := nsCoeff b c x.1
  map_add' x y := by
    ext i; fin_cases i <;> simp [nsCoeff] <;> ring
  map_smul' m x := by
    ext i; fin_cases i <;> simp [nsCoeff] <;> ring
  invFun g := ⟨∑ i, g i • fourCurves b c i,
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (fourCurves_mem i)⟩
  left_inv x := by
    apply Subtype.ext
    simp only [Fin.sum_univ_four]
    conv_rhs => rw [fourCurves_coeffs x.2]
    rfl
  right_inv g := by
    ext i
    fin_cases i <;>
      simp [nsCoeff, Fin.sum_univ_four, fourCurves, classEx0_eq, class0xE_eq, classDiag_eq,
        classGraphTau_eq] <;> ring

/-- **The four curves are a `ℤ`-basis of `NS(E_τ × E_τ)`.** -/
noncomputable def fourCurvesBasis (b c : ℤ) : Module.Basis (Fin 4) ℤ (nsPrin b c) :=
  Module.Basis.ofEquivFun (nsCoord b c)

theorem coe_fourCurvesBasis (i : Fin 4) : (fourCurvesBasis b c i : L6) = fourCurves b c i := by
  rw [fourCurvesBasis, Module.Basis.coe_ofEquivFun]
  change ∑ j, (Pi.single i (1 : ℤ) : Fin 4 → ℤ) j • fourCurves b c j = _
  simp [Pi.single_apply]

/-- **The Picard number of `E_τ × E_τ` is 4.** -/
theorem finrank_nsPrin : Module.finrank ℤ (nsPrin b c) = 4 := by
  rw [(nsCoord b c).finrank_eq, Module.finrank_fin_fun]

/-! ### Degrees of endomorphisms -/

theorem coords_of_mem (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) {v : Fin 4 → ℤ}
    (hv : v ∈ homLattice τ τ) : v 2 = -c * v 1 ∧ v 3 = v 0 - b * v 1 := by
  have e := (mem_homLattice_principal hτ h v).mp hv
  constructor
  · have := congrFun e 2
    simp [tauHom] at this
    rw [this]; ring
  · have := congrFun e 3
    simp [tauHom] at this
    rw [this]; ring

/-- **`deg(m + nτ) = m² − bmn + cn²`**, the principal form. -/
theorem degree_of_mem (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) {v : Fin 4 → ℤ}
    (hv : v ∈ homLattice τ τ) : degree v = v 0 ^ 2 - b * v 0 * v 1 + c * v 1 ^ 2 := by
  obtain ⟨h2, h3⟩ := coords_of_mem hτ h hv
  simp only [degree]
  rw [h2, h3]
  ring

/-- **`4 deg α = (2m − bn)² + |D| n²`.** -/
theorem four_mul_degree (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) {v : Fin 4 → ℤ}
    (hv : v ∈ homLattice τ τ) :
    4 * degree v = (2 * v 0 - b * v 1) ^ 2 + (4 * c - b ^ 2) * v 1 ^ 2 := by
  rw [degree_of_mem hτ h hv]
  ring

/-- **`4 deg α ≥ |D|` for `α ∉ ℤ`.** -/
theorem degree_ge (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) {v : Fin 4 → ℤ}
    (hv : v ∈ homLattice τ τ) (hn : v 1 ≠ 0) : 4 * c - b ^ 2 ≤ 4 * degree v := by
  rw [four_mul_degree hτ h hv]
  have hD := discr_neg hτ h
  have h1 : 1 ≤ v 1 ^ 2 := by
    have := sq_pos_of_ne_zero hn
    omega
  nlinarith [sq_nonneg (2 * v 0 - b * v 1)]

/-- Integers act as `(m, 0, 0, m)`. -/
theorem eq_of_v1_eq_zero (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) {v : Fin 4 → ℤ}
    (hv : v ∈ homLattice τ τ) (hn : v 1 = 0) : v = ![v 0, 0, 0, v 0] := by
  obtain ⟨h2, h3⟩ := coords_of_mem hτ h hv
  ext i
  fin_cases i <;> simp [h2, h3, hn]

/-- The degree-one integers are `±1`. -/
theorem eq_one_or_neg_one (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) {v : Fin 4 → ℤ}
    (hv : v ∈ homLattice τ τ) (hn : v 1 = 0) (hd : degree v = 1) :
    v = ![1, 0, 0, 1] ∨ v = ![-1, 0, 0, -1] := by
  have e := eq_of_v1_eq_zero hτ h hv hn
  have hd' : v 0 * v 0 = 1 := by
    rw [e] at hd; simpa [degree] using hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd' with ⟨h1, -⟩ | ⟨h1, -⟩
  · left; rw [e, h1]
  · right; rw [e, h1]

/-- **For `|D| > 4`, `Aut(E_τ) = {±1}`.** -/
theorem aut_iff (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) (hD : 4 < 4 * c - b ^ 2)
    (v : Fin 4 → ℤ) :
    (v ∈ homLattice τ τ ∧ degree v = 1) ↔ v = ![1, 0, 0, 1] ∨ v = ![-1, 0, 0, -1] := by
  constructor
  · rintro ⟨hv, hd⟩
    by_cases hn : v 1 = 0
    · exact eq_one_or_neg_one hτ h hv hn hd
    · have := degree_ge hτ h hv hn
      omega
  · rintro (rfl | rfl)
    · refine ⟨(mem_homLattice_principal hτ h _).mpr ?_, by simp [degree]⟩
      ext i; fin_cases i <;> simp [tauHom]
    · refine ⟨(mem_homLattice_principal hτ h _).mpr ?_, by simp [degree]⟩
      ext i; fin_cases i <;> simp [tauHom]

/-- `|D| ≥ 3`: `|D| > 0` and `|D| ≡ 0, 3 mod 4`. -/
theorem discr_ge_three (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) : 3 ≤ 4 * c - b ^ 2 := by
  have hD' : 0 < 4 * c - b ^ 2 := by linarith [discr_neg hτ h]
  rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have e : 4 * c - (k + k) ^ 2 = 4 * (c - k ^ 2) := by ring
    rw [e] at hD' ⊢
    generalize k ^ 2 = K at *
    omega
  · have e : 4 * c - (2 * k + 1) ^ 2 = 4 * (c - k ^ 2 - k) - 1 := by ring
    rw [e] at hD' ⊢
    generalize k ^ 2 = K at *
    omega

/-- **A degree-one endomorphism outside `ℤ` exists iff `D ∈ {−3, −4}`.** -/
theorem exists_aut_iff (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) :
    (∃ v ∈ homLattice τ τ, degree v = 1 ∧ v 1 ≠ 0) ↔ 4 * c - b ^ 2 = 3 ∨ 4 * c - b ^ 2 = 4 := by
  have hD := discr_neg hτ h
  constructor
  · rintro ⟨v, hv, hd, hn⟩
    have hle := degree_ge hτ h hv hn
    rw [hd] at hle
    have hD' : 0 < 4 * c - b ^ 2 := by linarith
    rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have e : 4 * c - (k + k) ^ 2 = 4 * (c - k ^ 2) := by ring
      rw [e] at hle hD' ⊢
      generalize k ^ 2 = K at *
      omega
    · have e : 4 * c - (2 * k + 1) ^ 2 = 4 * (c - k ^ 2 - k) - 1 := by ring
      rw [e] at hle hD' ⊢
      generalize k ^ 2 = K at *
      omega
  · intro hc
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (2 * k - b) ^ 2 + (4 * c - b ^ 2) = 4 := by
      rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨k, ?_⟩
        rcases hc with hc | hc
        · exfalso
          have e : 4 * c - (k + k) ^ 2 = 4 * (c - k ^ 2) := by ring
          rw [e] at hc
          omega
        · rw [hc]; ring
      · refine ⟨k, ?_⟩
        rcases hc with hc | hc
        · rw [hc]; ring
        · exfalso
          have e : 4 * c - (2 * k + 1) ^ 2 = 4 * (c - k ^ 2 - k) - 1 := by ring
          rw [e] at hc
          omega
    refine ⟨![k, 1, -c, k - b], (mem_homLattice_principal hτ h _).mpr ?_, ?_, by simp⟩
    · ext i; fin_cases i <;> simp [tauHom, sub_eq_add_neg]
    · have : 4 * degree ![k, 1, -c, k - b] = 4 := by
        simp only [degree, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination hk
      omega

/-! ### Which graphs complete the basis -/

theorem graphClass_mem_nsPrin (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) {v : Fin 4 → ℤ}
    (hv : v ∈ homLattice τ τ) : graphClass v ∈ nsPrin b c := by
  obtain ⟨h2, h3⟩ := coords_of_mem hτ h hv
  rw [mem_nsPrin, graphClass_eq]
  simp [h2, h3]
  ring

/-- **`E × 0`, `0 × E`, `Δ`, `Γ_α` span `NS` iff the `τ`-coefficient of `α` is `±1`.** -/
theorem span_graph_eq_iff (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) {v : Fin 4 → ℤ}
    (hv : v ∈ homLattice τ τ) :
    Submodule.span ℤ {classEx0, class0xE, classDiag, graphClass v} = nsPrin b c ↔
      v 1 = 1 ∨ v 1 = -1 := by
  set S : Set L6 := {classEx0, class0xE, classDiag, graphClass v}
  have hg := graphClass_mem_nsPrin hτ h hv
  have hx12 : graphClass v (inl 0) = -v 1 := by rw [graphClass_eq]; rfl
  constructor
  · intro hS
    have hle : Submodule.span ℤ S ≤ Submodule.comap
        (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℤ) (inl 0)) (Ideal.span {v 1}) := by
      rw [Submodule.span_le]
      intro x hx
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_proj, Function.eval,
        Ideal.mem_span_singleton]
      rcases hx with rfl | rfl | rfl | rfl
      · simp [classEx0_eq]
      · simp [class0xE_eq]
      · simp [classDiag_eq]
      · rw [hx12]; exact dvd_neg.mpr dvd_rfl
    have hmem : classGraphTau b c ∈ Submodule.span ℤ S := by
      rw [hS, ← span_fourCurves]
      exact Submodule.subset_span (by simp)
    have hd := hle hmem
    simp only [Submodule.mem_comap, LinearMap.coe_proj, Function.eval,
      Ideal.mem_span_singleton, classGraphTau_eq] at hd
    have hd' : v 1 ∣ 1 := by simpa using hd
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd')
  · intro hn
    have hnn : v 1 * v 1 = 1 := by rcases hn with hn | hn <;> rw [hn] <;> norm_num
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact fourCurves_mem 0
      · exact fourCurves_mem 1
      · exact fourCurves_mem 2
      · exact hg
    · rw [← span_fourCurves, algPrin, Submodule.span_le]
      have hE : classEx0 ∈ Submodule.span ℤ S := Submodule.subset_span (by simp [S])
      have hF : class0xE ∈ Submodule.span ℤ S := Submodule.subset_span (by simp [S])
      have hΔ : classDiag ∈ Submodule.span ℤ S := Submodule.subset_span (by simp [S])
      have hG : graphClass v ∈ Submodule.span ℤ S := Submodule.subset_span (by simp [S])
      have key := fourCurves_coeffs hg
      have h2 := (congrArg (· ∈ Submodule.span ℤ S) key).mp hG
      have hrest := (Submodule.add_mem_iff_right _
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hE)
          (Submodule.smul_mem _ _ hF)) (Submodule.smul_mem _ _ hΔ))).mp h2
      rw [hx12, neg_neg] at hrest
      have hT : classGraphTau b c ∈ Submodule.span ℤ S := by
        have := Submodule.smul_mem _ (v 1) hrest
        rwa [smul_smul, hnn, one_smul] at this
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hE
      · exact hF
      · exact hΔ
      · exact hT

/-- **The fourth curve can be the graph of an automorphism iff `D ∈ {−3, −4}`.** -/
theorem exists_aut_graph_basis_iff (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) :
    (∃ v ∈ homLattice τ τ, degree v = 1 ∧
        Submodule.span ℤ {classEx0, class0xE, classDiag, graphClass v} = nsPrin b c) ↔
      4 * c - b ^ 2 = 3 ∨ 4 * c - b ^ 2 = 4 := by
  rw [← exists_aut_iff hτ h]
  constructor
  · rintro ⟨v, hv, hd, hS⟩
    refine ⟨v, hv, hd, ?_⟩
    rcases (span_graph_eq_iff hτ h hv).mp hS with h1 | h1 <;> rw [h1] <;> norm_num
  · rintro ⟨v, hv, hd, hn⟩
    -- a degree-one `v = m + nτ` has `4 = (2m − bn)² + |D| n² ≥ 3 n²`, so `n = ±1`
    refine ⟨v, hv, hd, (span_graph_eq_iff hτ h hv).mpr ?_⟩
    have h4 := four_mul_degree hτ h hv
    rw [hd] at h4
    have hD := discr_neg hτ h
    have hsq : v 1 ^ 2 ≤ 1 := by
      have h3 := discr_ge_three hτ h
      nlinarith [sq_nonneg (2 * v 0 - b * v 1), sq_nonneg (v 1)]
    have : v 1 ^ 2 = 1 := by
      have := sq_pos_of_ne_zero hn
      omega
    have hf : (v 1 - 1) * (v 1 + 1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp hf with h1 | h1
    · left; linarith
    · right; linarith

/-! ### The corners are `D = −3, −4` -/

theorem one_mem_aut (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) :
    ![1, 0, 0, 1] ∈ homLattice τ τ ∧ degree ![1, 0, 0, 1] = 1 := by
  refine ⟨(mem_homLattice_principal hτ h _).mpr ?_, by simp [degree]⟩
  ext i; fin_cases i <;> simp [tauHom]

theorem neg_one_mem_aut (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) :
    ![-1, 0, 0, -1] ∈ homLattice τ τ ∧ degree ![-1, 0, 0, -1] = 1 := by
  refine ⟨(mem_homLattice_principal hτ h _).mpr ?_, by simp [degree]⟩
  ext i; fin_cases i <;> simp [tauHom]

/-- **`τ ∈ ℍ` with `τ² + bτ + c = 0` lies on the `SL₂(ℤ)`-orbit of `i` or of `ρ` iff `D ∈ {−3, −4}`.**
Through `Stab(τ) ≅ Aut(E_τ)` and the stabiliser orders 4, 6 on the corner orbits and 2 elsewhere. -/
theorem orbit_corner_iff (z : ℍ) (h : (z : ℂ) ^ 2 + b * z + c = 0) :
    ((⟦z⟧ : orbitRel.Quotient SL(2, ℤ) ℍ) = ⟦UpperHalfPlane.I⟧ ∨
        (⟦z⟧ : orbitRel.Quotient SL(2, ℤ) ℍ) = ⟦ρ⟧) ↔
      4 * c - b ^ 2 = 3 ∨ 4 * c - b ^ 2 = 4 := by
  have hτ : (z : ℂ).im ≠ 0 := by rw [coe_im]; exact z.im_pos.ne'
  set A : Set (Fin 4 → ℤ) := {v | v ∈ homLattice (z : ℂ) z ∧ degree v = 1} with hA
  have hcardA : Nat.card (stabilizer SL(2, ℤ) z) = A.ncard := by
    rw [Nat.card_congr (stabilizerEquivAut z), ← Nat.card_coe_set_eq]
    rfl
  have d01 : (![1, 0, 0, 1] : Fin 4 → ℤ) ≠ ![-1, 0, 0, -1] := by
    intro e; have := congrFun e 0; simp at this
  constructor
  · intro hor
    by_contra hD
    have hsub : A ⊆ {![1, 0, 0, 1], ![-1, 0, 0, -1]} := by
      rintro v ⟨hv, hd⟩
      by_cases hn : v 1 = 0
      · exact eq_one_or_neg_one hτ h hv hn hd
      · exact absurd ((exists_aut_iff hτ h).mp ⟨v, hv, hd, hn⟩) hD
    have hle : A.ncard ≤ 2 := by
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_pair d01] at this
    rcases hor with hor | hor
    · have := TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_I hor
      omega
    · have := TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_ρ hor
      omega
  · intro hD
    by_contra hor
    push Not at hor
    obtain ⟨w, hw, hdw, hn⟩ := (exists_aut_iff hτ h).mpr hD
    have h2 : A.ncard = 2 := by
      rw [← hcardA]
      exact TauCeti.ModularGroup.card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ z hor.1 hor.2
    have hfin : A.Finite := Set.finite_of_ncard_ne_zero (by omega)
    have hsub : ({![1, 0, 0, 1], ![-1, 0, 0, -1], w} : Set (Fin 4 → ℤ)) ⊆ A := by
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact one_mem_aut hτ h
      · exact neg_one_mem_aut hτ h
      · exact ⟨hw, hdw⟩
    have h3 : ({![1, 0, 0, 1], ![-1, 0, 0, -1], w} : Set (Fin 4 → ℤ)).ncard = 3 := by
      refine Set.ncard_eq_three.mpr ⟨_, _, _, d01, ?_, ?_, rfl⟩
      · intro e; apply hn; rw [← e]; rfl
      · intro e; apply hn; rw [← e]; rfl
    have := Set.ncard_le_ncard hsub hfin
    omega

/-- **The contrast at `|D| > 4`.** The four curves are still a `ℤ`-basis of `NS`, of rank 4, but no
choice of the fourth curve is the graph of an automorphism: every graph `Γ_α` completing
`E × 0, 0 × E, Δ` to a basis has `deg α ≥ |D|/4 > 1`; in particular `deg τ = c ≥ 2`. -/
theorem contrast (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) (hD : 4 < 4 * c - b ^ 2) :
    Module.finrank ℤ (nsPrin b c) = 4 ∧ algPrin b c = nsPrin b c ∧ degree (tauHom b c) = c ∧
      2 ≤ c ∧ ∀ v ∈ homLattice τ τ,
        Submodule.span ℤ {classEx0, class0xE, classDiag, graphClass v} = nsPrin b c →
          4 * c - b ^ 2 ≤ 4 * degree v ∧ 2 ≤ degree v := by
  refine ⟨finrank_nsPrin, span_fourCurves, degree_tauHom, by nlinarith [sq_nonneg b], ?_⟩
  intro v hv hS
  have hn : v 1 ≠ 0 := by
    rcases (span_graph_eq_iff hτ h hv).mp hS with h1 | h1 <;> rw [h1] <;> norm_num
  have := degree_ge hτ h hv hn
  exact ⟨this, by omega⟩

/-! ### An example: `D = −7` -/

theorem seven_root : prinPoint 1 2 ^ 2 + ((1 : ℤ) : ℂ) * prinPoint 1 2 + ((2 : ℤ) : ℂ) = 0 :=
  prinPoint_root (by norm_num)

theorem seven_im_ne_zero : (prinPoint 1 2).im ≠ 0 := (prinPoint_im_pos (by norm_num)).ne'

/-- At `D = −7`: the four curves span `NS`. -/
theorem integralHodgeConjectureFor_seven :
    IntegralHodgeConjectureFor (hodgeProd _ _ seven_im_ne_zero seven_im_ne_zero) 1 (algPrin 1 2) :=
  integralHodgeConjectureFor_principal seven_im_ne_zero seven_root

/-- **The Gram matrix at `D = −7`.** -/
theorem gram_fourCurves_seven :
    gram (fourCurves 1 2) = !![0, 1, 1, 2; 1, 0, 1, 1; 1, 1, 0, 4; 2, 1, 4, 0] :=
  gram_fourCurves_principal.trans (by norm_num)

theorem det_gram_fourCurves_seven : (gram (fourCurves 1 2)).det = -7 :=
  det_gram_fourCurves_principal.trans (by norm_num)

/-- `Γ_τ` is the graph of an isogeny of degree 2, and `Δ·Γ_τ = deg(1 − τ) = 4`. -/
theorem degree_seven : degree (tauHom 1 2) = 2 ∧ inter classDiag (classGraphTau 1 2) = 4 := by
  refine ⟨degree_tauHom, ?_⟩
  rw [inter_classDiag_classGraphTau]
  simp [degree, tauHom]

/-- `Aut(E_τ) = {±1}` at `D = −7`. -/
theorem aut_seven (v : Fin 4 → ℤ) :
    (v ∈ homLattice (prinPoint 1 2) (prinPoint 1 2) ∧ degree v = 1) ↔
      v = ![1, 0, 0, 1] ∨ v = ![-1, 0, 0, -1] :=
  aut_iff seven_im_ne_zero seven_root (by norm_num) v

/-- The point of `D = −7` is on neither corner orbit. -/
theorem orbit_seven :
    let z : ℍ := ⟨prinPoint 1 2, prinPoint_im_pos (by norm_num)⟩
    (⟦z⟧ : orbitRel.Quotient SL(2, ℤ) ℍ) ≠ ⟦UpperHalfPlane.I⟧ ∧
      (⟦z⟧ : orbitRel.Quotient SL(2, ℤ) ℍ) ≠ ⟦ρ⟧ := by
  intro z
  have := orbit_corner_iff z seven_root
  constructor
  · intro e; have := this.mp (Or.inl e); norm_num at this
  · intro e; have := this.mp (Or.inr e); norm_num at this

end TauTrack.Corners.FourCurves
