module

public import TauTrack.Corners.Embeddings.GrossLink
public import TauTrack.MassFormula.UniformComplete
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The ramified prime ideal `𝔓_i`, the Atkin–Lehner involution, and `p`-part factoring

Let `C : MassFormula.ClassList p c₁ c₃ h` be a class list of the definite quaternion algebra
`B_{p,∞} = ℍ[ℚ, c₁, 0, c₃]` at an odd prime `p`. Because `C.classOf_surjective_unconditional`
already proves that the `h` ideals `C.I i` exhaust all left `C.O 0`-ideal classes, the arithmetic
at the ramified prime `p` falls out without any per-level certificates:

* `glueDual Q`: for any `Q : QuatGlue p c₁ c₃`, the index-`p²` sublattice
  `{x ∈ latt Q.b : ∀ y ∈ latt Q.b, p ∣ 2 qpolar x y / Q.n} = latt (Q.L.A · Q.b)`.
* `ramIdeal C i := glueDual (C.glue i i)` and `dualP C i := glueDual (C.glue 0 i)`:
  `ramIdeal C i` is a star-closed two-sided ideal of `C.O i` of index `p²`, and `dualP C i` is a
  `(C.O 0, C.O i)`-bimodule of index `p²` in `C.I i`.
* `mem_ramIdeal_iff_p_dvd_nrdZ`: **`x ∈ ramIdeal C i ↔ (p : ℤ) ∣ nrdZ x`**. Proved by showing
  that any `x ∈ C.O i \ ramIdeal C i` with `p ∣ nrdZ x` would generate a left `C.O 0`-lattice
  `dualP C i ⊔ (C.I i) x` of index `p · nI(i)²` in `C.O 0`, contradicting
  `[C.O 0 : I_k α] = (qnrd α · nI(k))²`.
* `exists_uniformizer_ramIdeal`: **`∃ π : C.O i, (p : ℤ) ∣ nrdZ π ∧ ¬ (p : ℤ) ^ 2 ∣ nrdZ π`**,
  from the determinant `4 p²` of Gross's ternary lattice `S₁`.
* `alPerm C i` and `alElem C i`: the Atkin–Lehner involution on `Fin h` defined by
  `dualP C i = rmul (C.I (alPerm C i)) (alElem C i)`, satisfying:
  - `rightOrder_dualP`: `rightOrder (dualP C i) = C.O i`,
  - `conj_alElem_mem_iff`: `x ∈ C.O i ↔ alElem C i * x * qinv (alElem C i) ∈ C.O (alPerm C i)`,
  - `rmul_dualP_alElem`: `rmul (dualP C (alPerm C i)) (alElem C i) = rmul (C.I i) (p : ℚ)`,
  - `alPerm_involutive`: `alPerm C (alPerm C i) = i`,
  - `alElem_mul_alElem_eq_unit_mul_p`: `alElem C (alPerm C i) * alElem C i = u * p` (`u ∈ (C.O i)ˣ`),
  - `mul_mem_p_order_of_mem_ramIdeal`: `ramIdeal C i * ramIdeal C i ⊆ p · C.O i`,
  - `mem_p_order_iff_p_sq_dvd_nrdZ`: **`x ∈ p · C.O i ↔ (p : ℤ) ^ 2 ∣ nrdZ x`**.
* `le_dualP_of_p_dvd_relIndex` and `exists_factor_p_part`: Nakayama at `p` (`dualP C i = 𝔓₀ · I_i`)
  shows every left `C.O 0`-lattice `L ≤ C.I i` with `p ∣ [C.I i : L]` satisfies `L ≤ dualP C i`,
  so powers of `alElem` factor out uniquely until `p ∤ [C.I j : L₀]`.
* Arithmetic corollaries:
  - `legendreSym_neg_c_eq_neg_one`: `legendreSym p (-(C.glue i i).c) = -1`,
  - `isEmpty_optEmb_of_jacobiSym_eq_one`: split primes admit no embeddings (`OptEmb = ∅`),
  - `isEmpty_optEmb_of_p_sq_dvd`: discriminants divisible by `p²` admit no optimal embeddings.

Classical (recalled): M. Eichler (1955); M. Deuring (1950); J. Voight, *Quaternion Algebras*,
§13.3, §18.5, and §30.4. No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.Corners.Embeddings

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky
open TauTrack.GrossZagier
open TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.MassFormula TauTrack.MassFormula.Residue

variable {c₁ c₃ : ℚ}

/-! ## Helper lemmas on `qpolar`, `re`, and `EvenQuatGram.A` -/

section BasicHelpers

theorem re_mul_comm (x y : ℍ[ℚ, c₁, 0, c₃]) : (x * y).re = (y * x).re := by
  simp [QuaternionAlgebra.re_mul]
  ring

theorem qpolar_comm (x y : ℍ[ℚ, c₁, 0, c₃]) : qpolar x y = qpolar y x := by
  simp only [qpolar_eq]
  ring

theorem qpolar_self (x : ℍ[ℚ, c₁, 0, c₃]) : qpolar x x = qnrd x := by
  simp only [qpolar_eq, qnrd]
  ring

theorem qpolar_mul_left_adj (o x y : ℍ[ℚ, c₁, 0, c₃]) :
    qpolar (o * x) y = qpolar x (star o * y) := by
  simp only [qpolar, star_mul, star_star]
  rw [mul_assoc, re_mul_comm, ← mul_assoc]

theorem qpolar_mul_right_adj (x o y : ℍ[ℚ, c₁, 0, c₃]) :
    qpolar (x * o) y = qpolar x (y * star o) := by
  simp only [qpolar, star_mul, star_star, mul_assoc]

theorem qpolar_star_left (x y : ℍ[ℚ, c₁, 0, c₃]) :
    qpolar (star x) y = qpolar x (star y) := by
  simp only [qpolar, star_star]
  have h1 : (star x * star y).re = (star (y * x)).re := by rw [star_mul]
  rw [h1, QuaternionAlgebra.re_star, zero_mul, add_zero, re_mul_comm]

theorem qpolar_smul_left (r : ℚ) (x y : ℍ[ℚ, c₁, 0, c₃]) :
    qpolar (r • x) y = r * qpolar x y := by
  simp [qpolar]

theorem qpolar_smul_right (r : ℚ) (x y : ℍ[ℚ, c₁, 0, c₃]) :
    qpolar x (r • y) = r * qpolar x y := by
  rw [qpolar_comm, qpolar_smul_left, qpolar_comm]

theorem qpolar_mul_left (α x y : ℍ[ℚ, c₁, 0, c₃]) :
    qpolar (α * x) (α * y) = qnrd α * qpolar x y := by
  simp [qpolar_eq, qnrd]
  ring

theorem qpolar_conj (α : ℍ[ℚ, c₁, 0, c₃]) (hα : qnrd α ≠ 0) (x y : ℍ[ℚ, c₁, 0, c₃]) :
    qpolar (qinv α * x * α) (qinv α * y * α) = qpolar x y := by
  rw [qpolar_mul_right, qpolar_mul_left, qnrd_qinv, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]

/-- Left translation `α I = {α x : x ∈ I}`. -/
def lmul (α : ℍ[ℚ, c₁, 0, c₃]) (I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  I.map (AddMonoidHom.mulLeft α)

theorem mem_lmul {α y : ℍ[ℚ, c₁, 0, c₃]} {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} :
    y ∈ lmul α I ↔ ∃ x ∈ I, α * x = y := by
  simp [lmul]

theorem latt_mul_left (α : ℍ[ℚ, c₁, 0, c₃]) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) :
    latt (fun r ↦ α * b r) = lmul α (latt b) := by
  ext y
  simp only [mem_lmul]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨ofCoord b x, ⟨x, rfl⟩, ?_⟩
    simp only [ofCoord, Finset.mul_sum, mul_smul_comm]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    simp only [ofCoord, Finset.mul_sum, mul_smul_comm]

theorem gramOf_mul_left (α : ℍ[ℚ, c₁, 0, c₃]) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) :
    gramOf (fun r ↦ α * b r) = qnrd α • gramOf b := by
  ext i j
  simp [gramOf, qpolar_mul_left]

theorem det_gramOf_mul_left (α : ℍ[ℚ, c₁, 0, c₃]) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) :
    (gramOf (fun r ↦ α * b r)).det = qnrd α ^ 4 * (gramOf b).det := by
  rw [gramOf_mul_left, Matrix.det_smul, Fintype.card_fin]

theorem relIndex_lmul_glue {q : ℕ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (Q₀ Q : QuatGlue q c₁ c₃)
    {α : ℍ[ℚ, c₁, 0, c₃]} (hα : α ≠ 0) (hle : lmul α (latt Q.b) ≤ latt Q₀.b) :
    (((lmul α (latt Q.b)).relIndex (latt Q₀.b) : ℕ) : ℚ) = (qnrd α * Q.n / Q₀.n) ^ 2 := by
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast Q.hq.ne_zero
  have hn₀ := Q₀.hn
  have hn := Q.hn
  have hnrd : qnrd α ≠ 0 := qnrd_ne_zero hc₁ hc₃ hα
  rw [← latt_mul_left] at hle ⊢
  have h := relIndex_sq_mul_det Q₀.ofCoord_injective hle (by
    rw [det_gramOf_mul_left, det_gramOf_glue]
    positivity)
  rw [det_gramOf_mul_left, det_gramOf_glue, det_gramOf_glue] at h
  set x := (((latt (fun r ↦ α * Q.b r)).relIndex (latt Q₀.b) : ℕ) : ℚ)
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hsq : x ^ 2 = ((qnrd α * Q.n / Q₀.n) ^ 2) ^ 2 := by
    have hk : (Q₀.n / 2) ^ 4 * (q : ℚ) ^ 2 ≠ 0 := by positivity
    field_simp at h ⊢
    nlinarith [h]
  exact (pow_left_inj₀ hx0 (sq_nonneg _) two_ne_zero).mp hsq

/-- Product subgroup `A · B = closure {a * b : a ∈ A, b ∈ B}`. -/
def mulSubgroup (A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  AddSubgroup.closure {z | ∃ a ∈ A, ∃ b ∈ B, a * b = z}

theorem mul_mem_mulSubgroup {A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {a b : ℍ[ℚ, c₁, 0, c₃]}
    (ha : a ∈ A) (hb : b ∈ B) : a * b ∈ mulSubgroup A B :=
  AddSubgroup.subset_closure ⟨a, ha, b, hb, rfl⟩

/-- `L.A * L.G = N • 1` for an `EvenQuatGram N` with `N ≠ 0`. -/
theorem evenQuatGram_A_mul_G {N : ℕ} (hN : N ≠ 0) (L : EvenQuatGram N) :
    L.A * L.G = Matrix.diagonal fun _ ↦ (N : ℤ) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hGQ : L.G.map (Int.cast : ℤ → ℚ) * ((N : ℚ)⁻¹ • L.A.map (Int.cast : ℤ → ℚ)) = 1 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) L.mul
    simp only [Matrix.map_mul_intCast] at h
    rw [Matrix.mul_smul, h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> simp [hN0]
  have hGdet : (L.G.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [← Int.cast_det, L.det]
    push_cast
    exact pow_ne_zero 2 hN0
  have hGunit : IsUnit (L.G.map (Int.cast : ℤ → ℚ)).det := isUnit_iff_ne_zero.mpr hGdet
  have hinv_eq : (N : ℚ)⁻¹ • L.A.map (Int.cast : ℤ → ℚ) = (L.G.map (Int.cast : ℤ → ℚ))⁻¹ := by
    have h1 := congrArg ((L.G.map (Int.cast : ℤ → ℚ))⁻¹ * ·) hGQ
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGunit, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1
  have hAQ : ((N : ℚ)⁻¹ • L.A.map (Int.cast : ℤ → ℚ)) * L.G.map (Int.cast : ℤ → ℚ) = 1 := by
    rw [hinv_eq, Matrix.nonsing_inv_mul _ hGunit]
  have hAQ' : L.A.map (Int.cast : ℤ → ℚ) * L.G.map (Int.cast : ℤ → ℚ) =
      Matrix.diagonal fun _ ↦ (N : ℚ) := by
    rw [Matrix.smul_mul] at hAQ
    have h1 := congrArg ((N : ℚ) • ·) hAQ
    rw [smul_smul, mul_inv_cancel₀ hN0, one_smul] at h1
    rw [h1]
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  ext i j
  have hij := congrFun (congrFun hAQ' i) j
  rw [← Matrix.map_mul_intCast] at hij
  simp only [Matrix.map_apply, Matrix.diagonal_apply] at hij ⊢
  split_ifs at hij ⊢ <;> exact_mod_cast hij

theorem evenQuatGram_A_isSymm {N : ℕ} (hN : N ≠ 0) (L : EvenQuatGram N) : L.A.IsSymm := by
  have h1 : L.Aᵀ * L.G = Matrix.diagonal fun _ ↦ (N : ℤ) := by
    have h := congrArg Matrix.transpose L.mul
    rw [Matrix.transpose_mul, L.symm.eq, Matrix.diagonal_transpose] at h
    exact h
  have h2 := evenQuatGram_A_mul_G hN L
  have h3 : (L.Aᵀ - L.A) * L.G = 0 := by rw [Matrix.sub_mul, h1, h2, sub_self]
  have h4 := congrArg (· * L.A) h3
  rw [Matrix.mul_assoc, L.mul, Matrix.zero_mul] at h4
  have hN0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hN
  ext i j
  have hij := congrFun (congrFun h4 i) j
  simp only [Matrix.mul_diagonal, Matrix.sub_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
  have hsub : L.A j i - L.A i j = 0 := (mul_eq_zero.mp hij).resolve_right hN0
  exact sub_eq_zero.mp hsub

theorem evenQuatGram_det_A {N : ℕ} (hN : N ≠ 0) (L : EvenQuatGram N) : L.A.det = (N : ℤ) ^ 2 := by
  have h := congrArg Matrix.det L.mul
  rw [Matrix.det_mul, L.det, Matrix.det_diagonal, Fin.prod_univ_four] at h
  have hN2 : (N : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hN)
  apply mul_left_cancel₀ hN2
  linear_combination h

end BasicHelpers

/-! ## The dual lattice `glueDual Q` of index `p²` -/

section GlueDual

variable {p : ℕ} (Q : QuatGlue p c₁ c₃)

/-- The dual sublattice `A · Q.b ⊆ latt Q.b` of index `p²`, cut out by
`∀ y ∈ latt Q.b, p ∣ 2 qpolar x y / Q.n`. -/
def glueDual : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  latt (fun r ↦ ofCoord Q.b (Q.L.A r))

theorem two_qpolar_ofCoord_div_n (v w : Fin 4 → ℤ) :
    2 * qpolar (ofCoord Q.b v) (ofCoord Q.b w) / Q.n = ((v ⬝ᵥ (Q.L.G *ᵥ w) : ℤ) : ℚ) := by
  rw [qpolar_ofCoord]
  simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hg := Q.gram r s
  rw [hg]
  ring

theorem mem_glueDual_iff (x : ℍ[ℚ, c₁, 0, c₃]) :
    x ∈ glueDual Q ↔
      x ∈ latt Q.b ∧ ∀ y ∈ latt Q.b, ∃ k : ℤ, 2 * qpolar x y / Q.n = ((p : ℤ) * k : ℤ) := by
  have hp0 : p ≠ 0 := Q.hq.ne_zero
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp0
  have hAsym : Q.L.A.IsSymm := evenQuatGram_A_isSymm hp0 Q.L
  have hAG : Q.L.A * Q.L.G = Matrix.diagonal fun _ ↦ (p : ℤ) := evenQuatGram_A_mul_G hp0 Q.L
  constructor
  · rintro ⟨u, rfl⟩
    have heq : ofCoord (fun r ↦ ofCoord Q.b (Q.L.A r)) u = ofCoord Q.b (Q.L.A *ᵥ u) := by
      rw [ofCoord_comb (fun _ ↦ rfl), hAsym.eq]
    rw [heq]
    refine ⟨⟨Q.L.A *ᵥ u, rfl⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [two_qpolar_ofCoord_div_n, dotProduct_mulVec_comm_of_isSymm Q.L.symm,
      Matrix.mulVec_mulVec, Q.L.mul]
    refine ⟨w ⬝ᵥ u, ?_⟩
    have hdot : w ⬝ᵥ ((Matrix.diagonal fun _ ↦ (p : ℤ)) *ᵥ u) = (p : ℤ) * (w ⬝ᵥ u) := by
      simp [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, mul_left_comm]
    rw [hdot]
  · rintro ⟨⟨v, rfl⟩, hdvd⟩
    have hGv : ∀ s : Fin 4, (p : ℤ) ∣ (Q.L.G *ᵥ v) s := by
      intro s
      obtain ⟨k, hk⟩ := hdvd (ofCoord Q.b (Pi.single s 1)) ⟨Pi.single s 1, rfl⟩
      rw [two_qpolar_ofCoord_div_n, dotProduct_mulVec_comm_of_isSymm Q.L.symm,
        single_dotProduct, one_mul] at hk
      have hk' : (Q.L.G *ᵥ v) s = (p : ℤ) * k := by exact_mod_cast hk
      exact ⟨k, hk'⟩
    choose u hu using hGv
    have hGvu : Q.L.G *ᵥ v = (p : ℤ) • u := funext fun s ↦ by simp [hu s]
    have hv : v = Q.L.A *ᵥ u := by
      have h1 := congrArg (Q.L.A *ᵥ ·) hGvu
      rw [Matrix.mulVec_mulVec, hAG, Matrix.mulVec_smul] at h1
      funext r
      have hr := congrFun h1 r
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hr
      exact mul_left_cancel₀ hpZ hr
    refine ⟨u, ?_⟩
    rw [ofCoord_comb (fun _ ↦ rfl), hAsym.eq, ← hv]

theorem glueDual_le : glueDual Q ≤ latt Q.b :=
  fun x hx ↦ ((mem_glueDual_iff Q x).mp hx).1

theorem relIndex_glueDual : (glueDual Q).relIndex (latt Q.b) = p ^ 2 := by
  have hp0 : p ≠ 0 := Q.hq.ne_zero
  have hdet : Q.L.A.det = (p : ℤ) ^ 2 := evenQuatGram_det_A hp0 Q.L
  have hdet0 : Q.L.A.det ≠ 0 := by rw [hdet]; exact pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp0)
  rw [glueDual, relIndex_latt Q.ofCoord_injective (fun _ ↦ rfl) hdet0, hdet]
  simp [Int.natAbs_pow]

theorem rmul_p_le_glueDual : rmul (latt Q.b) (p : ℚ) ≤ glueDual Q := by
  intro z hz
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := mem_rmul.mp hz
  rw [mem_glueDual_iff]
  have hmul : ofCoord Q.b v * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = ofCoord Q.b ((p : ℤ) • v) := by
    rw [QuaternionAlgebra.mul_coe_eq_smul]
    simp [ofCoord, Finset.smul_sum, smul_smul]
  rw [hmul]
  refine ⟨⟨(p : ℤ) • v, rfl⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  rw [two_qpolar_ofCoord_div_n, smul_dotProduct, smul_eq_mul]
  exact ⟨v ⬝ᵥ (Q.L.G *ᵥ w), rfl⟩

end GlueDual

/-! ## `ramIdeal C i` and `dualP C i` -/

section RamifiedIdeal

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

theorem hp_prime (C : ClassList p c₁ c₃ h) : p.Prime := (C.glue 0 0).hq
theorem hp_ne_two (C : ClassList p c₁ c₃ h) : p ≠ 2 := (C.glue 0 0).hq2
theorem hp_pos (C : ClassList p c₁ c₃ h) : 0 < p := (hp_prime C).pos
theorem hp_ne_zero (C : ClassList p c₁ c₃ h) : p ≠ 0 := (hp_prime C).ne_zero
theorem hp_int_prime (C : ClassList p c₁ c₃ h) : Prime (p : ℤ) :=
  Nat.prime_iff_prime_int.mp (hp_prime C)

theorem not_p_dvd_two (C : ClassList p c₁ c₃ h) : ¬ (p : ℤ) ∣ 2 := by
  intro hd
  have h1 : p ∣ 2 := Int.natCast_dvd_natCast.mp hd
  have h2 := Nat.le_of_dvd (by norm_num) h1
  have h3 := (hp_prime C).two_le
  have h4 := hp_ne_two C
  omega

/-- The unique prime ideal of `C.O i` above `p`:
`𝔓_i = {x ∈ C.O i : ∀ y ∈ C.O i, p ∣ trd(x ȳ)}`. -/
def ramIdeal (i : Fin h) : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  glueDual (C.glue i i)

/-- The canonical index-`p²` sublattice `𝔓₀ · I_i = I_i · 𝔓_i` of `C.I i`. -/
def dualP (i : Fin h) : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  glueDual (C.glue 0 i)

theorem mem_ramIdeal_iff (i : Fin h) (x : ℍ[ℚ, c₁, 0, c₃]) :
    x ∈ ramIdeal C i ↔
      x ∈ C.O i ∧ ∀ y ∈ C.O i, ∃ k : ℤ, 2 * qpolar x y = ((p : ℤ) * k : ℤ) := by
  rw [ramIdeal, mem_glueDual_iff, C.latt_glue_diag i, C.n_glue_diag i]
  simp only [div_one]
  rfl

theorem mem_dualP_iff (i : Fin h) (x : ℍ[ℚ, c₁, 0, c₃]) :
    x ∈ dualP C i ↔
      x ∈ C.I i ∧ ∀ y ∈ C.I i, ∃ k : ℤ, 2 * qpolar x y / C.nI i = ((p : ℤ) * k : ℤ) := by
  rw [dualP, mem_glueDual_iff, C.latt_glue_zero i, C.n_glue_zero i]

theorem ramIdeal_le (i : Fin h) : ramIdeal C i ≤ (C.O i).toAddSubgroup := by
  rw [ramIdeal, ← C.latt_glue_diag i]
  exact glueDual_le _

theorem dualP_le (i : Fin h) : dualP C i ≤ C.I i := by
  rw [dualP, ← C.latt_glue_zero i]
  exact glueDual_le _

theorem relIndex_ramIdeal (i : Fin h) :
    (ramIdeal C i).relIndex (C.O i).toAddSubgroup = p ^ 2 := by
  rw [ramIdeal, ← C.latt_glue_diag i]
  exact relIndex_glueDual _

theorem relIndex_dualP (i : Fin h) : (dualP C i).relIndex (C.I i) = p ^ 2 := by
  rw [dualP, ← C.latt_glue_zero i]
  exact relIndex_glueDual _

theorem rmul_p_le_ramIdeal (i : Fin h) :
    rmul (C.O i).toAddSubgroup (p : ℚ) ≤ ramIdeal C i := by
  rw [ramIdeal, ← C.latt_glue_diag i]
  exact rmul_p_le_glueDual _

theorem rmul_p_le_dualP (i : Fin h) : rmul (C.I i) (p : ℚ) ≤ dualP C i := by
  rw [dualP, ← C.latt_glue_zero i]
  exact rmul_p_le_glueDual _

theorem p_mem_ramIdeal (i : Fin h) : ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ ramIdeal C i := by
  have h1 : (1 : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈
      rmul (C.O i).toAddSubgroup (p : ℚ) := mul_mem_rmul (C.O i).one_mem _
  rw [one_mul] at h1
  exact rmul_p_le_ramIdeal C i h1

theorem ramIdeal_mul_left (i : Fin h) {o x : ℍ[ℚ, c₁, 0, c₃]} (ho : o ∈ C.O i)
    (hx : x ∈ ramIdeal C i) : o * x ∈ ramIdeal C i := by
  rw [mem_ramIdeal_iff] at hx ⊢
  refine ⟨(C.O i).mul_mem ho hx.1, fun y hy ↦ ?_⟩
  rw [qpolar_mul_left_adj]
  exact hx.2 (star o * y) ((C.O i).mul_mem (C.star_mem i o ho) hy)

theorem ramIdeal_mul_right (i : Fin h) {x o : ℍ[ℚ, c₁, 0, c₃]} (hx : x ∈ ramIdeal C i)
    (ho : o ∈ C.O i) : x * o ∈ ramIdeal C i := by
  rw [mem_ramIdeal_iff] at hx ⊢
  refine ⟨(C.O i).mul_mem hx.1 ho, fun y hy ↦ ?_⟩
  rw [qpolar_mul_right_adj]
  exact hx.2 (y * star o) ((C.O i).mul_mem hy (C.star_mem i o ho))

theorem ramIdeal_star (i : Fin h) {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ∈ ramIdeal C i) :
    star x ∈ ramIdeal C i := by
  rw [mem_ramIdeal_iff] at hx ⊢
  refine ⟨C.star_mem i x hx.1, fun y hy ↦ ?_⟩
  rw [qpolar_star_left]
  exact hx.2 (star y) (C.star_mem i y hy)

theorem dualP_mul_left (i : Fin h) {o x : ℍ[ℚ, c₁, 0, c₃]} (ho : o ∈ C.O 0)
    (hx : x ∈ dualP C i) : o * x ∈ dualP C i := by
  rw [mem_dualP_iff] at hx ⊢
  refine ⟨C.left_mul i o ho x hx.1, fun y hy ↦ ?_⟩
  rw [qpolar_mul_left_adj]
  exact hx.2 (star o * y) (C.left_mul i _ (C.star_mem 0 o ho) y hy)

theorem dualP_mul_right (i : Fin h) {x o : ℍ[ℚ, c₁, 0, c₃]} (hx : x ∈ dualP C i)
    (ho : o ∈ C.O i) : x * o ∈ dualP C i := by
  rw [mem_dualP_iff] at hx ⊢
  refine ⟨C.right_mul i x hx.1 o ho, fun y hy ↦ ?_⟩
  rw [qpolar_mul_right_adj]
  exact hx.2 (y * star o) (C.right_mul i y hy _ (C.star_mem i o ho))

theorem mul_mem_dualP_of_mem_ramIdeal (i : Fin h) {y x : ℍ[ℚ, c₁, 0, c₃]} (hy : y ∈ C.I i)
    (hx : x ∈ ramIdeal C i) : y * x ∈ dualP C i := by
  rw [mem_ramIdeal_iff] at hx
  rw [mem_dualP_iff]
  refine ⟨C.right_mul i y hy x hx.1, fun y' hy' ↦ ?_⟩
  have h1 : 2 * qpolar (y * x) y' / C.nI i =
      2 * qpolar x (star (C.s i • (star y' * y))) := by
    have hs : C.s i = (C.nI i : ℚ)⁻¹ := by
      have := C.s_mul i
      have hn := C.nI_ne i
      field_simp at this ⊢
      linarith
    rw [qpolar_mul_left_adj, StarModule.star_smul, star_trivial (C.s i), star_mul, star_star,
      qpolar_smul_right, hs]
    ring
  rw [h1]
  exact hx.2 _ (C.star_mem i _ (C.star_mul i y' hy' y hy))

theorem star_mul_mem_ramIdeal_of_mem_dualP (i : Fin h) {y z : ℍ[ℚ, c₁, 0, c₃]}
    (hy : y ∈ C.I i) (hz : z ∈ dualP C i) : C.s i • (star y * z) ∈ ramIdeal C i := by
  rw [mem_dualP_iff] at hz
  rw [mem_ramIdeal_iff]
  refine ⟨C.star_mul i y hy z hz.1, fun o ho ↦ ?_⟩
  have h1 : 2 * qpolar (C.s i • (star y * z)) o = 2 * qpolar z (y * o) / C.nI i := by
    have hs : C.s i = (C.nI i : ℚ)⁻¹ := by
      have := C.s_mul i
      have hn := C.nI_ne i
      field_simp at this ⊢
      linarith
    rw [qpolar_smul_left, qpolar_mul_left_adj, star_star, hs]
    ring
  rw [h1]
  exact hz.2 (y * o) (C.right_mul i y hy o ho)

theorem ramIdeal_zero_mul_mem_dualP (i : Fin h) {x y : ℍ[ℚ, c₁, 0, c₃]}
    (hx : x ∈ ramIdeal C 0) (hy : y ∈ C.I i) : x * y ∈ dualP C i := by
  rw [mem_ramIdeal_iff] at hx
  rw [mem_dualP_iff]
  refine ⟨C.left_mul i x hx.1 y hy, fun y' hy' ↦ ?_⟩
  have h1 : 2 * qpolar (x * y) y' / C.nI i = 2 * qpolar x (C.s i • (y' * star y)) := by
    have hs : C.s i = (C.nI i : ℚ)⁻¹ := by
      have := C.s_mul i
      have hn := C.nI_ne i
      field_simp at this ⊢
      linarith
    rw [qpolar_mul_right_adj, qpolar_smul_right, hs]
    ring
  rw [h1]
  exact hx.2 _ (C.mul_star i y' hy' y hy)

theorem dualP_isLeftLattice (i : Fin h) : IsLeftLattice (C.O 0) (dualP C i) := by
  obtain ⟨_, d, hd, hdO, _⟩ := C.isLeftLattice i
  refine ⟨fun o ho x hx ↦ dualP_mul_left C i ho hx, p * d, Nat.mul_pos (hp_pos C) hd, ?_, ?_⟩
  · intro x hx
    have h1 : (d : ℚ) • x ∈ C.I i := hdO x hx
    have h2 : ((d : ℚ) • x) * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ dualP C i :=
      rmul_p_le_dualP C i (mul_mem_rmul h1 _)
    have heq : ((p * d : ℕ) : ℚ) • x = ((d : ℚ) • x) * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [QuaternionAlgebra.mul_coe_eq_smul, smul_smul, Nat.cast_mul]
    rw [heq]
    exact h2
  · intro y hy
    have hI : y ∈ C.O 0 := C.integral i (dualP_le C i hy)
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hI (p * d)

theorem relIndex_I_O0 (i : Fin h) : (C.I i).relIndex (C.O 0).toAddSubgroup = C.nI i ^ 2 := by
  have h := C.relIndex_rmul i one_ne_zero (by rw [rmul_one]; exact C.integral i)
  rw [rmul_one, show qnrd (1 : ℍ[ℚ, c₁, 0, c₃]) = 1 by simp [qnrd], one_mul] at h
  exact_mod_cast h

/-- Every integral left `C.O 0`-lattice `M ≤ C.O 0` has square index in `C.O 0`. -/
theorem isSquare_relIndex_of_isLeftLattice {M : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hM : IsLeftLattice (C.O 0) M) (hle : M ≤ (C.O 0).toAddSubgroup) :
    IsSquare (M.relIndex (C.O 0).toAddSubgroup) := by
  obtain ⟨k, hk⟩ := C.classOf_surjective_unconditional
    (Quotient.mk (classSetoid (C.O 0)) ⟨M, hM⟩)
  obtain ⟨α, hα, hM_eq⟩ := Quotient.exact hk
  have hα0 : α ≠ 0 := fun h0 ↦ hα (by rw [h0]; simp [qnrd])
  change M = rmul (C.I k) α at hM_eq
  have hr := C.relIndex_rmul k hα0 (hM_eq ▸ hle)
  rw [← hM_eq] at hr
  set q : ℚ := qnrd α * C.nI k
  set n : ℕ := M.relIndex (C.O 0).toAddSubgroup
  have hqsq : (n : ℚ) = q ^ 2 := hr
  have hden0 : q.den ≠ 0 := q.den_pos.ne'
  have hqeq : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
  have hmul : (q.num.natAbs : ℕ) ^ 2 = n * q.den ^ 2 := by
    have hQ : ((q.num.natAbs : ℕ) : ℚ) ^ 2 = ((n * q.den ^ 2 : ℕ) : ℚ) := by
      have h1 : ((q.num.natAbs : ℤ) : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
        exact_mod_cast Int.natAbs_sq q.num
      rw [← Int.cast_natCast, h1, hqeq, mul_pow, ← hqsq]
      push_cast
      ring
    exact_mod_cast hQ
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨n, by linarith⟩
  have hcop2 : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (hcop.symm.pow 2 2)
  have hden1 : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop2 dvd_rfl hdvd
  rw [hden1, mul_one] at hmul
  exact ⟨q.num.natAbs, by rw [← sq, hmul]⟩

/-- **Characterization of `ramIdeal C i` by reduced norm**:
`x ∈ ramIdeal C i ↔ (p : ℤ) ∣ nrdZ x`. -/
theorem mem_ramIdeal_iff_p_dvd_nrdZ (i : Fin h) (x : C.O i) :
    (x : ℍ[ℚ, c₁, 0, c₃]) ∈ ramIdeal C i ↔ (p : ℤ) ∣ nrdZ x := by
  have hO := classList_intOrder C i
  constructor
  · intro hx
    rw [mem_ramIdeal_iff] at hx
    obtain ⟨k, hk⟩ := hx.2 x x.2
    have hq : qpolar (x : ℍ[ℚ, c₁, 0, c₃]) x = (nrdZ x : ℚ) := by
      rw [qpolar_self, ← hO.nrdZ_cast x]
    rw [hq] at hk
    have h2 : (p : ℤ) ∣ 2 * nrdZ x := ⟨k, by exact_mod_cast hk⟩
    exact ((hp_int_prime C).dvd_or_dvd h2).resolve_left (not_p_dvd_two C)
  · intro hdvd
    by_contra hnot
    -- Build the intermediate left `C.O 0`-lattice `M = dualP C i ⊔ (C.I i) x`
    set J : AddSubgroup ℍ[ℚ, c₁, 0, c₃] := ramIdeal C i ⊔ rmul (C.O i).toAddSubgroup x
    set M : AddSubgroup ℍ[ℚ, c₁, 0, c₃] := dualP C i ⊔ rmul (C.I i) x
    have h1_not_J : (1 : ℍ[ℚ, c₁, 0, c₃]) ∉ J := by
      intro h1
      rw [AddSubgroup.mem_sup] at h1
      obtain ⟨r, hr, y, hy, hry⟩ := h1
      obtain ⟨o, ho, rfl⟩ := mem_rmul.mp hy
      have hox : o * (x : ℍ[ℚ, c₁, 0, c₃]) = 1 - r := by
        have := congrArg (· - r) hry
        simpa [add_sub_cancel_left] using this
      have hqnrd : qnrd (o * (x : ℍ[ℚ, c₁, 0, c₃])) = qnrd (1 - r) := congrArg qnrd hox
      have hrO : r ∈ C.O i := ramIdeal_le C i hr
      have hr_nrd : (p : ℤ) ∣ nrdZ (⟨r, hrO⟩ : C.O i) := by
        rw [mem_ramIdeal_iff] at hr
        obtain ⟨k, hk⟩ := hr.2 r hrO
        have hq : qpolar r r = (nrdZ (⟨r, hrO⟩ : C.O i) : ℚ) := by
          rw [qpolar_self, ← hO.nrdZ_cast ⟨r, hrO⟩]
        rw [hq] at hk
        have h2 : (p : ℤ) ∣ 2 * nrdZ (⟨r, hrO⟩ : C.O i) := ⟨k, by exact_mod_cast hk⟩
        exact ((hp_int_prime C).dvd_or_dvd h2).resolve_left (not_p_dvd_two C)
      obtain ⟨k1, hk1⟩ := (mem_ramIdeal_iff C i r).mp hr |>.2 1 (C.O i).one_mem
      have h1r : qnrd (1 - r) = 1 - 2 * qpolar r 1 + qnrd r := by
        simp [qnrd, qpolar]
        ring
      rw [qnrd_mul, h1r, hk1, ← hO.nrdZ_cast ⟨o, ho⟩, ← hO.nrdZ_cast x,
        ← hO.nrdZ_cast ⟨r, hrO⟩] at hqnrd
      have hZ : nrdZ (⟨o, ho⟩ : C.O i) * nrdZ x =
          1 - (p : ℤ) * k1 + nrdZ (⟨r, hrO⟩ : C.O i) := by
        exact_mod_cast hqnrd
      have hp1 : (p : ℤ) ∣ 1 := by
        have hL : (p : ℤ) ∣ nrdZ (⟨o, ho⟩ : C.O i) * nrdZ x := hdvd.mul_left _
        have hR : (p : ℤ) ∣ (p : ℤ) * k1 - nrdZ (⟨r, hrO⟩ : C.O i) :=
          (dvd_mul_right _ _).sub hr_nrd
        have heq : (1 : ℤ) = nrdZ (⟨o, ho⟩ : C.O i) * nrdZ x +
            ((p : ℤ) * k1 - nrdZ (⟨r, hrO⟩ : C.O i)) := by linarith
        rw [heq]
        exact hL.add hR
      exact (hp_int_prime C).not_dvd_one hp1
    have hdual_le_M : dualP C i ≤ M := le_sup_left
    have hM_le_I : M ≤ C.I i := sup_le (dualP_le C i) (rmul_le_of_mem fun y hy ↦ C.right_mul i y hy x x.2)
    have hM_lt_I : M ≠ C.I i := by
      intro hMI
      have hprod_le : prodLatt (C.s i) (C.I i) (C.I i) ≤ J := by
        refine (AddSubgroup.closure_le _).mpr ?_
        rintro _ ⟨y', hy', y, hy, rfl⟩
        rw [← hMI, AddSubgroup.mem_sup] at hy
        obtain ⟨z, hz, w, hw, rfl⟩ := hy
        obtain ⟨u, hu, rfl⟩ := mem_rmul.mp hw
        have heq : C.s i • (star y' * (z + u * (x : ℍ[ℚ, c₁, 0, c₃]))) =
            C.s i • (star y' * z) + (C.s i • (star y' * u)) * x := by
          rw [mul_add, smul_add, ← mul_assoc, smul_mul_assoc]
        rw [heq]
        exact AddSubgroup.add_mem _
          (AddSubgroup.mem_sup_left (star_mul_mem_ramIdeal_of_mem_dualP C i hy' hz))
          (AddSubgroup.mem_sup_right (mul_mem_rmul (C.star_mul i y' hy' u hu) _))
      exact h1_not_J (hprod_le (C.one_mem i))
    have hdual_lt_M : dualP C i ≠ M := by
      intro hDM
      have hrx : rmul (C.I i) x ≤ dualP C i := by rw [hDM]; exact le_sup_right
      have hprod : rmul (prodLatt (C.s i) (C.I i) (C.I i)) x ≤ ramIdeal C i := by
        rintro _ ⟨w, hw, rfl⟩
        refine AddSubgroup.closure_induction
          (p := fun w _ ↦ w * (x : ℍ[ℚ, c₁, 0, c₃]) ∈ ramIdeal C i)
          ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨y', hy', y, hy, rfl⟩
          rw [smul_mul_assoc, mul_assoc]
          exact star_mul_mem_ramIdeal_of_mem_dualP C i hy' (hrx (mul_mem_rmul hy _))
        · rw [zero_mul]; exact (ramIdeal C i).zero_mem
        · intro a b _ _ ha hb; rw [add_mul]; exact (ramIdeal C i).add_mem ha hb
        · intro a _ ha; rw [neg_mul]; exact (ramIdeal C i).neg_mem ha
      have h1x := hprod (mul_mem_rmul (C.one_mem i) _)
      rw [one_mul] at h1x
      exact hnot h1x
    have hM_lat : IsLeftLattice (C.O 0) M := by
      obtain ⟨_, d, hd, hdO, _⟩ := dualP_isLeftLattice C i
      refine ⟨fun o ho w hw ↦ ?_, d, hd, fun a ha ↦ hdual_le_M (hdO a ha), fun a ha ↦ ?_⟩
      · rw [AddSubgroup.mem_sup] at hw
        obtain ⟨z, hz, u, hu, rfl⟩ := hw
        obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hu
        rw [mul_add, ← mul_assoc]
        exact AddSubgroup.add_mem _
          (AddSubgroup.mem_sup_left (dualP_mul_left C i ho hz))
          (AddSubgroup.mem_sup_right (mul_mem_rmul (C.left_mul i o ho y hy) _))
      · rw [Nat.cast_smul_eq_nsmul]
        exact nsmul_mem (C.integral i (hM_le_I ha)) d
    -- Index calculation: `[I_i : M] = p`, so `[O_0 : M] = p * nI(i)^2` cannot be a square!
    have hprod_idx := AddSubgroup.relIndex_mul_relIndex (dualP C i) M (C.I i) hdual_le_M hM_le_I
    rw [relIndex_dualP C i] at hprod_idx
    have hM_idx_ne1 : M.relIndex (C.I i) ≠ 1 := by
      intro h1
      exact hM_lt_I (le_antisymm hM_le_I (AddSubgroup.relIndex_eq_one.mp h1))
    have hD_idx_ne1 : (dualP C i).relIndex M ≠ 1 := by
      intro h1
      exact hdual_lt_M (le_antisymm hdual_le_M (AddSubgroup.relIndex_eq_one.mp h1))
    have hM_idx_eq_p : M.relIndex (C.I i) = p := by
      have hdvd_p2 : M.relIndex (C.I i) ∣ p ^ 2 := ⟨(dualP C i).relIndex M, by linarith⟩
      rw [Nat.dvd_prime_pow (hp_prime C)] at hdvd_p2
      obtain ⟨k, hk, heq⟩ := hdvd_p2
      interval_cases k
      · simp at heq; exact absurd (le_antisymm hM_le_I heq) hM_lt_I
      · simpa using heq
      · rw [heq] at hprod_idx
        have hp2_pos : 0 < p ^ 2 := pow_pos (hp_pos C) 2
        have h1 : (dualP C i).relIndex M = 1 :=
          Nat.eq_of_mul_eq_mul_right hp2_pos (by linarith)
        exact absurd h1 hD_idx_ne1
    have hMO0 : M.relIndex (C.O 0).toAddSubgroup = p * C.nI i ^ 2 := by
      rw [← AddSubgroup.relIndex_mul_relIndex M (C.I i) (C.O 0).toAddSubgroup hM_le_I (C.integral i),
        hM_idx_eq_p, relIndex_I_O0 C i]
    obtain ⟨m, hm⟩ := isSquare_relIndex_of_isLeftLattice C hM_lat (hM_le_I.trans (C.integral i))
    rw [hMO0, ← sq] at hm
    have hnI0 : C.nI i ≠ 0 := by exact_mod_cast C.nI_ne i
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0] at hm
      have : p * C.nI i ^ 2 ≠ 0 := mul_ne_zero (hp_ne_zero C) (pow_ne_zero 2 hnI0)
      exact this hm
    have hval := congrArg (fun t : ℕ ↦ t.factorization p) hm
    rw [Nat.factorization_mul (hp_ne_zero C) (pow_ne_zero 2 hnI0),
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, (hp_prime C).factorization_self] at hval
    simp only [smul_eq_mul] at hval
    omega

/-! ## Existence of a uniformizer `π ∈ ramIdeal C i` with `p ‖ nrdZ π` -/

theorem exists_not_dvd_muL (i : Fin h) :
    ∃ k : Fin 3, ¬ (p : ℤ) ∣ (C.glue i i).mu (Fin.castAdd 3 k) := by
  set Q := C.glue i i
  by_contra h
  push Not at h
  have hN : ∀ y : Fin 3 → ℤ, (p : ℤ) ∣ y ⬝ᵥ (Q.S₁ *ᵥ y) := by
    intro y
    have hsq := Q.sq₁ ![y 0, y 1, y 2, 0, 0, 0]
    have hmu : (p : ℤ) ∣ muL Q.mu ![y 0, y 1, y 2, 0, 0, 0] := by
      simp only [muL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact (((h 0).mul_right _).add ((h 1).mul_right _)).add ((h 2).mul_right _)
    have h1 := hsq.add ((dvd_pow hmu two_ne_zero).mul_left Q.c)
    have h2 : N₁ Q.S₁ ![y 0, y 1, y 2, 0, 0, 0] = y ⬝ᵥ (Q.S₁ *ᵥ y) := by
      simp only [N₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, tf_eq_dotProduct]
    rw [← h2]
    simpa using h1
  have hS : ∀ r s : Fin 3, (p : ℤ) ∣ Q.S₁ r s := by
    intro r s
    have h1 := hN (Pi.single r 1 + Pi.single s 1)
    have h2 := hN (Pi.single r 1)
    have h3 := hN (Pi.single s 1)
    have hpol : 2 * Q.S₁ r s =
        (Pi.single r 1 + Pi.single s 1) ⬝ᵥ (Q.S₁ *ᵥ (Pi.single r 1 + Pi.single s 1)) -
        Pi.single r 1 ⬝ᵥ (Q.S₁ *ᵥ Pi.single r 1) - Pi.single s 1 ⬝ᵥ (Q.S₁ *ᵥ Pi.single s 1) := by
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
      rw [dotProduct_mulVec_comm_of_isSymm Q.symm₁ (Pi.single s 1) (Pi.single r 1)]
      simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
        Q.symm₁.apply s r]
      ring
    have h2dvd : (p : ℤ) ∣ 2 * Q.S₁ r s := by rw [hpol]; exact (h1.sub h2).sub h3
    exact ((hp_int_prime C).dvd_or_dvd h2dvd).resolve_left (not_p_dvd_two C)
  choose B hB using hS
  have hSB : Q.S₁ = (p : ℤ) • Matrix.of B := by
    ext r s; simp [hB r s]
  have hdet := Q.det₁
  rw [hSB, Matrix.det_smul, Fintype.card_fin] at hdet
  have hdvd : (p : ℤ) ∣ 4 := by
    refine ⟨(Matrix.of B).det, ?_⟩
    have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr (hp_ne_zero C))
    apply mul_left_cancel₀ hp2
    linear_combination -hdet
  have hdvd2 : (p : ℤ) ∣ 2 * 2 := by simpa using hdvd
  exact (not_p_dvd_two C) (((hp_int_prime C).dvd_or_dvd hdvd2).elim id id)

/-- **Uniformizer of `ramIdeal C i`**: there exists `π : C.O i` with `p ∣ nrdZ π` and
`¬ p² ∣ nrdZ π`. -/
theorem exists_uniformizer_ramIdeal (i : Fin h) :
    ∃ π : C.O i, (p : ℤ) ∣ nrdZ π ∧ ¬ (p : ℤ) ^ 2 ∣ nrdZ π := by
  set Q := C.glue i i
  have hO := classList_intOrder C i
  obtain ⟨k₀, hk₀⟩ := exists_not_dvd_muL C i
  set a₀ := Q.mu 0
  set a₁ := Q.mu 1
  set a₂ := Q.mu 2
  -- Pick an explicit 3×3 matrix `M` whose image lies in `ker(μ mod p)` with `p ‖ det M`
  have hexM : ∃ M : Matrix (Fin 3) (Fin 3) ℤ,
      (∀ w : Fin 3 → ℤ, (p : ℤ) ∣ muL Q.mu ![(M *ᵥ w) 0, (M *ᵥ w) 1, (M *ᵥ w) 2, 0, 0, 0]) ∧
      ¬ (p : ℤ) ^ 2 ∣ M.det := by
    fin_cases k₀
    · refine ⟨!![(p : ℤ), -a₁, -a₂; 0, a₀, 0; 0, 0, a₀], fun w ↦ ?_, ?_⟩
      · simp only [muL, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        refine ⟨a₀ * w 0, ?_⟩
        ring
      · have hdet : (!![(p : ℤ), -a₁, -a₂; 0, a₀, 0; 0, 0, a₀]).det = (p : ℤ) * a₀ ^ 2 := by
          simp [Matrix.det_fin_three]; ring
        rw [hdet]
        intro hd
        have hpa : (p : ℤ) ∣ a₀ ^ 2 := by
          obtain ⟨t, ht⟩ := hd
          refine ⟨t, mul_left_cancel₀ (Int.natCast_ne_zero.mpr (hp_ne_zero C)) ?_⟩
          linear_combination ht
        exact hk₀ ((hp_int_prime C).dvd_of_dvd_pow hpa)
    · refine ⟨!![a₁, 0, 0; -a₀, (p : ℤ), -a₂; 0, 0, a₁], fun w ↦ ?_, ?_⟩
      · simp only [muL, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        refine ⟨a₁ * w 1, ?_⟩
        ring
      · have hdet : (!![a₁, 0, 0; -a₀, (p : ℤ), -a₂; 0, 0, a₁]).det = (p : ℤ) * a₁ ^ 2 := by
          simp [Matrix.det_fin_three]; ring
        rw [hdet]
        intro hd
        have hpa : (p : ℤ) ∣ a₁ ^ 2 := by
          obtain ⟨t, ht⟩ := hd
          refine ⟨t, mul_left_cancel₀ (Int.natCast_ne_zero.mpr (hp_ne_zero C)) ?_⟩
          linear_combination ht
        exact hk₀ ((hp_int_prime C).dvd_of_dvd_pow hpa)
    · refine ⟨!![a₂, 0, 0; 0, a₂, 0; -a₀, -a₁, (p : ℤ)], fun w ↦ ?_, ?_⟩
      · simp only [muL, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        refine ⟨a₂ * w 2, ?_⟩
        ring
      · have hdet : (!![a₂, 0, 0; 0, a₂, 0; -a₀, -a₁, (p : ℤ)]).det = (p : ℤ) * a₂ ^ 2 := by
          simp [Matrix.det_fin_three]; ring
        rw [hdet]
        intro hd
        have hpa : (p : ℤ) ∣ a₂ ^ 2 := by
          obtain ⟨t, ht⟩ := hd
          refine ⟨t, mul_left_cancel₀ (Int.natCast_ne_zero.mpr (hp_ne_zero C)) ?_⟩
          linear_combination ht
        exact hk₀ ((hp_int_prime C).dvd_of_dvd_pow hpa)
  obtain ⟨M, hM_ker, hM_det⟩ := hexM
  have hex_w : ∃ w : Fin 3 → ℤ, ¬ (p : ℤ) ^ 2 ∣ (M *ᵥ w) ⬝ᵥ (Q.S₁ *ᵥ (M *ᵥ w)) := by
    by_contra hall
    push Not at hall
    set T := Mᵀ * Q.S₁ * M
    have hTsym : T.IsSymm := by
      unfold Matrix.IsSymm
      simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose, Q.symm₁.eq, Matrix.mul_assoc]
    have hT_quad : ∀ w : Fin 3 → ℤ, (p : ℤ) ^ 2 ∣ w ⬝ᵥ (T *ᵥ w) := fun w ↦ by
      rw [dotProduct_conj_int]; exact hall w
    have hT_ent : ∀ r s : Fin 3, (p : ℤ) ^ 2 ∣ T r s := by
      intro r s
      have h1 := hT_quad (Pi.single r 1 + Pi.single s 1)
      have h2 := hT_quad (Pi.single r 1)
      have h3 := hT_quad (Pi.single s 1)
      have hpol : 2 * T r s =
          (Pi.single r 1 + Pi.single s 1) ⬝ᵥ (T *ᵥ (Pi.single r 1 + Pi.single s 1)) -
          Pi.single r 1 ⬝ᵥ (T *ᵥ Pi.single r 1) - Pi.single s 1 ⬝ᵥ (T *ᵥ Pi.single s 1) := by
        simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        rw [dotProduct_mulVec_comm_of_isSymm hTsym (Pi.single s 1) (Pi.single r 1)]
        simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
          hTsym.apply s r]
        ring
      have h2dvd : (p : ℤ) ^ 2 ∣ 2 * T r s := by rw [hpol]; exact (h1.sub h2).sub h3
      have hcop : IsCoprime ((p : ℤ) ^ 2) 2 :=
        ((hp_int_prime C).coprime_iff_not_dvd.mpr (not_p_dvd_two C)).pow_left
      exact hcop.dvd_of_dvd_mul_left h2dvd
    choose B hB using hT_ent
    have hTB : T = ((p : ℤ) ^ 2) • Matrix.of B := by ext r s; simp [hB r s]
    have hdetT : T.det = M.det ^ 2 * (4 * (p : ℤ) ^ 2) := by
      simp only [T, Matrix.det_mul, Matrix.det_transpose, Q.det₁]
      ring
    rw [hTB, Matrix.det_smul, Fintype.card_fin] at hdetT
    have h4dvd : (p : ℤ) ^ 4 ∣ 4 * M.det ^ 2 := by
      refine ⟨(Matrix.of B).det, ?_⟩
      have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr (hp_ne_zero C))
      apply mul_left_cancel₀ hp2
      linear_combination -hdetT
    have hcop4 : IsCoprime ((p : ℤ) ^ 4) 4 := by
      have hc : IsCoprime (p : ℤ) 2 := (hp_int_prime C).coprime_iff_not_dvd.mpr (not_p_dvd_two C)
      have hc2 : IsCoprime (p : ℤ) (2 ^ 2) := hc.pow_right
      simpa using hc2.pow_left (m := 4)
    have hMdvd : (p : ℤ) ^ 4 ∣ M.det ^ 2 := hcop4.dvd_of_dvd_mul_left h4dvd
    have hMdvd2 : (p : ℤ) ^ 2 ∣ M.det := by
      have hnat : (p ^ 2) ^ 2 ∣ M.det.natAbs ^ 2 := by
        have h1 : (((p : ℤ) ^ 4).natAbs) ∣ (M.det ^ 2).natAbs := Int.natAbs_dvd_natAbs.mpr hMdvd
        have h2 : p ^ 4 ∣ M.det.natAbs ^ 2 := by simpa [Int.natAbs_pow] using h1
        have h4 : (p ^ 2) ^ 2 = p ^ 4 := by ring
        rwa [h4]
      have hnat' : p ^ 2 ∣ M.det.natAbs := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hnat
      exact Int.natCast_dvd.mpr (by simpa using hnat')
    exact hM_det hMdvd2
  obtain ⟨w, hw⟩ := hex_w
  set v := M *ᵥ w
  obtain ⟨x, hx⟩ := (mem_range_ofTau1_iff Q (C.n_glue_diag i) (C.latt_glue_diag i) hO
    (ofTau1 Q v)).mp ⟨v, rfl⟩
  have hmem : ofTau1 Q v ∈ C.O i := by
    rw [← hx]
    have h2 : (2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) = ((x + x : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [Subring.coe_add, two_smul]
    have ht : ((trdZ x : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = ((trdZ x : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [MassFormula.Residue.coe_intCast]
    rw [h2, ht]
    exact (C.O i).sub_mem (x + x).2 (trdZ x : C.O i).2
  set π : C.O i := ⟨ofTau1 Q v, hmem⟩
  have hnrd : nrdZ π = v ⬝ᵥ (Q.S₁ *ᵥ v) := by
    have h1 : (nrdZ π : ℚ) = qnrd (ofTau1 Q v) := hO.nrdZ_cast π
    have h2 : (tf Q.S₁ (v 0) (v 1) (v 2) : ℚ) = qnrd (ofTau1 Q v) := Q.norm₁ _ _ _
    rw [← h2, tf_eq_dotProduct] at h1
    exact_mod_cast h1
  refine ⟨π, ?_, ?_⟩
  · rw [hnrd]
    have hsq := Q.sq₁ ![v 0, v 1, v 2, 0, 0, 0]
    have hmu : (p : ℤ) ∣ muL Q.mu ![v 0, v 1, v 2, 0, 0, 0] := hM_ker w
    have h1 := hsq.add ((dvd_pow hmu two_ne_zero).mul_left Q.c)
    have h2 : N₁ Q.S₁ ![v 0, v 1, v 2, 0, 0, 0] = v ⬝ᵥ (Q.S₁ *ᵥ v) := by
      simp only [N₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, tf_eq_dotProduct]
    rw [← h2]
    simpa using h1
  · rw [hnrd]
    exact hw

/-! ## The Atkin–Lehner involution `(alPerm, alElem)` -/

theorem exists_al_rep (i : Fin h) :
    ∃ j : Fin h, ∃ α : ℍ[ℚ, c₁, 0, c₃], qnrd α ≠ 0 ∧ dualP C i = rmul (C.I j) α := by
  obtain ⟨j, hj⟩ := C.classOf_surjective_unconditional
    (Quotient.mk (classSetoid (C.O 0)) ⟨dualP C i, dualP_isLeftLattice C i⟩)
  obtain ⟨α, hα, hEq⟩ := Quotient.exact hj
  exact ⟨j, α, hα, hEq⟩

/-- The Atkin–Lehner permutation on `Fin h`: `dualP C i` lies in the class of `C.I (alPerm C i)`. -/
noncomputable def alPerm (i : Fin h) : Fin h :=
  (exists_al_rep C i).choose

/-- The Atkin–Lehner transition element `α_i`: `dualP C i = rmul (C.I (alPerm C i)) (alElem C i)`. -/
noncomputable def alElem (i : Fin h) : ℍ[ℚ, c₁, 0, c₃] :=
  (exists_al_rep C i).choose_spec.choose

theorem qnrd_alElem_ne_zero (i : Fin h) : qnrd (alElem C i) ≠ 0 :=
  (exists_al_rep C i).choose_spec.choose_spec.1

theorem alElem_ne_zero (i : Fin h) : alElem C i ≠ 0 :=
  fun h0 ↦ qnrd_alElem_ne_zero C i (by rw [h0]; simp [qnrd])

theorem dualP_eq_rmul_alElem (i : Fin h) :
    dualP C i = rmul (C.I (alPerm C i)) (alElem C i) :=
  (exists_al_rep C i).choose_spec.choose_spec.2

theorem qnrd_alElem (i : Fin h) :
    qnrd (alElem C i) = (p : ℚ) * C.nI i / C.nI (alPerm C i) := by
  have hle : dualP C i ≤ (C.O 0).toAddSubgroup := (dualP_le C i).trans (C.integral i)
  have h1 : (dualP C i).relIndex (C.O 0).toAddSubgroup = p ^ 2 * C.nI i ^ 2 := by
    rw [← AddSubgroup.relIndex_mul_relIndex (dualP C i) (C.I i) (C.O 0).toAddSubgroup
        (dualP_le C i) (C.integral i),
      relIndex_dualP C i, relIndex_I_O0 C i]
  have h2 := C.relIndex_rmul (alPerm C i) (alElem_ne_zero C i)
    ((dualP_eq_rmul_alElem C i) ▸ hle)
  rw [← dualP_eq_rmul_alElem C i, h1] at h2
  have hpos1 : 0 ≤ qnrd (alElem C i) * C.nI (alPerm C i) :=
    mul_nonneg (MassFormula.qnrd_pos C.hc₁ C.hc₃ (alElem_ne_zero C i)).le (C.nI_pos _).le
  have hpos2 : (0 : ℚ) ≤ p * C.nI i := mul_nonneg (Nat.cast_nonneg _) (C.nI_pos i).le
  have hsq : ((p : ℚ) * C.nI i) ^ 2 = (qnrd (alElem C i) * C.nI (alPerm C i)) ^ 2 := by
    push_cast at h2
    linarith
  have heq := (pow_left_inj₀ hpos2 hpos1 two_ne_zero).mp hsq
  rw [eq_div_iff (C.nI_ne _)]
  exact heq.symm

/-- **The right order of `dualP C i` is `C.O i`.** -/
theorem rightOrder_dualP (i : Fin h) : rightOrder (dualP C i) = C.O i := by
  set j := alPerm C i
  set α := alElem C i
  have hα : qnrd α ≠ 0 := qnrd_alElem_ne_zero C i
  have hle : (C.O i).toAddSubgroup ≤ (rightOrder (dualP C i)).toAddSubgroup :=
    fun o ho y hy ↦ dualP_mul_right C i hy ho
  have hrO : (rightOrder (dualP C i)).toAddSubgroup =
      latt (fun r ↦ qinv α * (C.glue j j).b r * α) := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ rightOrder (rmul (C.I j) α) := by
        rw [← dualP_eq_rmul_alElem C i]; exact hx
      let y := (rightOrderEquiv (C.I j) hα).symm ⟨x, hx'⟩
      have hy : (y : ℍ[ℚ, c₁, 0, c₃]) ∈ latt (C.glue j j).b := by
        rw [C.latt_glue_diag j]
        set yv : ℍ[ℚ, c₁, 0, c₃] := y.1
        have hyv : yv ∈ rightOrder (C.I j) := y.2
        rw [C.rightOrder_I j] at hyv
        exact hyv
      obtain ⟨v, hv⟩ := hy
      refine ⟨v, ?_⟩
      have hxy : qinv α * (y : ℍ[ℚ, c₁, 0, c₃]) * α = x := by
        have h := (rightOrderEquiv (C.I j) hα).apply_symm_apply ⟨x, hx'⟩
        exact congrArg Subtype.val h
      rw [← hxy, ← hv]
      simp only [ofCoord, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    · rintro ⟨v, rfl⟩
      have hy : ofCoord (C.glue j j).b v ∈ rightOrder (C.I j) := by
        rw [C.rightOrder_I j]
        change ofCoord (C.glue j j).b v ∈ (C.O j).toAddSubgroup
        rw [← C.latt_glue_diag j]
        exact ⟨v, rfl⟩
      have hx : qinv α * ofCoord (C.glue j j).b v * α ∈ rightOrder (dualP C i) := by
        rw [dualP_eq_rmul_alElem C i]
        exact (rightOrderEquiv (C.I j) hα ⟨_, hy⟩).2
      have heq : ofCoord (fun r ↦ qinv α * (C.glue j j).b r * α) v =
          qinv α * ofCoord (C.glue j j).b v * α := by
        simp only [ofCoord, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      rw [heq]
      exact hx
  have hgram : gramOf (fun r ↦ qinv α * (C.glue j j).b r * α) = gramOf (C.glue j j).b := by
    ext r s
    simp only [gramOf, Matrix.of_apply, qpolar_conj α hα]
  have hinj : Function.Injective (ofCoord (fun r ↦ qinv α * (C.glue j j).b r * α)) := by
    intro v w hvw
    have heq : ∀ u : Fin 4 → ℤ, ofCoord (fun r ↦ qinv α * (C.glue j j).b r * α) u =
        qinv α * ofCoord (C.glue j j).b u * α := fun u ↦ by
      simp only [ofCoord, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    rw [heq v, heq w] at hvw
    have h1 := congrArg (fun z ↦ α * z * qinv α) hvw
    simp only [mul_assoc, mul_qinv hα, mul_one] at h1
    rw [← mul_assoc α (qinv α), mul_qinv hα, one_mul,
      ← mul_assoc α (qinv α), mul_qinv hα, one_mul] at h1
    exact (C.glue j j).ofCoord_injective h1
  have hle' : latt (C.glue i i).b ≤ latt (fun r ↦ qinv α * (C.glue j j).b r * α) := by
    rw [C.latt_glue_diag i, ← hrO]; exact hle
  have hdet_ne : (gramOf (C.glue i i).b).det ≠ 0 := by
    rw [det_gramOf_glue, C.n_glue_diag i]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_ne_zero C)
    positivity
  have hrel := relIndex_sq_mul_det hinj hle' hdet_ne
  rw [hgram, det_gramOf_glue, det_gramOf_glue, C.n_glue_diag j, C.n_glue_diag i] at hrel
  have hdet_j_ne : ((1 : ℚ) / 2) ^ 4 * (p : ℚ) ^ 2 ≠ 0 := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_ne_zero C)
    positivity
  have hsq1 : (((latt (C.glue i i).b).relIndex
      (latt (fun r ↦ qinv α * (C.glue j j).b r * α)) : ℕ) : ℚ) ^ 2 = 1 ^ 2 := by
    apply mul_right_cancel₀ hdet_j_ne
    linarith
  have hidx1 : (latt (C.glue i i).b).relIndex
      (latt (fun r ↦ qinv α * (C.glue j j).b r * α)) = 1 := by
    have := (pow_left_inj₀ (Nat.cast_nonneg _) zero_le_one two_ne_zero).mp hsq1
    exact_mod_cast this
  have hge := AddSubgroup.relIndex_eq_one.mp hidx1
  rw [C.latt_glue_diag i, ← hrO] at hge
  exact Subring.toAddSubgroup_injective (le_antisymm hge hle)

/-- **Conjugation by `alElem C i` maps `C.O i` isomorphically onto `C.O (alPerm C i)`.** -/
theorem conj_alElem_mem_iff (i : Fin h) (x : ℍ[ℚ, c₁, 0, c₃]) :
    x ∈ C.O i ↔ alElem C i * x * qinv (alElem C i) ∈ C.O (alPerm C i) := by
  have hα := qnrd_alElem_ne_zero C i
  constructor
  · intro hx
    have hx' : x ∈ rightOrder (rmul (C.I (alPerm C i)) (alElem C i)) := by
      rw [← dualP_eq_rmul_alElem C i, rightOrder_dualP C i]; exact hx
    have h : alElem C i * x * qinv (alElem C i) ∈ rightOrder (C.I (alPerm C i)) :=
      ((rightOrderEquiv (C.I (alPerm C i)) hα).symm ⟨x, hx'⟩).2
    rwa [C.rightOrder_I (alPerm C i)] at h
  · intro hx
    rw [← C.rightOrder_I (alPerm C i)] at hx
    have h : qinv (alElem C i) * (alElem C i * x * qinv (alElem C i)) * alElem C i ∈
        rightOrder (rmul (C.I (alPerm C i)) (alElem C i)) :=
      (rightOrderEquiv (C.I (alPerm C i)) hα ⟨_, hx⟩).2
    rw [← dualP_eq_rmul_alElem C i, rightOrder_dualP C i] at h
    have heq : qinv (alElem C i) * (alElem C i * x * qinv (alElem C i)) * alElem C i = x := by
      calc qinv (alElem C i) * (alElem C i * x * qinv (alElem C i)) * alElem C i
          = (qinv (alElem C i) * alElem C i) * x * (qinv (alElem C i) * alElem C i) := by
            simp only [mul_assoc]
        _ = x := by rw [qinv_mul hα, one_mul, mul_one]
    rwa [heq] at h

/-- **Conjugation by `alElem C i` maps `ramIdeal C i` onto `ramIdeal C (alPerm C i)`.** -/
theorem conj_alElem_mem_ramIdeal_iff (i : Fin h) (x : ℍ[ℚ, c₁, 0, c₃]) :
    x ∈ ramIdeal C i ↔ alElem C i * x * qinv (alElem C i) ∈ ramIdeal C (alPerm C i) := by
  have hα := qnrd_alElem_ne_zero C i
  have hO1 := classList_intOrder C i
  have hO2 := classList_intOrder C (alPerm C i)
  have hqnrd : qnrd (alElem C i * x * qinv (alElem C i)) = qnrd x := by
    rw [qnrd_mul, qnrd_mul, qnrd_qinv, mul_right_comm, mul_inv_cancel₀ hα, one_mul]
  constructor
  · intro hx
    have hxO : x ∈ C.O i := ramIdeal_le C i hx
    have hxO' : alElem C i * x * qinv (alElem C i) ∈ C.O (alPerm C i) :=
      (conj_alElem_mem_iff C i x).mp hxO
    rw [mem_ramIdeal_iff_p_dvd_nrdZ C (alPerm C i) ⟨_, hxO'⟩]
    have h1 := (mem_ramIdeal_iff_p_dvd_nrdZ C i ⟨x, hxO⟩).mp hx
    have hEq : nrdZ (⟨alElem C i * x * qinv (alElem C i), hxO'⟩ : C.O (alPerm C i)) =
        nrdZ (⟨x, hxO⟩ : C.O i) := by
      have hq : ((nrdZ (⟨alElem C i * x * qinv (alElem C i), hxO'⟩ : C.O (alPerm C i)) : ℤ) : ℚ) =
          ((nrdZ (⟨x, hxO⟩ : C.O i) : ℤ) : ℚ) := by
        rw [hO2.nrdZ_cast, hO1.nrdZ_cast, hqnrd]
      exact_mod_cast hq
    rwa [hEq]
  · intro hx
    have hxO' : alElem C i * x * qinv (alElem C i) ∈ C.O (alPerm C i) := ramIdeal_le C _ hx
    have hxO : x ∈ C.O i := (conj_alElem_mem_iff C i x).mpr hxO'
    rw [mem_ramIdeal_iff_p_dvd_nrdZ C i ⟨x, hxO⟩]
    have h1 := (mem_ramIdeal_iff_p_dvd_nrdZ C (alPerm C i) ⟨_, hxO'⟩).mp hx
    have hEq : nrdZ (⟨x, hxO⟩ : C.O i) =
        nrdZ (⟨alElem C i * x * qinv (alElem C i), hxO'⟩ : C.O (alPerm C i)) := by
      have hq : ((nrdZ (⟨x, hxO⟩ : C.O i) : ℤ) : ℚ) =
          ((nrdZ (⟨alElem C i * x * qinv (alElem C i), hxO'⟩ : C.O (alPerm C i)) : ℤ) : ℚ) := by
        rw [hO1.nrdZ_cast, hO2.nrdZ_cast, hqnrd]
      exact_mod_cast hq
    rwa [hEq]

/-- **Core Atkin–Lehner identity**: `(dualP C (alPerm C i)) · (alElem C i) = p · C.I i`. -/
theorem rmul_dualP_alElem (i : Fin h) :
    rmul (dualP C (alPerm C i)) (alElem C i) = rmul (C.I i) (p : ℚ) := by
  set j := alPerm C i
  set α := alElem C i
  have hα := qnrd_alElem_ne_zero C i
  have hL_le_dual : rmul (dualP C j) α ≤ dualP C i := by
    rw [dualP_eq_rmul_alElem C i]
    exact AddSubgroup.map_mono (dualP_le C j)
  have hL_le_I : rmul (dualP C j) α ≤ C.I i := hL_le_dual.trans (dualP_le C i)
  have hp_le_L : rmul (C.I i) (p : ℚ) ≤ rmul (dualP C j) α := by
    intro z0 hz0
    obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz0
    have hyp : y * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ dualP C i :=
      rmul_p_le_dualP C i (mul_mem_rmul hy _)
    rw [dualP_eq_rmul_alElem C i] at hyp
    obtain ⟨w, hw, hwα⟩ := mem_rmul.mp hyp
    refine mem_rmul.mpr ⟨w, ?_, hwα⟩
    rw [mem_dualP_iff]
    refine ⟨hw, fun z hz ↦ ?_⟩
    have hzα : z * α ∈ dualP C i := by
      rw [dualP_eq_rmul_alElem C i]; exact mul_mem_rmul hz α
    obtain ⟨k, hk⟩ := ((mem_dualP_iff C i _).mp hzα).2 y hy
    refine ⟨k, ?_⟩
    have hpol : qpolar (w * α) (z * α) = qnrd α * qpolar w z := qpolar_mul_right w z α
    rw [hwα, QuaternionAlgebra.mul_coe_eq_smul, qpolar_smul_left, qpolar_comm y (z * α),
      qnrd_alElem C i] at hpol
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_ne_zero C)
    have hni := C.nI_ne i
    have hnj := C.nI_ne j
    have heq : 2 * qpolar w z / C.nI j = 2 * qpolar (z * α) y / C.nI i := by
      have hpol' : (p : ℚ) * qpolar (z * α) y = (p : ℚ) * C.nI i / C.nI j * qpolar w z := hpol
      have h1 : (p : ℚ) * (qpolar (z * α) y * C.nI j) = (p : ℚ) * (C.nI i * qpolar w z) := by
        have h2 : (p : ℚ) * qpolar (z * α) y * C.nI j = (p : ℚ) * C.nI i * qpolar w z := by
          rw [hpol']
          field_simp [hnj]
        linarith
      have h2 : qpolar (z * α) y * C.nI j = C.nI i * qpolar w z := mul_left_cancel₀ hpq h1
      field_simp
      linarith
    rw [heq, hk]
  -- Compare indices in `C.I i`: both equal `p ^ 4`
  have hL_idx_dual : (rmul (dualP C j) α).relIndex (dualP C i) = p ^ 2 := by
    rw [dualP_eq_rmul_alElem C i]
    have hmap := AddSubgroup.relIndex_map_map_of_injective (dualP C j) (C.I j)
      (mulRight_injective hα)
    rw [← rmul, ← rmul] at hmap
    rw [hmap, relIndex_dualP C j]
  have hL_idx_I : (rmul (dualP C j) α).relIndex (C.I i) = p ^ 4 := by
    rw [← AddSubgroup.relIndex_mul_relIndex _ (dualP C i) (C.I i) hL_le_dual (dualP_le C i),
      hL_idx_dual, relIndex_dualP C i]
    ring
  have hp_idx_I : (rmul (C.I i) (p : ℚ)).relIndex (C.I i) = p ^ 4 := by
    have h := relIndex_rmul_glue C.hc₁ C.hc₃ (C.glue 0 i) (C.glue 0 i)
      (show ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 by
        intro h0
        have := congrArg QuaternionAlgebra.re h0
        simp [hp_ne_zero C] at this)
      (by
        rw [C.latt_glue_zero i]
        exact (rmul_p_le_dualP C i).trans (dualP_le C i))
    rw [C.latt_glue_zero i, C.n_glue_zero i] at h
    have hqp : qnrd ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (p : ℚ) ^ 2 := by
      simp [qnrd]
    rw [hqp, mul_div_cancel_right₀ _ (C.nI_ne i)] at h
    change (((rmul (C.I i) (p : ℚ)).relIndex (C.I i) : ℕ) : ℚ) = ((p : ℚ) ^ 2) ^ 2 at h
    have h' : (((rmul (C.I i) (p : ℚ)).relIndex (C.I i) : ℕ) : ℚ) = ((p ^ 4 : ℕ) : ℚ) := by
      rw [h]; push_cast; ring
    exact_mod_cast h'
  have hrel := AddSubgroup.relIndex_mul_relIndex (rmul (C.I i) (p : ℚ))
    (rmul (dualP C j) α) (C.I i) hp_le_L hL_le_I
  rw [hp_idx_I, hL_idx_I] at hrel
  have h1 : (rmul (C.I i) (p : ℚ)).relIndex (rmul (dualP C j) α) = 1 :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (hp_pos C) 4) (by linarith)
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp h1) hp_le_L

/-- **`alPerm C` is an involution.** -/
theorem alPerm_involutive (i : Fin h) : alPerm C (alPerm C i) = i := by
  have h := rmul_dualP_alElem C i
  rw [dualP_eq_rmul_alElem C (alPerm C i), rmul_rmul] at h
  have hprod : alElem C (alPerm C i) * alElem C i ≠ 0 := by
    intro h0
    have := congrArg qnrd h0
    rw [qnrd_mul, show qnrd (0 : ℍ[ℚ, c₁, 0, c₃]) = 0 by simp [qnrd]] at this
    exact mul_ne_zero (qnrd_alElem_ne_zero C _) (qnrd_alElem_ne_zero C _) this
  have hp0 : ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
    intro h0
    have := congrArg QuaternionAlgebra.re h0
    simp [hp_ne_zero C] at this
  exact C.eq_of_rmul_eq hprod hp0 h

/-- **`alElem C (alPerm C i) * alElem C i = u * p` for a unit `u ∈ (C.O i)ˣ`.** -/
theorem exists_unit_alElem_mul (i : Fin h) :
    ∃ u : (C.O i)ˣ,
      alElem C (alPerm C i) * alElem C i = ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * (p : ℚ) := by
  have h := rmul_dualP_alElem C i
  rw [dualP_eq_rmul_alElem C (alPerm C i), rmul_rmul, alPerm_involutive C i] at h
  have hqp : qnrd ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
    simp [qnrd, hp_ne_zero C]
  have hqa : qnrd (alElem C (alPerm C i) * alElem C i) ≠ 0 := by
    rw [qnrd_mul]
    exact mul_ne_zero (qnrd_alElem_ne_zero C _) (qnrd_alElem_ne_zero C _)
  have hst := rmul_eq_rmul hqp h.symm
  have hst' := rmul_eq_rmul hqa h
  set pH : ℍ[ℚ, c₁, 0, c₃] := ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃])
  set γ := (alElem C (alPerm C i) * alElem C i) * qinv pH
  set γ' := pH * qinv (alElem C (alPerm C i) * alElem C i)
  have h1 : γ * γ' = 1 := by
    calc γ * γ'
        = (alElem C (alPerm C i) * alElem C i) * (qinv pH * pH) *
            qinv (alElem C (alPerm C i) * alElem C i) := by simp only [γ, γ', mul_assoc]
      _ = 1 := by rw [qinv_mul hqp, mul_one, mul_qinv hqa]
  have h2 : γ' * γ = 1 := by
    calc γ' * γ
        = pH * (qinv (alElem C (alPerm C i) * alElem C i) *
            (alElem C (alPerm C i) * alElem C i)) * qinv pH := by simp only [γ, γ', mul_assoc]
      _ = 1 := by rw [qinv_mul hqa, mul_one, mul_qinv hqp]
  let u : (C.O i)ˣ := mkUnit (C.right_order i) (mem_rightOrder_of_rmul_eq hst)
    (mem_rightOrder_of_rmul_eq hst') h1 h2
  refine ⟨u, ?_⟩
  show alElem C (alPerm C i) * alElem C i = γ * pH
  simp only [γ, mul_assoc, qinv_mul hqp, mul_one]

/-- **`ramIdeal C i * ramIdeal C i ⊆ p · C.O i`.** -/
theorem mul_mem_rmul_p_of_mem_ramIdeal (i : Fin h) {x₁ x₂ : ℍ[ℚ, c₁, 0, c₃]}
    (hx₁ : x₁ ∈ ramIdeal C i) (hx₂ : x₂ ∈ ramIdeal C i) :
    x₁ * x₂ ∈ rmul (C.O i).toAddSubgroup (p : ℚ) := by
  set j := alPerm C i
  set α := alElem C i
  have hα := qnrd_alElem_ne_zero C i
  have hx₂' : α * x₂ * qinv α ∈ ramIdeal C j := (conj_alElem_mem_ramIdeal_iff C i x₂).mp hx₂
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_ne_zero C)
  have hmem : (p : ℚ)⁻¹ • (x₁ * x₂) ∈ C.O i := by
    rw [← SetLike.mem_coe, C.right_order i]
    intro y hy
    have hy1 : y * x₁ ∈ dualP C i := mul_mem_dualP_of_mem_ramIdeal C i hy hx₁
    rw [dualP_eq_rmul_alElem C i] at hy1
    obtain ⟨z, hz, hy1z⟩ := mem_rmul.mp hy1
    have hz2 : z * (α * x₂ * qinv α) ∈ dualP C j := mul_mem_dualP_of_mem_ramIdeal C j hz hx₂'
    have hprod : y * (x₁ * x₂) ∈ rmul (dualP C j) α := by
      refine mem_rmul.mpr ⟨z * (α * x₂ * qinv α), hz2, ?_⟩
      calc z * (α * x₂ * qinv α) * α
          = (z * α) * x₂ * (qinv α * α) := by simp only [mul_assoc]
        _ = y * x₁ * x₂ * 1 := by rw [hy1z, qinv_mul hα]
        _ = y * (x₁ * x₂) := by rw [mul_one, mul_assoc]
    rw [rmul_dualP_alElem C i] at hprod
    obtain ⟨w, hw, hwp⟩ := mem_rmul.mp hprod
    have hEq : y * ((p : ℚ)⁻¹ • (x₁ * x₂)) = w := by
      rw [mul_smul_comm, ← hwp, QuaternionAlgebra.mul_coe_eq_smul, smul_smul,
        inv_mul_cancel₀ hpq, one_smul]
    rwa [hEq]
  refine mem_rmul.mpr ⟨(p : ℚ)⁻¹ • (x₁ * x₂), hmem, ?_⟩
  rw [QuaternionAlgebra.mul_coe_eq_smul, smul_smul, mul_inv_cancel₀ hpq, one_smul]

/-- **`x ∈ p · C.O i ↔ p² ∣ nrdZ x`.** -/
theorem mem_rmul_p_iff_p_sq_dvd_nrdZ (i : Fin h) (x : C.O i) :
    (x : ℍ[ℚ, c₁, 0, c₃]) ∈ rmul (C.O i).toAddSubgroup (p : ℚ) ↔ (p : ℤ) ^ 2 ∣ nrdZ x := by
  have hO := classList_intOrder C i
  constructor
  · intro hx_mem
    obtain ⟨w, hw, hwp⟩ := mem_rmul.mp hx_mem
    have hqnrd := congrArg qnrd hwp
    rw [qnrd_mul, show qnrd ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (p : ℚ) ^ 2 by simp [qnrd],
      ← hO.nrdZ_cast ⟨w, hw⟩, ← hO.nrdZ_cast x] at hqnrd
    refine ⟨nrdZ (⟨w, hw⟩ : C.O i), ?_⟩
    have hZ : nrdZ (⟨w, hw⟩ : C.O i) * (p : ℤ) ^ 2 = nrdZ x := by exact_mod_cast hqnrd
    linarith
  · intro hdvd
    have hpdvd : (p : ℤ) ∣ nrdZ x := dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hdvd
    have hxP : (x : ℍ[ℚ, c₁, 0, c₃]) ∈ ramIdeal C i :=
      (mem_ramIdeal_iff_p_dvd_nrdZ C i x).mpr hpdvd
    obtain ⟨π, hπ1, hπ2⟩ := exists_uniformizer_ramIdeal C i
    have hπP : (π : ℍ[ℚ, c₁, 0, c₃]) ∈ ramIdeal C i :=
      (mem_ramIdeal_iff_p_dvd_nrdZ C i π).mpr hπ1
    have hstπP : star (π : ℍ[ℚ, c₁, 0, c₃]) ∈ ramIdeal C i := ramIdeal_star C i hπP
    obtain ⟨z, hzO, hzp⟩ := mem_rmul.mp (mul_mem_rmul_p_of_mem_ramIdeal C i hxP hstπP)
    -- `p ∣ nrdZ z` since `p² · nrdZ z = nrdZ x · nrdZ π` and `p³ ∣ RHS`
    have hz_nrd : (p : ℤ) ∣ nrdZ (⟨z, hzO⟩ : C.O i) := by
      have hqnrd := congrArg qnrd hzp
      rw [qnrd_mul, qnrd_mul, qnrd_star,
        show qnrd ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (p : ℚ) ^ 2 by simp [qnrd],
        ← hO.nrdZ_cast ⟨z, hzO⟩, ← hO.nrdZ_cast x, ← hO.nrdZ_cast π] at hqnrd
      have hZ : nrdZ (⟨z, hzO⟩ : C.O i) * (p : ℤ) ^ 2 = nrdZ x * nrdZ π := by exact_mod_cast hqnrd
      obtain ⟨k1, hk1⟩ := hdvd
      obtain ⟨k2, hk2⟩ := hπ1
      refine ⟨k1 * k2, ?_⟩
      have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr (hp_ne_zero C))
      apply mul_right_cancel₀ hp2
      rw [hZ, hk1, hk2]
      ring
    have hzP : z ∈ ramIdeal C i := (mem_ramIdeal_iff_p_dvd_nrdZ C i ⟨z, hzO⟩).mpr hz_nrd
    obtain ⟨w, hwO, hwp⟩ := mem_rmul.mp (mul_mem_rmul_p_of_mem_ramIdeal C i hzP hπP)
    -- `x * nrdZ π = p² • w`
    have hx_nrdπ : (x : ℍ[ℚ, c₁, 0, c₃]) * ((nrdZ π : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
        w * (((p : ℚ) ^ 2 : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      have hstar : star (π : ℍ[ℚ, c₁, 0, c₃]) * π = ((nrdZ π : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [star_mul_eq_qnrd, ← hO.nrdZ_cast π]
      rw [← hstar, ← mul_assoc, ← hzp]
      have hpcomm : ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * (π : ℍ[ℚ, c₁, 0, c₃]) =
          (π : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul]
      rw [mul_assoc, hpcomm, ← mul_assoc, ← hwp, mul_assoc, ← QuaternionAlgebra.coe_mul, sq]
    -- Bézout: `a * (nrdZ π / p) + b * p = 1`
    obtain ⟨q₀, hq₀⟩ := hπ1
    have hnot : ¬ (p : ℤ) ∣ q₀ := fun hq ↦ hπ2 (by rw [hq₀]; obtain ⟨t, rfl⟩ := hq; exact ⟨t, by ring⟩)
    obtain ⟨a, b, hab⟩ := (hp_int_prime C).coprime_iff_not_dvd.mpr hnot
    -- `a * p + b * q₀ = 1`, so `a * p² + b * nrdZ π = p`
    have hbez : (a : ℚ) * (p : ℚ) ^ 2 + (b : ℚ) * (nrdZ π : ℚ) = (p : ℚ) := by
      have hZ : a * (p : ℤ) ^ 2 + b * nrdZ π = (p : ℤ) := by
        rw [hq₀]; linear_combination (p : ℤ) * hab
      exact_mod_cast hZ
    set u : ℍ[ℚ, c₁, 0, c₃] := (a : ℤ) • (x : ℍ[ℚ, c₁, 0, c₃]) + (b : ℤ) • w
    have huO : u ∈ C.O i := (C.O i).add_mem (zsmul_mem x.2 a) (zsmul_mem hwO b)
    refine mem_rmul.mpr ⟨u, huO, ?_⟩
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_ne_zero C)
    have hmul_p : u * (((p : ℚ) ^ 2 : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
        (x : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      simp only [u, add_mul, smul_mul_assoc]
      rw [← hx_nrdπ, QuaternionAlgebra.mul_coe_eq_smul, QuaternionAlgebra.mul_coe_eq_smul,
        QuaternionAlgebra.mul_coe_eq_smul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
        smul_smul, smul_smul, ← add_smul, hbez]
    have hcancel := congrArg (· * (((p : ℚ)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃])) hmul_p
    simp only [mul_assoc, ← QuaternionAlgebra.coe_mul, sq] at hcancel
    rw [mul_inv_cancel₀ hpq, mul_one, QuaternionAlgebra.coe_one, mul_one] at hcancel
    exact hcancel

/-! ## Nakayama at `p` and factoring the `p`-part of any left `C.O 0`-lattice -/

/-- **`𝔓₀ · I_i = dualP C i`.** -/
theorem mulSubgroup_ramIdeal_zero_I (i : Fin h) :
    mulSubgroup (ramIdeal C 0) (C.I i) = dualP C i := by
  set M := mulSubgroup (ramIdeal C 0) (C.I i)
  have hM_le : M ≤ dualP C i := (AddSubgroup.closure_le _).mpr <| by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ramIdeal_zero_mul_mem_dualP C i hx hy
  have hp_le : rmul (C.I i) (p : ℚ) ≤ M := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
    have heq : y * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * y := by
      rw [QuaternionAlgebra.mul_coe_eq_smul, QuaternionAlgebra.coe_mul_eq_smul]
    rw [heq]
    exact mul_mem_mulSubgroup (p_mem_ramIdeal C 0) hy
  obtain ⟨π, hπ1, hπ2⟩ := exists_uniformizer_ramIdeal C 0
  have hπP : (π : ℍ[ℚ, c₁, 0, c₃]) ∈ ramIdeal C 0 :=
    (mem_ramIdeal_iff_p_dvd_nrdZ C 0 π).mpr hπ1
  have hπ_le : lmul (π : ℍ[ℚ, c₁, 0, c₃]) (C.I i) ≤ M := by
    rintro _ ⟨y, hy, rfl⟩
    exact mul_mem_mulSubgroup hπP hy
  have hπ0 : (π : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
    intro h0
    have hnr : nrdZ π = 0 := by
      have := (classList_intOrder C 0).nrdZ_cast π
      rw [h0, show qnrd (0 : ℍ[ℚ, c₁, 0, c₃]) = 0 by simp [qnrd]] at this
      exact_mod_cast this
    rw [hnr] at hπ2
    exact hπ2 (dvd_zero _)
  have hπ_idx : (lmul (π : ℍ[ℚ, c₁, 0, c₃]) (C.I i)).relIndex (C.I i) = (nrdZ π).natAbs ^ 2 := by
    have h := relIndex_lmul_glue C.hc₁ C.hc₃ (C.glue 0 i) (C.glue 0 i) hπ0 (by
      rw [C.latt_glue_zero i]; exact hπ_le.trans (hM_le.trans (dualP_le C i)))
    rw [C.latt_glue_zero i, C.n_glue_zero i, mul_div_cancel_right₀ _ (C.nI_ne i),
      ← (classList_intOrder C 0).nrdZ_cast π] at h
    have h1 : (((nrdZ π).natAbs : ℕ) : ℚ) ^ 2 = (nrdZ π : ℚ) ^ 2 := by
      simp
    rw [← h1] at h
    exact_mod_cast h
  have hp_idx : (rmul (C.I i) (p : ℚ)).relIndex (C.I i) = p ^ 4 := by
    have h := relIndex_rmul_glue C.hc₁ C.hc₃ (C.glue 0 i) (C.glue 0 i)
      (show ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 by
        intro h0
        have := congrArg QuaternionAlgebra.re h0
        simp [hp_ne_zero C] at this)
      (by rw [C.latt_glue_zero i]; exact (rmul_p_le_dualP C i).trans (dualP_le C i))
    rw [C.latt_glue_zero i, C.n_glue_zero i,
      show qnrd ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (p : ℚ) ^ 2 by simp [qnrd],
      mul_div_cancel_right₀ _ (C.nI_ne i)] at h
    change (((rmul (C.I i) (p : ℚ)).relIndex (C.I i) : ℕ) : ℚ) = ((p : ℚ) ^ 2) ^ 2 at h
    have h' : (((rmul (C.I i) (p : ℚ)).relIndex (C.I i) : ℕ) : ℚ) = ((p ^ 4 : ℕ) : ℚ) := by
      rw [h]; push_cast; ring
    exact_mod_cast h'
  have hdvd1 : M.relIndex (C.I i) ∣ p ^ 4 := by
    rw [← hp_idx, ← AddSubgroup.relIndex_mul_relIndex _ M (C.I i) hp_le (hM_le.trans (dualP_le C i))]
    exact dvd_mul_left _ _
  have hdvd2 : M.relIndex (C.I i) ∣ (nrdZ π).natAbs ^ 2 := by
    rw [← hπ_idx, ← AddSubgroup.relIndex_mul_relIndex _ M (C.I i) hπ_le (hM_le.trans (dualP_le C i))]
    exact dvd_mul_left _ _
  have hdvd3 : p ^ 2 ∣ M.relIndex (C.I i) := by
    rw [← relIndex_dualP C i, ← AddSubgroup.relIndex_mul_relIndex M (dualP C i) (C.I i) hM_le (dualP_le C i)]
    exact dvd_mul_left _ _
  rw [Nat.dvd_prime_pow (hp_prime C)] at hdvd1
  obtain ⟨k, hk, hMk⟩ := hdvd1
  have hk_eq : k = 2 := by
    have hk_ge : 2 ≤ k := by
      rw [hMk] at hdvd3
      exact (Nat.pow_dvd_pow_iff_le_right (hp_prime C).one_lt).mp hdvd3
    have hk_le : k ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have h3 : p ^ 3 ∣ (nrdZ π).natAbs ^ 2 :=
        dvd_trans (Nat.pow_dvd_pow p (by omega : 3 ≤ k)) (hMk ▸ hdvd2)
      have h3' : p ^ 2 ∣ (nrdZ π).natAbs := by
        have h4 : (nrdZ π).natAbs ≠ 0 := by
          intro h0
          rw [Int.natAbs_eq_zero.mp h0] at hπ2
          exact hπ2 (dvd_zero _)
        have hval := (Nat.Prime.pow_dvd_iff_le_factorization (hp_prime C) (pow_ne_zero 2 h4)).mp h3
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
        exact (Nat.Prime.pow_dvd_iff_le_factorization (hp_prime C) h4).mpr (by omega)
      exact hπ2 (Int.natCast_dvd.mpr (by simpa using h3'))
    omega
  rw [hk_eq] at hMk
  have hrel := AddSubgroup.relIndex_mul_relIndex M (dualP C i) (C.I i) hM_le (dualP_le C i)
  rw [hMk, relIndex_dualP C i] at hrel
  have h1 : M.relIndex (dualP C i) = 1 :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (hp_pos C) 2) (by linarith)
  exact le_antisymm hM_le (AddSubgroup.relIndex_eq_one.mp h1)

/-- **Nakayama at `p`**: every left `C.O 0`-lattice `L ≤ C.I i` with `p ∣ [C.I i : L]` is
contained in `dualP C i`. -/
theorem le_dualP_of_p_dvd_relIndex (i : Fin h) {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hL : IsLeftLattice (C.O 0) L) (hle : L ≤ C.I i) (hp_dvd : p ∣ L.relIndex (C.I i)) :
    L ≤ dualP C i := by
  set K := L ⊔ dualP C i
  have hK_le : K ≤ C.I i := sup_le hle (dualP_le C i)
  have hdual_le : dualP C i ≤ K := le_sup_right
  have hK_lat : IsLeftLattice (C.O 0) K := by
    obtain ⟨_, d, hd, hdO, _⟩ := dualP_isLeftLattice C i
    refine ⟨fun o ho w hw ↦ ?_, d, hd, fun a ha ↦ hdual_le (hdO a ha), fun a ha ↦ ?_⟩
    · rw [AddSubgroup.mem_sup] at hw
      obtain ⟨l, hl, z, hz, rfl⟩ := hw
      rw [mul_add]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hL.1 o ho l hl))
        (AddSubgroup.mem_sup_right (dualP_mul_left C i ho hz))
    · rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (C.integral i (hK_le ha)) d
  have hK_sq : IsSquare (K.relIndex (C.I i)) := by
    obtain ⟨m, hm⟩ := isSquare_relIndex_of_isLeftLattice C hK_lat (hK_le.trans (C.integral i))
    rw [← AddSubgroup.relIndex_mul_relIndex K (C.I i) (C.O 0).toAddSubgroup hK_le (C.integral i),
      relIndex_I_O0 C i, ← sq] at hm
    have hnI0 : C.nI i ≠ 0 := by exact_mod_cast C.nI_ne i
    have hdvd : C.nI i ^ 2 ∣ m ^ 2 := ⟨K.relIndex (C.I i), by linarith⟩
    have hdvd' : C.nI i ∣ m := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd
    obtain ⟨q₀, rfl⟩ := hdvd'
    refine ⟨q₀, ?_⟩
    have h1 : K.relIndex (C.I i) * C.nI i ^ 2 = q₀ ^ 2 * C.nI i ^ 2 := by linarith
    have := Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hnI0) 2) h1
    simpa [sq] using this
  have hK_dvd : K.relIndex (C.I i) ∣ p ^ 2 := by
    rw [← relIndex_dualP C i, ← AddSubgroup.relIndex_mul_relIndex (dualP C i) K (C.I i) hdual_le hK_le]
    exact dvd_mul_left _ _
  -- Show `K ≠ C.I i` by Nakayama + Cauchy's theorem
  have hK_ne : K ≠ C.I i := by
    intro hKI
    have hmul_le : mulSubgroup (ramIdeal C 0) (C.I i) ≤ L ⊔ rmul (C.I i) (p : ℚ) := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨r, hr, y, hy, rfl⟩
      rw [← hKI, AddSubgroup.mem_sup] at hy
      obtain ⟨l, hl, z, hz, rfl⟩ := hy
      rw [mul_add]
      refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hL.1 r (ramIdeal_le C 0 hr) l hl))
        (AddSubgroup.mem_sup_right ?_)
      rw [← mulSubgroup_ramIdeal_zero_I C i] at hz
      refine AddSubgroup.closure_induction
        (p := fun z _ ↦ r * z ∈ rmul (C.I i) (p : ℚ))
        ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨r', hr', w, hw, rfl⟩
        obtain ⟨o, ho, hop⟩ := mem_rmul.mp (mul_mem_rmul_p_of_mem_ramIdeal C 0 hr hr')
        refine mem_rmul.mpr ⟨o * w, C.left_mul i o ho w hw, ?_⟩
        rw [← mul_assoc, ← hop, QuaternionAlgebra.mul_coe_eq_smul, QuaternionAlgebra.mul_coe_eq_smul,
          smul_mul_assoc]
      · rw [mul_zero]; exact (rmul (C.I i) (p : ℚ)).zero_mem
      · intro a b _ _ ha hb; rw [mul_add]; exact (rmul (C.I i) (p : ℚ)).add_mem ha hb
      · intro a _ ha; rw [mul_neg]; exact (rmul (C.I i) (p : ℚ)).neg_mem ha
    rw [mulSubgroup_ramIdeal_zero_I C i] at hmul_le
    have hLp : L ⊔ rmul (C.I i) (p : ℚ) = C.I i :=
      le_antisymm (sup_le hle ((rmul_p_le_dualP C i).trans (dualP_le C i)))
        (fun x hx ↦ sup_le le_sup_left hmul_le (show x ∈ K by rwa [hKI]))
    -- Pass to the finite quotient `Q = C.I i ⧸ L.addSubgroupOf (C.I i)`
    set H := L.addSubgroupOf (C.I i)
    set Q := C.I i ⧸ H
    have hQcard : Nat.card Q = L.relIndex (C.I i) := rfl
    have hLidx_ne0 : L.relIndex (C.I i) ≠ 0 := by
      intro h0
      have hMO0 := AddSubgroup.relIndex_mul_relIndex L (C.I i) (C.O 0).toAddSubgroup hle (C.integral i)
      rw [h0, zero_mul] at hMO0
      obtain ⟨_, d, hd, hdO, _⟩ := hL
      have hd_le : rmul (C.O 0).toAddSubgroup (d : ℚ) ≤ L := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_rmul.mp hz
        rw [QuaternionAlgebra.mul_coe_eq_smul]
        exact hdO x hx
      have hd_idx : (rmul (C.O 0).toAddSubgroup (d : ℚ)).relIndex (C.O 0).toAddSubgroup ≠ 0 := by
        have hd0 : ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
          intro h0'
          have := congrArg QuaternionAlgebra.re h0'
          simp [hd.ne'] at this
        have h := C.relIndex_rmul 0 hd0 (by rw [C.I_zero]; exact hd_le.trans (hle.trans (C.integral i)))
        rw [C.I_zero, C.nI_zero, Nat.cast_one, mul_one,
          show qnrd ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (d : ℚ) ^ 2 by simp [qnrd]] at h
        intro hzero
        rw [hzero, Nat.cast_zero] at h
        have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        exact pow_ne_zero 2 (pow_ne_zero 2 hdq) h.symm
      have hmul := AddSubgroup.relIndex_mul_relIndex _ L (C.O 0).toAddSubgroup hd_le
        (hle.trans (C.integral i))
      rw [← hMO0, mul_zero] at hmul
      exact hd_idx hmul.symm
    have : Finite Q := Nat.finite_of_card_ne_zero (hQcard ▸ hLidx_ne0)
    let _ : Fintype Q := Fintype.ofFinite Q
    -- Multiplication by `p` is surjective on `Q`
    have hsurj : Function.Surjective (fun q : Q ↦ p • q) := by
      intro q
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hy : (y : ℍ[ℚ, c₁, 0, c₃]) ∈ L ⊔ rmul (C.I i) (p : ℚ) := by rw [hLp]; exact y.2
      rw [AddSubgroup.mem_sup] at hy
      obtain ⟨l, hl, z0, hz0, hlw⟩ := hy
      obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz0
      refine ⟨QuotientAddGroup.mk ⟨w, hw⟩, ?_⟩
      dsimp only
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
      change -((p • (⟨w, hw⟩ : C.I i) : C.I i) : ℍ[ℚ, c₁, 0, c₃]) + y ∈ L
      have hpw : ((p • (⟨w, hw⟩ : C.I i) : C.I i) : ℍ[ℚ, c₁, 0, c₃]) =
          w * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [AddSubgroup.coe_nsmul, QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
      rw [hpw, ← hlw]
      simpa [add_comm] using hl
    have hinj : Function.Injective (fun q : Q ↦ p • q) := Finite.injective_iff_surjective.mpr hsurj
    -- Cauchy's theorem gives an element of order `p` in `Q`, contradicting injectivity!
    have hdvd_card : p ∣ Fintype.card (Multiplicative Q) := by
      rw [Fintype.card_multiplicative, ← Nat.card_eq_fintype_card, hQcard]
      exact hp_dvd
    have : Fact p.Prime := ⟨hp_prime C⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd_card
    have hg_ne : (Multiplicative.toAdd g) ≠ 0 := by
      intro h0
      have h1 : g = 1 := h0
      rw [h1, orderOf_one] at hg
      exact (hp_prime C).ne_one hg.symm
    have hpg : p • (Multiplicative.toAdd g) = 0 := by
      have hpow : g ^ orderOf g = 1 := pow_orderOf_eq_one g
      rw [hg] at hpow
      exact hpow
    exact hg_ne (hinj (hpg.trans (nsmul_zero p).symm))
  -- Therefore `K.relIndex (C.I i) = p ^ 2`, so `K = dualP C i`, hence `L ≤ dualP C i`.
  rw [Nat.dvd_prime_pow (hp_prime C)] at hK_dvd
  obtain ⟨k, hk, hKk⟩ := hK_dvd
  have hk2 : k = 2 := by
    interval_cases k
    · simp at hKk
      exact absurd (le_antisymm hK_le hKk) hK_ne
    · rw [pow_one] at hKk
      obtain ⟨m, hm⟩ := hK_sq
      rw [hKk, ← sq] at hm
      have hm0 : m ≠ 0 := fun h0 ↦ (hp_ne_zero C) (by simpa [h0] using hm)
      have hval := congrArg (fun t : ℕ ↦ t.factorization p) hm
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (hp_prime C).factorization_self] at hval
      omega
    · rfl
  rw [hk2] at hKk
  have hrel := AddSubgroup.relIndex_mul_relIndex (dualP C i) K (C.I i) hdual_le hK_le
  rw [relIndex_dualP C i, hKk] at hrel
  have h1 : (dualP C i).relIndex K = 1 :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (hp_pos C) 2) (by linarith)
  have hK_eq : K = dualP C i := le_antisymm (AddSubgroup.relIndex_eq_one.mp h1) hdual_le
  rw [← hK_eq]
  exact le_sup_left

/-- Conjugating a unit of `C.O (alPerm C i)` by `alElem C i` yields a unit of `C.O i`. -/
noncomputable def conjUnitAlElem (i : Fin h) (u : (C.O (alPerm C i))ˣ) : (C.O i)ˣ :=
  let α := alElem C i
  let hα := qnrd_alElem_ne_zero C i
  let uVal : ℍ[ℚ, c₁, 0, c₃] := ((u : C.O (alPerm C i)) : ℍ[ℚ, c₁, 0, c₃])
  let uInv : ℍ[ℚ, c₁, 0, c₃] := (((u⁻¹ : (C.O (alPerm C i))ˣ) : C.O (alPerm C i)) : ℍ[ℚ, c₁, 0, c₃])
  have hmem : ∀ z ∈ C.O (alPerm C i), qinv α * z * α ∈ C.O i := fun z hz ↦ by
    rw [conj_alElem_mem_iff C i]
    have heq : α * (qinv α * z * α) * qinv α = z := by
      calc α * (qinv α * z * α) * qinv α
          = (α * qinv α) * z * (α * qinv α) := by simp only [mul_assoc]
        _ = z := by rw [mul_qinv hα, one_mul, mul_one]
    rwa [heq]
  { val := ⟨qinv α * uVal * α, hmem uVal (u : C.O (alPerm C i)).2⟩
    inv := ⟨qinv α * uInv * α, hmem uInv ((u⁻¹ : (C.O (alPerm C i))ˣ) : C.O (alPerm C i)).2⟩
    val_inv := Subtype.ext <| by
      show qinv α * uVal * α * (qinv α * uInv * α) = 1
      calc qinv α * uVal * α * (qinv α * uInv * α)
          = qinv α * uVal * (α * qinv α) * uInv * α := by simp only [mul_assoc]
        _ = qinv α * (uVal * uInv) * α := by rw [mul_qinv hα, mul_one]; simp only [mul_assoc]
        _ = qinv α * 1 * α := by
            have h1 : uVal * uInv = 1 := by
              rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
            rw [h1]
        _ = 1 := by rw [mul_one, qinv_mul hα]
    inv_val := Subtype.ext <| by
      show qinv α * uInv * α * (qinv α * uVal * α) = 1
      calc qinv α * uInv * α * (qinv α * uVal * α)
          = qinv α * uInv * (α * qinv α) * uVal * α := by simp only [mul_assoc]
        _ = qinv α * (uInv * uVal) * α := by rw [mul_qinv hα, mul_one]; simp only [mul_assoc]
        _ = qinv α * 1 * α := by
            have h1 : uInv * uVal = 1 := by
              rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
            rw [h1]
        _ = 1 := by rw [mul_one, qinv_mul hα] }

/-- **Factoring out the `p`-part of any left `C.O 0`-lattice `L ≤ C.I i`**:
there exist `k : ℕ`, a left `C.O 0`-lattice `L₀ ≤ C.I j` with `¬ p ∣ [C.I j : L₀]`, and a scalar/AL
factor `β` such that `L = rmul L₀ β` with:
- if `Even k`: `j = i` and `β = u * p^(k/2)` (`u ∈ (C.O i)ˣ`),
- if `Odd k`: `j = alPerm C i` and `β = alElem C i * u * p^(k/2)` (`u ∈ (C.O i)ˣ`). -/
theorem exists_factor_p_part (i : Fin h) {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hL : IsLeftLattice (C.O 0) L) (hle : L ≤ C.I i) :
    (∃ (L₀ : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) (m : ℕ) (u : (C.O i)ˣ),
        IsLeftLattice (C.O 0) L₀ ∧ L₀ ≤ C.I i ∧ ¬ p ∣ L₀.relIndex (C.I i) ∧
        L = rmul L₀ (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) ^ m : ℚ))) ∨
    (∃ (L₀ : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) (m : ℕ) (u : (C.O i)ˣ),
        IsLeftLattice (C.O 0) L₀ ∧ L₀ ≤ C.I (alPerm C i) ∧
        ¬ p ∣ L₀.relIndex (C.I (alPerm C i)) ∧
        L = rmul L₀ (alElem C i * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) ^ m : ℚ))) := by
  -- Strong induction on `N = L.relIndex (C.I i)`
  suffices ∀ N : ℕ, ∀ (i : Fin h) (L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]),
      L.relIndex (C.I i) = N → IsLeftLattice (C.O 0) L → L ≤ C.I i →
      (∃ (L₀ : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) (m : ℕ) (u : (C.O i)ˣ),
          IsLeftLattice (C.O 0) L₀ ∧ L₀ ≤ C.I i ∧ ¬ p ∣ L₀.relIndex (C.I i) ∧
          L = rmul L₀ (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) ^ m : ℚ))) ∨
      (∃ (L₀ : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) (m : ℕ) (u : (C.O i)ˣ),
          IsLeftLattice (C.O 0) L₀ ∧ L₀ ≤ C.I (alPerm C i) ∧
          ¬ p ∣ L₀.relIndex (C.I (alPerm C i)) ∧
          L = rmul L₀ (alElem C i * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) ^ m : ℚ))) by
    exact this _ i L rfl hL hle
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro i L hN hL hle
  by_cases hpdvd : p ∣ L.relIndex (C.I i)
  · have hL_dual : L ≤ dualP C i := le_dualP_of_p_dvd_relIndex C i hL hle hpdvd
    set j := alPerm C i
    set α := alElem C i
    have hα := qnrd_alElem_ne_zero C i
    set L₁ := rmul L (qinv α)
    have hL₁_le : L₁ ≤ C.I j := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_rmul.mp hz
      have hx' : x ∈ rmul (C.I j) α := (dualP_eq_rmul_alElem C i) ▸ hL_dual hx
      obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hx'
      rwa [mul_assoc, mul_qinv hα, mul_one]
    have hL₁_lat : IsLeftLattice (C.O 0) L₁ := by
      obtain ⟨hL_left, d₁, hd₁, hd₁O, _⟩ := hL
      obtain ⟨_, d₂, hd₂, hd₂O, _⟩ := C.isLeftLattice j
      have hα_den : (d₂ : ℚ) • α ∈ C.O 0 := by
        have h1 : (d₂ : ℚ) • (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ C.I j := hd₂O 1 (C.O 0).one_mem
        have h2 : ((d₂ : ℚ) • (1 : ℍ[ℚ, c₁, 0, c₃])) * α ∈ dualP C i := by
          rw [dualP_eq_rmul_alElem C i]; exact mul_mem_rmul h1 α
        rw [smul_mul_assoc, one_mul] at h2
        exact C.integral i (dualP_le C i h2)
      refine ⟨rmul_left_mul hL_left (qinv α), d₁ * d₂, Nat.mul_pos hd₁ hd₂, fun x hx ↦ ?_,
        fun y hy ↦ ?_⟩
      · have h1 : (d₁ : ℚ) • (x * ((d₂ : ℚ) • α)) ∈ L :=
          hd₁O _ ((C.O 0).mul_mem hx hα_den)
        refine mem_rmul.mpr ⟨_, h1, ?_⟩
        rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_qinv hα, mul_one,
          smul_smul, Nat.cast_mul]
      · rw [Nat.cast_smul_eq_nsmul]
        exact nsmul_mem (C.integral j (hL₁_le hy)) (d₁ * d₂)
    have hL₁_idx : L₁.relIndex (C.I j) * p ^ 2 = N := by
      have hmap := AddSubgroup.relIndex_map_map_of_injective L₁ (C.I j) (mulRight_injective hα)
      change (rmul L₁ α).relIndex (rmul (C.I j) α) = L₁.relIndex (C.I j) at hmap
      rw [rmul_rmul, qinv_mul hα, rmul_one, ← dualP_eq_rmul_alElem C i] at hmap
      rw [← hmap, ← relIndex_dualP C i,
        AddSubgroup.relIndex_mul_relIndex L (dualP C i) (C.I i) hL_dual (dualP_le C i), hN]
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0] at hN
      obtain ⟨_, d, hd, hdO, _⟩ := hL
      have hd_le : rmul (C.O 0).toAddSubgroup (d : ℚ) ≤ L := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_rmul.mp hz
        rw [QuaternionAlgebra.mul_coe_eq_smul]
        exact hdO x hx
      have hd0 : ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
        intro h0'; have := congrArg QuaternionAlgebra.re h0'; simp [hd.ne'] at this
      have h1 := C.relIndex_rmul 0 hd0 (by rw [C.I_zero]; exact hd_le.trans (hle.trans (C.integral i)))
      have hmul := AddSubgroup.relIndex_mul_relIndex L (C.I i) (C.O 0).toAddSubgroup hle (C.integral i)
      rw [hN, zero_mul] at hmul
      have hmul2 := AddSubgroup.relIndex_mul_relIndex _ L (C.O 0).toAddSubgroup hd_le
        (hle.trans (C.integral i))
      rw [← hmul, mul_zero] at hmul2
      rw [C.I_zero, C.nI_zero, Nat.cast_one, mul_one, ← hmul2, Nat.cast_zero,
        show qnrd ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (d : ℚ) ^ 2 by simp [qnrd]] at h1
      exact pow_ne_zero 2 (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd.ne')) h1.symm
    have hlt : L₁.relIndex (C.I j) < N := by
      have hp2 : 1 < p ^ 2 := by
        have := (hp_prime C).one_lt; nlinarith
      have hpos1 : 0 < L₁.relIndex (C.I j) := Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, zero_mul] at hL₁_idx; omega)
      nlinarith
    have hL_eq_L₁ : L = rmul L₁ α := by rw [rmul_rmul, qinv_mul hα, rmul_one]
    rcases ih (L₁.relIndex (C.I j)) hlt j L₁ rfl hL₁_lat hL₁_le with
      ⟨L₀, m, u, hL₀, hL₀le, hL₀ndvd, hL₁eq⟩ | ⟨L₀, m, u, hL₀, hL₀le, hL₀ndvd, hL₁eq⟩
    · right
      let u' : (C.O i)ˣ := conjUnitAlElem C i u
      refine ⟨L₀, m, u', hL₀, hL₀le, hL₀ndvd, ?_⟩
      rw [hL_eq_L₁, hL₁eq, rmul_rmul]
      congr 1
      show ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) ^ m : ℚ) * α =
        α * (qinv α * ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α) * ((p : ℚ) ^ m : ℚ)
      have hcomm : (((p : ℚ) ^ m : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * α =
          α * (((p : ℚ) ^ m : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul]
      rw [mul_assoc, hcomm, ← mul_assoc]
      congr 1
      calc ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α
          = (α * qinv α) * ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α := by rw [mul_qinv hα, one_mul]
        _ = α * (qinv α * ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α) := by simp only [mul_assoc]
    · left
      rw [alPerm_involutive C i] at hL₀le hL₀ndvd
      obtain ⟨v, hv⟩ := exists_unit_alElem_mul C i
      let u' : (C.O i)ˣ := conjUnitAlElem C i u
      refine ⟨L₀, m + 1, v * u', hL₀, hL₀le, hL₀ndvd, ?_⟩
      rw [hL_eq_L₁, hL₁eq, rmul_rmul]
      congr 1
      have hcomm1 : (((p : ℚ) ^ m : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * α =
          α * (((p : ℚ) ^ m : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul]
      have hcomm2 : ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * ((u' : C.O i) : ℍ[ℚ, c₁, 0, c₃]) =
          ((u' : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul]
      have hu_eq : ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α = α * ((u' : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
        show ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α = α * (qinv α * ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α)
        calc ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α
            = (α * qinv α) * ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α := by rw [mul_qinv hα, one_mul]
          _ = α * (qinv α * ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α) := by simp only [mul_assoc]
      calc alElem C j * ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) ^ m : ℚ) * α
          = alElem C j * (((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * α) * ((p : ℚ) ^ m : ℚ) := by
            rw [mul_assoc (alElem C j * _), hcomm1, ← mul_assoc, mul_assoc (alElem C j)]
        _ = (alElem C j * α) * ((u' : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) ^ m : ℚ) := by
            rw [hu_eq]; simp only [mul_assoc]
        _ = ((v : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) *
              ((u' : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) ^ m : ℚ) := by rw [hv]
        _ = (((v * u' : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
              (((p : ℚ) ^ (m + 1) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
            rw [Units.val_mul, Subring.coe_mul, mul_assoc ((v : C.O i) : ℍ[ℚ, c₁, 0, c₃]),
              hcomm2, ← mul_assoc ((v : C.O i) : ℍ[ℚ, c₁, 0, c₃]), mul_assoc,
              ← QuaternionAlgebra.coe_mul, pow_succ']
  · left
    exact ⟨L, 0, 1, hL, hle, hpdvd, by simp [rmul_one]⟩

/-! ## Arithmetic corollaries: Legendre sign of `-c` and vanishing of `OptEmb` -/

/-- **`legendreSym p (-(C.glue i i).c) = -1`**: the quadratic form on Gross's ternary lattice
`S₁` mod `p` has non-square negative leading coefficient. -/
theorem legendreSym_neg_c_eq_neg_one (i : Fin h) [Fact p.Prime] :
    legendreSym p (-(C.glue i i).c) = -1 := by
  set Q := C.glue i i
  have hO := classList_intOrder C i
  have hc0 : ((-(Q.c) : ℤ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun hd ↦ Q.hc (dvd_neg.mp hd)
  rcases legendreSym.eq_one_or_neg_one p hc0 with h1 | hm1
  · exfalso
    obtain ⟨rZ, hrZ⟩ := (legendreSym.eq_one_iff p hc0).mp h1
    set r : ℤ := (rZ.val : ℤ)
    have hr : (p : ℤ) ∣ r ^ 2 + Q.c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hcast : (r : ZMod p) = rZ := by simp [r]
      rw [hcast, sq, ← hrZ, Int.cast_neg]
      ring
    obtain ⟨k₀, hk₀⟩ := exists_not_dvd_muL C i
    set y : Fin 3 → ℤ := Pi.single k₀ 1
    set μ₀ : ℤ := muL Q.mu ![y 0, y 1, y 2, 0, 0, 0]
    have hμ₀ : ¬ (p : ℤ) ∣ μ₀ := by
      have heq : μ₀ = Q.mu (Fin.castAdd 3 k₀) := by
        fin_cases k₀ <;> simp [μ₀, y, muL]
      rwa [heq]
    obtain ⟨x, hx⟩ := (mem_range_ofTau1_iff Q (C.n_glue_diag i) (C.latt_glue_diag i) hO
      (ofTau1 Q y)).mp ⟨y, rfl⟩
    have hδ_mem : ofTau1 Q y ∈ C.O i := by
      rw [← hx]
      have h2 : (2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) = ((x + x : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [Subring.coe_add, two_smul]
      have ht : ((trdZ x : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = ((trdZ x : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [MassFormula.Residue.coe_intCast]
      rw [h2, ht]
      exact (C.O i).sub_mem (x + x).2 (trdZ x : C.O i).2
    set δ : C.O i := ⟨ofTau1 Q y, hδ_mem⟩
    have hδ_re : (δ : ℍ[ℚ, c₁, 0, c₃]).re = 0 := by
      simp [δ, ofTau1, re_tau1_zero]
    have hδ_nrd : nrdZ δ = tf Q.S₁ (y 0) (y 1) (y 2) := by
      have h1' := hO.nrdZ_cast δ
      have h2' := Q.norm₁ (y 0) (y 1) (y 2)
      change (nrdZ δ : ℚ) = qnrd (ofTau1 Q y) at h1'
      change (tf Q.S₁ (y 0) (y 1) (y 2) : ℚ) = qnrd (ofTau1 Q y) at h2'
      rw [← h2'] at h1'
      exact_mod_cast h1'
    set z : C.O i := ((r * μ₀ : ℤ) : C.O i) + δ
    have hz_nrd : nrdZ z = (r * μ₀) ^ 2 + nrdZ δ := by
      have hq : (nrdZ z : ℚ) = qnrd (z : ℍ[ℚ, c₁, 0, c₃]) := hO.nrdZ_cast z
      have hz_coe : (z : ℍ[ℚ, c₁, 0, c₃]) = (((r * μ₀ : ℤ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + δ := by
        rw [Subring.coe_add, MassFormula.Residue.coe_intCast]
      rw [hz_coe, qnrd_add] at hq
      have hqp : qpolar (((r * μ₀ : ℤ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) (δ : ℍ[ℚ, c₁, 0, c₃]) = 0 := by
        simp [qpolar_eq, hδ_re]
      rw [hqp, mul_zero, add_zero, show qnrd (((r * μ₀ : ℤ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
        ((r * μ₀ : ℤ) : ℚ) ^ 2 by simp [qnrd], ← hO.nrdZ_cast δ] at hq
      exact_mod_cast hq
    have hp_nrd : (p : ℤ) ∣ nrdZ z := by
      have hsq := Q.sq₁ ![y 0, y 1, y 2, 0, 0, 0]
      have hN1 : N₁ Q.S₁ ![y 0, y 1, y 2, 0, 0, 0] = nrdZ δ := by
        rw [hδ_nrd, N₁]; rfl
      rw [hN1] at hsq
      have h2 : (p : ℤ) ∣ (r ^ 2 + Q.c) * μ₀ ^ 2 := hr.mul_right _
      have heq : nrdZ z = (r ^ 2 + Q.c) * μ₀ ^ 2 + (nrdZ δ - Q.c * μ₀ ^ 2) := by
        rw [hz_nrd]; ring
      rw [heq]
      exact h2.add hsq
    have hzP : (z : ℍ[ℚ, c₁, 0, c₃]) ∈ ramIdeal C i :=
      (mem_ramIdeal_iff_p_dvd_nrdZ C i z).mpr hp_nrd
    obtain ⟨k, hk⟩ := ((mem_ramIdeal_iff C i _).mp hzP).2 1 (C.O i).one_mem
    have htr : 2 * qpolar (z : ℍ[ℚ, c₁, 0, c₃]) 1 = ((2 * r * μ₀ : ℤ) : ℚ) := by
      have hz_coe : (z : ℍ[ℚ, c₁, 0, c₃]) = (((r * μ₀ : ℤ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + δ := by
        rw [Subring.coe_add, MassFormula.Residue.coe_intCast]
      rw [hz_coe]
      simp [qpolar_eq, hδ_re]
      ring
    rw [htr] at hk
    have hp2rμ : (p : ℤ) ∣ 2 * r * μ₀ := ⟨k, by exact_mod_cast hk⟩
    have hpr : (p : ℤ) ∣ r := by
      rcases (hp_int_prime C).dvd_or_dvd hp2rμ with h2r | hμ
      · exact ((hp_int_prime C).dvd_or_dvd h2r).resolve_left (not_p_dvd_two C)
      · exact absurd hμ hμ₀
    have hpc : (p : ℤ) ∣ Q.c := by
      have := hr.sub (dvd_pow hpr two_ne_zero)
      simpa using this
    exact Q.hc hpc
  · exact hm1

/-- **Split vanishing**: if `jacobiSym d p = 1`, no element of `C.O i` has discriminant `d`,
so `OptEmb (C.O i) d hd` is empty. -/
theorem isEmpty_optEmb_of_jacobiSym_eq_one (i : Fin h) {d : ℤ} (hd_neg : d < 0)
    (hd : d % 4 = 0 ∨ d % 4 = 1) (hsplit : jacobiSym d p = 1) :
    IsEmpty (OptEmb (C.O i) d hd) := by
  have : Fact p.Prime := ⟨hp_prime C⟩
  set Q := C.glue i i
  have hO := classList_intOrder C i
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨x, htr, hnr, _⟩ := optEmbEquivPrimitive hO hd_neg hd φ
  have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
    rcases hq with rfl | rfl
    · exact ⟨4 * q ^ 2 - q, by ring⟩
    · exact ⟨4 * q ^ 2 + q, by ring⟩
  have hdisc : elemDisc x = d := by
    rw [elemDisc, htr, hnr, Int.mul_ediv_cancel' hd4]
    ring
  obtain ⟨y, hy⟩ := exists_ofTau1_eq_two_mul_sub_trd Q (C.n_glue_diag i) (C.latt_glue_diag i) hO x
  have htf : tf Q.S₁ (y 0) (y 1) (y 2) = -d := by
    have h1 := Q.norm₁ (y 0) (y 1) (y 2)
    change (tf Q.S₁ (y 0) (y 1) (y 2) : ℚ) = qnrd (ofTau1 Q y) at h1
    rw [hy, hO.trdZ_cast x, ← nrd_eq_qnrd, nrd_two_mul_sub_trd (x : ℍ[ℚ, c₁, 0, c₃]), nrd_eq_qnrd,
      ← hO.trdZ_cast x, ← hO.nrdZ_cast x] at h1
    have h2 : (tf Q.S₁ (y 0) (y 1) (y 2) : ℚ) = (-(elemDisc x) : ℚ) := by
      simp only [elemDisc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
      linarith
    rw [hdisc] at h2
    exact_mod_cast h2
  have hsq := Q.sq₁ ![y 0, y 1, y 2, 0, 0, 0]
  have hN1 : N₁ Q.S₁ ![y 0, y 1, y 2, 0, 0, 0] = -d := by rw [N₁]; exact htf
  rw [hN1] at hsq
  set m := muL Q.mu ![y 0, y 1, y 2, 0, 0, 0]
  have hmod : (d : ZMod p) = ((-Q.c * m ^ 2 : ℤ) : ZMod p) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have heq : d - -Q.c * m ^ 2 = -(-d - Q.c * m ^ 2) := by ring
    rw [heq]
    exact dvd_neg.mpr hsq
  have hleg_d : legendreSym p d = 1 := by
    rwa [← jacobiSym.legendreSym.to_jacobiSym] at hsplit
  have hleg_eq : legendreSym p d = legendreSym p (-Q.c * m ^ 2) := by
    simpa [legendreSym] using congrArg (quadraticChar (ZMod p)) hmod
  rw [hleg_d, legendreSym.mul, legendreSym_neg_c_eq_neg_one C i] at hleg_eq
  have hm0 : (m : ZMod p) ≠ 0 := by
    intro h0
    have hz : legendreSym p (m ^ 2) = 0 := by
      rw [legendreSym.eq_zero_iff]; push_cast; simp [h0]
    rw [hz, mul_zero] at hleg_eq
    norm_num at hleg_eq
  have hmsq : legendreSym p (m ^ 2) = 1 := by
    rw [sq, legendreSym.mul]
    rcases legendreSym.eq_one_or_neg_one p hm0 with h | h <;> rw [h] <;> norm_num
  rw [hmsq] at hleg_eq
  norm_num at hleg_eq

/-- **No optimal embeddings when `p² ∣ d`**: if `p² ∣ d`, every element of discriminant `d` in
`C.O i` has `p ∣ elemConductor`, contradicting optimality. -/
theorem isEmpty_optEmb_of_p_sq_dvd (i : Fin h) {d : ℤ} (hd_neg : d < 0)
    (hd : d % 4 = 0 ∨ d % 4 = 1) (hdiv : (p : ℤ) ^ 2 ∣ d) :
    IsEmpty (OptEmb (C.O i) d hd) := by
  have hO := classList_intOrder C i
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨x, htr, hnr, hprim⟩ := optEmbEquivPrimitive hO hd_neg hd φ
  have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
    rcases hq with rfl | rfl
    · exact ⟨4 * q ^ 2 - q, by ring⟩
    · exact ⟨4 * q ^ 2 + q, by ring⟩
  have hdisc : elemDisc x = d := by
    rw [elemDisc, htr, hnr, Int.mul_ediv_cancel' hd4]
    ring
  set δ : C.O i := (2 : ℤ) • x - (trdZ x : C.O i)
  have hδ_coe : (δ : ℍ[ℚ, c₁, 0, c₃]) = (2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ x : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
    rw [AddSubgroupClass.coe_sub, two_zsmul, Subring.coe_add, two_smul,
      MassFormula.Residue.coe_intCast]
  have hδ_nrd : nrdZ δ = -d := by
    have h1 := hO.nrdZ_cast δ
    rw [hδ_coe, hO.trdZ_cast x, ← nrd_eq_qnrd, nrd_two_mul_sub_trd (x : ℍ[ℚ, c₁, 0, c₃]),
      nrd_eq_qnrd, ← hO.trdZ_cast x, ← hO.nrdZ_cast x] at h1
    have h2 : (nrdZ δ : ℚ) = (-(elemDisc x) : ℚ) := by
      simp only [elemDisc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
      linarith
    rw [hdisc] at h2
    exact_mod_cast h2
  have hp2_nrd : (p : ℤ) ^ 2 ∣ nrdZ δ := by rw [hδ_nrd]; exact dvd_neg.mpr hdiv
  obtain ⟨z, hzO, hzp⟩ := mem_rmul.mp ((mem_rmul_p_iff_p_sq_dvd_nrdZ C i δ).mpr hp2_nrd)
  set z' : C.O i := ⟨z, hzO⟩
  have hδ_eq : δ = (p : ℤ) • z' := by
    apply Subtype.ext
    rw [AddSubgroupClass.coe_zsmul, ← hzp, QuaternionAlgebra.mul_coe_eq_smul]
    change (p : ℚ) • z = (p : ℤ) • z
    rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  -- Since `p` is odd, `a * p + b * 2 = 1`, giving `IsElemDiv (C.O i) x p`
  obtain ⟨a, b, hab⟩ := (hp_int_prime C).coprime_iff_not_dvd.mpr (not_p_dvd_two C)
  have hdiv_p : IsElemDiv (C.O i) x p := by
    refine ⟨hp_pos C, b * trdZ x, a • x + b • z', ?_⟩
    have h1 : x - ((b * trdZ x : ℤ) : C.O i) = (a * (p : ℤ) + b * 2) • x - b • (trdZ x : C.O i) := by
      rw [hab, one_zsmul, Int.cast_mul, zsmul_eq_mul]
    rw [h1, add_zsmul, mul_zsmul, mul_zsmul, add_sub_assoc, ← smul_sub,
      show (2 : ℤ) • x - (trdZ x : C.O i) = δ from rfl, hδ_eq, smul_add,
      smul_comm (p : ℤ) a x, smul_comm (p : ℤ) b z']
  have hp1 := hprim p hdiv_p
  exact (hp_prime C).ne_one hp1

end RamifiedIdeal

end TauTrack.Corners.Embeddings
