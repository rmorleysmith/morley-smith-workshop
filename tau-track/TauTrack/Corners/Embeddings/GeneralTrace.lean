import TauTrack.Corners.Embeddings.EichlerTheorem
import TauTrack.Corners.Trace.ClassGroup
import TauTrack.Corners.Trace.CuspSpace

/-!
# Eichler's trace formula over an arbitrary `ClassList` for every `m ≥ 1`

Combining Target 1 (`Saturation.ncard_norm_eq_scalar_add_sum_optEmb`, `GrossLink.classList_ncard_norm_eq_r2`)
and Target 2 (`EichlerTheorem.eichler_E1_negNat`, `eichler_E1_of_p_sq_dvd`) with TauCeti's
form–Picard correspondence (`Corners.Trace.classNo_mul_cornerWeight_eq`) and Eichler's mass formula
(`MassFormula.ClassList.mass`) yields Eichler's trace formula uniformly for every class list
`C : MassFormula.ClassList p c₁ c₃ h` and every `m ≥ 1` (with no upper bound on `m`):

* `trace_diag_eq_shapeSide`:
  `∑ i : Fin h, (r2 (C.glue i i).L m : ℚ) / (2 * C.w i) = Corners.Trace.shapeSide p m`,
  for every `m > 0`.
* `brandtMatrix C m`: the Brandt matrix `B(m)_ij = r2 (C.glue i j).L m / (2 * C.w j)` attached to
  a class list `C`.
* `trace_brandtMatrix_eq_shapeSide`: **`(brandtMatrix C m).trace = Corners.Trace.shapeSide p m`**
  for every `m > 0`.
* `cuspTrace_eq_shapeSide_sub_sigmaN` and `cuspTrace_eq_shapeSide_sub_sigma`: the trace of
  `brandtMatrix C m` on the cusp hyperplane `{v : ∑ i, v_i / w_i = 0}` equals
  `shapeSide p m − σ_p(m)` for every `m > 0`, and `shapeSide p m − σ(m)` whenever `p ∤ m`.

Classical (recalled): M. Eichler, *Zur Zahlentheorie der Quaternionen-Algebren*, J. reine angew.
Math. 195 (1955); M. Eichler, *The basis problem for modular forms and the traces of the Hecke
operators*, LNM 320 (1973); B. Gross, *Heights and the special values of L-series* (1987), §1;
J. Voight, *Quaternion Algebras*, §41.5. No novelty is claimed.
-/

open Finset Matrix Quaternion

namespace TauTrack.Corners.Embeddings

open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.ThetaBrandt
open TauTrack.MassFormula TauTrack.Corners.Trace TauCeti

variable {c₁ c₃ : ℚ}

/-! ## Non-discriminant vanishing and single-term bridge -/

/-- If `n ≠ 0` and `-n ≢ 0, 1 (mod 4)`, then there are no primitive reduced binary quadratic forms of
discriminant `-n`, so `classNo n = 0`. -/
theorem classNo_eq_zero_of_not_disc {n : ℕ} (hn0 : n ≠ 0)
    (hnd : ¬ ((-(n : ℤ)) % 4 = 0 ∨ (-(n : ℤ)) % 4 = 1)) :
    Corners.Trace.classNo n = 0 := by
  rw [Corners.Trace.classNo, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hdisc : f.discrim = -(n : ℤ) := ((TauCeti.mem_primitiveReducedForms hn0).mp hf).1
  apply hnd
  rw [← hdisc, BinaryQuadraticForm.discrim_def, discrim]
  rcases Int.emod_two_eq_zero_or_one f.b with hb | hb
  · left
    obtain ⟨k, hk⟩ : ∃ k : ℤ, f.b = 2 * k := ⟨f.b / 2, by omega⟩
    rw [hk]
    have : (2 * k) ^ 2 - 4 * f.a * f.c = 4 * (k ^ 2 - f.a * f.c) := by ring
    rw [this]
    omega
  · right
    obtain ⟨k, hk⟩ : ∃ k : ℤ, f.b = 2 * k + 1 := ⟨f.b / 2, by omega⟩
    rw [hk]
    have : (2 * k + 1) ^ 2 - 4 * f.a * f.c = 4 * (k ^ 2 + k - f.a * f.c) + 1 := by ring
    rw [this]
    omega

/-- **Single-term Eichler bridge**: for any `n ≠ 0` and `d = -n`, the weighted sum of optimal
embeddings of `O_d` across a class list `C` equals half the corresponding `shapeCount` summand
(vanishing automatically when `-n` is not a discriminant or when `p² ∣ n`). -/
theorem sum_optEmb_div_eq_half_shapeTerm {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)
    {n : ℕ} (hn0 : n ≠ 0) {d : ℤ} (hd_eq : d = -(n : ℤ)) :
    (if hmod : d % 4 = 0 ∨ d % 4 = 1 then
      ∑ i : Fin h, (Nat.card (OptEmb (C.O i) d hmod) : ℚ) / (2 * (C.w i : ℚ))
    else 0) =
    if ¬ p ^ 2 ∣ n then
      1 / 2 * ((Corners.Trace.classNo n : ℚ) * Corners.Trace.cornerWeight n *
        (1 - (jacobiSym (-(n : ℤ)) p : ℚ)))
    else 0 := by
  subst hd_eq
  by_cases hmod : (-(n : ℤ)) % 4 = 0 ∨ (-(n : ℤ)) % 4 = 1
  · simp only [hmod, ↓reduceDIte]
    by_cases hp2 : p ^ 2 ∣ n
    · simp only [hp2, not_true_eq_false, ↓reduceIte]
      have hsqZ : (p : ℤ) ^ 2 ∣ (-(n : ℤ)) := dvd_neg.mpr (by exact_mod_cast hp2)
      exact eichler_E1_of_p_sq_dvd C (by omega) hmod hsqZ
    · simp only [hp2, not_false_eq_true, ↓reduceIte]
      have : NeZero n := ⟨hn0⟩
      have hnsqZ : ¬ (p : ℤ) ^ 2 ∣ (-(n : ℤ)) := fun h ↦ hp2 (by exact_mod_cast dvd_neg.mp h)
      have hE1 := eichler_E1_negNat C n hmod hnsqZ
      have hp_odd : Odd p := (hp_prime C).odd_of_ne_two (hp_ne_two C)
      rw [kroneckerSym_eq_jacobiSym (-(n : ℤ)) hp_odd] at hE1
      rw [hE1, Corners.Trace.classNo_mul_cornerWeight_eq n hmod]
      ring
  · simp only [hmod, ↓reduceDIte]
    rw [classNo_eq_zero_of_not_disc hn0 hmod]
    simp

/-! ## Eichler's trace formula on an arbitrary `ClassList` -/

section ClassListTrace

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- **Eichler's mass in the `1 / (2 * w_i)` normalisation**: `∑ i, 1 / (2 * w_i) = (p − 1)/24`. -/
theorem sum_inv_two_w_eq_mass :
    ∑ i : Fin h, (1 : ℚ) / (2 * (C.w i : ℚ)) = ((p : ℚ) - 1) / 24 := by
  have : NeZero p := ⟨hp_ne_zero C⟩
  rw [← C.mass]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [C.card_units i]
  push_cast
  rfl

/-- **Eichler's mass in the `1 / w_i` normalisation**: `∑ i, 1 / w_i = (p − 1)/12`. -/
theorem sum_inv_w_eq_mass :
    ∑ i : Fin h, (1 : ℚ) / (C.w i : ℚ) = ((p : ℚ) - 1) / 12 := by
  have h1 := sum_inv_two_w_eq_mass C
  have h2 : ∑ i : Fin h, (1 : ℚ) / (C.w i : ℚ) =
      2 * ∑ i : Fin h, (1 : ℚ) / (2 * (C.w i : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h2, h1]
  ring

/-- **Eichler's trace formula (diagonal sum form)**: for every class list `C` of `B_{p,∞}` and
every `m > 0`,
`∑ i, r2 (C.glue i i).L m / (2 * C.w i) = (p − 1)/12 · [m = □] + ½ Σ_{s² < 4m} H_p(4m − s²)`. -/
theorem trace_diag_eq_shapeSide {m : ℕ} (hm : 0 < m) :
    ∑ i : Fin h, (r2 (C.glue i i).L m : ℚ) / (2 * (C.w i : ℚ)) =
      Corners.Trace.shapeSide p m := by
  -- Step 1: rewrite `r2 (C.glue i i).L m` via Target 1 (`Saturation` + `GrossLink`).
  have hr2 : ∀ i : Fin h,
      (r2 (C.glue i i).L m : ℚ) / (2 * (C.w i : ℚ)) =
        ((if IsSquare m then 2 else 0 : ℕ) : ℚ) / (2 * (C.w i : ℚ)) +
          ∑ s ∈ Corners.Trace.traceSet m,
            ∑ f ∈ (Finset.filter (fun f : ℕ ↦ f ^ 2 ∣ (4 * (m : ℤ) - s ^ 2).toNat)
                ((4 * (m : ℤ) - s ^ 2).toNat).divisors : Finset ℕ),
              (if hmod : ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
                  (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1) then
                (Nat.card (OptEmb (C.O i) ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2) hmod) : ℚ)
              else 0) / (2 * (C.w i : ℚ)) := by
    intro i
    rw [← classList_ncard_norm_eq_r2 C i m,
      ncard_norm_eq_scalar_add_sum_optEmb C.hc₁ C.hc₃ (classList_intOrder C i) hm
        (classList_finite_norm_shell C i m)]
    rw [Nat.cast_add, add_div]
    congr 1
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hr2]
  rw [Finset.sum_add_distrib, Corners.Trace.shapeSide]
  congr 1
  · -- Step 2: scalar contribution = `(p − 1)/12` if `IsSquare m`, else `0`.
    have hfactor : ∑ i : Fin h, ((if IsSquare m then 2 else 0 : ℕ) : ℚ) / (2 * (C.w i : ℚ)) =
        ((if IsSquare m then 2 else 0 : ℕ) : ℚ) * ∑ i : Fin h, (1 : ℚ) / (2 * (C.w i : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfactor, sum_inv_two_w_eq_mass C]
    split_ifs <;> push_cast <;> ring
  · -- Step 3: swap `∑ i` inside `∑ s` and `∑ f`, then apply `sum_optEmb_div_eq_half_shapeTerm`.
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s ^ 2 < 4 * (m : ℤ) := Corners.Trace.mem_traceSet.mp hs
    set N : ℕ := (4 * (m : ℤ) - s ^ 2).toNat with hN_def
    have hN_cast : (N : ℤ) = 4 * (m : ℤ) - s ^ 2 := Int.toNat_of_nonneg (by omega)
    rw [Finset.sum_comm, Corners.Trace.shapeCount, Finset.mul_sum]
    have hterm : ∀ f ∈ N.divisors.filter (fun f : ℕ ↦ f ^ 2 ∣ N),
        ∑ i : Fin h,
          (if hmod : ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
              (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1) then
            (Nat.card (OptEmb (C.O i) ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2) hmod) : ℚ)
          else 0) / (2 * (C.w i : ℚ)) =
        if ¬ p ^ 2 ∣ N / f ^ 2 then
          1 / 2 * ((Corners.Trace.classNo (N / f ^ 2) : ℚ) *
            Corners.Trace.cornerWeight (N / f ^ 2) *
            (1 - (jacobiSym (-((N / f ^ 2 : ℕ) : ℤ)) p : ℚ)))
        else 0 := by
      intro f hf
      simp only [Finset.mem_filter, Nat.mem_divisors] at hf
      obtain ⟨⟨_, hN0⟩, hf2⟩ := hf
      have hf0 : 0 < f := by
        by_contra h0
        have hf0' : f = 0 := by omega
        subst hf0'; simp at hf2; exact hN0 hf2
      have hfn : f ^ 2 * (N / f ^ 2) = N := Nat.mul_div_cancel' hf2
      have hn0 : N / f ^ 2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hfn; exact hN0 hfn.symm
      have hd_eq : (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 = -((N / f ^ 2 : ℕ) : ℤ) := by
        have hfnZ : ((f : ℤ) ^ 2) * ((N / f ^ 2 : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast hfn
        have hmul : (f : ℤ) ^ 2 * (-((N / f ^ 2 : ℕ) : ℤ)) = s ^ 2 - 4 * (m : ℤ) := by
          linarith [hfnZ, hN_cast]
        rw [← hmul, Int.mul_ediv_cancel_left _ (by positivity)]
      have hpull : (∑ i : Fin h,
          (if hmod : ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
              (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1) then
            (Nat.card (OptEmb (C.O i) ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2) hmod) : ℚ)
          else 0) / (2 * (C.w i : ℚ))) =
        if hmod : ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
            (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1) then
          ∑ i : Fin h,
            (Nat.card (OptEmb (C.O i) ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2) hmod) : ℚ) /
              (2 * (C.w i : ℚ))
        else 0 := by
        split_ifs with hmod
        · rfl
        · simp
      rw [hpull]
      exact sum_optEmb_div_eq_half_shapeTerm C hn0 hd_eq
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (N.divisors.filter (fun f : ℕ ↦ f ^ 2 ∣ N)).filter (fun f : ℕ ↦ ¬ p ^ 2 ∣ N / f ^ 2) =
        N.divisors.filter (fun f : ℕ ↦ f ^ 2 ∣ N ∧ ¬ p ^ 2 ∣ N / f ^ 2) := by
      rw [Finset.filter_filter]
    rw [hfilt]

/-- **The Brandt matrix of a `ClassList`**: `B(m)_ij = r2 (C.glue i j).L m / (2 * C.w j)`. -/
noncomputable def brandtMatrix (m : ℕ) : Matrix (Fin h) (Fin h) ℚ :=
  fun i j ↦ (r2 (C.glue i j).L m : ℚ) / (2 * (C.w j : ℚ))

/-- **Eichler's trace formula (Brandt-matrix form)** for every `ClassList` and every `m > 0`:
`(brandtMatrix C m).trace = Corners.Trace.shapeSide p m`. -/
theorem trace_brandtMatrix_eq_shapeSide {m : ℕ} (hm : 0 < m) :
    (brandtMatrix C m).trace = Corners.Trace.shapeSide p m := by
  simpa [Matrix.trace, Matrix.diag, brandtMatrix] using trace_diag_eq_shapeSide C hm

/-- The weights `(C.w i : ℚ)` are nonzero. -/
theorem classList_w_ne_zero (i : Fin h) : (C.w i : ℚ) ≠ 0 := by
  exact_mod_cast (C.w_pos i).ne'

/-- The mass `∑ i, 1 / (C.w i : ℚ)` is nonzero (since `p ≥ 3`). -/
theorem classList_sum_inv_w_ne_zero : ∑ i : Fin h, (1 : ℚ) / (C.w i : ℚ) ≠ 0 := by
  rw [sum_inv_w_eq_mass C]
  have hp2 : 2 ≤ p := (hp_prime C).two_le
  have hpne : p ≠ 2 := hp_ne_two C
  have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 3 ≤ p by omega)
  linarith

/-- **Cusp-hyperplane trace formula for an arbitrary `ClassList`**, for every `m > 0`:
given detailed balance and constant row sums `σ_p(m)`, the trace on the cusp hyperplane is
`shapeSide p m − σ_p(m)`. -/
theorem cuspTrace_eq_shapeSide_sub_sigmaN {m : ℕ} (hm : 0 < m)
    (hbal : ∀ i j, (C.w j : ℚ) * brandtMatrix C m i j = (C.w i : ℚ) * brandtMatrix C m j i)
    (hrow : ∀ i, ∑ j, brandtMatrix C m i j = (sigmaN p m : ℚ)) :
    cuspTrace (brandtMatrix C m) (fun i ↦ (C.w i : ℚ)) (classList_w_ne_zero C) hbal hrow =
      Corners.Trace.shapeSide p m - (sigmaN p m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandtMatrix C m) (fun i ↦ (C.w i : ℚ))
    (classList_w_ne_zero C) hbal hrow (classList_sum_inv_w_ne_zero C)
  rw [trace_brandtMatrix_eq_shapeSide C hm] at h
  linarith

/-- **Cusp-hyperplane trace formula for `p ∤ m`**, over an arbitrary `ClassList`:
`tr(B(m) | cusp hyperplane) = (p − 1)/12 · [m = □] + ½ Σ_{s² < 4m} H_p(4m − s²) − σ(m)`. -/
theorem cuspTrace_eq_shapeSide_sub_sigma {m : ℕ} (hm : 0 < m) (hpm : ¬ p ∣ m)
    (hbal : ∀ i j, (C.w j : ℚ) * brandtMatrix C m i j = (C.w i : ℚ) * brandtMatrix C m j i)
    (hrow : ∀ i, ∑ j, brandtMatrix C m i j = (sigmaN p m : ℚ)) :
    cuspTrace (brandtMatrix C m) (fun i ↦ (C.w i : ℚ)) (classList_w_ne_zero C) hbal hrow =
      Corners.Trace.shapeSide p m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := cuspTrace_eq_shapeSide_sub_sigmaN C hm hbal hrow
  have hs : (sigmaN p m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  linarith

end ClassListTrace

end TauTrack.Corners.Embeddings
