import TauTrack.S73.GenusTwoLambda

/-!
# Genus two off the torus: `Λ²g = [ν] + W` for every symplectic similitude

S73-PLAN §8.15. `GenusTwoLambda` splits `λ²V = [q] + W` on eigenvalue classes, and on the
diagonal torus of `GSp(4)` it matches S41's `Λ²g` with `ω` the line `[q]`. Here the split holds
for every `g` with `gᵀJ₄g = νJ₄` (`IsGSp g ν`), `ν` a non-zero-divisor (for example `ν = p` over
`ℤ`, the multiplier of a Frobenius).

* `det_eq_sq_of_isGSp`: `det g = ν²` (S41's Pfaffian proof, applied to `gᵀ`).
* `mul_J4_mul_transpose_of_isGSp`, `IsGSp.transpose`: `gJ₄gᵀ = νJ₄`. S41 does `ν = 1` with
  `mul_eq_one_comm`; for a non-unit `ν` the adjugate and `det g = ν²` replace it.
* `act_omega_of_isGSp`, `wedge2_mulVec_omega_of_isGSp`: **`Λ²g ω = νω`**.
* `pf_act_of_isGSp`, `pfPair_act_of_isGSp`: `Λ²g` is an orthogonal similitude of `(Λ², Pf)` with
  multiplier `ν²`.
* `pfPair_act_omega_of_isGSp`, `act_mem_perp_of_isGSp`: **`ω^⊥` is stable and `g` acts on
  `Λ²/ω^⊥` by `ν`**. So `Λ²g` restricted to `ω^⊥` is the five-dimensional piece `W`, an
  orthogonal similitude with multiplier `ν²`.
* `adapted`, `adaptedInv`: a unimodular basis `e₀, e₂, e₃, e₅, e₁ − e₄` of `ω^⊥`, completed by
  `e₁`; the last coordinate of `adaptedInv a` is `Pf(a, ω)`. `wedge2Perp g` is `Λ²g` on `ω^⊥`.
* `wedge2Adapted_last`: in that basis the last row of `Λ²g` is `(0, 0, 0, 0, 0, ν)`.
* `charpoly_wedge2_of_isGSp`: **`χ(Λ²g) = (X − ν) · χ(W)`**, over any commutative ring.
* `charpoly_wedge2Perp_diagonal`: on the torus `χ(W)` has the roots `q` and `V₁V₂`, the matrix
  form of `lambda_two_spinor`.
* `isGSp_parabolic`: the Siegel parabolic `[[1, S], [0, ν]]` (`S` symmetric) is a similitude with
  multiplier `ν`, a non-diagonal witness for the hypothesis.

Over `ℤ` the split is a filtration, `0 → ω^⊥ → Λ² → R(ν) → 0`: `ω` maps to `Pf(ω, ω) = −2` in
the quotient, so `Λ² = Rω ⊕ ω^⊥` only once `2` is inverted. `Λ²(4) = 1 ⊕ 5` for `Sp(4)` is
classical (É. Cartan); the matrix version on a field is in PaperLib's `ExteriorStdPol4`.
-/

open Matrix TauTrack.S41.Wedge TauTrack.S73.GenusTwoLambda

namespace TauTrack.S73.GenusTwoSplit

variable {R : Type*} [CommRing R]

/-- `g` is a symplectic similitude with multiplier `ν`: `gᵀ J₄ g = ν J₄`. -/
def IsGSp (g : Matrix (Fin 4) (Fin 4) R) (ν : R) : Prop := gᵀ * J4 * g = ν • J4

variable {g : Matrix (Fin 4) (Fin 4) R} {ν : R}

theorem coords_smul_J4 (ν : R) : coords (ν • J4 : Matrix (Fin 4) (Fin 4) R) = ν • omega := by
  ext i
  fin_cases i <;> simp [coords, J4, omega]

theorem pf_smul (c : R) (a : Fin 6 → R) : pf (c • a) = c ^ 2 * pf a := by
  simp only [pf, Pi.smul_apply, smul_eq_mul]
  ring

theorem pfPair_smul_right (c : R) (a b : Fin 6 → R) : pfPair a (c • b) = c * pfPair a b := by
  simp only [pfPair, Pi.smul_apply, smul_eq_mul]
  ring

/-- `gᵀ` moves `ω` by `ν`: the hypothesis `gᵀJ₄g = νJ₄` read as a bivector. -/
theorem act_transpose_omega (hg : IsGSp g ν) : act gᵀ omega = ν • omega := by
  rw [act, antisym_omega, transpose_transpose, hg, coords_smul_J4]

/-- **`det g = ν²`**, by the Pfaffian. -/
theorem det_eq_sq_of_isGSp (hg : IsGSp g ν) : g.det = ν ^ 2 := by
  have h := pf_act gᵀ (omega : Fin 6 → R)
  rw [act_transpose_omega hg, pf_smul, pf_omega, det_transpose] at h
  linear_combination h

/-- **`gJ₄gᵀ = νJ₄`** when `ν` is a non-zero-divisor. -/
theorem mul_J4_mul_transpose_of_isGSp (hg : IsGSp g ν) (hν : ν ∈ nonZeroDivisors R) :
    g * J4 * gᵀ = ν • J4 := by
  have h1 : (-(J4 * gᵀ * J4)) * g = ν • 1 := by
    rw [neg_mul, Matrix.mul_assoc (J4 * gᵀ), show J4 * gᵀ * (J4 * g) = J4 * (gᵀ * J4 * g) by
      simp only [Matrix.mul_assoc], hg, Matrix.mul_smul, J4_mul_J4, smul_neg, neg_neg]
  have h2 : (g * (-(J4 * gᵀ * J4)) - ν • 1) * g = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, sub_self]
  have h3 : g.det • (g * (-(J4 * gᵀ * J4)) - ν • 1) = 0 := by
    calc g.det • (g * (-(J4 * gᵀ * J4)) - ν • 1)
        = (g * (-(J4 * gᵀ * J4)) - ν • 1) * (g * g.adjugate) := by
          rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = (g * (-(J4 * gᵀ * J4)) - ν • 1) * g * g.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [h2, Matrix.zero_mul]
  have hd : g.det ∈ nonZeroDivisors R := by
    rw [det_eq_sq_of_isGSp hg]
    exact pow_mem hν 2
  have h4 : g * (-(J4 * gᵀ * J4)) = ν • 1 := by
    rw [← sub_eq_zero]
    ext i j
    have h := congrFun (congrFun h3 i) j
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm] at h
    simpa using (mul_right_mem_nonZeroDivisors_eq_zero_iff hd).mp h
  have h5 : g * J4 * gᵀ * J4 = -(ν • 1) := by
    rw [← neg_neg (g * J4 * gᵀ * J4), ← h4]
    simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  calc g * J4 * gᵀ = g * J4 * gᵀ * (J4 * (-J4)) := by
        rw [Matrix.mul_neg, J4_mul_J4, neg_neg, Matrix.mul_one]
    _ = (g * J4 * gᵀ * J4) * (-J4) := by simp only [Matrix.mul_assoc]
    _ = ν • J4 := by rw [h5, neg_mul_neg, Matrix.smul_mul, Matrix.one_mul]

theorem IsGSp.transpose (hg : IsGSp g ν) (hν : ν ∈ nonZeroDivisors R) : IsGSp gᵀ ν := by
  rw [IsGSp, transpose_transpose]
  exact mul_J4_mul_transpose_of_isGSp hg hν

/-- **`Λ²g ω = νω`** for every similitude. -/
theorem act_omega_of_isGSp (hg : IsGSp g ν) (hν : ν ∈ nonZeroDivisors R) :
    act g omega = ν • omega := by
  have h := act_transpose_omega (hg.transpose hν)
  rwa [transpose_transpose] at h

theorem wedge2_mulVec_omega_of_isGSp (hg : IsGSp g ν) (hν : ν ∈ nonZeroDivisors R) :
    wedge2 g *ᵥ omega = ν • omega := by
  rw [← act_eq, act_omega_of_isGSp hg hν]

theorem pf_act_of_isGSp (hg : IsGSp g ν) (a : Fin 6 → R) : pf (act g a) = ν ^ 2 * pf a := by
  rw [pf_act, det_eq_sq_of_isGSp hg]

/-- **`Λ²g` is an orthogonal similitude of `(Λ², Pf)` with multiplier `ν²`.** -/
theorem pfPair_act_of_isGSp (hg : IsGSp g ν) (a b : Fin 6 → R) :
    pfPair (act g a) (act g b) = ν ^ 2 * pfPair a b := by
  have h := pf_act_of_isGSp hg (a + b)
  rw [act_add, pf_add, pf_add, pf_act_of_isGSp hg, pf_act_of_isGSp hg] at h
  linear_combination h

/-- **`g` acts on `Λ²/ω^⊥` by `ν`**: `Pf(Λ²g a, ω) = ν Pf(a, ω)`. -/
theorem pfPair_act_omega_of_isGSp (hg : IsGSp g ν) (hν : ν ∈ nonZeroDivisors R)
    (a : Fin 6 → R) : pfPair (act g a) omega = ν * pfPair a omega := by
  have h := pfPair_act_of_isGSp hg a omega
  rw [act_omega_of_isGSp hg hν, pfPair_smul_right] at h
  have h' : (pfPair (act g a) omega - ν * pfPair a omega) * ν = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hν).mp h')

/-- **`ω^⊥` is stable.** -/
theorem act_mem_perp_of_isGSp (hg : IsGSp g ν) (hν : ν ∈ nonZeroDivisors R) {a : Fin 6 → R}
    (ha : pfPair a omega = 0) : pfPair (act g a) omega = 0 := by
  rw [pfPair_act_omega_of_isGSp hg hν, ha, mul_zero]

/-! ## The adapted basis and the characteristic polynomial -/

/-- Columns `e₀, e₂, e₃, e₅, e₁ − e₄` (a basis of `ω^⊥ = {a₁ + a₄ = 0}`) and `e₁`. -/
def adapted : Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 1; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, -1, 0;
    0, 0, 0, 1, 0, 0]

/-- `a ↦ (a₀, a₂, a₃, a₅, −a₄, a₁ + a₄)`; the last coordinate is `Pf(a, ω)`. -/
def adaptedInv : Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0;
    0, 1, 0, 0, 1, 0]

theorem adaptedInv_mul_adapted : (adaptedInv : Matrix (Fin 6) (Fin 6) R) * adapted = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adaptedInv, adapted, Matrix.mul_apply, Fin.sum_univ_six]

theorem adapted_mul_adaptedInv : (adapted : Matrix (Fin 6) (Fin 6) R) * adaptedInv = 1 :=
  mul_eq_one_comm.mp adaptedInv_mul_adapted

/-- `Λ²g` in the adapted basis. -/
def wedge2Adapted (g : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  adaptedInv * wedge2 g * adapted

/-- **The five-dimensional piece**: `Λ²g` on `ω^⊥`, in the basis `e₀, e₂, e₃, e₅, e₁ − e₄`. -/
def wedge2Perp (g : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 5) (Fin 5) R :=
  (wedge2Adapted g).submatrix Fin.castSucc Fin.castSucc

theorem wedge2Adapted_last_eq (g : Matrix (Fin 4) (Fin 4) R) (j : Fin 6) :
    wedge2Adapted g 5 j = pfPair (act g fun k => adapted k j) omega := by
  rw [pfPair_omega, act_eq]
  simp [wedge2Adapted, adaptedInv, Matrix.mul_apply, Fin.sum_univ_six, Matrix.mulVec,
    Matrix.vecMul, dotProduct]
  ring

/-- **The last row of `Λ²g` in the adapted basis is `(0, 0, 0, 0, 0, ν)`.** -/
theorem wedge2Adapted_last (hg : IsGSp g ν) (hν : ν ∈ nonZeroDivisors R) (j : Fin 6) :
    wedge2Adapted g (Fin.last 5) j = if j = Fin.last 5 then ν else 0 := by
  rw [show (Fin.last 5 : Fin 6) = 5 from rfl, wedge2Adapted_last_eq,
    pfPair_act_omega_of_isGSp hg hν, pfPair_omega]
  fin_cases j <;> simp [adapted]

theorem charmatrix_submatrix_castSucc (M : Matrix (Fin 6) (Fin 6) R) :
    (charmatrix M).submatrix Fin.castSucc Fin.castSucc =
      charmatrix (M.submatrix Fin.castSucc Fin.castSucc) := by
  ext i j
  simp [charmatrix_apply, Matrix.diagonal_apply]

/-- **`χ(Λ²g) = (X − ν) · χ(W)`** for every symplectic similitude. -/
theorem charpoly_wedge2_of_isGSp (hg : IsGSp g ν) (hν : ν ∈ nonZeroDivisors R) :
    (wedge2 g).charpoly = (Polynomial.X - Polynomial.C ν) * (wedge2Perp g).charpoly := by
  have hsim : (wedge2 g).charpoly = (wedge2Adapted g).charpoly := by
    rw [wedge2Adapted, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, adapted_mul_adaptedInv,
      Matrix.one_mul]
  rw [hsim, Matrix.charpoly, Matrix.det_succ_row _ (Fin.last 5), Fin.sum_univ_castSucc]
  have hx : ∀ x : Fin 5, x.castSucc ≠ (5 : Fin 6) := fun x => Fin.castSucc_ne_last x
  have hx' : ∀ x : Fin 5, (5 : Fin 6) ≠ x.castSucc := fun x => (hx x).symm
  simp only [charmatrix_apply, wedge2Adapted_last hg hν, Fin.succAbove_last,
    charmatrix_submatrix_castSucc]
  simp [hx, hx', wedge2Perp, Matrix.charpoly]
  ring

/-- **On the torus**, `χ(W)` has the roots `q` and `V₁V₂ = {d₀d₁, d₀d₃, d₁d₂, d₂d₃}`: the matrix
form of `lambda_two_spinor`. -/
theorem charpoly_wedge2Perp_diagonal {d : Fin 4 → R} {q : R} (h02 : d 0 * d 2 = q)
    (h13 : d 1 * d 3 = q) (hq : q ∈ nonZeroDivisors R) :
    (wedge2Perp (diagonal d)).charpoly =
      (Polynomial.X - Polynomial.C q) * ((Polynomial.X - Polynomial.C (d 0 * d 1)) *
        (Polynomial.X - Polynomial.C (d 0 * d 3)) * (Polynomial.X - Polynomial.C (d 1 * d 2)) *
        (Polynomial.X - Polynomial.C (d 2 * d 3))) := by
  have hg : IsGSp (diagonal d) q := (transpose_mul_J4_mul_diagonal d q).mpr ⟨h02, h13⟩
  have h := charpoly_wedge2_of_isGSp hg hq
  rw [wedge2_diagonal, charpoly_diagonal, Fin.prod_univ_six] at h
  simp only [pI, pJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h02, h13] at h
  refine ((Polynomial.monic_X_sub_C q).isRegular.left ?_).symm
  simp only
  rw [← h]
  ring

/-- **A non-diagonal witness**: the Siegel parabolic `[[1, S], [0, ν]]`, `S` symmetric. -/
theorem isGSp_parabolic (s t u ν : R) :
    IsGSp !![1, 0, s, t; 0, 1, t, u; 0, 0, ν, 0; 0, 0, 0, ν] ν := by
  rw [IsGSp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

example : wedge2 (!![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ
    omega = (2 : ℤ) • omega :=
  wedge2_mulVec_omega_of_isGSp (isGSp_parabolic 1 0 0 2)
    (mem_nonZeroDivisors_of_ne_zero two_ne_zero)

end TauTrack.S73.GenusTwoSplit
