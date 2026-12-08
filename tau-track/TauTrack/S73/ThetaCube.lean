import TauTrack.S56.Ladder32Eta
import TauTrack.S73.LatticeShells

/-!
# `θ³` as a lattice series: `coeff n (φ³) = r₃(n)` (S73 §22.6)

The bridge between S73's shell count `r₃(n) = #{k ∈ ℤ³ : |k|² = n}` (`LatticeShells.r3`) and
S54's theta series `φ = ∑_{t ∈ ℤ} X^{t²}` (`S54.Lattice.phi`), for both routes to Gauss's theorem
at fundamental discriminants (S73-PLAN §22.5).

* `phi_pow_three_ser`: `φ³` is the lattice series of `a² + b² + c²` on `(ℤ × ℤ) × ℤ`
  (S54's `ser_mul`, twice).
* **`coeff_phi_pow_three`**: `coeff n (φ³) = r₃(n)`; **`phi_pow_three`**: `φ³ = ∑ r₃(n)Xⁿ`.
* **`phi_mul_r3`**: Jacobi's four-square theorem (S56 `phi_pow_four`) read through `r₃`:
  `φ · ∑ r₃(n)Xⁿ = 1 + 8S(X) − 32S(X⁴)`, `S = ∑ σ(n)Xⁿ`. Since `φ` is a unit, this identity
  determines `r₃`; it is the starting point of route A in S73-PLAN §22.5.
-/

open PowerSeries Finset

namespace TauTrack.S73.ThetaCube

open TauTrack.S54 LatticeShells GalerkinEnergy

theorem normSq_cast (k : Wave) :
    (normSq k : ℤ) = Lattice.sq (k 0) + Lattice.sq (k 1) + Lattice.sq (k 2) := by
  simp only [normSq, Fin.sum_univ_three, Lattice.sq]
  push_cast
  rw [sq_abs, sq_abs, sq_abs]

/-- **`φ³` as one lattice series** over `(ℤ × ℤ) × ℤ`. -/
theorem phi_pow_three_ser :
    Lattice.phi ^ 3 = Lattice.ser
      (fun v : (ℤ × ℤ) × ℤ => Lattice.sq v.1.1 + Lattice.sq v.1.2 + Lattice.sq v.2)
      (fun _ => 1) := by
  have h2 : Lattice.phi * Lattice.phi =
      Lattice.ser (fun p : ℤ × ℤ => Lattice.sq p.1 + Lattice.sq p.2) (fun _ => 1) := by
    rw [Lattice.phi, Lattice.ser_mul _ _ _ _ Lattice.sq_nonneg' Lattice.sq_nonneg'
      Lattice.finFib_sq Lattice.finFib_sq]
    simp only [mul_one]
  rw [pow_three', h2, Lattice.phi, Lattice.ser_mul _ _ _ _
    (fun p => add_nonneg (Lattice.sq_nonneg' _) (Lattice.sq_nonneg' _)) Lattice.sq_nonneg'
    (Lattice.finFib_prod _ _ Lattice.sq_nonneg' Lattice.sq_nonneg' Lattice.finFib_sq
      Lattice.finFib_sq) Lattice.finFib_sq]
  simp only [mul_one]

/-- **`coeff n (φ³) = r₃(n)`**. -/
theorem coeff_phi_pow_three (n : ℕ) : coeff n (Lattice.phi ^ 3) = (r3 n : ℤ) := by
  classical
  rw [phi_pow_three_ser, Lattice.coeff_ser]
  set g : Wave → (ℤ × ℤ) × ℤ := fun k => ((k 0, k 1), k 2) with hg_def
  have hg : Function.Injective g := by
    intro k k' h
    simp only [hg_def, Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  have hset : {v : (ℤ × ℤ) × ℤ |
      Lattice.sq v.1.1 + Lattice.sq v.1.2 + Lattice.sq v.2 = (n : ℤ)} =
      ↑((shell n).image g) := by
    ext v
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, mem_shell_iff]
    constructor
    · intro h
      refine ⟨![v.1.1, v.1.2, v.2], ?_, rfl⟩
      have := normSq_cast ![v.1.1, v.1.2, v.2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      rw [← hk, normSq_cast]
  rw [hset, finsum_mem_coe_finset, sum_const, card_image_of_injective _ hg, r3, nsmul_eq_mul,
    mul_one]

/-- **`φ³ = ∑ r₃(n)Xⁿ`**. -/
theorem phi_pow_three : Lattice.phi ^ 3 = mk fun n => (r3 n : ℤ) := by
  ext n
  rw [coeff_phi_pow_three, coeff_mk]

/-- **Jacobi's four-square theorem read through `r₃`**:
`φ · ∑ r₃(n)Xⁿ = 1 + 8S(X) − 32S(X⁴)`. -/
theorem phi_mul_r3 :
    Lattice.phi * (mk fun n => (r3 n : ℤ)) =
      1 + C 8 * S56.sigmaS - C 32 * expand 4 (by norm_num) S56.sigmaS := by
  rw [← phi_pow_three, ← pow_succ', S56.phi_pow_four]

end TauTrack.S73.ThetaCube
