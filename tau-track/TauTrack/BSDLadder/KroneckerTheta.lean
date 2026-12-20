module

public import TauTrack.BSDLadder.KroneckerCert

/-!
# The integral theta series of a quaternary lattice of level `N`, from one packed histogram

`KroneckerCert.agree_of_boxPow` reads the theta series of a lattice of level 389 off one packed
histogram. This file states the same for every `c : EvenQuatGram N`.

* `thetaZ c`: the series `Σ r_c(2m) qᵐ ∈ ℤ⟦q⟧`.
* `map_thetaZ`: over `ℂ` it is the `q`-expansion of the modular form `c.thetaForm`.
* `agree_thetaZ_of_boxPow`: if the box `|xᵢ| ≤ bᵢ` contains every vector with `Q ≤ 2M`
  (`2M·Aᵢᵢ < N(bᵢ + 1)²`) and `B` exceeds the number of points of the box, then from
  `boxPow B M f … = pack B sh` (one kernel computation) follows `r_c(2m) = sh[m]` for all `m ≤ M`.
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BSDLadder.Kronecker

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.X0ThirtySeven
  TauTrack.BSDLadder.X0ThreeEightyNine

variable {N : ℕ}

/-- `θ_c` with integer coefficients: `Σ r_c(2m) qᵐ`. -/
noncomputable def thetaZ (c : EvenQuatGram N) : ℤ⟦X⟧ :=
  mk fun m ↦ (c.lattice.representationNumber (2 * m) : ℤ)

theorem coeff_thetaZ (c : EvenQuatGram N) (m : ℕ) :
    coeff m (thetaZ c) = (c.lattice.representationNumber (2 * m) : ℤ) := by
  rw [thetaZ, coeff_mk]

/-- Over `ℂ`, `thetaZ c` is the `q`-expansion of the theta series of `c`. -/
theorem map_thetaZ [NeZero N] (c : EvenQuatGram N) :
    map (Int.castRingHom ℂ) (thetaZ c) = UpperHalfPlane.qExpansion 1 c.thetaForm := by
  ext m
  rw [coeff_map, coeff_thetaZ, c.qExpansion_thetaForm_coeff]
  simp

/-- **The theta series of a lattice of level `N` up to `q^M`, from one packed histogram.** -/
theorem agree_thetaZ_of_boxPow [NeZero N] {B M : ℕ} (hB : 1 < B) (c : EvenQuatGram N)
    (f : ℤ → ℤ → ℤ → ℤ → ℤ) (hf : ∀ a b c' d, qf c.G a b c' d = f a b c' d) (b0 b1 b2 b3 : ℕ)
    (sh : List ℕ) (hlen : sh.length = M + 1) (hsh : ∀ x ∈ sh, x < B)
    (hbox : (2 * b0 + 1) * ((2 * b1 + 1) * ((2 * b2 + 1) * (2 * b3 + 1))) < B)
    (hA : ∀ i, 0 ≤ c.A i i) (h0 : 2 * (M : ℤ) * c.A 0 0 < N * ((b0 : ℤ) + 1) ^ 2)
    (h1 : 2 * (M : ℤ) * c.A 1 1 < N * ((b1 : ℤ) + 1) ^ 2)
    (h2 : 2 * (M : ℤ) * c.A 2 2 < N * ((b2 : ℤ) + 1) ^ 2)
    (h3 : 2 * (M : ℤ) * c.A 3 3 < N * ((b3 : ℤ) + 1) ^ 2)
    (h : boxPow B M f b0 b1 b2 b3 = pack B sh) :
    AgreeTo M (thetaZ c) (zN sh) := by
  have hfun : qf c.G = f := by
    funext a b c' d
    exact hf a b c' d
  intro n hn
  have hn' : ((2 * n : ℕ) : ℤ) ≤ 2 * (M : ℤ) := by push_cast; omega
  have hle (i : Fin 4) : ((2 * n : ℕ) : ℤ) * c.A i i ≤ 2 * (M : ℤ) * c.A i i :=
    mul_le_mul_of_nonneg_right hn' (hA i)
  have hr := c.representationNumber_eq_shellCount (2 * n) b0 b1 b2 b3 ((hle 0).trans_lt h0)
    ((hle 1).trans_lt h1) ((hle 2).trans_lt h2) ((hle 3).trans_lt h3)
  push_cast at hr
  rw [coeff_thetaZ, hr,
    shellCount_eq_of_boxPow hB c.G b0 b1 b2 b3 sh hlen hsh hbox (hfun ▸ h) n hn, zN]

end TauTrack.BSDLadder.Kronecker
