/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Simplex.Orbit
import TauTrack.Corners.Simplex.Level109

/-!
# Level 109: the Galois orbits of newforms, their Brandt eigenvectors, and the equilibrium line

At level `109` there are `9` classes, `w = (1, 1, 1, 1, 1, 1, 1, 1, 1)`, and the newforms of weight `2` fall
into Galois orbits of dimensions `[1, 3, 4]` (PARI's `mfeigenbasis`, `mffields`):

* the rational newform, `w_109 = -1`, root number `+1`: corpus eigenvector `psi109_0 = (0, 0, 0, 1, -1, 1, 0, -1, 0)`;
* the orbit with Hecke field `ℚ[y]/(y^3 - y^2 - 2*y + 1)`, `w_109 = +1`, root number `-1`:
  `ψ(y) = v_0 + y v_1 + y^2 v_2` with
  `v_0 = (0, 1, -1, 1, 0, -1, 0, 0, 0)`,
  `v_1 = (0, 0, 0, 0, 0, 0, 1, 0, -1)`,
  `v_2 = (0, 0, 0, -1, 0, 1, 0, 0, 0)`;
* the orbit with Hecke field `ℚ[y]/(y^4 - y^3 - 5*y^2 + 4*y + 3)`, `w_109 = -1`, root number `+1`:
  `ψ(y) = v_0 + y v_1 + y^2 v_2 + y^3 v_3` with
  `v_0 = (4, -2, -2, 1, -5, 1, -2, 7, -2)`,
  `v_1 = (0, -2, -2, 5, -3, 5, -8, 13, -8)`,
  `v_2 = (0, 0, 0, 0, 2, 0, 0, -2, 0)`,
  `v_3 = (0, 0, 0, -1, 1, -1, 2, -3, 2)`.

Each newform of an orbit is a real root `α` of its Hecke polynomial, and its Brandt eigenvector is
`ψ(α)`. Pairing with an embedding vector `e`, `⟨ψ(α), e⟩ = Σ_k α^k ⟨v_k, e⟩`.

* `orbV109_1`, `orbRoots109_1`: the orbit `y^3 - y^2 - 2*y + 1` and its 3 real roots;
  `orbEigen109_1_<ℓ>`: **`B(ℓ) φ = a_ℓ(α) φ`**, `φ_j = w_j ψ(α)_j`, at every root, for
  `ℓ ∈ [2, 3, 5, 7, 11]`; `orbForm109_1`: the theta series of `ψ(α)`, a nonzero cusp form on `Γ₀(109)`
  with coefficient `1` equal to `1` and coefficient `ℓ` equal to `a_ℓ(α)` for these `ℓ`.
* `orbV109_2`, `orbRoots109_2`: the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3` and its 4 real roots;
  `orbEigen109_2_<ℓ>`: **`B(ℓ) φ = a_ℓ(α) φ`**, `φ_j = w_j ψ(α)_j`, at every root, for
  `ℓ ∈ [2, 3, 5, 7, 11]`; `orbForm109_2`: the theta series of `ψ(α)`, a nonzero cusp form on `Γ₀(109)`
  with coefficient `1` equal to `1` and coefficient `ℓ` equal to `a_ℓ(α)` for these `ℓ`.
* `mem_eisLine_iff_amps_109`: the rational eigenvectors and all the `v_k` span the degree-zero
  space (`orbCert109`), so **`e` lies on the equilibrium line iff every amplitude `⟨v_k, e⟩`
  vanishes**; `mem_eisLine_iff_orbits_109`: **iff `⟨ψ_g, e⟩ = 0` for every newform `g`, Galois
  conjugates included** (the Vandermonde determinant of the roots); `orbTrace109_<o>`: for an
  orbit, the conjugate hyperplanes all contain `e` iff the trace form `Σ_α ⟨ψ(α), e⟩²` vanishes.
* `eisLine_eq_iInf_109`: over `ℝ`, the equilibrium line is the intersection of the 8
  hyperplanes `ψ_g^⊥`; `span_eigBasis109`: **the Eisenstein vector and the 8 cusp
  eigenvectors span `ℝ^9`**.
* `orbOdd109_<o>`: under the mirror `σ = mirror109` the orbits with `w_109 = +1` are odd, so their
  hyperplanes contain every `σ`-invariant `e`; `mem_eisLine_iff_of_mirror_109`: for such `e` the
  equilibrium line is cut out by the orbits with `w_109 = −1` alone.
* `mem_eisLine_iff_L_109`: with Gross's Proposition 6.4 for `c_D` (`GrossPrime.GrossProp64`) and
  Gross's formula for every orbit newform as a named hypothesis (`Simplex.GrossFormulaReal`):
  **`e(D)` lies on the equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g`
  of level 109**.
* `mem_eisLine_iff_L_of_mirror_109`: for a mirror-invariant `e(D)`, **`e(D)` lies on the
  equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g` with `w_109 = −1`**
  (Gross's formula for these newforms as named hypotheses).
* `orbHyper109_<D>`: for every `D` of the corpus's lists, which hyperplanes contain `e(D)`
  (`⟨ψ_f, e⟩` for the rational newforms, the amplitudes `(⟨v_k, e⟩)_k` for the orbits):
  `D = -11`: `e = (0, 0, 0, 0, 2, 0, 0, 0, 0)`; `⟨psi109_0, e⟩ = -2`, `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on), `y^4 - y^3 - 5*y^2 + 4*y + 3`: `(-10, -6, 4, 2)` (off);
  `D = -19`: `e = (0, 0, 0, 0, 0, 0, 0, 2, 0)`; `⟨psi109_0, e⟩ = -2`, `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on), `y^4 - y^3 - 5*y^2 + 4*y + 3`: `(14, 26, -4, -6)` (off);
  `D = -23`: `e = (0, 0, 0, 0, 0, 0, 2, 2, 2)`; `⟨psi109_0, e⟩ = -2`, `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on), `y^4 - y^3 - 5*y^2 + 4*y + 3`: `(6, -6, -4, 2)` (off);
  `D = -47`: `e = (0, 2, 2, 2, 2, 2, 0, 0, 0)`; `⟨psi109_0, e⟩ = 2`, `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on), `y^4 - y^3 - 5*y^2 + 4*y + 3`: `(-14, 6, 4, -2)` (off);
  `D = -59`: `e = (2, 0, 0, 0, 0, 0, 2, 0, 2)`; `⟨psi109_0, e⟩ = 0`, `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on), `y^4 - y^3 - 5*y^2 + 4*y + 3`: `(0, -32, 0, 8)` (off);
  `D = -67`: `e = (2, 0, 0, 0, 0, 0, 0, 0, 0)`; `⟨psi109_0, e⟩ = 0`, `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on), `y^4 - y^3 - 5*y^2 + 4*y + 3`: `(8, 0, 0, 0)` (off);
  `D = -79`: `e = (2, 2, 2, 2, 0, 2, 0, 0, 0)`; `⟨psi109_0, e⟩ = 4`, `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on), `y^4 - y^3 - 5*y^2 + 4*y + 3`: `(4, 12, 0, -4)` (off);
  `D = -103`: `e = (0, 0, 0, 2, 0, 2, 2, 2, 2)`; `⟨psi109_0, e⟩ = 2`, `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on), `y^4 - y^3 - 5*y^2 + 4*y + 3`: `(10, 14, -4, -2)` (off);
  `D = -107`: `e = (0, 2, 2, 0, 0, 0, 0, 2, 0)`; `⟨psi109_0, e⟩ = -2`, `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on), `y^4 - y^3 - 5*y^2 + 4*y + 3`: `(6, 18, -4, -6)` (off);
  `D = -127`: `e = (4, 2, 2, 0, 2, 0, 0, 0, 0)`; `⟨psi109_0, e⟩ = -2`, `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on), `y^4 - y^3 - 5*y^2 + 4*y + 3`: `(-2, -14, 4, 2)` (off);

Classical links (recalled): M. Eichler (1955); B. Gross, *Heights and the special values of
L-series* (1987), Prop. 11.2 and Cor. 11.6; G. Shimura (1977) for the Galois action on central
values. No novelty is claimed.

Generated by `scripts/numerics/convex_hulls/gen_orbit_levels.py` from the orbit eigenvectors of
`scripts/numerics/convex_hulls/hecke_orbits.py`.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.Corners.Simplex.Q109

open TauTrack.Corners.Trace TauTrack.Corners.Simplex TauTrack.GrossPrime
open TauTrack.GrossPrime.Q109
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q109
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Level109
open Matrix

/-! ### The Brandt matrices as integer rows -/

/-- `r_ij(2) = 2 w_j δ_ij`: **`B(1)` is the identity**. -/
theorem bQ109_one : thetaData109.bQ 1 = 1 :=
  bQ_one_of_rows thetaData109 fun i j ↦ by
    rw [show thetaData109.L = latAll109 from rfl, show thetaData109.w = w109 from rfl,
      rep_latAll109 i j (by norm_num)]
    revert i j
    decide

/-- The representation numbers `r_ij(4)` (`B(2)_ij = r_ij(4)/(2 w_j)`). -/
def rMat109_2 : Fin 9 → Fin 9 → ℤ := ![![2, 2, 2, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 2, 2, 0, 0, 0, 0], ![2, 0, 0, 0, 2, 2, 0, 0, 0], ![0, 2, 0, 0, 0, 2, 2, 0, 0], ![0, 2, 2, 0, 0, 0, 0, 2, 0], ![0, 0, 2, 2, 0, 0, 0, 0, 2], ![0, 0, 0, 2, 0, 0, 0, 2, 2], ![0, 0, 0, 0, 2, 0, 2, 0, 2], ![0, 0, 0, 0, 0, 2, 2, 2, 0]]

theorem rMat109_2_spec (i j : Fin 9) : (r2 (thetaData109.L i j) 2 : ℤ) = rMat109_2 i j := by
  rw [show thetaData109.L = latAll109 from rfl, rep_latAll109 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(6)` (`B(3)_ij = r_ij(6)/(2 w_j)`). -/
def rMat109_3 : Fin 9 → Fin 9 → ℤ := ![![4, 0, 0, 0, 0, 0, 2, 0, 2], ![0, 0, 4, 0, 0, 2, 0, 2, 0], ![0, 4, 0, 2, 0, 0, 0, 2, 0], ![0, 0, 2, 0, 2, 2, 0, 0, 2], ![0, 0, 0, 2, 4, 2, 0, 0, 0], ![0, 2, 0, 2, 2, 0, 2, 0, 0], ![2, 0, 0, 0, 0, 2, 0, 2, 2], ![0, 2, 2, 0, 0, 0, 2, 0, 2], ![2, 0, 0, 2, 0, 0, 2, 2, 0]]

theorem rMat109_3_spec (i j : Fin 9) : (r2 (thetaData109.L i j) 3 : ℤ) = rMat109_3 i j := by
  rw [show thetaData109.L = latAll109 from rfl, rep_latAll109 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(10)` (`B(5)_ij = r_ij(10)/(2 w_j)`). -/
def rMat109_5 : Fin 9 → Fin 9 → ℤ := ![![0, 0, 0, 2, 2, 2, 2, 2, 2], ![0, 0, 4, 0, 0, 2, 0, 2, 4], ![0, 4, 0, 2, 0, 0, 4, 2, 0], ![2, 0, 2, 0, 0, 6, 2, 0, 0], ![2, 0, 0, 0, 4, 0, 2, 2, 2], ![2, 2, 0, 6, 0, 0, 0, 0, 2], ![2, 0, 4, 2, 2, 0, 0, 0, 2], ![2, 2, 2, 0, 2, 0, 0, 4, 0], ![2, 4, 0, 0, 2, 2, 2, 0, 0]]

theorem rMat109_5_spec (i j : Fin 9) : (r2 (thetaData109.L i j) 5 : ℤ) = rMat109_5 i j := by
  rw [show thetaData109.L = latAll109 from rfl, rep_latAll109 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(14)` (`B(7)_ij = r_ij(14)/(2 w_j)`). -/
def rMat109_7 : Fin 9 → Fin 9 → ℤ := ![![0, 2, 2, 2, 0, 2, 2, 4, 2], ![2, 0, 0, 4, 4, 0, 6, 0, 0], ![2, 0, 0, 0, 4, 4, 0, 0, 6], ![2, 4, 0, 4, 0, 2, 0, 2, 2], ![0, 4, 4, 0, 0, 0, 2, 4, 2], ![2, 0, 4, 2, 0, 4, 2, 2, 0], ![2, 6, 0, 0, 2, 2, 0, 0, 4], ![4, 0, 0, 2, 4, 2, 0, 4, 0], ![2, 0, 6, 2, 2, 0, 4, 0, 0]]

theorem rMat109_7_spec (i j : Fin 9) : (r2 (thetaData109.L i j) 7 : ℤ) = rMat109_7 i j := by
  rw [show thetaData109.L = latAll109 from rfl, rep_latAll109 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(22)` (`B(11)_ij = r_ij(22)/(2 w_j)`). -/
def rMat109_11 : Fin 9 → Fin 9 → ℤ := ![![4, 2, 2, 4, 6, 4, 0, 2, 0], ![2, 2, 10, 2, 0, 0, 4, 2, 2], ![2, 10, 2, 0, 0, 2, 2, 2, 4], ![4, 2, 0, 0, 2, 8, 2, 4, 2], ![6, 0, 0, 2, 6, 2, 4, 0, 4], ![4, 0, 2, 8, 2, 0, 2, 4, 2], ![0, 4, 2, 2, 4, 2, 0, 0, 10], ![2, 2, 2, 4, 0, 4, 0, 10, 0], ![0, 2, 4, 2, 4, 2, 10, 0, 0]]

theorem rMat109_11_spec (i j : Fin 9) : (r2 (thetaData109.L i j) 11 : ℤ) = rMat109_11 i j := by
  rw [show thetaData109.L = latAll109 from rfl, rep_latAll109 i j (by norm_num)]
  revert i j
  decide

/-! ### The orbit `y^3 - y^2 - 2*y + 1` (`w_109 = +1`, root number `-1`) -/

/-- **The Brandt eigenvector of the orbit** in the basis `1, y, …`: `ψ(y) = Σ_k y^k v_k`. -/
def orbV109_1 : Fin 3 → Fin 9 → ℤ := ![![0, 1, -1, 1, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, -1], ![0, 0, 0, -1, 0, 1, 0, 0, 0]]

theorem orbV109_1_deg : ∀ k, ∑ j, orbV109_1 k j = 0 := by decide

/-- The Hecke polynomial `y^3 - y^2 - 2*y + 1` of the orbit. -/
noncomputable def orbPoly109_1 : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - 2 * x + 1

theorem orbPoly109_1_cont : Continuous orbPoly109_1 := by
  unfold orbPoly109_1
  fun_prop

/-- **The 3 newforms of the orbit**: the real roots of `y^3 - y^2 - 2*y + 1`, isolated by sign changes in `(-2, -1)`, `(0, 1)`, `(1, 2)`. -/
noncomputable def orbRoots109_1 : Fin 3 → ℝ :=
  ![isolatedRoot (a := (-2 : ℝ)) (b := (-1 : ℝ)) orbPoly109_1_cont (by norm_num)
      (by norm_num [orbPoly109_1]),
    isolatedRoot (a := (0 : ℝ)) (b := (1 : ℝ)) orbPoly109_1_cont (by norm_num)
      (by norm_num [orbPoly109_1]),
    isolatedRoot (a := (1 : ℝ)) (b := (2 : ℝ)) orbPoly109_1_cont (by norm_num)
      (by norm_num [orbPoly109_1])]

theorem orbRoots109_1_eq (m : Fin 3) : orbRoots109_1 m ^ 3 - orbRoots109_1 m ^ 2 - 2 * orbRoots109_1 m + 1 = 0 := by
  fin_cases m
  · exact isolatedRoot_eq (a := (-2 : ℝ)) (b := (-1 : ℝ)) orbPoly109_1_cont (by norm_num)
      (by norm_num [orbPoly109_1])
  · exact isolatedRoot_eq (a := (0 : ℝ)) (b := (1 : ℝ)) orbPoly109_1_cont (by norm_num)
      (by norm_num [orbPoly109_1])
  · exact isolatedRoot_eq (a := (1 : ℝ)) (b := (2 : ℝ)) orbPoly109_1_cont (by norm_num)
      (by norm_num [orbPoly109_1])

theorem orbRoots109_1_mem (m : Fin 3) : orbRoots109_1 m ∈ Set.Ioo (![(-2 : ℝ), (0 : ℝ), (1 : ℝ)] m) (![(-1 : ℝ), (1 : ℝ), (2 : ℝ)] m) := by
  fin_cases m
  · exact isolatedRoot_mem (a := (-2 : ℝ)) (b := (-1 : ℝ)) orbPoly109_1_cont (by norm_num)
      (by norm_num [orbPoly109_1])
  · exact isolatedRoot_mem (a := (0 : ℝ)) (b := (1 : ℝ)) orbPoly109_1_cont (by norm_num)
      (by norm_num [orbPoly109_1])
  · exact isolatedRoot_mem (a := (1 : ℝ)) (b := (2 : ℝ)) orbPoly109_1_cont (by norm_num)
      (by norm_num [orbPoly109_1])

theorem orbRoots109_1_injective : Function.Injective orbRoots109_1 :=
  injective_of_isolating orbRoots109_1 _ _ orbRoots109_1_mem (by intro m; fin_cases m <;> norm_num)

/-- `a_2 = -y ^ 2 + 1` on the orbit. -/
def orbA109_1_2 : ℝ → ℝ := fun x ↦ -x ^ 2 + 1

/-- Multiplication by `a_2` in the basis `1, y, …` modulo `y^3 - y^2 - 2*y + 1`. -/
def orbM109_1_2 : Fin 3 → Fin 3 → ℤ := ![![1, 1, 1], ![0, -1, -1], ![-1, -1, -2]]

theorem orbM109_1_2_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 2 * x + 1 = 0) (k : Fin 3) :
    orbA109_1_2 x * x ^ (k : ℕ) = ∑ t, (orbM109_1_2 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA109_1_2 orbM109_1_2
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx
  · orbit_expand
    linear_combination (-x - 1) * hx

theorem orbCoord109_1_2 : ∀ i t, ∑ j, rMat109_2 i j * orbV109_1 t j =
    2 * (w109 i : ℤ) * ∑ k, orbM109_1_2 t k * orbV109_1 k i := by
  decide

/-- **`B(2) φ = a_2(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen109_1_2 (m : Fin 3) (i : Fin 9) :
    ∑ j, ((thetaData109.bQ 2 i j : ℚ) : ℝ) * (thetaData109.w j * psiAt orbV109_1 (orbRoots109_1 m) j) =
      orbA109_1_2 (orbRoots109_1 m) * (thetaData109.w i * psiAt orbV109_1 (orbRoots109_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData109 2 rMat109_2 rMat109_2_spec _ _
    (rows_of_coords rMat109_2 w109 orbV109_1 orbM109_1_2 _ _
      (orbM109_1_2_spec _ (orbRoots109_1_eq m)) orbCoord109_1_2) i

/-- `a_3 = y ^ 2 - 3` on the orbit. -/
def orbA109_1_3 : ℝ → ℝ := fun x ↦ x ^ 2 - 3

/-- Multiplication by `a_3` in the basis `1, y, …` modulo `y^3 - y^2 - 2*y + 1`. -/
def orbM109_1_3 : Fin 3 → Fin 3 → ℤ := ![![-3, -1, -1], ![0, -1, 1], ![1, 1, 0]]

theorem orbM109_1_3_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 2 * x + 1 = 0) (k : Fin 3) :
    orbA109_1_3 x * x ^ (k : ℕ) = ∑ t, (orbM109_1_3 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA109_1_3 orbM109_1_3
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx
  · orbit_expand
    linear_combination (x + 1) * hx

theorem orbCoord109_1_3 : ∀ i t, ∑ j, rMat109_3 i j * orbV109_1 t j =
    2 * (w109 i : ℤ) * ∑ k, orbM109_1_3 t k * orbV109_1 k i := by
  decide

/-- **`B(3) φ = a_3(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen109_1_3 (m : Fin 3) (i : Fin 9) :
    ∑ j, ((thetaData109.bQ 3 i j : ℚ) : ℝ) * (thetaData109.w j * psiAt orbV109_1 (orbRoots109_1 m) j) =
      orbA109_1_3 (orbRoots109_1 m) * (thetaData109.w i * psiAt orbV109_1 (orbRoots109_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData109 3 rMat109_3 rMat109_3_spec _ _
    (rows_of_coords rMat109_3 w109 orbV109_1 orbM109_1_3 _ _
      (orbM109_1_3_spec _ (orbRoots109_1_eq m)) orbCoord109_1_3) i

/-- `a_5 = y ^ 2 - 2 * y - 3` on the orbit. -/
def orbA109_1_5 : ℝ → ℝ := fun x ↦ x ^ 2 - 2 * x - 3

/-- Multiplication by `a_5` in the basis `1, y, …` modulo `y^3 - y^2 - 2*y + 1`. -/
def orbM109_1_5 : Fin 3 → Fin 3 → ℤ := ![![-3, -1, 1], ![-2, -1, -3], ![1, -1, -2]]

theorem orbM109_1_5_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 2 * x + 1 = 0) (k : Fin 3) :
    orbA109_1_5 x * x ^ (k : ℕ) = ∑ t, (orbM109_1_5 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA109_1_5 orbM109_1_5
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx
  · orbit_expand
    linear_combination (x - 1) * hx

theorem orbCoord109_1_5 : ∀ i t, ∑ j, rMat109_5 i j * orbV109_1 t j =
    2 * (w109 i : ℤ) * ∑ k, orbM109_1_5 t k * orbV109_1 k i := by
  decide

/-- **`B(5) φ = a_5(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen109_1_5 (m : Fin 3) (i : Fin 9) :
    ∑ j, ((thetaData109.bQ 5 i j : ℚ) : ℝ) * (thetaData109.w j * psiAt orbV109_1 (orbRoots109_1 m) j) =
      orbA109_1_5 (orbRoots109_1 m) * (thetaData109.w i * psiAt orbV109_1 (orbRoots109_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData109 5 rMat109_5 rMat109_5_spec _ _
    (rows_of_coords rMat109_5 w109 orbV109_1 orbM109_1_5 _ _
      (orbM109_1_5_spec _ (orbRoots109_1_eq m)) orbCoord109_1_5) i

/-- `a_7 = -2 * y ^ 2 + 3 * y + 2` on the orbit. -/
def orbA109_1_7 : ℝ → ℝ := fun x ↦ -2 * x ^ 2 + 3 * x + 2

/-- Multiplication by `a_7` in the basis `1, y, …` modulo `y^3 - y^2 - 2*y + 1`. -/
def orbM109_1_7 : Fin 3 → Fin 3 → ℤ := ![![2, 2, -1], ![3, -2, 4], ![-2, 1, -1]]

theorem orbM109_1_7_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 2 * x + 1 = 0) (k : Fin 3) :
    orbA109_1_7 x * x ^ (k : ℕ) = ∑ t, (orbM109_1_7 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA109_1_7 orbM109_1_7
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-2) * hx
  · orbit_expand
    linear_combination (-2 * x + 1) * hx

theorem orbCoord109_1_7 : ∀ i t, ∑ j, rMat109_7 i j * orbV109_1 t j =
    2 * (w109 i : ℤ) * ∑ k, orbM109_1_7 t k * orbV109_1 k i := by
  decide

/-- **`B(7) φ = a_7(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen109_1_7 (m : Fin 3) (i : Fin 9) :
    ∑ j, ((thetaData109.bQ 7 i j : ℚ) : ℝ) * (thetaData109.w j * psiAt orbV109_1 (orbRoots109_1 m) j) =
      orbA109_1_7 (orbRoots109_1 m) * (thetaData109.w i * psiAt orbV109_1 (orbRoots109_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData109 7 rMat109_7 rMat109_7_spec _ _
    (rows_of_coords rMat109_7 w109 orbV109_1 orbM109_1_7 _ _
      (orbM109_1_7_spec _ (orbRoots109_1_eq m)) orbCoord109_1_7) i

/-- `a_11 = -y ^ 2 + y - 3` on the orbit. -/
def orbA109_1_11 : ℝ → ℝ := fun x ↦ -x ^ 2 + x - 3

/-- Multiplication by `a_11` in the basis `1, y, …` modulo `y^3 - y^2 - 2*y + 1`. -/
def orbM109_1_11 : Fin 3 → Fin 3 → ℤ := ![![-3, 1, 0], ![1, -5, 1], ![-1, 0, -5]]

theorem orbM109_1_11_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 2 * x + 1 = 0) (k : Fin 3) :
    orbA109_1_11 x * x ^ (k : ℕ) = ∑ t, (orbM109_1_11 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA109_1_11 orbM109_1_11
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx
  · orbit_expand
    linear_combination (-x) * hx

theorem orbCoord109_1_11 : ∀ i t, ∑ j, rMat109_11 i j * orbV109_1 t j =
    2 * (w109 i : ℤ) * ∑ k, orbM109_1_11 t k * orbV109_1 k i := by
  decide

/-- **`B(11) φ = a_11(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen109_1_11 (m : Fin 3) (i : Fin 9) :
    ∑ j, ((thetaData109.bQ 11 i j : ℚ) : ℝ) * (thetaData109.w j * psiAt orbV109_1 (orbRoots109_1 m) j) =
      orbA109_1_11 (orbRoots109_1 m) * (thetaData109.w i * psiAt orbV109_1 (orbRoots109_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData109 11 rMat109_11 rMat109_11_spec _ _
    (rows_of_coords rMat109_11 w109 orbV109_1 orbM109_1_11 _ _
      (orbM109_1_11_spec _ (orbRoots109_1_eq m)) orbCoord109_1_11) i

theorem orbV109_1_a0 (x : ℝ) : psiAt orbV109_1 x 1 = 1 := by
  unfold orbV109_1
  orbit_expand
  ring

theorem orbV109_1_a0_ne (x : ℝ) : psiAt orbV109_1 x 1 ≠ 0 := by
  rw [orbV109_1_a0]
  norm_num

theorem orbPsi109_1_ne_zero (m : Fin 3) : psiAt orbV109_1 (orbRoots109_1 m) ≠ 0 :=
  psiAt_ne_zero _ _ (orbV109_1_a0_ne _)

/-- **The newforms of the orbit**: the normalised theta series of `ψ(α)` at each root. -/
noncomputable def orbForm109_1 (m : Fin 3) : CuspForm ((Gamma0 109).map (mapGL ℝ)) 2 :=
  orbitForm thetaData109 (by norm_num) orbV109_1 orbV109_1_deg 1 (orbRoots109_1 m)

theorem orbForm109_1_ne_zero (m : Fin 3) : orbForm109_1 m ≠ 0 :=
  orbitForm_ne_zero thetaData109 _ orbV109_1 orbV109_1_deg 1 bQ109_one _ (orbV109_1_a0_ne _)

theorem coeff_one_orbForm109_1 (m : Fin 3) : (qExpansion 1 (orbForm109_1 m)).coeff 1 = 1 :=
  coeff_one_orbitForm thetaData109 _ orbV109_1 orbV109_1_deg 1 bQ109_one _ (orbV109_1_a0_ne _)

/-- The coefficient `a_2` of the orbit newform at `α` is `a_2(α)`. -/
theorem coeff_2_orbForm109_1 (m : Fin 3) :
    (qExpansion 1 (orbForm109_1 m)).coeff 2 = (orbA109_1_2 (orbRoots109_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData109 _ orbV109_1 orbV109_1_deg 1 2 _ _ (orbV109_1_a0_ne _)
    (orbEigen109_1_2 m 1)

/-- The coefficient `a_3` of the orbit newform at `α` is `a_3(α)`. -/
theorem coeff_3_orbForm109_1 (m : Fin 3) :
    (qExpansion 1 (orbForm109_1 m)).coeff 3 = (orbA109_1_3 (orbRoots109_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData109 _ orbV109_1 orbV109_1_deg 1 3 _ _ (orbV109_1_a0_ne _)
    (orbEigen109_1_3 m 1)

/-- The coefficient `a_5` of the orbit newform at `α` is `a_5(α)`. -/
theorem coeff_5_orbForm109_1 (m : Fin 3) :
    (qExpansion 1 (orbForm109_1 m)).coeff 5 = (orbA109_1_5 (orbRoots109_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData109 _ orbV109_1 orbV109_1_deg 1 5 _ _ (orbV109_1_a0_ne _)
    (orbEigen109_1_5 m 1)

/-- The coefficient `a_7` of the orbit newform at `α` is `a_7(α)`. -/
theorem coeff_7_orbForm109_1 (m : Fin 3) :
    (qExpansion 1 (orbForm109_1 m)).coeff 7 = (orbA109_1_7 (orbRoots109_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData109 _ orbV109_1 orbV109_1_deg 1 7 _ _ (orbV109_1_a0_ne _)
    (orbEigen109_1_7 m 1)

/-- The coefficient `a_11` of the orbit newform at `α` is `a_11(α)`. -/
theorem coeff_11_orbForm109_1 (m : Fin 3) :
    (qExpansion 1 (orbForm109_1 m)).coeff 11 = (orbA109_1_11 (orbRoots109_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData109 _ orbV109_1 orbV109_1_deg 1 11 _ _ (orbV109_1_a0_ne _)
    (orbEigen109_1_11 m 1)

/-- **The trace form of the orbit**: `Σ_α ⟨ψ(α), e⟩² = 0` iff every conjugate amplitude vanishes. -/
theorem orbTrace109_1 (e : Fin 9 → ℕ) :
    ∑ m, (psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ))) ^ 2 = 0 ↔
      ∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  rw [sum_sq_psiAt_natCast_eq_zero_iff _ orbRoots109_1_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots109_1_injective]

/-- The orbit is odd under the mirror `σ = mirror109` (`w_109 = +1`). -/
theorem orbV109_1_odd : ∀ k j, orbV109_1 k (mirror109 j) = -orbV109_1 k j := by decide

/-- **An odd orbit contains every mirror-invariant `e`** in all its hyperplanes. -/
theorem orbOdd109_1 (e : Fin 9 → ℕ) (he : e ∘ mirror109 = e) (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 :=
  psiAt_natCast_eq_zero_of_odd orbV109_1 mirror109_involutive orbV109_1_odd e he _

/-! ### The orbit `y^4 - y^3 - 5*y^2 + 4*y + 3` (`w_109 = -1`, root number `+1`) -/

/-- **The Brandt eigenvector of the orbit** in the basis `1, y, …`: `ψ(y) = Σ_k y^k v_k`. -/
def orbV109_2 : Fin 4 → Fin 9 → ℤ := ![![4, -2, -2, 1, -5, 1, -2, 7, -2], ![0, -2, -2, 5, -3, 5, -8, 13, -8], ![0, 0, 0, 0, 2, 0, 0, -2, 0], ![0, 0, 0, -1, 1, -1, 2, -3, 2]]

theorem orbV109_2_deg : ∀ k, ∑ j, orbV109_2 k j = 0 := by decide

/-- The Hecke polynomial `y^4 - y^3 - 5*y^2 + 4*y + 3` of the orbit. -/
noncomputable def orbPoly109_2 : ℝ → ℝ := fun x ↦ x ^ 4 - x ^ 3 - 5 * x ^ 2 + 4 * x + 3

theorem orbPoly109_2_cont : Continuous orbPoly109_2 := by
  unfold orbPoly109_2
  fun_prop

/-- **The 4 newforms of the orbit**: the real roots of `y^4 - y^3 - 5*y^2 + 4*y + 3`, isolated by sign changes in `(-3, -2)`, `(-1, 0)`, `(1, 2)`, `(2, 3)`. -/
noncomputable def orbRoots109_2 : Fin 4 → ℝ :=
  ![isolatedRoot (a := (-3 : ℝ)) (b := (-2 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2]),
    isolatedRoot (a := (-1 : ℝ)) (b := (0 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2]),
    isolatedRoot (a := (1 : ℝ)) (b := (2 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2]),
    isolatedRoot (a := (2 : ℝ)) (b := (3 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2])]

theorem orbRoots109_2_eq (m : Fin 4) : orbRoots109_2 m ^ 4 - orbRoots109_2 m ^ 3 - 5 * orbRoots109_2 m ^ 2 + 4 * orbRoots109_2 m + 3 = 0 := by
  fin_cases m
  · exact isolatedRoot_eq (a := (-3 : ℝ)) (b := (-2 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2])
  · exact isolatedRoot_eq (a := (-1 : ℝ)) (b := (0 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2])
  · exact isolatedRoot_eq (a := (1 : ℝ)) (b := (2 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2])
  · exact isolatedRoot_eq (a := (2 : ℝ)) (b := (3 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2])

theorem orbRoots109_2_mem (m : Fin 4) : orbRoots109_2 m ∈ Set.Ioo (![(-3 : ℝ), (-1 : ℝ), (1 : ℝ), (2 : ℝ)] m) (![(-2 : ℝ), (0 : ℝ), (2 : ℝ), (3 : ℝ)] m) := by
  fin_cases m
  · exact isolatedRoot_mem (a := (-3 : ℝ)) (b := (-2 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2])
  · exact isolatedRoot_mem (a := (-1 : ℝ)) (b := (0 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2])
  · exact isolatedRoot_mem (a := (1 : ℝ)) (b := (2 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2])
  · exact isolatedRoot_mem (a := (2 : ℝ)) (b := (3 : ℝ)) orbPoly109_2_cont (by norm_num)
      (by norm_num [orbPoly109_2])

theorem orbRoots109_2_injective : Function.Injective orbRoots109_2 :=
  injective_of_isolating orbRoots109_2 _ _ orbRoots109_2_mem (by intro m; fin_cases m <;> norm_num)

/-- `a_2 = -y` on the orbit. -/
def orbA109_2_2 : ℝ → ℝ := fun x ↦ -x

/-- Multiplication by `a_2` in the basis `1, y, …` modulo `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
def orbM109_2_2 : Fin 4 → Fin 4 → ℤ := ![![0, 0, 0, 3], ![-1, 0, 0, 4], ![0, -1, 0, -5], ![0, 0, -1, -1]]

theorem orbM109_2_2_spec (x : ℝ) (hx : x ^ 4 - x ^ 3 - 5 * x ^ 2 + 4 * x + 3 = 0) (k : Fin 4) :
    orbA109_2_2 x * x ^ (k : ℕ) = ∑ t, (orbM109_2_2 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA109_2_2 orbM109_2_2
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx

theorem orbCoord109_2_2 : ∀ i t, ∑ j, rMat109_2 i j * orbV109_2 t j =
    2 * (w109 i : ℤ) * ∑ k, orbM109_2_2 t k * orbV109_2 k i := by
  decide

/-- **`B(2) φ = a_2(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen109_2_2 (m : Fin 4) (i : Fin 9) :
    ∑ j, ((thetaData109.bQ 2 i j : ℚ) : ℝ) * (thetaData109.w j * psiAt orbV109_2 (orbRoots109_2 m) j) =
      orbA109_2_2 (orbRoots109_2 m) * (thetaData109.w i * psiAt orbV109_2 (orbRoots109_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData109 2 rMat109_2 rMat109_2_spec _ _
    (rows_of_coords rMat109_2 w109 orbV109_2 orbM109_2_2 _ _
      (orbM109_2_2_spec _ (orbRoots109_2_eq m)) orbCoord109_2_2) i

/-- `a_3 = y ^ 3 - 4 * y + 1` on the orbit. -/
def orbA109_2_3 : ℝ → ℝ := fun x ↦ x ^ 3 - 4 * x + 1

/-- Multiplication by `a_3` in the basis `1, y, …` modulo `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
def orbM109_2_3 : Fin 4 → Fin 4 → ℤ := ![![1, -3, -3, -6], ![-4, -3, -7, -11], ![0, 1, 2, 3], ![1, 1, 2, 4]]

theorem orbM109_2_3_spec (x : ℝ) (hx : x ^ 4 - x ^ 3 - 5 * x ^ 2 + 4 * x + 3 = 0) (k : Fin 4) :
    orbA109_2_3 x * x ^ (k : ℕ) = ∑ t, (orbM109_2_3 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA109_2_3 orbM109_2_3
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx
  · orbit_expand
    linear_combination (x + 1) * hx
  · orbit_expand
    linear_combination (x ^ 2 + x + 2) * hx

theorem orbCoord109_2_3 : ∀ i t, ∑ j, rMat109_3 i j * orbV109_2 t j =
    2 * (w109 i : ℤ) * ∑ k, orbM109_2_3 t k * orbV109_2 k i := by
  decide

/-- **`B(3) φ = a_3(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen109_2_3 (m : Fin 4) (i : Fin 9) :
    ∑ j, ((thetaData109.bQ 3 i j : ℚ) : ℝ) * (thetaData109.w j * psiAt orbV109_2 (orbRoots109_2 m) j) =
      orbA109_2_3 (orbRoots109_2 m) * (thetaData109.w i * psiAt orbV109_2 (orbRoots109_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData109 3 rMat109_3 rMat109_3_spec _ _
    (rows_of_coords rMat109_3 w109 orbV109_2 orbM109_2_3 _ _
      (orbM109_2_3_spec _ (orbRoots109_2_eq m)) orbCoord109_2_3) i

/-- `a_5 = y` on the orbit. -/
def orbA109_2_5 : ℝ → ℝ := fun x ↦ x

/-- Multiplication by `a_5` in the basis `1, y, …` modulo `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
def orbM109_2_5 : Fin 4 → Fin 4 → ℤ := ![![0, 0, 0, -3], ![1, 0, 0, -4], ![0, 1, 0, 5], ![0, 0, 1, 1]]

theorem orbM109_2_5_spec (x : ℝ) (hx : x ^ 4 - x ^ 3 - 5 * x ^ 2 + 4 * x + 3 = 0) (k : Fin 4) :
    orbA109_2_5 x * x ^ (k : ℕ) = ∑ t, (orbM109_2_5 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA109_2_5 orbM109_2_5
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx

theorem orbCoord109_2_5 : ∀ i t, ∑ j, rMat109_5 i j * orbV109_2 t j =
    2 * (w109 i : ℤ) * ∑ k, orbM109_2_5 t k * orbV109_2 k i := by
  decide

/-- **`B(5) φ = a_5(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen109_2_5 (m : Fin 4) (i : Fin 9) :
    ∑ j, ((thetaData109.bQ 5 i j : ℚ) : ℝ) * (thetaData109.w j * psiAt orbV109_2 (orbRoots109_2 m) j) =
      orbA109_2_5 (orbRoots109_2 m) * (thetaData109.w i * psiAt orbV109_2 (orbRoots109_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData109 5 rMat109_5 rMat109_5_spec _ _
    (rows_of_coords rMat109_5 w109 orbV109_2 orbM109_2_5 _ _
      (orbM109_2_5_spec _ (orbRoots109_2_eq m)) orbCoord109_2_5) i

/-- `a_7 = -y ^ 3 - y ^ 2 + 4 * y + 2` on the orbit. -/
def orbA109_2_7 : ℝ → ℝ := fun x ↦ -x ^ 3 - x ^ 2 + 4 * x + 2

/-- Multiplication by `a_7` in the basis `1, y, …` modulo `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
def orbM109_2_7 : Fin 4 → Fin 4 → ℤ := ![![2, 3, 6, 9], ![4, 6, 11, 18], ![-1, -1, -4, -4], ![-1, -2, -3, -7]]

theorem orbM109_2_7_spec (x : ℝ) (hx : x ^ 4 - x ^ 3 - 5 * x ^ 2 + 4 * x + 3 = 0) (k : Fin 4) :
    orbA109_2_7 x * x ^ (k : ℕ) = ∑ t, (orbM109_2_7 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA109_2_7 orbM109_2_7
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx
  · orbit_expand
    linear_combination (-x - 2) * hx
  · orbit_expand
    linear_combination (-x ^ 2 - 2 * x - 3) * hx

theorem orbCoord109_2_7 : ∀ i t, ∑ j, rMat109_7 i j * orbV109_2 t j =
    2 * (w109 i : ℤ) * ∑ k, orbM109_2_7 t k * orbV109_2 k i := by
  decide

/-- **`B(7) φ = a_7(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen109_2_7 (m : Fin 4) (i : Fin 9) :
    ∑ j, ((thetaData109.bQ 7 i j : ℚ) : ℝ) * (thetaData109.w j * psiAt orbV109_2 (orbRoots109_2 m) j) =
      orbA109_2_7 (orbRoots109_2 m) * (thetaData109.w i * psiAt orbV109_2 (orbRoots109_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData109 7 rMat109_7 rMat109_7_spec _ _
    (rows_of_coords rMat109_7 w109 orbV109_2 orbM109_2_7 _ _
      (orbM109_2_7_spec _ (orbRoots109_2_eq m)) orbCoord109_2_7) i

/-- `a_11 = -y ^ 3 + y ^ 2 + 5 * y` on the orbit. -/
def orbA109_2_11 : ℝ → ℝ := fun x ↦ -x ^ 3 + x ^ 2 + 5 * x

/-- Multiplication by `a_11` in the basis `1, y, …` modulo `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
def orbM109_2_11 : Fin 4 → Fin 4 → ℤ := ![![0, 3, 0, 0], ![5, 4, 3, 0], ![1, 0, 4, 3], ![-1, 0, 0, 4]]

theorem orbM109_2_11_spec (x : ℝ) (hx : x ^ 4 - x ^ 3 - 5 * x ^ 2 + 4 * x + 3 = 0) (k : Fin 4) :
    orbA109_2_11 x * x ^ (k : ℕ) = ∑ t, (orbM109_2_11 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA109_2_11 orbM109_2_11
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx
  · orbit_expand
    linear_combination (-x) * hx
  · orbit_expand
    linear_combination (-x ^ 2) * hx

theorem orbCoord109_2_11 : ∀ i t, ∑ j, rMat109_11 i j * orbV109_2 t j =
    2 * (w109 i : ℤ) * ∑ k, orbM109_2_11 t k * orbV109_2 k i := by
  decide

/-- **`B(11) φ = a_11(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen109_2_11 (m : Fin 4) (i : Fin 9) :
    ∑ j, ((thetaData109.bQ 11 i j : ℚ) : ℝ) * (thetaData109.w j * psiAt orbV109_2 (orbRoots109_2 m) j) =
      orbA109_2_11 (orbRoots109_2 m) * (thetaData109.w i * psiAt orbV109_2 (orbRoots109_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData109 11 rMat109_11 rMat109_11_spec _ _
    (rows_of_coords rMat109_11 w109 orbV109_2 orbM109_2_11 _ _
      (orbM109_2_11_spec _ (orbRoots109_2_eq m)) orbCoord109_2_11) i

theorem orbV109_2_a0 (x : ℝ) : psiAt orbV109_2 x 0 = 4 := by
  unfold orbV109_2
  orbit_expand
  ring

theorem orbV109_2_a0_ne (x : ℝ) : psiAt orbV109_2 x 0 ≠ 0 := by
  rw [orbV109_2_a0]
  norm_num

theorem orbPsi109_2_ne_zero (m : Fin 4) : psiAt orbV109_2 (orbRoots109_2 m) ≠ 0 :=
  psiAt_ne_zero _ _ (orbV109_2_a0_ne _)

/-- **The newforms of the orbit**: the normalised theta series of `ψ(α)` at each root. -/
noncomputable def orbForm109_2 (m : Fin 4) : CuspForm ((Gamma0 109).map (mapGL ℝ)) 2 :=
  orbitForm thetaData109 (by norm_num) orbV109_2 orbV109_2_deg 0 (orbRoots109_2 m)

theorem orbForm109_2_ne_zero (m : Fin 4) : orbForm109_2 m ≠ 0 :=
  orbitForm_ne_zero thetaData109 _ orbV109_2 orbV109_2_deg 0 bQ109_one _ (orbV109_2_a0_ne _)

theorem coeff_one_orbForm109_2 (m : Fin 4) : (qExpansion 1 (orbForm109_2 m)).coeff 1 = 1 :=
  coeff_one_orbitForm thetaData109 _ orbV109_2 orbV109_2_deg 0 bQ109_one _ (orbV109_2_a0_ne _)

/-- The coefficient `a_2` of the orbit newform at `α` is `a_2(α)`. -/
theorem coeff_2_orbForm109_2 (m : Fin 4) :
    (qExpansion 1 (orbForm109_2 m)).coeff 2 = (orbA109_2_2 (orbRoots109_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData109 _ orbV109_2 orbV109_2_deg 0 2 _ _ (orbV109_2_a0_ne _)
    (orbEigen109_2_2 m 0)

/-- The coefficient `a_3` of the orbit newform at `α` is `a_3(α)`. -/
theorem coeff_3_orbForm109_2 (m : Fin 4) :
    (qExpansion 1 (orbForm109_2 m)).coeff 3 = (orbA109_2_3 (orbRoots109_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData109 _ orbV109_2 orbV109_2_deg 0 3 _ _ (orbV109_2_a0_ne _)
    (orbEigen109_2_3 m 0)

/-- The coefficient `a_5` of the orbit newform at `α` is `a_5(α)`. -/
theorem coeff_5_orbForm109_2 (m : Fin 4) :
    (qExpansion 1 (orbForm109_2 m)).coeff 5 = (orbA109_2_5 (orbRoots109_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData109 _ orbV109_2 orbV109_2_deg 0 5 _ _ (orbV109_2_a0_ne _)
    (orbEigen109_2_5 m 0)

/-- The coefficient `a_7` of the orbit newform at `α` is `a_7(α)`. -/
theorem coeff_7_orbForm109_2 (m : Fin 4) :
    (qExpansion 1 (orbForm109_2 m)).coeff 7 = (orbA109_2_7 (orbRoots109_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData109 _ orbV109_2 orbV109_2_deg 0 7 _ _ (orbV109_2_a0_ne _)
    (orbEigen109_2_7 m 0)

/-- The coefficient `a_11` of the orbit newform at `α` is `a_11(α)`. -/
theorem coeff_11_orbForm109_2 (m : Fin 4) :
    (qExpansion 1 (orbForm109_2 m)).coeff 11 = (orbA109_2_11 (orbRoots109_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData109 _ orbV109_2 orbV109_2_deg 0 11 _ _ (orbV109_2_a0_ne _)
    (orbEigen109_2_11 m 0)

/-- **The trace form of the orbit**: `Σ_α ⟨ψ(α), e⟩² = 0` iff every conjugate amplitude vanishes. -/
theorem orbTrace109_2 (e : Fin 9 → ℕ) :
    ∑ m, (psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ))) ^ 2 = 0 ↔
      ∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  rw [sum_sq_psiAt_natCast_eq_zero_iff _ orbRoots109_2_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots109_2_injective]

/-! ### The equilibrium line and the eigenbasis -/

/-- The rational eigenvectors and the orbit vectors `v_k`. -/
def orbInt109 : Fin 8 → Fin 9 → ℤ := ![psi109_0, orbV109_1 0, orbV109_1 1, orbV109_1 2, orbV109_2 0, orbV109_2 1, orbV109_2 2, orbV109_2 3]

theorem orbInt109_deg : ∀ k, ∑ j, orbInt109 k j = 0 := by decide

/-- The spanning certificate: `Σ_k X_ik orbInt_k = 4 (δ_i − δ_0)`. -/
def orbX109 : Fin 9 → Fin 8 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 2, -1, 0, -2, -1], ![0, -2, 0, -2, -1, 0, -2, -1], ![1, 0, 0, -2, -1, 1, -2, 3], ![-1, 0, 0, 0, -1, 1, -1, 3], ![1, 0, 0, 2, -1, 1, -2, 3], ![0, 0, 2, 0, -1, 1, -3, 4], ![-1, 0, 0, 0, -1, 1, -3, 3], ![0, 0, -2, 0, -1, 1, -3, 4]]

theorem orbCert109 : ∀ i j, ∑ k, orbX109 i k * orbInt109 k j =
    4 * ((if j = i then 1 else 0) - if j = 0 then 1 else 0) := by
  decide

/-- **The equilibrium line from the amplitudes**: `e` is constant iff `⟨u, e⟩ = 0` for every
rational eigenvector and every orbit vector `v_k`. -/
theorem mem_eisLine_iff_amps_109 (e : Fin 9 → ℕ) :
    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 9 → ℚ)) ↔
      ∀ k, ∑ j, orbInt109 k j * (e j : ℤ) = 0 := by
  rw [mem_eisLine_iff_of_span (fun k j ↦ (orbInt109 k j : ℚ))
    (fun k ↦ intCast_mem_degZero (orbInt109_deg k))
    (degZero_le_span_of_cert orbInt109 0 orbX109 4 (by norm_num) orbCert109)]
  exact forall_congr' fun k ↦ natCast_dotProduct_eq_zero_iff (orbInt109 k) e

/-- **The equilibrium line is cut out by every newform of level 109, Galois conjugates included**:
`e` is constant iff `⟨ψ_g, e⟩ = 0` for every newform `g`. -/
theorem mem_eisLine_iff_orbits_109 (e : Fin 9 → ℕ) :
    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 9 → ℚ)) ↔
      ∑ j, psi109_0 j * (e j : ℤ) = 0 ∧
      (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) ∧
      (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) := by
  rw [mem_eisLine_iff_amps_109,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots109_1_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots109_2_injective]
  constructor
  · intro h
    exact ⟨h 0,
      (fun k ↦ by fin_cases k; exacts [h 1, h 2, h 3]),
      (fun k ↦ by fin_cases k; exacts [h 4, h 5, h 6, h 7])⟩
  · rintro ⟨h0, h1, h2⟩ k
    fin_cases k
    exacts [h0, h1 0, h1 1, h1 2, h2 0, h2 1, h2 2, h2 3]

/-- **The 8 cusp eigenvectors over `ℝ`**: the rational ones and `ψ(α)` at every root of every orbit. -/
noncomputable def cuspBasis109 : Fin 8 → Fin 9 → ℝ :=
  ![fun j ↦ (psi109_0 j : ℝ),
    psiAt orbV109_1 (orbRoots109_1 0),
    psiAt orbV109_1 (orbRoots109_1 1),
    psiAt orbV109_1 (orbRoots109_1 2),
    psiAt orbV109_2 (orbRoots109_2 0),
    psiAt orbV109_2 (orbRoots109_2 1),
    psiAt orbV109_2 (orbRoots109_2 2),
    psiAt orbV109_2 (orbRoots109_2 3)]

theorem cuspBasis109_deg : ∀ k, cuspBasis109 k ∈ (degZero : Submodule ℝ (Fin 9 → ℝ)) := by
  intro k
  rw [mem_degZero]
  fin_cases k
  · exact (show ∑ j, (psi109_0 j : ℝ) = 0 by exact_mod_cast (by decide : ∑ j, psi109_0 j = 0))
  · exact sum_psiAt orbV109_1 orbV109_1_deg (orbRoots109_1 0)
  · exact sum_psiAt orbV109_1 orbV109_1_deg (orbRoots109_1 1)
  · exact sum_psiAt orbV109_1 orbV109_1_deg (orbRoots109_1 2)
  · exact sum_psiAt orbV109_2 orbV109_2_deg (orbRoots109_2 0)
  · exact sum_psiAt orbV109_2 orbV109_2_deg (orbRoots109_2 1)
  · exact sum_psiAt orbV109_2 orbV109_2_deg (orbRoots109_2 2)
  · exact sum_psiAt orbV109_2 orbV109_2_deg (orbRoots109_2 3)

theorem orbRange109_1 : Set.range (fun m ↦ psiAt orbV109_1 (orbRoots109_1 m)) ⊆
    Set.range cuspBasis109 := by
  rintro _ ⟨m, rfl⟩
  fin_cases m
  exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem orbRange109_2 : Set.range (fun m ↦ psiAt orbV109_2 (orbRoots109_2 m)) ⊆
    Set.range cuspBasis109 := by
  rintro _ ⟨m, rfl⟩
  fin_cases m
  exacts [⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]

theorem degZero_le_span_cuspBasis109 :
    (degZero : Submodule ℝ (Fin 9 → ℝ)) ≤ Submodule.span ℝ (Set.range cuspBasis109) := by
  refine degZero_le_span_of_cert_of_mem cuspBasis109 orbInt109 0 orbX109 4 (by norm_num)
    orbCert109 fun k ↦ ?_
  fin_cases k
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.span_mono (orbRange109_1)
      (mem_span_psiAt orbV109_1 orbRoots109_1_injective 0)
  · exact Submodule.span_mono (orbRange109_1)
      (mem_span_psiAt orbV109_1 orbRoots109_1_injective 1)
  · exact Submodule.span_mono (orbRange109_1)
      (mem_span_psiAt orbV109_1 orbRoots109_1_injective 2)
  · exact Submodule.span_mono (orbRange109_2)
      (mem_span_psiAt orbV109_2 orbRoots109_2_injective 0)
  · exact Submodule.span_mono (orbRange109_2)
      (mem_span_psiAt orbV109_2 orbRoots109_2_injective 1)
  · exact Submodule.span_mono (orbRange109_2)
      (mem_span_psiAt orbV109_2 orbRoots109_2_injective 2)
  · exact Submodule.span_mono (orbRange109_2)
      (mem_span_psiAt orbV109_2 orbRoots109_2_injective 3)

/-- **The equilibrium line is the intersection of the 8 hyperplanes `ψ_g^⊥`**, `g` running
over all newforms of level 109, Galois conjugates included. -/
theorem eisLine_eq_iInf_109 :
    (eisLine : Submodule ℝ (Fin 9 → ℝ)) = ⨅ k, hyperplane (cuspBasis109 k) :=
  eisLine_eq_iInf_hyperplane cuspBasis109 cuspBasis109_deg degZero_le_span_cuspBasis109

/-- **The full eigenbasis**: the Eisenstein vector `ψ_E = 1/w` (`φ_E = 1`, row sums
`ThetaBrandtData.rowSum`) and the 8 cusp eigenvectors. -/
noncomputable def eigBasis109 : Fin 9 → Fin 9 → ℝ := Fin.cons (fun j ↦ ((w109 j : ℝ))⁻¹) cuspBasis109

/-- **The eigenvectors span `ℝ^9`.** -/
theorem span_eigBasis109 : Submodule.span ℝ (Set.range eigBasis109) = ⊤ := by
  refine eq_top_of_degZero_le (degZero_le_span_cuspBasis109.trans (Submodule.span_mono ?_))
    (Submodule.subset_span ⟨0, rfl⟩) ?_
  · rintro _ ⟨k, rfl⟩
    exact ⟨k.succ, rfl⟩
  · refine (Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty).ne'
    exact inv_pos.mpr (by exact_mod_cast w109_pos' j)

/-- **For a mirror-invariant `e`, the orbits with `w_109 = −1` cut out the equilibrium line.** -/
theorem mem_eisLine_iff_of_mirror_109 (e : Fin 9 → ℕ) (he : e ∘ mirror109 = e) :
    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 9 → ℚ)) ↔
      ∑ j, psi109_0 j * (e j : ℤ) = 0 ∧
      (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) := by
  rw [mem_eisLine_iff_orbits_109]
  have hodd : (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) :=
    orbOdd109_1 e he
  tauto

/-! ### The Gross points of the corpus's lists -/

/-- `⟨ψ(x), e(-11)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp109_1_m11 (x : ℝ) :
    psiAt orbV109_1 x ⬝ᵥ (fun j ↦ (emb109 (-11) j : ℝ)) = 0 := by
  rw [emb109_m11]
  unfold orbV109_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-11)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn109_1_m11 (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-11) j : ℝ)) = 0 :=
  orbAmp109_1_m11 _

/-- `⟨ψ(x), e(-11)⟩ = 2 * x ^ 3 + 4 * x ^ 2 - 6 * x - 10` on the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
theorem orbAmp109_2_m11 (x : ℝ) :
    psiAt orbV109_2 x ⬝ᵥ (fun j ↦ (emb109 (-11) j : ℝ)) = 2 * x ^ 3 + 4 * x ^ 2 - 6 * x - 10 := by
  rw [emb109_m11]
  unfold orbV109_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-11)⟩ ≠ 0` at every root: `U A + V P = 8` with `A = 2 * x ^ 3 + 4 * x ^ 2 - 6 * x - 10`. -/
theorem orbOff109_2_m11 (m : Fin 4) :
    psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-11) j : ℝ)) ≠ 0 := by
  rw [orbAmp109_2_m11]
  intro h
  have : (8 : ℝ) = 0 := by
    linear_combination (orbRoots109_2 m ^ 2 - orbRoots109_2 m - 2) * h +
      (-2 * orbRoots109_2 m - 4) * orbRoots109_2_eq m
  norm_num at this

/-- **`D = -11`**: `e = (0, 0, 0, 0, 2, 0, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper109_m11 :
    ∑ j, psi109_0 j * (emb109 (-11) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-11) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-11) j : ℝ)) ≠ 0) :=
  ⟨(by rw [emb109_m11]; decide),
    orbOn109_1_m11,
    orbOff109_2_m11⟩

/-- `⟨ψ(x), e(-19)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp109_1_m19 (x : ℝ) :
    psiAt orbV109_1 x ⬝ᵥ (fun j ↦ (emb109 (-19) j : ℝ)) = 0 := by
  rw [emb109_m19]
  unfold orbV109_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-19)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn109_1_m19 (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-19) j : ℝ)) = 0 :=
  orbAmp109_1_m19 _

/-- `⟨ψ(x), e(-19)⟩ = -6 * x ^ 3 - 4 * x ^ 2 + 26 * x + 14` on the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
theorem orbAmp109_2_m19 (x : ℝ) :
    psiAt orbV109_2 x ⬝ᵥ (fun j ↦ (emb109 (-19) j : ℝ)) = -6 * x ^ 3 - 4 * x ^ 2 + 26 * x + 14 := by
  rw [emb109_m19]
  unfold orbV109_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-19)⟩ ≠ 0` at every root: `U A + V P = 8` with `A = -6 * x ^ 3 - 4 * x ^ 2 + 26 * x + 14`. -/
theorem orbOff109_2_m19 (m : Fin 4) :
    psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-19) j : ℝ)) ≠ 0 := by
  rw [orbAmp109_2_m19]
  intro h
  have : (8 : ℝ) = 0 := by
    linear_combination (orbRoots109_2 m ^ 3 - 2 * orbRoots109_2 m ^ 2 - 4 * orbRoots109_2 m + 7) * h +
      (6 * orbRoots109_2 m ^ 2 - 2 * orbRoots109_2 m - 30) * orbRoots109_2_eq m
  norm_num at this

/-- **`D = -19`**: `e = (0, 0, 0, 0, 0, 0, 0, 2, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper109_m19 :
    ∑ j, psi109_0 j * (emb109 (-19) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-19) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-19) j : ℝ)) ≠ 0) :=
  ⟨(by rw [emb109_m19]; decide),
    orbOn109_1_m19,
    orbOff109_2_m19⟩

/-- `⟨ψ(x), e(-23)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp109_1_m23 (x : ℝ) :
    psiAt orbV109_1 x ⬝ᵥ (fun j ↦ (emb109 (-23) j : ℝ)) = 0 := by
  rw [emb109_m23]
  unfold orbV109_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-23)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn109_1_m23 (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-23) j : ℝ)) = 0 :=
  orbAmp109_1_m23 _

/-- `⟨ψ(x), e(-23)⟩ = 2 * x ^ 3 - 4 * x ^ 2 - 6 * x + 6` on the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
theorem orbAmp109_2_m23 (x : ℝ) :
    psiAt orbV109_2 x ⬝ᵥ (fun j ↦ (emb109 (-23) j : ℝ)) = 2 * x ^ 3 - 4 * x ^ 2 - 6 * x + 6 := by
  rw [emb109_m23]
  unfold orbV109_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-23)⟩ ≠ 0` at every root: `U A + V P = 24` with `A = 2 * x ^ 3 - 4 * x ^ 2 - 6 * x + 6`. -/
theorem orbOff109_2_m23 (m : Fin 4) :
    psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-23) j : ℝ)) ≠ 0 := by
  rw [orbAmp109_2_m23]
  intro h
  have : (24 : ℝ) = 0 := by
    linear_combination (orbRoots109_2 m ^ 3 - orbRoots109_2 m ^ 2 - 5 * orbRoots109_2 m + 1) * h +
      (-2 * orbRoots109_2 m ^ 2 + 4 * orbRoots109_2 m + 6) * orbRoots109_2_eq m
  norm_num at this

/-- **`D = -23`**: `e = (0, 0, 0, 0, 0, 0, 2, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper109_m23 :
    ∑ j, psi109_0 j * (emb109 (-23) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-23) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-23) j : ℝ)) ≠ 0) :=
  ⟨(by rw [emb109_m23]; decide),
    orbOn109_1_m23,
    orbOff109_2_m23⟩

/-- `⟨ψ(x), e(-47)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp109_1_m47 (x : ℝ) :
    psiAt orbV109_1 x ⬝ᵥ (fun j ↦ (emb109 (-47) j : ℝ)) = 0 := by
  rw [emb109_m47]
  unfold orbV109_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-47)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn109_1_m47 (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-47) j : ℝ)) = 0 :=
  orbAmp109_1_m47 _

/-- `⟨ψ(x), e(-47)⟩ = -2 * x ^ 3 + 4 * x ^ 2 + 6 * x - 14` on the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
theorem orbAmp109_2_m47 (x : ℝ) :
    psiAt orbV109_2 x ⬝ᵥ (fun j ↦ (emb109 (-47) j : ℝ)) = -2 * x ^ 3 + 4 * x ^ 2 + 6 * x - 14 := by
  rw [emb109_m47]
  unfold orbV109_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-47)⟩ ≠ 0` at every root: `U A + V P = 8` with `A = -2 * x ^ 3 + 4 * x ^ 2 + 6 * x - 14`. -/
theorem orbOff109_2_m47 (m : Fin 4) :
    psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-47) j : ℝ)) ≠ 0 := by
  rw [orbAmp109_2_m47]
  intro h
  have : (8 : ℝ) = 0 := by
    linear_combination (-orbRoots109_2 m - 1) * h +
      (-2) * orbRoots109_2_eq m
  norm_num at this

/-- **`D = -47`**: `e = (0, 2, 2, 2, 2, 2, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper109_m47 :
    ∑ j, psi109_0 j * (emb109 (-47) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-47) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-47) j : ℝ)) ≠ 0) :=
  ⟨(by rw [emb109_m47]; decide),
    orbOn109_1_m47,
    orbOff109_2_m47⟩

/-- `⟨ψ(x), e(-59)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp109_1_m59 (x : ℝ) :
    psiAt orbV109_1 x ⬝ᵥ (fun j ↦ (emb109 (-59) j : ℝ)) = 0 := by
  rw [emb109_m59]
  unfold orbV109_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-59)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn109_1_m59 (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-59) j : ℝ)) = 0 :=
  orbAmp109_1_m59 _

/-- `⟨ψ(x), e(-59)⟩ = 8 * x ^ 3 - 32 * x` on the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
theorem orbAmp109_2_m59 (x : ℝ) :
    psiAt orbV109_2 x ⬝ᵥ (fun j ↦ (emb109 (-59) j : ℝ)) = 8 * x ^ 3 - 32 * x := by
  rw [emb109_m59]
  unfold orbV109_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-59)⟩ ≠ 0` at every root: `U A + V P = 24` with `A = 8 * x ^ 3 - 32 * x`. -/
theorem orbOff109_2_m59 (m : Fin 4) :
    psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-59) j : ℝ)) ≠ 0 := by
  rw [orbAmp109_2_m59]
  intro h
  have : (24 : ℝ) = 0 := by
    linear_combination (orbRoots109_2 m ^ 3 - orbRoots109_2 m ^ 2 - 2 * orbRoots109_2 m + 1) * h +
      (-8 * orbRoots109_2 m ^ 2 + 8) * orbRoots109_2_eq m
  norm_num at this

/-- **`D = -59`**: `e = (2, 0, 0, 0, 0, 0, 2, 0, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper109_m59 :
    ∑ j, psi109_0 j * (emb109 (-59) j : ℤ) = 0 ∧
    (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-59) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-59) j : ℝ)) ≠ 0) :=
  ⟨(by rw [emb109_m59]; decide),
    orbOn109_1_m59,
    orbOff109_2_m59⟩

/-- `⟨ψ(x), e(-67)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp109_1_m67 (x : ℝ) :
    psiAt orbV109_1 x ⬝ᵥ (fun j ↦ (emb109 (-67) j : ℝ)) = 0 := by
  rw [emb109_m67]
  unfold orbV109_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-67)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn109_1_m67 (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-67) j : ℝ)) = 0 :=
  orbAmp109_1_m67 _

/-- `⟨ψ(x), e(-67)⟩ = 8` on the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
theorem orbAmp109_2_m67 (x : ℝ) :
    psiAt orbV109_2 x ⬝ᵥ (fun j ↦ (emb109 (-67) j : ℝ)) = 8 := by
  rw [emb109_m67]
  unfold orbV109_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-67)⟩ ≠ 0` at every root: `U A + V P = 8` with `A = 8`. -/
theorem orbOff109_2_m67 (m : Fin 4) :
    psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-67) j : ℝ)) ≠ 0 := by
  rw [orbAmp109_2_m67]
  intro h
  have : (8 : ℝ) = 0 := by
    linear_combination h
  norm_num at this

/-- **`D = -67`**: `e = (2, 0, 0, 0, 0, 0, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper109_m67 :
    ∑ j, psi109_0 j * (emb109 (-67) j : ℤ) = 0 ∧
    (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-67) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-67) j : ℝ)) ≠ 0) :=
  ⟨(by rw [emb109_m67]; decide),
    orbOn109_1_m67,
    orbOff109_2_m67⟩

/-- `⟨ψ(x), e(-79)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp109_1_m79 (x : ℝ) :
    psiAt orbV109_1 x ⬝ᵥ (fun j ↦ (emb109 (-79) j : ℝ)) = 0 := by
  rw [emb109_m79]
  unfold orbV109_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-79)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn109_1_m79 (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-79) j : ℝ)) = 0 :=
  orbAmp109_1_m79 _

/-- `⟨ψ(x), e(-79)⟩ = -4 * x ^ 3 + 12 * x + 4` on the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
theorem orbAmp109_2_m79 (x : ℝ) :
    psiAt orbV109_2 x ⬝ᵥ (fun j ↦ (emb109 (-79) j : ℝ)) = -4 * x ^ 3 + 12 * x + 4 := by
  rw [emb109_m79]
  unfold orbV109_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-79)⟩ ≠ 0` at every root: `U A + V P = 8` with `A = -4 * x ^ 3 + 12 * x + 4`. -/
theorem orbOff109_2_m79 (m : Fin 4) :
    psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-79) j : ℝ)) ≠ 0 := by
  rw [orbAmp109_2_m79]
  intro h
  have : (8 : ℝ) = 0 := by
    linear_combination (-orbRoots109_2 m ^ 3 + orbRoots109_2 m ^ 2 + 4 * orbRoots109_2 m - 4) * h +
      (-4 * orbRoots109_2 m ^ 2 + 8) * orbRoots109_2_eq m
  norm_num at this

/-- **`D = -79`**: `e = (2, 2, 2, 2, 0, 2, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper109_m79 :
    ∑ j, psi109_0 j * (emb109 (-79) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-79) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-79) j : ℝ)) ≠ 0) :=
  ⟨(by rw [emb109_m79]; decide),
    orbOn109_1_m79,
    orbOff109_2_m79⟩

/-- `⟨ψ(x), e(-103)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp109_1_m103 (x : ℝ) :
    psiAt orbV109_1 x ⬝ᵥ (fun j ↦ (emb109 (-103) j : ℝ)) = 0 := by
  rw [emb109_m103]
  unfold orbV109_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-103)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn109_1_m103 (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-103) j : ℝ)) = 0 :=
  orbAmp109_1_m103 _

/-- `⟨ψ(x), e(-103)⟩ = -2 * x ^ 3 - 4 * x ^ 2 + 14 * x + 10` on the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
theorem orbAmp109_2_m103 (x : ℝ) :
    psiAt orbV109_2 x ⬝ᵥ (fun j ↦ (emb109 (-103) j : ℝ)) = -2 * x ^ 3 - 4 * x ^ 2 + 14 * x + 10 := by
  rw [emb109_m103]
  unfold orbV109_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-103)⟩ ≠ 0` at every root: `U A + V P = 8` with `A = -2 * x ^ 3 - 4 * x ^ 2 + 14 * x + 10`. -/
theorem orbOff109_2_m103 (m : Fin 4) :
    psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-103) j : ℝ)) ≠ 0 := by
  rw [orbAmp109_2_m103]
  intro h
  have : (8 : ℝ) = 0 := by
    linear_combination (orbRoots109_2 m ^ 3 - 3 * orbRoots109_2 m + 2) * h +
      (2 * orbRoots109_2 m ^ 2 + 6 * orbRoots109_2 m - 4) * orbRoots109_2_eq m
  norm_num at this

/-- **`D = -103`**: `e = (0, 0, 0, 2, 0, 2, 2, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper109_m103 :
    ∑ j, psi109_0 j * (emb109 (-103) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-103) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-103) j : ℝ)) ≠ 0) :=
  ⟨(by rw [emb109_m103]; decide),
    orbOn109_1_m103,
    orbOff109_2_m103⟩

/-- `⟨ψ(x), e(-107)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp109_1_m107 (x : ℝ) :
    psiAt orbV109_1 x ⬝ᵥ (fun j ↦ (emb109 (-107) j : ℝ)) = 0 := by
  rw [emb109_m107]
  unfold orbV109_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-107)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn109_1_m107 (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-107) j : ℝ)) = 0 :=
  orbAmp109_1_m107 _

/-- `⟨ψ(x), e(-107)⟩ = -6 * x ^ 3 - 4 * x ^ 2 + 18 * x + 6` on the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
theorem orbAmp109_2_m107 (x : ℝ) :
    psiAt orbV109_2 x ⬝ᵥ (fun j ↦ (emb109 (-107) j : ℝ)) = -6 * x ^ 3 - 4 * x ^ 2 + 18 * x + 6 := by
  rw [emb109_m107]
  unfold orbV109_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-107)⟩ ≠ 0` at every root: `U A + V P = 24` with `A = -6 * x ^ 3 - 4 * x ^ 2 + 18 * x + 6`. -/
theorem orbOff109_2_m107 (m : Fin 4) :
    psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-107) j : ℝ)) ≠ 0 := by
  rw [orbAmp109_2_m107]
  intro h
  have : (24 : ℝ) = 0 := by
    linear_combination (-2 * orbRoots109_2 m ^ 3 + 2 * orbRoots109_2 m ^ 2 + 7 * orbRoots109_2 m - 5) * h +
      (-12 * orbRoots109_2 m ^ 2 - 8 * orbRoots109_2 m + 18) * orbRoots109_2_eq m
  norm_num at this

/-- **`D = -107`**: `e = (0, 2, 2, 0, 0, 0, 0, 2, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper109_m107 :
    ∑ j, psi109_0 j * (emb109 (-107) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-107) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-107) j : ℝ)) ≠ 0) :=
  ⟨(by rw [emb109_m107]; decide),
    orbOn109_1_m107,
    orbOff109_2_m107⟩

/-- `⟨ψ(x), e(-127)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp109_1_m127 (x : ℝ) :
    psiAt orbV109_1 x ⬝ᵥ (fun j ↦ (emb109 (-127) j : ℝ)) = 0 := by
  rw [emb109_m127]
  unfold orbV109_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-127)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn109_1_m127 (m : Fin 3) :
    psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-127) j : ℝ)) = 0 :=
  orbAmp109_1_m127 _

/-- `⟨ψ(x), e(-127)⟩ = 2 * x ^ 3 + 4 * x ^ 2 - 14 * x - 2` on the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`. -/
theorem orbAmp109_2_m127 (x : ℝ) :
    psiAt orbV109_2 x ⬝ᵥ (fun j ↦ (emb109 (-127) j : ℝ)) = 2 * x ^ 3 + 4 * x ^ 2 - 14 * x - 2 := by
  rw [emb109_m127]
  unfold orbV109_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-127)⟩ ≠ 0` at every root: `U A + V P = 16` with `A = 2 * x ^ 3 + 4 * x ^ 2 - 14 * x - 2`. -/
theorem orbOff109_2_m127 (m : Fin 4) :
    psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-127) j : ℝ)) ≠ 0 := by
  rw [orbAmp109_2_m127]
  intro h
  have : (16 : ℝ) = 0 := by
    linear_combination (orbRoots109_2 m ^ 3 - 4 * orbRoots109_2 m + 1) * h +
      (-2 * orbRoots109_2 m ^ 2 - 6 * orbRoots109_2 m + 6) * orbRoots109_2_eq m
  norm_num at this

/-- **`D = -127`**: `e = (4, 2, 2, 0, 2, 0, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper109_m127 :
    ∑ j, psi109_0 j * (emb109 (-127) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV109_1 (orbRoots109_1 m) ⬝ᵥ (fun j ↦ (emb109 (-127) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV109_2 (orbRoots109_2 m) ⬝ᵥ (fun j ↦ (emb109 (-127) j : ℝ)) ≠ 0) :=
  ⟨(by rw [emb109_m127]; decide),
    orbOn109_1_m127,
    orbOff109_2_m127⟩

/-! ### The L-function side -/

/-- **Gross's point at the equilibrium ⟺ every central product vanishes** (level 109): for
every negative fundamental `D` with `χ_D(109) = −1`, with Gross's Proposition 6.4 for `c_D` and
Gross's formula for every orbit newform (`GrossFormulaReal`, named hypotheses: B. Gross 1987,
Prop. 11.2 and Cor. 11.6, for every newform of prime level), `e(D)` lies on the equilibrium
line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g` of level 109. -/
theorem mem_eisLine_iff_L_109 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 109 latAll109 hD_fund (grossPoint w109 (emb109 D)))
    (hG1 : ∀ m, GrossFormulaReal (orbForm109_1 m) hD_fund w109
      (psiAt orbV109_1 (orbRoots109_1 m)) (emb109 D))
    (hG2 : ∀ m, GrossFormulaReal (orbForm109_2 m) hD_fund w109
      (psiAt orbV109_2 (orbRoots109_2 m)) (emb109 D)) :
    (fun i ↦ (emb109 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 9 → ℚ)) ↔
      ModularForm.L two_pos cusp109 1 * ModularForm.L two_pos (twistChiD 109 hD_fund cusp109) 1 = 0 ∧
      (∀ m, ModularForm.L two_pos (orbForm109_1 m) 1 *
        ModularForm.L two_pos (twistChiD 109 hD_fund (orbForm109_1 m)) 1 = 0) ∧
      (∀ m, ModularForm.L two_pos (orbForm109_2 m) 1 *
        ModularForm.L two_pos (twistChiD 109 hD_fund (orbForm109_2 m)) 1 = 0) := by
  rw [mem_eisLine_iff_orbits_109, mul_eq_zero_iff_mem_hyperplane_109 hD_neg hD_fund hχ hP,
    natCast_mem_hyperplane_iff]
  exact and_congr Iff.rfl (and_congr (forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm109_1_ne_zero m)
        hD_neg.ne w109_pos' (orbPsi109_1_ne_zero m) (hG1 m)).symm)
    ((forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm109_2_ne_zero m)
        hD_neg.ne w109_pos' (orbPsi109_2_ne_zero m) (hG2 m)).symm)))

/-- **At a mirror-invariant Gross point, the equilibrium is the vanishing of the central
products of the newforms with `w_109 = −1`** (level 109): for every negative fundamental `D`
with `e(D) ∘ σ = e(D)`, given Gross's formula for every orbit newform with `w_109 = −1`
(`GrossFormulaReal`, named hypotheses: B. Gross 1987, Prop. 11.2 and Cor. 11.6, true when
`χ_D(109) = −1`) and Gross's Proposition 6.4 for `c_D`, `e(D)` lies on the equilibrium line
iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for each of these newforms. The newforms with `w_109 = +1`
are odd under the mirror (`mem_eisLine_iff_of_mirror_109`) and drop out. -/
theorem mem_eisLine_iff_L_of_mirror_109 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 109 latAll109 hD_fund (grossPoint w109 (emb109 D)))
    (hG2 : ∀ m, GrossFormulaReal (orbForm109_2 m) hD_fund w109
      (psiAt orbV109_2 (orbRoots109_2 m)) (emb109 D))
    (he : emb109 D ∘ mirror109 = emb109 D) :
    (fun i ↦ (emb109 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 9 → ℚ)) ↔
      ModularForm.L two_pos cusp109 1 * ModularForm.L two_pos (twistChiD 109 hD_fund cusp109) 1 = 0 ∧
      (∀ m, ModularForm.L two_pos (orbForm109_2 m) 1 *
        ModularForm.L two_pos (twistChiD 109 hD_fund (orbForm109_2 m)) 1 = 0) := by
  rw [mem_eisLine_iff_of_mirror_109 _ he, mul_eq_zero_iff_mem_hyperplane_109 hD_neg hD_fund hχ hP,
    natCast_mem_hyperplane_iff]
  exact and_congr Iff.rfl ((forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm109_2_ne_zero m)
        hD_neg.ne w109_pos' (orbPsi109_2_ne_zero m) (hG2 m)).symm))

/-- **`L(g, 1) ≠ 0` for the newforms of the orbit `y^4 - y^3 - 5*y^2 + 4*y + 3`**, from Gross's formula at
`D = -11` (named hypothesis), where `⟨ψ(α), e(-11)⟩ ≠ 0`. -/
theorem L_one_ne_zero_orb109_2 (m : Fin 4)
    (hG : GrossFormulaReal (orbForm109_2 m) fund_m11 w109
      (psiAt orbV109_2 (orbRoots109_2 m)) (emb109 (-11))) :
    ModularForm.L two_pos (orbForm109_2 m) 1 ≠ 0 :=
  left_ne_zero_of_mul ((mul_eq_zero_iff_of_grossFormulaReal (orbForm109_2_ne_zero m)
    (by norm_num) w109_pos' (orbPsi109_2_ne_zero m) hG).not.mpr (orbOff109_2_m11 m))

end TauTrack.Corners.Simplex.Q109
