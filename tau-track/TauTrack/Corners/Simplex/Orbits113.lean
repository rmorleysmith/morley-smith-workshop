/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Simplex.Orbit
import TauTrack.Corners.Simplex.Level113

/-!
# Level 113: the Galois orbits of newforms, their Brandt eigenvectors, and the equilibrium line

At level `113` there are `10` classes, `w = (3, 1, 1, 1, 1, 1, 1, 1, 1, 1)`, and the newforms of weight `2` fall
into Galois orbits of dimensions `[1, 2, 3, 3]` (PARI's `mfeigenbasis`, `mffields`):

* the rational newform, `w_113 = -1`, root number `+1`: corpus eigenvector `psi113_0 = (1, -1, -1, -1, 1, 1, 1, 1, -1, -1)`;
* the orbit with Hecke field `ℚ[y]/(y^2 - 3)`, `w_113 = -1`, root number `+1`:
  `ψ(y) = v_0 + y v_1` with
  `v_0 = (1, 1, -1, -1, -2, 0, 0, 0, 1, 1)`,
  `v_1 = (0, 0, 0, 0, 1, -1, -1, 1, 0, 0)`;
* the orbit with Hecke field `ℚ[y]/(y^3 - y^2 - 4*y + 1)`, `w_113 = -1`, root number `+1`:
  `ψ(y) = v_0 + y v_1 + y^2 v_2` with
  `v_0 = (2, 4, 2, 2, 0, -1, -1, -2, -3, -3)`,
  `v_1 = (0, 2, -1, -1, 2, 0, 0, -2, 0, 0)`,
  `v_2 = (0, -2, 0, 0, 0, 0, 0, 0, 1, 1)`;
* the orbit with Hecke field `ℚ[y]/(y^3 - y^2 - 2*y + 1)`, `w_113 = +1`, root number `-1`:
  `ψ(y) = v_0 + y v_1 + y^2 v_2` with
  `v_0 = (0, 0, 1, -1, 0, 1, -1, 0, 0, 0)`,
  `v_1 = (0, 0, 0, 0, 0, 0, 0, 0, 1, -1)`,
  `v_2 = (0, 0, 0, 0, 0, -1, 1, 0, 0, 0)`.

Each newform of an orbit is a real root `α` of its Hecke polynomial, and its Brandt eigenvector is
`ψ(α)`. Pairing with an embedding vector `e`, `⟨ψ(α), e⟩ = Σ_k α^k ⟨v_k, e⟩`.

* `orbV113_1`, `orbRoots113_1`: the orbit `y^2 - 3` and its 2 real roots;
  `orbEigen113_1_<ℓ>`: **`B(ℓ) φ = a_ℓ(α) φ`**, `φ_j = w_j ψ(α)_j`, at every root, for
  `ℓ ∈ [2, 3, 5, 7, 11]`; `orbForm113_1`: the theta series of `ψ(α)`, a nonzero cusp form on `Γ₀(113)`
  with coefficient `1` equal to `1` and coefficient `ℓ` equal to `a_ℓ(α)` for these `ℓ`.
* `orbV113_2`, `orbRoots113_2`: the orbit `y^3 - y^2 - 4*y + 1` and its 3 real roots;
  `orbEigen113_2_<ℓ>`: **`B(ℓ) φ = a_ℓ(α) φ`**, `φ_j = w_j ψ(α)_j`, at every root, for
  `ℓ ∈ [2, 3, 5, 7, 11]`; `orbForm113_2`: the theta series of `ψ(α)`, a nonzero cusp form on `Γ₀(113)`
  with coefficient `1` equal to `1` and coefficient `ℓ` equal to `a_ℓ(α)` for these `ℓ`.
* `orbV113_3`, `orbRoots113_3`: the orbit `y^3 - y^2 - 2*y + 1` and its 3 real roots;
  `orbEigen113_3_<ℓ>`: **`B(ℓ) φ = a_ℓ(α) φ`**, `φ_j = w_j ψ(α)_j`, at every root, for
  `ℓ ∈ [2, 3, 5, 7, 11]`; `orbForm113_3`: the theta series of `ψ(α)`, a nonzero cusp form on `Γ₀(113)`
  with coefficient `1` equal to `1` and coefficient `ℓ` equal to `a_ℓ(α)` for these `ℓ`.
* `mem_eisLine_iff_amps_113`: the rational eigenvectors and all the `v_k` span the degree-zero
  space (`orbCert113`), so **`e` lies on the equilibrium line iff every amplitude `⟨v_k, e⟩`
  vanishes**; `mem_eisLine_iff_orbits_113`: **iff `⟨ψ_g, e⟩ = 0` for every newform `g`, Galois
  conjugates included** (the Vandermonde determinant of the roots); `orbTrace113_<o>`: for an
  orbit, the conjugate hyperplanes all contain `e` iff the trace form `Σ_α ⟨ψ(α), e⟩²` vanishes.
* `eisLine_eq_iInf_113`: over `ℝ`, the equilibrium line is the intersection of the 9
  hyperplanes `ψ_g^⊥`; `span_eigBasis113`: **the Eisenstein vector and the 9 cusp
  eigenvectors span `ℝ^10`**.
* `orbOdd113_<o>`: under the mirror `σ = mirror113` the orbits with `w_113 = +1` are odd, so their
  hyperplanes contain every `σ`-invariant `e`; `mem_eisLine_iff_of_mirror_113`: for such `e` the
  equilibrium line is cut out by the orbits with `w_113 = −1` alone.
* `mem_eisLine_iff_L_113`: with Gross's Proposition 6.4 for `c_D` (`GrossPrime.GrossProp64`) and
  Gross's formula for every orbit newform as a named hypothesis (`Simplex.GrossFormulaReal`):
  **`e(D)` lies on the equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g`
  of level 113**.
* `mem_eisLine_iff_L_of_mirror_113`: for a mirror-invariant `e(D)`, **`e(D)` lies on the
  equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g` with `w_113 = −1`**
  (Gross's formula for these newforms as named hypotheses).
* `orbHyper113_<D>`: for every `D` of the corpus's lists, which hyperplanes contain `e(D)`
  (`⟨ψ_f, e⟩` for the rational newforms, the amplitudes `(⟨v_k, e⟩)_k` for the orbits):
  `D = -3`: `e = (2, 0, 0, 0, 0, 0, 0, 0, 0, 0)`; `⟨psi113_0, e⟩ = 2`, `y^2 - 3`: `(2, 0)` (off), `y^3 - y^2 - 4*y + 1`: `(4, 0, 0)` (off), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);
  `D = -19`: `e = (0, 0, 0, 0, 2, 0, 0, 0, 0, 0)`; `⟨psi113_0, e⟩ = 2`, `y^2 - 3`: `(-4, 2)` (off), `y^3 - y^2 - 4*y + 1`: `(0, 4, 0)` (off), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);
  `D = -23`: `e = (0, 0, 0, 0, 0, 0, 0, 2, 2, 2)`; `⟨psi113_0, e⟩ = -2`, `y^2 - 3`: `(4, 2)` (off), `y^3 - y^2 - 4*y + 1`: `(-16, -4, 4)` (off), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);
  `D = -43`: `e = (0, 2, 0, 0, 0, 0, 0, 0, 0, 0)`; `⟨psi113_0, e⟩ = -2`, `y^2 - 3`: `(2, 0)` (off), `y^3 - y^2 - 4*y + 1`: `(8, 4, -4)` (off), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);
  `D = -47`: `e = (0, 0, 2, 2, 2, 2, 2, 0, 0, 0)`; `⟨psi113_0, e⟩ = 2`, `y^2 - 3`: `(-8, -2)` (off), `y^3 - y^2 - 4*y + 1`: `(4, 0, 0)` (off), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);
  `D = -59`: `e = (0, 2, 0, 0, 0, 0, 0, 0, 2, 2)`; `⟨psi113_0, e⟩ = -6`, `y^2 - 3`: `(6, 0)` (off), `y^3 - y^2 - 4*y + 1`: `(-4, 4, 0)` (off), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);
  `D = -67`: `e = (0, 0, 0, 0, 0, 0, 0, 2, 0, 0)`; `⟨psi113_0, e⟩ = 2`, `y^2 - 3`: `(0, 2)` (off), `y^3 - y^2 - 4*y + 1`: `(-4, -4, 0)` (off), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);
  `D = -71`: `e = (0, 2, 2, 2, 0, 2, 2, 0, 2, 2)`; `⟨psi113_0, e⟩ = -6`, `y^2 - 3`: `(2, -4)` (off), `y^3 - y^2 - 4*y + 1`: `(0, 0, 0)` (on), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);
  `D = -79`: `e = (0, 0, 0, 0, 0, 2, 2, 2, 2, 2)`; `⟨psi113_0, e⟩ = 2`, `y^2 - 3`: `(4, -2)` (off), `y^3 - y^2 - 4*y + 1`: `(-20, -4, 4)` (off), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);
  `D = -103`: `e = (0, 2, 2, 2, 0, 2, 2, 0, 0, 0)`; `⟨psi113_0, e⟩ = -2`, `y^2 - 3`: `(-2, -4)` (off), `y^3 - y^2 - 4*y + 1`: `(12, 0, -4)` (off), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);
  `D = -107`: `e = (0, 0, 0, 0, 2, 2, 2, 0, 0, 0)`; `⟨psi113_0, e⟩ = 6`, `y^2 - 3`: `(-4, -2)` (off), `y^3 - y^2 - 4*y + 1`: `(-4, 4, 0)` (off), `y^3 - y^2 - 2*y + 1`: `(0, 0, 0)` (on);

Classical links (recalled): M. Eichler (1955); B. Gross, *Heights and the special values of
L-series* (1987), Prop. 11.2 and Cor. 11.6; G. Shimura (1977) for the Galois action on central
values. No novelty is claimed.

Generated by `scripts/numerics/convex_hulls/gen_orbit_levels.py` from the orbit eigenvectors of
`scripts/numerics/convex_hulls/hecke_orbits.py`.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.Corners.Simplex.Q113

open TauTrack.Corners.Trace TauTrack.Corners.Simplex TauTrack.GrossPrime
open TauTrack.GrossPrime.Q113
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q113
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Level113
open Matrix

/-! ### The Brandt matrices as integer rows -/

/-- `r_ij(2) = 2 w_j δ_ij`: **`B(1)` is the identity**. -/
theorem bQ113_one : thetaData113.bQ 1 = 1 :=
  bQ_one_of_rows thetaData113 fun i j ↦ by
    rw [show thetaData113.L = latAll113 from rfl, show thetaData113.w = w113 from rfl,
      rep_latAll113 i j (by norm_num)]
    revert i j
    decide

/-- The representation numbers `r_ij(4)` (`B(2)_ij = r_ij(4)/(2 w_j)`). -/
def rMat113_2 : Fin 10 → Fin 10 → ℤ := ![![0, 6, 0, 0, 0, 0, 0, 0, 0, 0], ![6, 0, 2, 2, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 2, 2, 0, 0, 0, 0], ![0, 2, 0, 0, 2, 0, 2, 0, 0, 0], ![0, 0, 2, 2, 0, 0, 0, 2, 0, 0], ![0, 0, 2, 0, 0, 0, 2, 0, 2, 0], ![0, 0, 0, 2, 0, 2, 0, 0, 0, 2], ![0, 0, 0, 0, 2, 0, 0, 0, 2, 2], ![0, 0, 0, 0, 0, 2, 0, 2, 0, 2], ![0, 0, 0, 0, 0, 0, 2, 2, 2, 0]]

theorem rMat113_2_spec (i j : Fin 10) : (r2 (thetaData113.L i j) 2 : ℤ) = rMat113_2 i j := by
  rw [show thetaData113.L = latAll113 from rfl, rep_latAll113 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(6)` (`B(3)_ij = r_ij(6)/(2 w_j)`). -/
def rMat113_3 : Fin 10 → Fin 10 → ℤ := ![![6, 0, 0, 0, 0, 0, 0, 6, 0, 0], ![0, 2, 0, 0, 2, 0, 0, 0, 2, 2], ![0, 0, 0, 4, 0, 0, 2, 0, 0, 2], ![0, 0, 4, 0, 0, 2, 0, 0, 2, 0], ![0, 2, 0, 0, 0, 2, 2, 2, 0, 0], ![0, 0, 0, 2, 2, 0, 4, 0, 0, 0], ![0, 0, 2, 0, 2, 4, 0, 0, 0, 0], ![6, 0, 0, 0, 2, 0, 0, 0, 2, 2], ![0, 2, 0, 2, 0, 0, 0, 2, 0, 2], ![0, 2, 2, 0, 0, 0, 0, 2, 2, 0]]

theorem rMat113_3_spec (i j : Fin 10) : (r2 (thetaData113.L i j) 3 : ℤ) = rMat113_3 i j := by
  rw [show thetaData113.L = latAll113 from rfl, rep_latAll113 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(10)` (`B(5)_ij = r_ij(10)/(2 w_j)`). -/
def rMat113_5 : Fin 10 → Fin 10 → ℤ := ![![0, 0, 0, 0, 0, 6, 6, 0, 0, 0], ![0, 0, 2, 2, 0, 2, 2, 0, 2, 2], ![0, 2, 0, 2, 2, 0, 0, 2, 4, 0], ![0, 2, 2, 0, 2, 0, 0, 2, 0, 4], ![0, 0, 2, 2, 4, 0, 0, 4, 0, 0], ![6, 2, 0, 0, 0, 2, 0, 2, 0, 4], ![6, 2, 0, 0, 0, 0, 2, 2, 4, 0], ![0, 0, 2, 2, 4, 2, 2, 0, 0, 0], ![0, 2, 4, 0, 0, 0, 4, 0, 0, 2], ![0, 2, 0, 4, 0, 4, 0, 0, 2, 0]]

theorem rMat113_5_spec (i j : Fin 10) : (r2 (thetaData113.L i j) 5 : ℤ) = rMat113_5 i j := by
  rw [show thetaData113.L = latAll113 from rfl, rep_latAll113 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(14)` (`B(7)_ij = r_ij(14)/(2 w_j)`). -/
def rMat113_7 : Fin 10 → Fin 10 → ℤ := ![![12, 0, 0, 0, 0, 0, 0, 0, 6, 6], ![0, 4, 0, 0, 0, 2, 2, 4, 2, 2], ![0, 0, 0, 6, 2, 2, 2, 2, 0, 2], ![0, 0, 6, 0, 2, 2, 2, 2, 2, 0], ![0, 0, 2, 2, 8, 0, 0, 0, 2, 2], ![0, 2, 2, 2, 0, 0, 8, 0, 2, 0], ![0, 2, 2, 2, 0, 8, 0, 0, 0, 2], ![0, 4, 2, 2, 0, 0, 0, 8, 0, 0], ![6, 2, 0, 2, 2, 2, 0, 0, 0, 6], ![6, 2, 2, 0, 2, 0, 2, 0, 6, 0]]

theorem rMat113_7_spec (i j : Fin 10) : (r2 (thetaData113.L i j) 7 : ℤ) = rMat113_7 i j := by
  rw [show thetaData113.L = latAll113 from rfl, rep_latAll113 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(22)` (`B(11)_ij = r_ij(22)/(2 w_j)`). -/
def rMat113_11 : Fin 10 → Fin 10 → ℤ := ![![0, 0, 6, 6, 0, 6, 6, 0, 0, 0], ![0, 4, 2, 2, 4, 4, 4, 0, 2, 2], ![6, 2, 4, 2, 2, 0, 2, 4, 0, 6], ![6, 2, 2, 4, 2, 2, 0, 4, 6, 0], ![0, 4, 2, 2, 4, 2, 2, 4, 2, 2], ![6, 4, 0, 2, 2, 0, 2, 4, 6, 2], ![6, 4, 2, 0, 2, 2, 0, 4, 2, 6], ![0, 0, 4, 4, 4, 4, 4, 0, 2, 2], ![0, 2, 0, 6, 2, 6, 2, 2, 4, 0], ![0, 2, 6, 0, 2, 2, 6, 2, 0, 4]]

theorem rMat113_11_spec (i j : Fin 10) : (r2 (thetaData113.L i j) 11 : ℤ) = rMat113_11 i j := by
  rw [show thetaData113.L = latAll113 from rfl, rep_latAll113 i j (by norm_num)]
  revert i j
  decide

/-! ### The orbit `y^2 - 3` (`w_113 = -1`, root number `+1`) -/

/-- **The Brandt eigenvector of the orbit** in the basis `1, y, …`: `ψ(y) = Σ_k y^k v_k`. -/
def orbV113_1 : Fin 2 → Fin 10 → ℤ := ![![1, 1, -1, -1, -2, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, -1, -1, 1, 0, 0]]

theorem orbV113_1_deg : ∀ k, ∑ j, orbV113_1 k j = 0 := by decide

/-- **The two newforms of the orbit**: the real roots `(0 ± √12)/2` of `y^2 - 3`. -/
noncomputable def orbRoots113_1 : Fin 2 → ℝ := quadRoots (0) 12

theorem orbRoots113_1_eq (m : Fin 2) : orbRoots113_1 m ^ 2 - 3 = 0 := by
  have h := quadRoots_eq_int (0) 12 (-3) (by norm_num) m
  simp only [orbRoots113_1]
  push_cast at h
  linear_combination h

theorem orbRoots113_1_injective : Function.Injective orbRoots113_1 := quadRoots_injective (0) (by norm_num)

theorem irrational_orbRoots113_1 (m : Fin 2) : Irrational (orbRoots113_1 m) :=
  irrational_quadRoots (0) (by norm_num) m

/-- `a_2 = 1` on the orbit. -/
def orbA113_1_2 : ℝ → ℝ := fun _ ↦ 1

/-- Multiplication by `a_2` in the basis `1, y, …` modulo `y^2 - 3`. -/
def orbM113_1_2 : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![0, 1]]

theorem orbM113_1_2_spec (x : ℝ) (hx : x ^ 2 - 3 = 0) (k : Fin 2) :
    orbA113_1_2 x * x ^ (k : ℕ) = ∑ t, (orbM113_1_2 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_1_2 orbM113_1_2
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx

theorem orbCoord113_1_2 : ∀ i t, ∑ j, rMat113_2 i j * orbV113_1 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_1_2 t k * orbV113_1 k i := by
  decide

/-- **`B(2) φ = a_2(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_1_2 (m : Fin 2) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 2 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_1 (orbRoots113_1 m) j) =
      orbA113_1_2 (orbRoots113_1 m) * (thetaData113.w i * psiAt orbV113_1 (orbRoots113_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 2 rMat113_2 rMat113_2_spec _ _
    (rows_of_coords rMat113_2 w113 orbV113_1 orbM113_1_2 _ _
      (orbM113_1_2_spec _ (orbRoots113_1_eq m)) orbCoord113_1_2) i

/-- `a_3 = y + 1` on the orbit. -/
def orbA113_1_3 : ℝ → ℝ := fun x ↦ x + 1

/-- Multiplication by `a_3` in the basis `1, y, …` modulo `y^2 - 3`. -/
def orbM113_1_3 : Fin 2 → Fin 2 → ℤ := ![![1, 3], ![1, 1]]

theorem orbM113_1_3_spec (x : ℝ) (hx : x ^ 2 - 3 = 0) (k : Fin 2) :
    orbA113_1_3 x * x ^ (k : ℕ) = ∑ t, (orbM113_1_3 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_1_3 orbM113_1_3
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx

theorem orbCoord113_1_3 : ∀ i t, ∑ j, rMat113_3 i j * orbV113_1 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_1_3 t k * orbV113_1 k i := by
  decide

/-- **`B(3) φ = a_3(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_1_3 (m : Fin 2) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 3 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_1 (orbRoots113_1 m) j) =
      orbA113_1_3 (orbRoots113_1 m) * (thetaData113.w i * psiAt orbV113_1 (orbRoots113_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 3 rMat113_3 rMat113_3_spec _ _
    (rows_of_coords rMat113_3 w113 orbV113_1 orbM113_1_3 _ _
      (orbM113_1_3_spec _ (orbRoots113_1_eq m)) orbCoord113_1_3) i

/-- `a_5 = -2 * y` on the orbit. -/
def orbA113_1_5 : ℝ → ℝ := fun x ↦ -2 * x

/-- Multiplication by `a_5` in the basis `1, y, …` modulo `y^2 - 3`. -/
def orbM113_1_5 : Fin 2 → Fin 2 → ℤ := ![![0, -6], ![-2, 0]]

theorem orbM113_1_5_spec (x : ℝ) (hx : x ^ 2 - 3 = 0) (k : Fin 2) :
    orbA113_1_5 x * x ^ (k : ℕ) = ∑ t, (orbM113_1_5 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_1_5 orbM113_1_5
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-2) * hx

theorem orbCoord113_1_5 : ∀ i t, ∑ j, rMat113_5 i j * orbV113_1 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_1_5 t k * orbV113_1 k i := by
  decide

/-- **`B(5) φ = a_5(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_1_5 (m : Fin 2) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 5 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_1 (orbRoots113_1 m) j) =
      orbA113_1_5 (orbRoots113_1 m) * (thetaData113.w i * psiAt orbV113_1 (orbRoots113_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 5 rMat113_5 rMat113_5_spec _ _
    (rows_of_coords rMat113_5 w113 orbV113_1 orbM113_1_5 _ _
      (orbM113_1_5_spec _ (orbRoots113_1_eq m)) orbCoord113_1_5) i

/-- `a_7 = 4` on the orbit. -/
def orbA113_1_7 : ℝ → ℝ := fun _ ↦ 4

/-- Multiplication by `a_7` in the basis `1, y, …` modulo `y^2 - 3`. -/
def orbM113_1_7 : Fin 2 → Fin 2 → ℤ := ![![4, 0], ![0, 4]]

theorem orbM113_1_7_spec (x : ℝ) (hx : x ^ 2 - 3 = 0) (k : Fin 2) :
    orbA113_1_7 x * x ^ (k : ℕ) = ∑ t, (orbM113_1_7 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_1_7 orbM113_1_7
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx

theorem orbCoord113_1_7 : ∀ i t, ∑ j, rMat113_7 i j * orbV113_1 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_1_7 t k * orbV113_1 k i := by
  decide

/-- **`B(7) φ = a_7(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_1_7 (m : Fin 2) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 7 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_1 (orbRoots113_1 m) j) =
      orbA113_1_7 (orbRoots113_1 m) * (thetaData113.w i * psiAt orbV113_1 (orbRoots113_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 7 rMat113_7 rMat113_7_spec _ _
    (rows_of_coords rMat113_7 w113 orbV113_1 orbM113_1_7 _ _
      (orbM113_1_7_spec _ (orbRoots113_1_eq m)) orbCoord113_1_7) i

/-- `a_11 = -2 * y - 2` on the orbit. -/
def orbA113_1_11 : ℝ → ℝ := fun x ↦ -2 * x - 2

/-- Multiplication by `a_11` in the basis `1, y, …` modulo `y^2 - 3`. -/
def orbM113_1_11 : Fin 2 → Fin 2 → ℤ := ![![-2, -6], ![-2, -2]]

theorem orbM113_1_11_spec (x : ℝ) (hx : x ^ 2 - 3 = 0) (k : Fin 2) :
    orbA113_1_11 x * x ^ (k : ℕ) = ∑ t, (orbM113_1_11 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_1_11 orbM113_1_11
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-2) * hx

theorem orbCoord113_1_11 : ∀ i t, ∑ j, rMat113_11 i j * orbV113_1 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_1_11 t k * orbV113_1 k i := by
  decide

/-- **`B(11) φ = a_11(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_1_11 (m : Fin 2) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 11 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_1 (orbRoots113_1 m) j) =
      orbA113_1_11 (orbRoots113_1 m) * (thetaData113.w i * psiAt orbV113_1 (orbRoots113_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 11 rMat113_11 rMat113_11_spec _ _
    (rows_of_coords rMat113_11 w113 orbV113_1 orbM113_1_11 _ _
      (orbM113_1_11_spec _ (orbRoots113_1_eq m)) orbCoord113_1_11) i

theorem orbV113_1_a0 (x : ℝ) : psiAt orbV113_1 x 0 = 1 := by
  unfold orbV113_1
  orbit_expand
  ring

theorem orbV113_1_a0_ne (x : ℝ) : psiAt orbV113_1 x 0 ≠ 0 := by
  rw [orbV113_1_a0]
  norm_num

theorem orbPsi113_1_ne_zero (m : Fin 2) : psiAt orbV113_1 (orbRoots113_1 m) ≠ 0 :=
  psiAt_ne_zero _ _ (orbV113_1_a0_ne _)

/-- **The newforms of the orbit**: the normalised theta series of `ψ(α)` at each root. -/
noncomputable def orbForm113_1 (m : Fin 2) : CuspForm ((Gamma0 113).map (mapGL ℝ)) 2 :=
  orbitForm thetaData113 (by norm_num) orbV113_1 orbV113_1_deg 0 (orbRoots113_1 m)

theorem orbForm113_1_ne_zero (m : Fin 2) : orbForm113_1 m ≠ 0 :=
  orbitForm_ne_zero thetaData113 _ orbV113_1 orbV113_1_deg 0 bQ113_one _ (orbV113_1_a0_ne _)

theorem coeff_one_orbForm113_1 (m : Fin 2) : (qExpansion 1 (orbForm113_1 m)).coeff 1 = 1 :=
  coeff_one_orbitForm thetaData113 _ orbV113_1 orbV113_1_deg 0 bQ113_one _ (orbV113_1_a0_ne _)

/-- The coefficient `a_2` of the orbit newform at `α` is `a_2(α)`. -/
theorem coeff_2_orbForm113_1 (m : Fin 2) :
    (qExpansion 1 (orbForm113_1 m)).coeff 2 = (orbA113_1_2 (orbRoots113_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_1 orbV113_1_deg 0 2 _ _ (orbV113_1_a0_ne _)
    (orbEigen113_1_2 m 0)

/-- The coefficient `a_3` of the orbit newform at `α` is `a_3(α)`. -/
theorem coeff_3_orbForm113_1 (m : Fin 2) :
    (qExpansion 1 (orbForm113_1 m)).coeff 3 = (orbA113_1_3 (orbRoots113_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_1 orbV113_1_deg 0 3 _ _ (orbV113_1_a0_ne _)
    (orbEigen113_1_3 m 0)

/-- The coefficient `a_5` of the orbit newform at `α` is `a_5(α)`. -/
theorem coeff_5_orbForm113_1 (m : Fin 2) :
    (qExpansion 1 (orbForm113_1 m)).coeff 5 = (orbA113_1_5 (orbRoots113_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_1 orbV113_1_deg 0 5 _ _ (orbV113_1_a0_ne _)
    (orbEigen113_1_5 m 0)

/-- The coefficient `a_7` of the orbit newform at `α` is `a_7(α)`. -/
theorem coeff_7_orbForm113_1 (m : Fin 2) :
    (qExpansion 1 (orbForm113_1 m)).coeff 7 = (orbA113_1_7 (orbRoots113_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_1 orbV113_1_deg 0 7 _ _ (orbV113_1_a0_ne _)
    (orbEigen113_1_7 m 0)

/-- The coefficient `a_11` of the orbit newform at `α` is `a_11(α)`. -/
theorem coeff_11_orbForm113_1 (m : Fin 2) :
    (qExpansion 1 (orbForm113_1 m)).coeff 11 = (orbA113_1_11 (orbRoots113_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_1 orbV113_1_deg 0 11 _ _ (orbV113_1_a0_ne _)
    (orbEigen113_1_11 m 0)

/-- **The trace form of the orbit**: `Σ_α ⟨ψ(α), e⟩² = 0` iff every conjugate amplitude vanishes. -/
theorem orbTrace113_1 (e : Fin 10 → ℕ) :
    ∑ m, (psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ))) ^ 2 = 0 ↔
      ∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  rw [sum_sq_psiAt_natCast_eq_zero_iff _ orbRoots113_1_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots113_1_injective]

/-- **Galois conjugation**: one newform of the orbit has `e` on its hyperplane iff both do. -/
theorem orbOne113_1 (e : Fin 10 → ℕ) (m₀ : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m₀) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 ↔
      ∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  rw [psiAt_natCast_eq_zero_iff_of_irrational _ (irrational_orbRoots113_1 m₀),
    forall_psiAt_natCast_eq_zero_iff _ orbRoots113_1_injective]

/-! ### The orbit `y^3 - y^2 - 4*y + 1` (`w_113 = -1`, root number `+1`) -/

/-- **The Brandt eigenvector of the orbit** in the basis `1, y, …`: `ψ(y) = Σ_k y^k v_k`. -/
def orbV113_2 : Fin 3 → Fin 10 → ℤ := ![![2, 4, 2, 2, 0, -1, -1, -2, -3, -3], ![0, 2, -1, -1, 2, 0, 0, -2, 0, 0], ![0, -2, 0, 0, 0, 0, 0, 0, 1, 1]]

theorem orbV113_2_deg : ∀ k, ∑ j, orbV113_2 k j = 0 := by decide

/-- The Hecke polynomial `y^3 - y^2 - 4*y + 1` of the orbit. -/
noncomputable def orbPoly113_2 : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - 4 * x + 1

theorem orbPoly113_2_cont : Continuous orbPoly113_2 := by
  unfold orbPoly113_2
  fun_prop

/-- **The 3 newforms of the orbit**: the real roots of `y^3 - y^2 - 4*y + 1`, isolated by sign changes in `(-2, -1)`, `(0, 1)`, `(2, 3)`. -/
noncomputable def orbRoots113_2 : Fin 3 → ℝ :=
  ![isolatedRoot (a := (-2 : ℝ)) (b := (-1 : ℝ)) orbPoly113_2_cont (by norm_num)
      (by norm_num [orbPoly113_2]),
    isolatedRoot (a := (0 : ℝ)) (b := (1 : ℝ)) orbPoly113_2_cont (by norm_num)
      (by norm_num [orbPoly113_2]),
    isolatedRoot (a := (2 : ℝ)) (b := (3 : ℝ)) orbPoly113_2_cont (by norm_num)
      (by norm_num [orbPoly113_2])]

theorem orbRoots113_2_eq (m : Fin 3) : orbRoots113_2 m ^ 3 - orbRoots113_2 m ^ 2 - 4 * orbRoots113_2 m + 1 = 0 := by
  fin_cases m
  · exact isolatedRoot_eq (a := (-2 : ℝ)) (b := (-1 : ℝ)) orbPoly113_2_cont (by norm_num)
      (by norm_num [orbPoly113_2])
  · exact isolatedRoot_eq (a := (0 : ℝ)) (b := (1 : ℝ)) orbPoly113_2_cont (by norm_num)
      (by norm_num [orbPoly113_2])
  · exact isolatedRoot_eq (a := (2 : ℝ)) (b := (3 : ℝ)) orbPoly113_2_cont (by norm_num)
      (by norm_num [orbPoly113_2])

theorem orbRoots113_2_mem (m : Fin 3) : orbRoots113_2 m ∈ Set.Ioo (![(-2 : ℝ), (0 : ℝ), (2 : ℝ)] m) (![(-1 : ℝ), (1 : ℝ), (3 : ℝ)] m) := by
  fin_cases m
  · exact isolatedRoot_mem (a := (-2 : ℝ)) (b := (-1 : ℝ)) orbPoly113_2_cont (by norm_num)
      (by norm_num [orbPoly113_2])
  · exact isolatedRoot_mem (a := (0 : ℝ)) (b := (1 : ℝ)) orbPoly113_2_cont (by norm_num)
      (by norm_num [orbPoly113_2])
  · exact isolatedRoot_mem (a := (2 : ℝ)) (b := (3 : ℝ)) orbPoly113_2_cont (by norm_num)
      (by norm_num [orbPoly113_2])

theorem orbRoots113_2_injective : Function.Injective orbRoots113_2 :=
  injective_of_isolating orbRoots113_2 _ _ orbRoots113_2_mem (by intro m; fin_cases m <;> norm_num)

/-- `a_2 = -y ^ 2 + y + 2` on the orbit. -/
def orbA113_2_2 : ℝ → ℝ := fun x ↦ -x ^ 2 + x + 2

/-- Multiplication by `a_2` in the basis `1, y, …` modulo `y^3 - y^2 - 4*y + 1`. -/
def orbM113_2_2 : Fin 3 → Fin 3 → ℤ := ![![2, 1, 0], ![1, -2, 1], ![-1, 0, -2]]

theorem orbM113_2_2_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 4 * x + 1 = 0) (k : Fin 3) :
    orbA113_2_2 x * x ^ (k : ℕ) = ∑ t, (orbM113_2_2 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_2_2 orbM113_2_2
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx
  · orbit_expand
    linear_combination (-x) * hx

theorem orbCoord113_2_2 : ∀ i t, ∑ j, rMat113_2 i j * orbV113_2 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_2_2 t k * orbV113_2 k i := by
  decide

/-- **`B(2) φ = a_2(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_2_2 (m : Fin 3) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 2 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_2 (orbRoots113_2 m) j) =
      orbA113_2_2 (orbRoots113_2 m) * (thetaData113.w i * psiAt orbV113_2 (orbRoots113_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 2 rMat113_2 rMat113_2_spec _ _
    (rows_of_coords rMat113_2 w113 orbV113_2 orbM113_2_2 _ _
      (orbM113_2_2_spec _ (orbRoots113_2_eq m)) orbCoord113_2_2) i

/-- `a_3 = -y` on the orbit. -/
def orbA113_2_3 : ℝ → ℝ := fun x ↦ -x

/-- Multiplication by `a_3` in the basis `1, y, …` modulo `y^3 - y^2 - 4*y + 1`. -/
def orbM113_2_3 : Fin 3 → Fin 3 → ℤ := ![![0, 0, 1], ![-1, 0, -4], ![0, -1, -1]]

theorem orbM113_2_3_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 4 * x + 1 = 0) (k : Fin 3) :
    orbA113_2_3 x * x ^ (k : ℕ) = ∑ t, (orbM113_2_3 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_2_3 orbM113_2_3
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx

theorem orbCoord113_2_3 : ∀ i t, ∑ j, rMat113_3 i j * orbV113_2 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_2_3 t k * orbV113_2 k i := by
  decide

/-- **`B(3) φ = a_3(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_2_3 (m : Fin 3) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 3 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_2 (orbRoots113_2 m) j) =
      orbA113_2_3 (orbRoots113_2 m) * (thetaData113.w i * psiAt orbV113_2 (orbRoots113_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 3 rMat113_3 rMat113_3_spec _ _
    (rows_of_coords rMat113_3 w113 orbV113_2 orbM113_2_3 _ _
      (orbM113_2_3_spec _ (orbRoots113_2_eq m)) orbCoord113_2_3) i

/-- `a_5 = -1` on the orbit. -/
def orbA113_2_5 : ℝ → ℝ := fun _ ↦ -1

/-- Multiplication by `a_5` in the basis `1, y, …` modulo `y^3 - y^2 - 4*y + 1`. -/
def orbM113_2_5 : Fin 3 → Fin 3 → ℤ := ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]

theorem orbM113_2_5_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 4 * x + 1 = 0) (k : Fin 3) :
    orbA113_2_5 x * x ^ (k : ℕ) = ∑ t, (orbM113_2_5 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_2_5 orbM113_2_5
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx

theorem orbCoord113_2_5 : ∀ i t, ∑ j, rMat113_5 i j * orbV113_2 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_2_5 t k * orbV113_2 k i := by
  decide

/-- **`B(5) φ = a_5(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_2_5 (m : Fin 3) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 5 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_2 (orbRoots113_2 m) j) =
      orbA113_2_5 (orbRoots113_2 m) * (thetaData113.w i * psiAt orbV113_2 (orbRoots113_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 5 rMat113_5 rMat113_5_spec _ _
    (rows_of_coords rMat113_5 w113 orbV113_2 orbM113_2_5 _ _
      (orbM113_2_5_spec _ (orbRoots113_2_eq m)) orbCoord113_2_5) i

/-- `a_7 = y ^ 2 - 1` on the orbit. -/
def orbA113_2_7 : ℝ → ℝ := fun x ↦ x ^ 2 - 1

/-- Multiplication by `a_7` in the basis `1, y, …` modulo `y^3 - y^2 - 4*y + 1`. -/
def orbM113_2_7 : Fin 3 → Fin 3 → ℤ := ![![-1, -1, -1], ![0, 3, 3], ![1, 1, 4]]

theorem orbM113_2_7_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 4 * x + 1 = 0) (k : Fin 3) :
    orbA113_2_7 x * x ^ (k : ℕ) = ∑ t, (orbM113_2_7 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_2_7 orbM113_2_7
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx
  · orbit_expand
    linear_combination (x + 1) * hx

theorem orbCoord113_2_7 : ∀ i t, ∑ j, rMat113_7 i j * orbV113_2 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_2_7 t k * orbV113_2 k i := by
  decide

/-- **`B(7) φ = a_7(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_2_7 (m : Fin 3) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 7 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_2 (orbRoots113_2 m) j) =
      orbA113_2_7 (orbRoots113_2 m) * (thetaData113.w i * psiAt orbV113_2 (orbRoots113_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 7 rMat113_7 rMat113_7_spec _ _
    (rows_of_coords rMat113_7 w113 orbV113_2 orbM113_2_7 _ _
      (orbM113_2_7_spec _ (orbRoots113_2_eq m)) orbCoord113_2_7) i

/-- `a_11 = -y + 1` on the orbit. -/
def orbA113_2_11 : ℝ → ℝ := fun x ↦ -x + 1

/-- Multiplication by `a_11` in the basis `1, y, …` modulo `y^3 - y^2 - 4*y + 1`. -/
def orbM113_2_11 : Fin 3 → Fin 3 → ℤ := ![![1, 0, 1], ![-1, 1, -4], ![0, -1, 0]]

theorem orbM113_2_11_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 4 * x + 1 = 0) (k : Fin 3) :
    orbA113_2_11 x * x ^ (k : ℕ) = ∑ t, (orbM113_2_11 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_2_11 orbM113_2_11
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx

theorem orbCoord113_2_11 : ∀ i t, ∑ j, rMat113_11 i j * orbV113_2 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_2_11 t k * orbV113_2 k i := by
  decide

/-- **`B(11) φ = a_11(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_2_11 (m : Fin 3) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 11 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_2 (orbRoots113_2 m) j) =
      orbA113_2_11 (orbRoots113_2 m) * (thetaData113.w i * psiAt orbV113_2 (orbRoots113_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 11 rMat113_11 rMat113_11_spec _ _
    (rows_of_coords rMat113_11 w113 orbV113_2 orbM113_2_11 _ _
      (orbM113_2_11_spec _ (orbRoots113_2_eq m)) orbCoord113_2_11) i

theorem orbV113_2_a0 (x : ℝ) : psiAt orbV113_2 x 0 = 2 := by
  unfold orbV113_2
  orbit_expand
  ring

theorem orbV113_2_a0_ne (x : ℝ) : psiAt orbV113_2 x 0 ≠ 0 := by
  rw [orbV113_2_a0]
  norm_num

theorem orbPsi113_2_ne_zero (m : Fin 3) : psiAt orbV113_2 (orbRoots113_2 m) ≠ 0 :=
  psiAt_ne_zero _ _ (orbV113_2_a0_ne _)

/-- **The newforms of the orbit**: the normalised theta series of `ψ(α)` at each root. -/
noncomputable def orbForm113_2 (m : Fin 3) : CuspForm ((Gamma0 113).map (mapGL ℝ)) 2 :=
  orbitForm thetaData113 (by norm_num) orbV113_2 orbV113_2_deg 0 (orbRoots113_2 m)

theorem orbForm113_2_ne_zero (m : Fin 3) : orbForm113_2 m ≠ 0 :=
  orbitForm_ne_zero thetaData113 _ orbV113_2 orbV113_2_deg 0 bQ113_one _ (orbV113_2_a0_ne _)

theorem coeff_one_orbForm113_2 (m : Fin 3) : (qExpansion 1 (orbForm113_2 m)).coeff 1 = 1 :=
  coeff_one_orbitForm thetaData113 _ orbV113_2 orbV113_2_deg 0 bQ113_one _ (orbV113_2_a0_ne _)

/-- The coefficient `a_2` of the orbit newform at `α` is `a_2(α)`. -/
theorem coeff_2_orbForm113_2 (m : Fin 3) :
    (qExpansion 1 (orbForm113_2 m)).coeff 2 = (orbA113_2_2 (orbRoots113_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_2 orbV113_2_deg 0 2 _ _ (orbV113_2_a0_ne _)
    (orbEigen113_2_2 m 0)

/-- The coefficient `a_3` of the orbit newform at `α` is `a_3(α)`. -/
theorem coeff_3_orbForm113_2 (m : Fin 3) :
    (qExpansion 1 (orbForm113_2 m)).coeff 3 = (orbA113_2_3 (orbRoots113_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_2 orbV113_2_deg 0 3 _ _ (orbV113_2_a0_ne _)
    (orbEigen113_2_3 m 0)

/-- The coefficient `a_5` of the orbit newform at `α` is `a_5(α)`. -/
theorem coeff_5_orbForm113_2 (m : Fin 3) :
    (qExpansion 1 (orbForm113_2 m)).coeff 5 = (orbA113_2_5 (orbRoots113_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_2 orbV113_2_deg 0 5 _ _ (orbV113_2_a0_ne _)
    (orbEigen113_2_5 m 0)

/-- The coefficient `a_7` of the orbit newform at `α` is `a_7(α)`. -/
theorem coeff_7_orbForm113_2 (m : Fin 3) :
    (qExpansion 1 (orbForm113_2 m)).coeff 7 = (orbA113_2_7 (orbRoots113_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_2 orbV113_2_deg 0 7 _ _ (orbV113_2_a0_ne _)
    (orbEigen113_2_7 m 0)

/-- The coefficient `a_11` of the orbit newform at `α` is `a_11(α)`. -/
theorem coeff_11_orbForm113_2 (m : Fin 3) :
    (qExpansion 1 (orbForm113_2 m)).coeff 11 = (orbA113_2_11 (orbRoots113_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_2 orbV113_2_deg 0 11 _ _ (orbV113_2_a0_ne _)
    (orbEigen113_2_11 m 0)

/-- **The trace form of the orbit**: `Σ_α ⟨ψ(α), e⟩² = 0` iff every conjugate amplitude vanishes. -/
theorem orbTrace113_2 (e : Fin 10 → ℕ) :
    ∑ m, (psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ))) ^ 2 = 0 ↔
      ∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  rw [sum_sq_psiAt_natCast_eq_zero_iff _ orbRoots113_2_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots113_2_injective]

/-! ### The orbit `y^3 - y^2 - 2*y + 1` (`w_113 = +1`, root number `-1`) -/

/-- **The Brandt eigenvector of the orbit** in the basis `1, y, …`: `ψ(y) = Σ_k y^k v_k`. -/
def orbV113_3 : Fin 3 → Fin 10 → ℤ := ![![0, 0, 1, -1, 0, 1, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1], ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0]]

theorem orbV113_3_deg : ∀ k, ∑ j, orbV113_3 k j = 0 := by decide

/-- The Hecke polynomial `y^3 - y^2 - 2*y + 1` of the orbit. -/
noncomputable def orbPoly113_3 : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - 2 * x + 1

theorem orbPoly113_3_cont : Continuous orbPoly113_3 := by
  unfold orbPoly113_3
  fun_prop

/-- **The 3 newforms of the orbit**: the real roots of `y^3 - y^2 - 2*y + 1`, isolated by sign changes in `(-2, -1)`, `(0, 1)`, `(1, 2)`. -/
noncomputable def orbRoots113_3 : Fin 3 → ℝ :=
  ![isolatedRoot (a := (-2 : ℝ)) (b := (-1 : ℝ)) orbPoly113_3_cont (by norm_num)
      (by norm_num [orbPoly113_3]),
    isolatedRoot (a := (0 : ℝ)) (b := (1 : ℝ)) orbPoly113_3_cont (by norm_num)
      (by norm_num [orbPoly113_3]),
    isolatedRoot (a := (1 : ℝ)) (b := (2 : ℝ)) orbPoly113_3_cont (by norm_num)
      (by norm_num [orbPoly113_3])]

theorem orbRoots113_3_eq (m : Fin 3) : orbRoots113_3 m ^ 3 - orbRoots113_3 m ^ 2 - 2 * orbRoots113_3 m + 1 = 0 := by
  fin_cases m
  · exact isolatedRoot_eq (a := (-2 : ℝ)) (b := (-1 : ℝ)) orbPoly113_3_cont (by norm_num)
      (by norm_num [orbPoly113_3])
  · exact isolatedRoot_eq (a := (0 : ℝ)) (b := (1 : ℝ)) orbPoly113_3_cont (by norm_num)
      (by norm_num [orbPoly113_3])
  · exact isolatedRoot_eq (a := (1 : ℝ)) (b := (2 : ℝ)) orbPoly113_3_cont (by norm_num)
      (by norm_num [orbPoly113_3])

theorem orbRoots113_3_mem (m : Fin 3) : orbRoots113_3 m ∈ Set.Ioo (![(-2 : ℝ), (0 : ℝ), (1 : ℝ)] m) (![(-1 : ℝ), (1 : ℝ), (2 : ℝ)] m) := by
  fin_cases m
  · exact isolatedRoot_mem (a := (-2 : ℝ)) (b := (-1 : ℝ)) orbPoly113_3_cont (by norm_num)
      (by norm_num [orbPoly113_3])
  · exact isolatedRoot_mem (a := (0 : ℝ)) (b := (1 : ℝ)) orbPoly113_3_cont (by norm_num)
      (by norm_num [orbPoly113_3])
  · exact isolatedRoot_mem (a := (1 : ℝ)) (b := (2 : ℝ)) orbPoly113_3_cont (by norm_num)
      (by norm_num [orbPoly113_3])

theorem orbRoots113_3_injective : Function.Injective orbRoots113_3 :=
  injective_of_isolating orbRoots113_3 _ _ orbRoots113_3_mem (by intro m; fin_cases m <;> norm_num)

/-- `a_2 = -y ^ 2 + 1` on the orbit. -/
def orbA113_3_2 : ℝ → ℝ := fun x ↦ -x ^ 2 + 1

/-- Multiplication by `a_2` in the basis `1, y, …` modulo `y^3 - y^2 - 2*y + 1`. -/
def orbM113_3_2 : Fin 3 → Fin 3 → ℤ := ![![1, 1, 1], ![0, -1, -1], ![-1, -1, -2]]

theorem orbM113_3_2_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 2 * x + 1 = 0) (k : Fin 3) :
    orbA113_3_2 x * x ^ (k : ℕ) = ∑ t, (orbM113_3_2 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_3_2 orbM113_3_2
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx
  · orbit_expand
    linear_combination (-x - 1) * hx

theorem orbCoord113_3_2 : ∀ i t, ∑ j, rMat113_2 i j * orbV113_3 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_3_2 t k * orbV113_3 k i := by
  decide

/-- **`B(2) φ = a_2(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_3_2 (m : Fin 3) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 2 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_3 (orbRoots113_3 m) j) =
      orbA113_3_2 (orbRoots113_3 m) * (thetaData113.w i * psiAt orbV113_3 (orbRoots113_3 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 2 rMat113_2 rMat113_2_spec _ _
    (rows_of_coords rMat113_2 w113 orbV113_3 orbM113_3_2 _ _
      (orbM113_3_2_spec _ (orbRoots113_3_eq m)) orbCoord113_3_2) i

/-- `a_3 = y ^ 2 - y - 3` on the orbit. -/
def orbA113_3_3 : ℝ → ℝ := fun x ↦ x ^ 2 - x - 3

/-- Multiplication by `a_3` in the basis `1, y, …` modulo `y^3 - y^2 - 2*y + 1`. -/
def orbM113_3_3 : Fin 3 → Fin 3 → ℤ := ![![-3, -1, 0], ![-1, -1, -1], ![1, 0, -1]]

theorem orbM113_3_3_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 2 * x + 1 = 0) (k : Fin 3) :
    orbA113_3_3 x * x ^ (k : ℕ) = ∑ t, (orbM113_3_3 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_3_3 orbM113_3_3
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx
  · orbit_expand
    linear_combination (x) * hx

theorem orbCoord113_3_3 : ∀ i t, ∑ j, rMat113_3 i j * orbV113_3 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_3_3 t k * orbV113_3 k i := by
  decide

/-- **`B(3) φ = a_3(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_3_3 (m : Fin 3) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 3 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_3 (orbRoots113_3 m) j) =
      orbA113_3_3 (orbRoots113_3 m) * (thetaData113.w i * psiAt orbV113_3 (orbRoots113_3 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 3 rMat113_3 rMat113_3_spec _ _
    (rows_of_coords rMat113_3 w113 orbV113_3 orbM113_3_3 _ _
      (orbM113_3_3_spec _ (orbRoots113_3_eq m)) orbCoord113_3_3) i

/-- `a_5 = 2 * y - 1` on the orbit. -/
def orbA113_3_5 : ℝ → ℝ := fun x ↦ 2 * x - 1

/-- Multiplication by `a_5` in the basis `1, y, …` modulo `y^3 - y^2 - 2*y + 1`. -/
def orbM113_3_5 : Fin 3 → Fin 3 → ℤ := ![![-1, 0, -2], ![2, -1, 4], ![0, 2, 1]]

theorem orbM113_3_5_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 2 * x + 1 = 0) (k : Fin 3) :
    orbA113_3_5 x * x ^ (k : ℕ) = ∑ t, (orbM113_3_5 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_3_5 orbM113_3_5
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (2) * hx

theorem orbCoord113_3_5 : ∀ i t, ∑ j, rMat113_5 i j * orbV113_3 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_3_5 t k * orbV113_3 k i := by
  decide

/-- **`B(5) φ = a_5(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_3_5 (m : Fin 3) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 5 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_3 (orbRoots113_3 m) j) =
      orbA113_3_5 (orbRoots113_3 m) * (thetaData113.w i * psiAt orbV113_3 (orbRoots113_3 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 5 rMat113_5 rMat113_5_spec _ _
    (rows_of_coords rMat113_5 w113 orbV113_3 orbM113_3_5 _ _
      (orbM113_3_5_spec _ (orbRoots113_3_eq m)) orbCoord113_3_5) i

/-- `a_7 = -y - 3` on the orbit. -/
def orbA113_3_7 : ℝ → ℝ := fun x ↦ -x - 3

/-- Multiplication by `a_7` in the basis `1, y, …` modulo `y^3 - y^2 - 2*y + 1`. -/
def orbM113_3_7 : Fin 3 → Fin 3 → ℤ := ![![-3, 0, 1], ![-1, -3, -2], ![0, -1, -4]]

theorem orbM113_3_7_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 2 * x + 1 = 0) (k : Fin 3) :
    orbA113_3_7 x * x ^ (k : ℕ) = ∑ t, (orbM113_3_7 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_3_7 orbM113_3_7
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx

theorem orbCoord113_3_7 : ∀ i t, ∑ j, rMat113_7 i j * orbV113_3 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_3_7 t k * orbV113_3 k i := by
  decide

/-- **`B(7) φ = a_7(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_3_7 (m : Fin 3) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 7 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_3 (orbRoots113_3 m) j) =
      orbA113_3_7 (orbRoots113_3 m) * (thetaData113.w i * psiAt orbV113_3 (orbRoots113_3 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 7 rMat113_7 rMat113_7_spec _ _
    (rows_of_coords rMat113_7 w113 orbV113_3 orbM113_3_7 _ _
      (orbM113_3_7_spec _ (orbRoots113_3_eq m)) orbCoord113_3_7) i

/-- `a_11 = y ^ 2 - 3 * y` on the orbit. -/
def orbA113_3_11 : ℝ → ℝ := fun x ↦ x ^ 2 - 3 * x

/-- Multiplication by `a_11` in the basis `1, y, …` modulo `y^3 - y^2 - 2*y + 1`. -/
def orbM113_3_11 : Fin 3 → Fin 3 → ℤ := ![![0, -1, 2], ![-3, 2, -5], ![1, -2, 0]]

theorem orbM113_3_11_spec (x : ℝ) (hx : x ^ 3 - x ^ 2 - 2 * x + 1 = 0) (k : Fin 3) :
    orbA113_3_11 x * x ^ (k : ℕ) = ∑ t, (orbM113_3_11 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA113_3_11 orbM113_3_11
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx
  · orbit_expand
    linear_combination (x - 2) * hx

theorem orbCoord113_3_11 : ∀ i t, ∑ j, rMat113_11 i j * orbV113_3 t j =
    2 * (w113 i : ℤ) * ∑ k, orbM113_3_11 t k * orbV113_3 k i := by
  decide

/-- **`B(11) φ = a_11(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen113_3_11 (m : Fin 3) (i : Fin 10) :
    ∑ j, ((thetaData113.bQ 11 i j : ℚ) : ℝ) * (thetaData113.w j * psiAt orbV113_3 (orbRoots113_3 m) j) =
      orbA113_3_11 (orbRoots113_3 m) * (thetaData113.w i * psiAt orbV113_3 (orbRoots113_3 m) i) :=
  bQ_mulVec_eq_of_rows thetaData113 11 rMat113_11 rMat113_11_spec _ _
    (rows_of_coords rMat113_11 w113 orbV113_3 orbM113_3_11 _ _
      (orbM113_3_11_spec _ (orbRoots113_3_eq m)) orbCoord113_3_11) i

theorem orbV113_3_a0 (x : ℝ) : psiAt orbV113_3 x 2 = 1 := by
  unfold orbV113_3
  orbit_expand
  ring

theorem orbV113_3_a0_ne (x : ℝ) : psiAt orbV113_3 x 2 ≠ 0 := by
  rw [orbV113_3_a0]
  norm_num

theorem orbPsi113_3_ne_zero (m : Fin 3) : psiAt orbV113_3 (orbRoots113_3 m) ≠ 0 :=
  psiAt_ne_zero _ _ (orbV113_3_a0_ne _)

/-- **The newforms of the orbit**: the normalised theta series of `ψ(α)` at each root. -/
noncomputable def orbForm113_3 (m : Fin 3) : CuspForm ((Gamma0 113).map (mapGL ℝ)) 2 :=
  orbitForm thetaData113 (by norm_num) orbV113_3 orbV113_3_deg 2 (orbRoots113_3 m)

theorem orbForm113_3_ne_zero (m : Fin 3) : orbForm113_3 m ≠ 0 :=
  orbitForm_ne_zero thetaData113 _ orbV113_3 orbV113_3_deg 2 bQ113_one _ (orbV113_3_a0_ne _)

theorem coeff_one_orbForm113_3 (m : Fin 3) : (qExpansion 1 (orbForm113_3 m)).coeff 1 = 1 :=
  coeff_one_orbitForm thetaData113 _ orbV113_3 orbV113_3_deg 2 bQ113_one _ (orbV113_3_a0_ne _)

/-- The coefficient `a_2` of the orbit newform at `α` is `a_2(α)`. -/
theorem coeff_2_orbForm113_3 (m : Fin 3) :
    (qExpansion 1 (orbForm113_3 m)).coeff 2 = (orbA113_3_2 (orbRoots113_3 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_3 orbV113_3_deg 2 2 _ _ (orbV113_3_a0_ne _)
    (orbEigen113_3_2 m 2)

/-- The coefficient `a_3` of the orbit newform at `α` is `a_3(α)`. -/
theorem coeff_3_orbForm113_3 (m : Fin 3) :
    (qExpansion 1 (orbForm113_3 m)).coeff 3 = (orbA113_3_3 (orbRoots113_3 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_3 orbV113_3_deg 2 3 _ _ (orbV113_3_a0_ne _)
    (orbEigen113_3_3 m 2)

/-- The coefficient `a_5` of the orbit newform at `α` is `a_5(α)`. -/
theorem coeff_5_orbForm113_3 (m : Fin 3) :
    (qExpansion 1 (orbForm113_3 m)).coeff 5 = (orbA113_3_5 (orbRoots113_3 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_3 orbV113_3_deg 2 5 _ _ (orbV113_3_a0_ne _)
    (orbEigen113_3_5 m 2)

/-- The coefficient `a_7` of the orbit newform at `α` is `a_7(α)`. -/
theorem coeff_7_orbForm113_3 (m : Fin 3) :
    (qExpansion 1 (orbForm113_3 m)).coeff 7 = (orbA113_3_7 (orbRoots113_3 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_3 orbV113_3_deg 2 7 _ _ (orbV113_3_a0_ne _)
    (orbEigen113_3_7 m 2)

/-- The coefficient `a_11` of the orbit newform at `α` is `a_11(α)`. -/
theorem coeff_11_orbForm113_3 (m : Fin 3) :
    (qExpansion 1 (orbForm113_3 m)).coeff 11 = (orbA113_3_11 (orbRoots113_3 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData113 _ orbV113_3 orbV113_3_deg 2 11 _ _ (orbV113_3_a0_ne _)
    (orbEigen113_3_11 m 2)

/-- **The trace form of the orbit**: `Σ_α ⟨ψ(α), e⟩² = 0` iff every conjugate amplitude vanishes. -/
theorem orbTrace113_3 (e : Fin 10 → ℕ) :
    ∑ m, (psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (e j : ℝ))) ^ 2 = 0 ↔
      ∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  rw [sum_sq_psiAt_natCast_eq_zero_iff _ orbRoots113_3_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots113_3_injective]

/-- The orbit is odd under the mirror `σ = mirror113` (`w_113 = +1`). -/
theorem orbV113_3_odd : ∀ k j, orbV113_3 k (mirror113 j) = -orbV113_3 k j := by decide

/-- **An odd orbit contains every mirror-invariant `e`** in all its hyperplanes. -/
theorem orbOdd113_3 (e : Fin 10 → ℕ) (he : e ∘ mirror113 = e) (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 :=
  psiAt_natCast_eq_zero_of_odd orbV113_3 mirror113_involutive orbV113_3_odd e he _

/-! ### The equilibrium line and the eigenbasis -/

/-- The rational eigenvectors and the orbit vectors `v_k`. -/
def orbInt113 : Fin 9 → Fin 10 → ℤ := ![psi113_0, orbV113_1 0, orbV113_1 1, orbV113_2 0, orbV113_2 1, orbV113_2 2, orbV113_3 0, orbV113_3 1, orbV113_3 2]

theorem orbInt113_deg : ∀ k, ∑ j, orbInt113 k j = 0 := by decide

/-- The spanning certificate: `Σ_k X_ik orbInt_k = 66 (δ_i − δ_0)`. -/
def orbX113 : Fin 10 → Fin 9 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![-22, -12, -6, -16, 2, -58, 0, 0, 0], ![-22, -24, -12, -10, -7, -28, 33, 0, 33], ![-22, -24, -12, -10, -7, -28, -33, 0, -33], ![-11, -27, 3, -14, 10, -26, 0, 0, 0], ![-11, -21, -27, -17, -2, -41, 0, 0, -33], ![-11, -21, -27, -17, -2, -41, 0, 0, 33], ![-11, -15, 9, -20, -14, -56, 0, 0, 0], ![-22, -12, -6, -16, 2, -25, 0, 33, 0], ![-22, -12, -6, -16, 2, -25, 0, -33, 0]]

theorem orbCert113 : ∀ i j, ∑ k, orbX113 i k * orbInt113 k j =
    66 * ((if j = i then 1 else 0) - if j = 0 then 1 else 0) := by
  decide

/-- **The equilibrium line from the amplitudes**: `e` is constant iff `⟨u, e⟩ = 0` for every
rational eigenvector and every orbit vector `v_k`. -/
theorem mem_eisLine_iff_amps_113 (e : Fin 10 → ℕ) :
    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 10 → ℚ)) ↔
      ∀ k, ∑ j, orbInt113 k j * (e j : ℤ) = 0 := by
  rw [mem_eisLine_iff_of_span (fun k j ↦ (orbInt113 k j : ℚ))
    (fun k ↦ intCast_mem_degZero (orbInt113_deg k))
    (degZero_le_span_of_cert orbInt113 0 orbX113 66 (by norm_num) orbCert113)]
  exact forall_congr' fun k ↦ natCast_dotProduct_eq_zero_iff (orbInt113 k) e

/-- **The equilibrium line is cut out by every newform of level 113, Galois conjugates included**:
`e` is constant iff `⟨ψ_g, e⟩ = 0` for every newform `g`. -/
theorem mem_eisLine_iff_orbits_113 (e : Fin 10 → ℕ) :
    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 10 → ℚ)) ↔
      ∑ j, psi113_0 j * (e j : ℤ) = 0 ∧
      (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) ∧
      (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) ∧
      (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) := by
  rw [mem_eisLine_iff_amps_113,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots113_1_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots113_2_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots113_3_injective]
  constructor
  · intro h
    exact ⟨h 0,
      (fun k ↦ by fin_cases k; exacts [h 1, h 2]),
      (fun k ↦ by fin_cases k; exacts [h 3, h 4, h 5]),
      (fun k ↦ by fin_cases k; exacts [h 6, h 7, h 8])⟩
  · rintro ⟨h0, h1, h2, h3⟩ k
    fin_cases k
    exacts [h0, h1 0, h1 1, h2 0, h2 1, h2 2, h3 0, h3 1, h3 2]

/-- **The 9 cusp eigenvectors over `ℝ`**: the rational ones and `ψ(α)` at every root of every orbit. -/
noncomputable def cuspBasis113 : Fin 9 → Fin 10 → ℝ :=
  ![fun j ↦ (psi113_0 j : ℝ),
    psiAt orbV113_1 (orbRoots113_1 0),
    psiAt orbV113_1 (orbRoots113_1 1),
    psiAt orbV113_2 (orbRoots113_2 0),
    psiAt orbV113_2 (orbRoots113_2 1),
    psiAt orbV113_2 (orbRoots113_2 2),
    psiAt orbV113_3 (orbRoots113_3 0),
    psiAt orbV113_3 (orbRoots113_3 1),
    psiAt orbV113_3 (orbRoots113_3 2)]

theorem cuspBasis113_deg : ∀ k, cuspBasis113 k ∈ (degZero : Submodule ℝ (Fin 10 → ℝ)) := by
  intro k
  rw [mem_degZero]
  fin_cases k
  · exact (show ∑ j, (psi113_0 j : ℝ) = 0 by exact_mod_cast (by decide : ∑ j, psi113_0 j = 0))
  · exact sum_psiAt orbV113_1 orbV113_1_deg (orbRoots113_1 0)
  · exact sum_psiAt orbV113_1 orbV113_1_deg (orbRoots113_1 1)
  · exact sum_psiAt orbV113_2 orbV113_2_deg (orbRoots113_2 0)
  · exact sum_psiAt orbV113_2 orbV113_2_deg (orbRoots113_2 1)
  · exact sum_psiAt orbV113_2 orbV113_2_deg (orbRoots113_2 2)
  · exact sum_psiAt orbV113_3 orbV113_3_deg (orbRoots113_3 0)
  · exact sum_psiAt orbV113_3 orbV113_3_deg (orbRoots113_3 1)
  · exact sum_psiAt orbV113_3 orbV113_3_deg (orbRoots113_3 2)

theorem orbRange113_1 : Set.range (fun m ↦ psiAt orbV113_1 (orbRoots113_1 m)) ⊆
    Set.range cuspBasis113 := by
  rintro _ ⟨m, rfl⟩
  fin_cases m
  exacts [⟨1, rfl⟩, ⟨2, rfl⟩]

theorem orbRange113_2 : Set.range (fun m ↦ psiAt orbV113_2 (orbRoots113_2 m)) ⊆
    Set.range cuspBasis113 := by
  rintro _ ⟨m, rfl⟩
  fin_cases m
  exacts [⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]

theorem orbRange113_3 : Set.range (fun m ↦ psiAt orbV113_3 (orbRoots113_3 m)) ⊆
    Set.range cuspBasis113 := by
  rintro _ ⟨m, rfl⟩
  fin_cases m
  exacts [⟨6, rfl⟩, ⟨7, rfl⟩, ⟨8, rfl⟩]

theorem degZero_le_span_cuspBasis113 :
    (degZero : Submodule ℝ (Fin 10 → ℝ)) ≤ Submodule.span ℝ (Set.range cuspBasis113) := by
  refine degZero_le_span_of_cert_of_mem cuspBasis113 orbInt113 0 orbX113 66 (by norm_num)
    orbCert113 fun k ↦ ?_
  fin_cases k
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.span_mono (orbRange113_1)
      (mem_span_psiAt orbV113_1 orbRoots113_1_injective 0)
  · exact Submodule.span_mono (orbRange113_1)
      (mem_span_psiAt orbV113_1 orbRoots113_1_injective 1)
  · exact Submodule.span_mono (orbRange113_2)
      (mem_span_psiAt orbV113_2 orbRoots113_2_injective 0)
  · exact Submodule.span_mono (orbRange113_2)
      (mem_span_psiAt orbV113_2 orbRoots113_2_injective 1)
  · exact Submodule.span_mono (orbRange113_2)
      (mem_span_psiAt orbV113_2 orbRoots113_2_injective 2)
  · exact Submodule.span_mono (orbRange113_3)
      (mem_span_psiAt orbV113_3 orbRoots113_3_injective 0)
  · exact Submodule.span_mono (orbRange113_3)
      (mem_span_psiAt orbV113_3 orbRoots113_3_injective 1)
  · exact Submodule.span_mono (orbRange113_3)
      (mem_span_psiAt orbV113_3 orbRoots113_3_injective 2)

/-- **The equilibrium line is the intersection of the 9 hyperplanes `ψ_g^⊥`**, `g` running
over all newforms of level 113, Galois conjugates included. -/
theorem eisLine_eq_iInf_113 :
    (eisLine : Submodule ℝ (Fin 10 → ℝ)) = ⨅ k, hyperplane (cuspBasis113 k) :=
  eisLine_eq_iInf_hyperplane cuspBasis113 cuspBasis113_deg degZero_le_span_cuspBasis113

/-- **The full eigenbasis**: the Eisenstein vector `ψ_E = 1/w` (`φ_E = 1`, row sums
`ThetaBrandtData.rowSum`) and the 9 cusp eigenvectors. -/
noncomputable def eigBasis113 : Fin 10 → Fin 10 → ℝ := Fin.cons (fun j ↦ ((w113 j : ℝ))⁻¹) cuspBasis113

/-- **The eigenvectors span `ℝ^10`.** -/
theorem span_eigBasis113 : Submodule.span ℝ (Set.range eigBasis113) = ⊤ := by
  refine eq_top_of_degZero_le (degZero_le_span_cuspBasis113.trans (Submodule.span_mono ?_))
    (Submodule.subset_span ⟨0, rfl⟩) ?_
  · rintro _ ⟨k, rfl⟩
    exact ⟨k.succ, rfl⟩
  · refine (Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty).ne'
    exact inv_pos.mpr (by exact_mod_cast w113_pos' j)

/-- **For a mirror-invariant `e`, the orbits with `w_113 = −1` cut out the equilibrium line.** -/
theorem mem_eisLine_iff_of_mirror_113 (e : Fin 10 → ℕ) (he : e ∘ mirror113 = e) :
    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 10 → ℚ)) ↔
      ∑ j, psi113_0 j * (e j : ℤ) = 0 ∧
      (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) ∧
      (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) := by
  rw [mem_eisLine_iff_orbits_113]
  have hodd : (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) :=
    orbOdd113_3 e he
  tauto

/-! ### The Gross points of the corpus's lists -/

/-- `⟨ψ(x), e(-3)⟩ = 2` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_neg_three (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-3) j : ℝ)) = 2 := by
  rw [emb113_neg_three]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-3)⟩ ≠ 0` at every root: `U A + V P = 2` with `A = 2`. -/
theorem orbOff113_1_neg_three (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-3) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_neg_three]
  intro h
  have : (2 : ℝ) = 0 := by
    linear_combination h
  norm_num at this

/-- `⟨ψ(x), e(-3)⟩ = 4` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_neg_three (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-3) j : ℝ)) = 4 := by
  rw [emb113_neg_three]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-3)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = 4`. -/
theorem orbOff113_2_neg_three (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-3) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_2_neg_three]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination h
  norm_num at this

/-- `⟨ψ(x), e(-3)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_neg_three (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-3) j : ℝ)) = 0 := by
  rw [emb113_neg_three]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-3)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_neg_three (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-3) j : ℝ)) = 0 :=
  orbAmp113_3_neg_three _

/-- **`D = -3`**: `e = (2, 0, 0, 0, 0, 0, 0, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_neg_three :
    ∑ j, psi113_0 j * (emb113 (-3) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-3) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-3) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-3) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_neg_three]; decide),
    orbOff113_1_neg_three,
    orbOff113_2_neg_three,
    orbOn113_3_neg_three⟩

/-- `⟨ψ(x), e(-19)⟩ = 2 * x - 4` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_m19 (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-19) j : ℝ)) = 2 * x - 4 := by
  rw [emb113_m19]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-19)⟩ ≠ 0` at every root: `U A + V P = 2` with `A = 2 * x - 4`. -/
theorem orbOff113_1_m19 (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-19) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_m19]
  intro h
  have : (2 : ℝ) = 0 := by
    linear_combination (-orbRoots113_1 m - 2) * h +
      (2) * orbRoots113_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-19)⟩ = 4 * x` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_m19 (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-19) j : ℝ)) = 4 * x := by
  rw [emb113_m19]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-19)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = 4 * x`. -/
theorem orbOff113_2_m19 (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-19) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_2_m19]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination (-orbRoots113_2 m ^ 2 + orbRoots113_2 m + 4) * h +
      (4) * orbRoots113_2_eq m
  norm_num at this

/-- `⟨ψ(x), e(-19)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_m19 (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-19) j : ℝ)) = 0 := by
  rw [emb113_m19]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-19)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_m19 (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-19) j : ℝ)) = 0 :=
  orbAmp113_3_m19 _

/-- **`D = -19`**: `e = (0, 0, 0, 0, 2, 0, 0, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_m19 :
    ∑ j, psi113_0 j * (emb113 (-19) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-19) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-19) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-19) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_m19]; decide),
    orbOff113_1_m19,
    orbOff113_2_m19,
    orbOn113_3_m19⟩

/-- `⟨ψ(x), e(-23)⟩ = 2 * x + 4` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_m23 (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-23) j : ℝ)) = 2 * x + 4 := by
  rw [emb113_m23]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-23)⟩ ≠ 0` at every root: `U A + V P = 2` with `A = 2 * x + 4`. -/
theorem orbOff113_1_m23 (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-23) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_m23]
  intro h
  have : (2 : ℝ) = 0 := by
    linear_combination (-orbRoots113_1 m + 2) * h +
      (2) * orbRoots113_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-23)⟩ = 4 * x ^ 2 - 4 * x - 16` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_m23 (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-23) j : ℝ)) = 4 * x ^ 2 - 4 * x - 16 := by
  rw [emb113_m23]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-23)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = 4 * x ^ 2 - 4 * x - 16`. -/
theorem orbOff113_2_m23 (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-23) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_2_m23]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination (-orbRoots113_2 m) * h +
      (4) * orbRoots113_2_eq m
  norm_num at this

/-- `⟨ψ(x), e(-23)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_m23 (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-23) j : ℝ)) = 0 := by
  rw [emb113_m23]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-23)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_m23 (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-23) j : ℝ)) = 0 :=
  orbAmp113_3_m23 _

/-- **`D = -23`**: `e = (0, 0, 0, 0, 0, 0, 0, 2, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_m23 :
    ∑ j, psi113_0 j * (emb113 (-23) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-23) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-23) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-23) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_m23]; decide),
    orbOff113_1_m23,
    orbOff113_2_m23,
    orbOn113_3_m23⟩

/-- `⟨ψ(x), e(-43)⟩ = 2` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_m43 (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-43) j : ℝ)) = 2 := by
  rw [emb113_m43]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-43)⟩ ≠ 0` at every root: `U A + V P = 2` with `A = 2`. -/
theorem orbOff113_1_m43 (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-43) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_m43]
  intro h
  have : (2 : ℝ) = 0 := by
    linear_combination h
  norm_num at this

/-- `⟨ψ(x), e(-43)⟩ = -4 * x ^ 2 + 4 * x + 8` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_m43 (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-43) j : ℝ)) = -4 * x ^ 2 + 4 * x + 8 := by
  rw [emb113_m43]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-43)⟩ ≠ 0` at every root: `U A + V P = 36` with `A = -4 * x ^ 2 + 4 * x + 8`. -/
theorem orbOff113_2_m43 (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-43) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_2_m43]
  intro h
  have : (36 : ℝ) = 0 := by
    linear_combination (-2 * orbRoots113_2 m ^ 2 + orbRoots113_2 m + 4) * h +
      (-8 * orbRoots113_2 m + 4) * orbRoots113_2_eq m
  norm_num at this

/-- `⟨ψ(x), e(-43)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_m43 (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-43) j : ℝ)) = 0 := by
  rw [emb113_m43]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-43)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_m43 (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-43) j : ℝ)) = 0 :=
  orbAmp113_3_m43 _

/-- **`D = -43`**: `e = (0, 2, 0, 0, 0, 0, 0, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_m43 :
    ∑ j, psi113_0 j * (emb113 (-43) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-43) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-43) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-43) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_m43]; decide),
    orbOff113_1_m43,
    orbOff113_2_m43,
    orbOn113_3_m43⟩

/-- `⟨ψ(x), e(-47)⟩ = -2 * x - 8` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_m47 (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-47) j : ℝ)) = -2 * x - 8 := by
  rw [emb113_m47]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-47)⟩ ≠ 0` at every root: `U A + V P = 26` with `A = -2 * x - 8`. -/
theorem orbOff113_1_m47 (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-47) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_m47]
  intro h
  have : (26 : ℝ) = 0 := by
    linear_combination (orbRoots113_1 m - 4) * h +
      (2) * orbRoots113_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-47)⟩ = 4` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_m47 (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-47) j : ℝ)) = 4 := by
  rw [emb113_m47]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-47)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = 4`. -/
theorem orbOff113_2_m47 (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-47) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_2_m47]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination h
  norm_num at this

/-- `⟨ψ(x), e(-47)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_m47 (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-47) j : ℝ)) = 0 := by
  rw [emb113_m47]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-47)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_m47 (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-47) j : ℝ)) = 0 :=
  orbAmp113_3_m47 _

/-- **`D = -47`**: `e = (0, 0, 2, 2, 2, 2, 2, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_m47 :
    ∑ j, psi113_0 j * (emb113 (-47) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-47) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-47) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-47) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_m47]; decide),
    orbOff113_1_m47,
    orbOff113_2_m47,
    orbOn113_3_m47⟩

/-- `⟨ψ(x), e(-59)⟩ = 6` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_m59 (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-59) j : ℝ)) = 6 := by
  rw [emb113_m59]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-59)⟩ ≠ 0` at every root: `U A + V P = 6` with `A = 6`. -/
theorem orbOff113_1_m59 (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-59) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_m59]
  intro h
  have : (6 : ℝ) = 0 := by
    linear_combination h
  norm_num at this

/-- `⟨ψ(x), e(-59)⟩ = 4 * x - 4` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_m59 (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-59) j : ℝ)) = 4 * x - 4 := by
  rw [emb113_m59]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-59)⟩ ≠ 0` at every root: `U A + V P = 12` with `A = 4 * x - 4`. -/
theorem orbOff113_2_m59 (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-59) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_2_m59]
  intro h
  have : (12 : ℝ) = 0 := by
    linear_combination (orbRoots113_2 m ^ 2 - 4) * h +
      (-4) * orbRoots113_2_eq m
  norm_num at this

/-- `⟨ψ(x), e(-59)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_m59 (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-59) j : ℝ)) = 0 := by
  rw [emb113_m59]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-59)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_m59 (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-59) j : ℝ)) = 0 :=
  orbAmp113_3_m59 _

/-- **`D = -59`**: `e = (0, 2, 0, 0, 0, 0, 0, 0, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_m59 :
    ∑ j, psi113_0 j * (emb113 (-59) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-59) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-59) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-59) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_m59]; decide),
    orbOff113_1_m59,
    orbOff113_2_m59,
    orbOn113_3_m59⟩

/-- `⟨ψ(x), e(-67)⟩ = 2 * x` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_m67 (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-67) j : ℝ)) = 2 * x := by
  rw [emb113_m67]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-67)⟩ ≠ 0` at every root: `U A + V P = 6` with `A = 2 * x`. -/
theorem orbOff113_1_m67 (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-67) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_m67]
  intro h
  have : (6 : ℝ) = 0 := by
    linear_combination (orbRoots113_1 m) * h +
      (-2) * orbRoots113_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-67)⟩ = -4 * x - 4` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_m67 (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-67) j : ℝ)) = -4 * x - 4 := by
  rw [emb113_m67]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-67)⟩ ≠ 0` at every root: `U A + V P = 12` with `A = -4 * x - 4`. -/
theorem orbOff113_2_m67 (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-67) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_2_m67]
  intro h
  have : (12 : ℝ) = 0 := by
    linear_combination (orbRoots113_2 m ^ 2 - 2 * orbRoots113_2 m - 2) * h +
      (4) * orbRoots113_2_eq m
  norm_num at this

/-- `⟨ψ(x), e(-67)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_m67 (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-67) j : ℝ)) = 0 := by
  rw [emb113_m67]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-67)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_m67 (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-67) j : ℝ)) = 0 :=
  orbAmp113_3_m67 _

/-- **`D = -67`**: `e = (0, 0, 0, 0, 0, 0, 0, 2, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_m67 :
    ∑ j, psi113_0 j * (emb113 (-67) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-67) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-67) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-67) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_m67]; decide),
    orbOff113_1_m67,
    orbOff113_2_m67,
    orbOn113_3_m67⟩

/-- `⟨ψ(x), e(-71)⟩ = -4 * x + 2` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_m71 (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-71) j : ℝ)) = -4 * x + 2 := by
  rw [emb113_m71]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-71)⟩ ≠ 0` at every root: `U A + V P = 22` with `A = -4 * x + 2`. -/
theorem orbOff113_1_m71 (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-71) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_m71]
  intro h
  have : (22 : ℝ) = 0 := by
    linear_combination (-2 * orbRoots113_1 m - 1) * h +
      (-8) * orbRoots113_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-71)⟩ = 0` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_m71 (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-71) j : ℝ)) = 0 := by
  rw [emb113_m71]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-71)⟩ = 0` at every root of `y^3 - y^2 - 4*y + 1`. -/
theorem orbOn113_2_m71 (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-71) j : ℝ)) = 0 :=
  orbAmp113_2_m71 _

/-- `⟨ψ(x), e(-71)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_m71 (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-71) j : ℝ)) = 0 := by
  rw [emb113_m71]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-71)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_m71 (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-71) j : ℝ)) = 0 :=
  orbAmp113_3_m71 _

/-- **`D = -71`**: `e = (0, 2, 2, 2, 0, 2, 2, 0, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_m71 :
    ∑ j, psi113_0 j * (emb113 (-71) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-71) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-71) j : ℝ)) = 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-71) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_m71]; decide),
    orbOff113_1_m71,
    orbOn113_2_m71,
    orbOn113_3_m71⟩

/-- `⟨ψ(x), e(-79)⟩ = -2 * x + 4` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_m79 (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-79) j : ℝ)) = -2 * x + 4 := by
  rw [emb113_m79]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-79)⟩ ≠ 0` at every root: `U A + V P = 2` with `A = -2 * x + 4`. -/
theorem orbOff113_1_m79 (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-79) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_m79]
  intro h
  have : (2 : ℝ) = 0 := by
    linear_combination (orbRoots113_1 m + 2) * h +
      (2) * orbRoots113_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-79)⟩ = 4 * x ^ 2 - 4 * x - 20` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_m79 (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-79) j : ℝ)) = 4 * x ^ 2 - 4 * x - 20 := by
  rw [emb113_m79]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-79)⟩ ≠ 0` at every root: `U A + V P = 12` with `A = 4 * x ^ 2 - 4 * x - 20`. -/
theorem orbOff113_2_m79 (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-79) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_2_m79]
  intro h
  have : (12 : ℝ) = 0 := by
    linear_combination (-orbRoots113_2 m ^ 2 + 2 * orbRoots113_2 m - 1) * h +
      (4 * orbRoots113_2 m - 8) * orbRoots113_2_eq m
  norm_num at this

/-- `⟨ψ(x), e(-79)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_m79 (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-79) j : ℝ)) = 0 := by
  rw [emb113_m79]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-79)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_m79 (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-79) j : ℝ)) = 0 :=
  orbAmp113_3_m79 _

/-- **`D = -79`**: `e = (0, 0, 0, 0, 0, 2, 2, 2, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_m79 :
    ∑ j, psi113_0 j * (emb113 (-79) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-79) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-79) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-79) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_m79]; decide),
    orbOff113_1_m79,
    orbOff113_2_m79,
    orbOn113_3_m79⟩

/-- `⟨ψ(x), e(-103)⟩ = -4 * x - 2` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_m103 (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-103) j : ℝ)) = -4 * x - 2 := by
  rw [emb113_m103]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-103)⟩ ≠ 0` at every root: `U A + V P = 22` with `A = -4 * x - 2`. -/
theorem orbOff113_1_m103 (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-103) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_m103]
  intro h
  have : (22 : ℝ) = 0 := by
    linear_combination (-2 * orbRoots113_1 m + 1) * h +
      (-8) * orbRoots113_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-103)⟩ = -4 * x ^ 2 + 12` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_m103 (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-103) j : ℝ)) = -4 * x ^ 2 + 12 := by
  rw [emb113_m103]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-103)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = -4 * x ^ 2 + 12`. -/
theorem orbOff113_2_m103 (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-103) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_2_m103]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination (orbRoots113_2 m ^ 2 - 3 * orbRoots113_2 m + 1) * h +
      (4 * orbRoots113_2 m - 8) * orbRoots113_2_eq m
  norm_num at this

/-- `⟨ψ(x), e(-103)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_m103 (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-103) j : ℝ)) = 0 := by
  rw [emb113_m103]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-103)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_m103 (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-103) j : ℝ)) = 0 :=
  orbAmp113_3_m103 _

/-- **`D = -103`**: `e = (0, 2, 2, 2, 0, 2, 2, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_m103 :
    ∑ j, psi113_0 j * (emb113 (-103) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-103) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-103) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-103) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_m103]; decide),
    orbOff113_1_m103,
    orbOff113_2_m103,
    orbOn113_3_m103⟩

/-- `⟨ψ(x), e(-107)⟩ = -2 * x - 4` on the orbit `y^2 - 3`. -/
theorem orbAmp113_1_m107 (x : ℝ) :
    psiAt orbV113_1 x ⬝ᵥ (fun j ↦ (emb113 (-107) j : ℝ)) = -2 * x - 4 := by
  rw [emb113_m107]
  unfold orbV113_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-107)⟩ ≠ 0` at every root: `U A + V P = 2` with `A = -2 * x - 4`. -/
theorem orbOff113_1_m107 (m : Fin 2) :
    psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-107) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_1_m107]
  intro h
  have : (2 : ℝ) = 0 := by
    linear_combination (orbRoots113_1 m - 2) * h +
      (2) * orbRoots113_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-107)⟩ = 4 * x - 4` on the orbit `y^3 - y^2 - 4*y + 1`. -/
theorem orbAmp113_2_m107 (x : ℝ) :
    psiAt orbV113_2 x ⬝ᵥ (fun j ↦ (emb113 (-107) j : ℝ)) = 4 * x - 4 := by
  rw [emb113_m107]
  unfold orbV113_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-107)⟩ ≠ 0` at every root: `U A + V P = 12` with `A = 4 * x - 4`. -/
theorem orbOff113_2_m107 (m : Fin 3) :
    psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-107) j : ℝ)) ≠ 0 := by
  rw [orbAmp113_2_m107]
  intro h
  have : (12 : ℝ) = 0 := by
    linear_combination (orbRoots113_2 m ^ 2 - 4) * h +
      (-4) * orbRoots113_2_eq m
  norm_num at this

/-- `⟨ψ(x), e(-107)⟩ = 0` on the orbit `y^3 - y^2 - 2*y + 1`. -/
theorem orbAmp113_3_m107 (x : ℝ) :
    psiAt orbV113_3 x ⬝ᵥ (fun j ↦ (emb113 (-107) j : ℝ)) = 0 := by
  rw [emb113_m107]
  unfold orbV113_3
  orbit_expand
  ring

/-- `⟨ψ(α), e(-107)⟩ = 0` at every root of `y^3 - y^2 - 2*y + 1`. -/
theorem orbOn113_3_m107 (m : Fin 3) :
    psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-107) j : ℝ)) = 0 :=
  orbAmp113_3_m107 _

/-- **`D = -107`**: `e = (0, 0, 0, 0, 2, 2, 2, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper113_m107 :
    ∑ j, psi113_0 j * (emb113 (-107) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV113_1 (orbRoots113_1 m) ⬝ᵥ (fun j ↦ (emb113 (-107) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_2 (orbRoots113_2 m) ⬝ᵥ (fun j ↦ (emb113 (-107) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV113_3 (orbRoots113_3 m) ⬝ᵥ (fun j ↦ (emb113 (-107) j : ℝ)) = 0) :=
  ⟨(by rw [emb113_m107]; decide),
    orbOff113_1_m107,
    orbOff113_2_m107,
    orbOn113_3_m107⟩

/-! ### The L-function side -/

/-- **Gross's point at the equilibrium ⟺ every central product vanishes** (level 113): for
every negative fundamental `D` with `χ_D(113) = −1`, with Gross's Proposition 6.4 for `c_D` and
Gross's formula for every orbit newform (`GrossFormulaReal`, named hypotheses: B. Gross 1987,
Prop. 11.2 and Cor. 11.6, for every newform of prime level), `e(D)` lies on the equilibrium
line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g` of level 113. -/
theorem mem_eisLine_iff_L_113 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (113 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 113 latAll113 hD_fund (grossPoint w113 (emb113 D)))
    (hG1 : ∀ m, GrossFormulaReal (orbForm113_1 m) hD_fund w113
      (psiAt orbV113_1 (orbRoots113_1 m)) (emb113 D))
    (hG2 : ∀ m, GrossFormulaReal (orbForm113_2 m) hD_fund w113
      (psiAt orbV113_2 (orbRoots113_2 m)) (emb113 D))
    (hG3 : ∀ m, GrossFormulaReal (orbForm113_3 m) hD_fund w113
      (psiAt orbV113_3 (orbRoots113_3 m)) (emb113 D)) :
    (fun i ↦ (emb113 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 10 → ℚ)) ↔
      ModularForm.L two_pos cusp113 1 * ModularForm.L two_pos (twistChiD 113 hD_fund cusp113) 1 = 0 ∧
      (∀ m, ModularForm.L two_pos (orbForm113_1 m) 1 *
        ModularForm.L two_pos (twistChiD 113 hD_fund (orbForm113_1 m)) 1 = 0) ∧
      (∀ m, ModularForm.L two_pos (orbForm113_2 m) 1 *
        ModularForm.L two_pos (twistChiD 113 hD_fund (orbForm113_2 m)) 1 = 0) ∧
      (∀ m, ModularForm.L two_pos (orbForm113_3 m) 1 *
        ModularForm.L two_pos (twistChiD 113 hD_fund (orbForm113_3 m)) 1 = 0) := by
  rw [mem_eisLine_iff_orbits_113, mul_eq_zero_iff_mem_hyperplane_113 hD_neg hD_fund hχ hP,
    natCast_mem_hyperplane_iff]
  exact and_congr Iff.rfl (and_congr (forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm113_1_ne_zero m)
        hD_neg.ne w113_pos' (orbPsi113_1_ne_zero m) (hG1 m)).symm)
    (and_congr (forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm113_2_ne_zero m)
        hD_neg.ne w113_pos' (orbPsi113_2_ne_zero m) (hG2 m)).symm)
    ((forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm113_3_ne_zero m)
        hD_neg.ne w113_pos' (orbPsi113_3_ne_zero m) (hG3 m)).symm))))

/-- **At a mirror-invariant Gross point, the equilibrium is the vanishing of the central
products of the newforms with `w_113 = −1`** (level 113): for every negative fundamental `D`
with `e(D) ∘ σ = e(D)`, given Gross's formula for every orbit newform with `w_113 = −1`
(`GrossFormulaReal`, named hypotheses: B. Gross 1987, Prop. 11.2 and Cor. 11.6, true when
`χ_D(113) = −1`) and Gross's Proposition 6.4 for `c_D`, `e(D)` lies on the equilibrium line
iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for each of these newforms. The newforms with `w_113 = +1`
are odd under the mirror (`mem_eisLine_iff_of_mirror_113`) and drop out. -/
theorem mem_eisLine_iff_L_of_mirror_113 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (113 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 113 latAll113 hD_fund (grossPoint w113 (emb113 D)))
    (hG1 : ∀ m, GrossFormulaReal (orbForm113_1 m) hD_fund w113
      (psiAt orbV113_1 (orbRoots113_1 m)) (emb113 D))
    (hG2 : ∀ m, GrossFormulaReal (orbForm113_2 m) hD_fund w113
      (psiAt orbV113_2 (orbRoots113_2 m)) (emb113 D))
    (he : emb113 D ∘ mirror113 = emb113 D) :
    (fun i ↦ (emb113 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 10 → ℚ)) ↔
      ModularForm.L two_pos cusp113 1 * ModularForm.L two_pos (twistChiD 113 hD_fund cusp113) 1 = 0 ∧
      (∀ m, ModularForm.L two_pos (orbForm113_1 m) 1 *
        ModularForm.L two_pos (twistChiD 113 hD_fund (orbForm113_1 m)) 1 = 0) ∧
      (∀ m, ModularForm.L two_pos (orbForm113_2 m) 1 *
        ModularForm.L two_pos (twistChiD 113 hD_fund (orbForm113_2 m)) 1 = 0) := by
  rw [mem_eisLine_iff_of_mirror_113 _ he, mul_eq_zero_iff_mem_hyperplane_113 hD_neg hD_fund hχ hP,
    natCast_mem_hyperplane_iff]
  exact and_congr Iff.rfl (and_congr (forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm113_1_ne_zero m)
        hD_neg.ne w113_pos' (orbPsi113_1_ne_zero m) (hG1 m)).symm)
    ((forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm113_2_ne_zero m)
        hD_neg.ne w113_pos' (orbPsi113_2_ne_zero m) (hG2 m)).symm)))

/-- **`L(g, 1) ≠ 0` for the newforms of the orbit `y^2 - 3`**, from Gross's formula at
`D = -3` (named hypothesis), where `⟨ψ(α), e(-3)⟩ ≠ 0`. -/
theorem L_one_ne_zero_orb113_1 (m : Fin 2)
    (hG : GrossFormulaReal (orbForm113_1 m) isFundamentalDiscr_neg_three w113
      (psiAt orbV113_1 (orbRoots113_1 m)) (emb113 (-3))) :
    ModularForm.L two_pos (orbForm113_1 m) 1 ≠ 0 :=
  left_ne_zero_of_mul ((mul_eq_zero_iff_of_grossFormulaReal (orbForm113_1_ne_zero m)
    (by norm_num) w113_pos' (orbPsi113_1_ne_zero m) hG).not.mpr (orbOff113_1_neg_three m))

/-- **`L(g, 1) ≠ 0` for the newforms of the orbit `y^3 - y^2 - 4*y + 1`**, from Gross's formula at
`D = -3` (named hypothesis), where `⟨ψ(α), e(-3)⟩ ≠ 0`. -/
theorem L_one_ne_zero_orb113_2 (m : Fin 3)
    (hG : GrossFormulaReal (orbForm113_2 m) isFundamentalDiscr_neg_three w113
      (psiAt orbV113_2 (orbRoots113_2 m)) (emb113 (-3))) :
    ModularForm.L two_pos (orbForm113_2 m) 1 ≠ 0 :=
  left_ne_zero_of_mul ((mul_eq_zero_iff_of_grossFormulaReal (orbForm113_2_ne_zero m)
    (by norm_num) w113_pos' (orbPsi113_2_ne_zero m) hG).not.mpr (orbOff113_2_neg_three m))

/-- **`L(g ⊗ χ_{-71}, 1) = 0` for all 3 conjugates of the orbit `y^3 - y^2 - 4*y + 1`**, from
Gross's formula (named hypotheses) at `D = -3` and `D = -71`. -/
theorem twist_eq_zero_orb113_2_m71 (m : Fin 3)
    (hG₀ : GrossFormulaReal (orbForm113_2 m) isFundamentalDiscr_neg_three w113
      (psiAt orbV113_2 (orbRoots113_2 m)) (emb113 (-3)))
    (hG : GrossFormulaReal (orbForm113_2 m) fund_m71 w113
      (psiAt orbV113_2 (orbRoots113_2 m)) (emb113 (-71))) :
    ModularForm.L two_pos (twistChiD 113 fund_m71 (orbForm113_2 m)) 1 = 0 :=
  (mul_eq_zero.mp ((mul_eq_zero_iff_of_grossFormulaReal (orbForm113_2_ne_zero m)
    (by norm_num) w113_pos' (orbPsi113_2_ne_zero m) hG).mpr (orbOn113_2_m71 m))).resolve_left
    (L_one_ne_zero_orb113_2 m hG₀)

end TauTrack.Corners.Simplex.Q113
