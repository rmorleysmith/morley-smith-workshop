/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Simplex.Orbit
import TauTrack.Corners.Simplex.Level67

/-!
# Level 67: the Galois orbits of newforms, their Brandt eigenvectors, and the equilibrium line

At level `67` there are `6` classes, `w = (2, 1, 1, 1, 1, 1)`, and the newforms of weight `2` fall
into Galois orbits of dimensions `[1, 2, 2]` (PARI's `mfeigenbasis`, `mffields`):

* the rational newform, `w_67 = -1`, root number `+1`: corpus eigenvector `psi67_0 = (1, 1, 0, 0, -1, -1)`;
* the orbit with Hecke field `ℚ[y]/(y^2 - y - 1)`, `w_67 = -1`, root number `+1`:
  `ψ(y) = v_0 + y v_1` with
  `v_0 = (2, -4, 1, 1, 0, 0)`,
  `v_1 = (0, 2, -2, -2, 1, 1)`;
* the orbit with Hecke field `ℚ[y]/(y^2 - y - 1)`, `w_67 = +1`, root number `-1`:
  `ψ(y) = v_0 + y v_1` with
  `v_0 = (0, 0, 1, -1, -1, 1)`,
  `v_1 = (0, 0, 0, 0, 1, -1)`.

Each newform of an orbit is a real root `α` of its Hecke polynomial, and its Brandt eigenvector is
`ψ(α)`. Pairing with an embedding vector `e`, `⟨ψ(α), e⟩ = Σ_k α^k ⟨v_k, e⟩`.

* `orbV67_1`, `orbRoots67_1`: the orbit `y^2 - y - 1` and its 2 real roots;
  `orbEigen67_1_<ℓ>`: **`B(ℓ) φ = a_ℓ(α) φ`**, `φ_j = w_j ψ(α)_j`, at every root, for
  `ℓ ∈ [2, 3, 5, 7, 11]`; `orbForm67_1`: the theta series of `ψ(α)`, a nonzero cusp form on `Γ₀(67)`
  with coefficient `1` equal to `1` and coefficient `ℓ` equal to `a_ℓ(α)` for these `ℓ`.
* `orbV67_2`, `orbRoots67_2`: the orbit `y^2 - y - 1` and its 2 real roots;
  `orbEigen67_2_<ℓ>`: **`B(ℓ) φ = a_ℓ(α) φ`**, `φ_j = w_j ψ(α)_j`, at every root, for
  `ℓ ∈ [2, 3, 5, 7, 11]`; `orbForm67_2`: the theta series of `ψ(α)`, a nonzero cusp form on `Γ₀(67)`
  with coefficient `1` equal to `1` and coefficient `ℓ` equal to `a_ℓ(α)` for these `ℓ`.
* `mem_eisLine_iff_amps_67`: the rational eigenvectors and all the `v_k` span the degree-zero
  space (`orbCert67`), so **`e` lies on the equilibrium line iff every amplitude `⟨v_k, e⟩`
  vanishes**; `mem_eisLine_iff_orbits_67`: **iff `⟨ψ_g, e⟩ = 0` for every newform `g`, Galois
  conjugates included** (the Vandermonde determinant of the roots); `orbTrace67_<o>`: for an
  orbit, the conjugate hyperplanes all contain `e` iff the trace form `Σ_α ⟨ψ(α), e⟩²` vanishes.
* `eisLine_eq_iInf_67`: over `ℝ`, the equilibrium line is the intersection of the 5
  hyperplanes `ψ_g^⊥`; `span_eigBasis67`: **the Eisenstein vector and the 5 cusp
  eigenvectors span `ℝ^6`**.
* `orbOdd67_<o>`: under the mirror `σ = mirror67` the orbits with `w_67 = +1` are odd, so their
  hyperplanes contain every `σ`-invariant `e`; `mem_eisLine_iff_of_mirror_67`: for such `e` the
  equilibrium line is cut out by the orbits with `w_67 = −1` alone.
* `mem_eisLine_iff_L_67`: with Gross's Proposition 6.4 for `c_D` (`GrossPrime.GrossProp64`) and
  Gross's formula for every orbit newform as a named hypothesis (`Simplex.GrossFormulaReal`):
  **`e(D)` lies on the equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g`
  of level 67**.
* `mem_eisLine_iff_L_of_mirror_67`: for a mirror-invariant `e(D)`, **`e(D)` lies on the
  equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g` with `w_67 = −1`**
  (Gross's formula for these newforms as named hypotheses).
* `orbHyper67_<D>`: for every `D` of the corpus's lists, which hyperplanes contain `e(D)`
  (`⟨ψ_f, e⟩` for the rational newforms, the amplitudes `(⟨v_k, e⟩)_k` for the orbits):
  `D = -4`: `e = (2, 0, 0, 0, 0, 0)`; `⟨psi67_0, e⟩ = 2`, `y^2 - y - 1`: `(4, 0)` (off), `y^2 - y - 1`: `(0, 0)` (on);
  `D = -19`: `e = (0, 2, 0, 0, 0, 0)`; `⟨psi67_0, e⟩ = 2`, `y^2 - y - 1`: `(-8, 4)` (off), `y^2 - y - 1`: `(0, 0)` (on);
  `D = -23`: `e = (0, 2, 2, 2, 0, 0)`; `⟨psi67_0, e⟩ = 2`, `y^2 - y - 1`: `(-4, -4)` (off), `y^2 - y - 1`: `(0, 0)` (on);
  `D = -47`: `e = (0, 2, 2, 2, 2, 2)`; `⟨psi67_0, e⟩ = -2`, `y^2 - y - 1`: `(-4, 0)` (off), `y^2 - y - 1`: `(0, 0)` (on);
  `D = -59`: `e = (0, 2, 0, 0, 2, 2)`; `⟨psi67_0, e⟩ = -2`, `y^2 - y - 1`: `(-8, 8)` (off), `y^2 - y - 1`: `(0, 0)` (on);
  `D = -71`: `e = (4, 4, 2, 2, 2, 2)`; `⟨psi67_0, e⟩ = 4`, `y^2 - y - 1`: `(-4, 4)` (off), `y^2 - y - 1`: `(0, 0)` (on);
  `D = -83`: `e = (4, 0, 0, 0, 2, 2)`; `⟨psi67_0, e⟩ = 0`, `y^2 - y - 1`: `(8, 4)` (off), `y^2 - y - 1`: `(0, 0)` (on);
  `D = -103`: `e = (4, 4, 2, 2, 0, 0)`; `⟨psi67_0, e⟩ = 8`, `y^2 - y - 1`: `(-4, 0)` (off), `y^2 - y - 1`: `(0, 0)` (on);
  `D = -107`: `e = (0, 2, 2, 2, 0, 0)`; `⟨psi67_0, e⟩ = 2`, `y^2 - y - 1`: `(-4, -4)` (off), `y^2 - y - 1`: `(0, 0)` (on);
  `D = -127`: `e = (0, 2, 2, 2, 2, 2)`; `⟨psi67_0, e⟩ = -2`, `y^2 - y - 1`: `(-4, 0)` (off), `y^2 - y - 1`: `(0, 0)` (on);
  `D = -131`: `e = (4, 0, 2, 2, 2, 2)`; `⟨psi67_0, e⟩ = 0`, `y^2 - y - 1`: `(12, -4)` (off), `y^2 - y - 1`: `(0, 0)` (on);

Classical links (recalled): M. Eichler (1955); B. Gross, *Heights and the special values of
L-series* (1987), Prop. 11.2 and Cor. 11.6; G. Shimura (1977) for the Galois action on central
values. No novelty is claimed.

Generated by `scripts/numerics/convex_hulls/gen_orbit_levels.py` from the orbit eigenvectors of
`scripts/numerics/convex_hulls/hecke_orbits.py`.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.Corners.Simplex.Q67

open TauTrack.Corners.Trace TauTrack.Corners.Simplex TauTrack.GrossPrime
open TauTrack.GrossPrime.Q67
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q67
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Level67
open Matrix

/-! ### The Brandt matrices as integer rows -/

/-- `r_ij(2) = 2 w_j δ_ij`: **`B(1)` is the identity**. -/
theorem bQ67_one : thetaData67.bQ 1 = 1 :=
  bQ_one_of_rows thetaData67 fun i j ↦ by
    rw [show thetaData67.L = latAll67 from rfl, show thetaData67.w = w67 from rfl,
      rep_latAll67 i j (by norm_num)]
    revert i j
    decide

/-- The representation numbers `r_ij(4)` (`B(2)_ij = r_ij(4)/(2 w_j)`). -/
def rMat67_2 : Fin 6 → Fin 6 → ℤ := ![![4, 4, 0, 0, 0, 0], ![4, 0, 2, 2, 0, 0], ![0, 2, 0, 2, 2, 0], ![0, 2, 2, 0, 0, 2], ![0, 0, 2, 0, 0, 4], ![0, 0, 0, 2, 4, 0]]

theorem rMat67_2_spec (i j : Fin 6) : (r2 (thetaData67.L i j) 2 : ℤ) = rMat67_2 i j := by
  rw [show thetaData67.L = latAll67 from rfl, rep_latAll67 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(6)` (`B(3)_ij = r_ij(6)/(2 w_j)`). -/
def rMat67_3 : Fin 6 → Fin 6 → ℤ := ![![0, 0, 0, 0, 4, 4], ![0, 0, 2, 2, 2, 2], ![0, 2, 0, 4, 0, 2], ![0, 2, 4, 0, 2, 0], ![4, 2, 0, 2, 0, 2], ![4, 2, 2, 0, 2, 0]]

theorem rMat67_3_spec (i j : Fin 6) : (r2 (thetaData67.L i j) 3 : ℤ) = rMat67_3 i j := by
  rw [show thetaData67.L = latAll67 from rfl, rep_latAll67 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(10)` (`B(5)_ij = r_ij(10)/(2 w_j)`). -/
def rMat67_5 : Fin 6 → Fin 6 → ℤ := ![![8, 0, 4, 4, 0, 0], ![0, 8, 0, 0, 2, 2], ![4, 0, 0, 6, 2, 2], ![4, 0, 6, 0, 2, 2], ![0, 2, 2, 2, 0, 6], ![0, 2, 2, 2, 6, 0]]

theorem rMat67_5_spec (i j : Fin 6) : (r2 (thetaData67.L i j) 5 : ℤ) = rMat67_5 i j := by
  rw [show thetaData67.L = latAll67 from rfl, rep_latAll67 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(14)` (`B(7)_ij = r_ij(14)/(2 w_j)`). -/
def rMat67_7 : Fin 6 → Fin 6 → ℤ := ![![0, 0, 4, 4, 4, 4], ![0, 4, 2, 2, 4, 4], ![4, 2, 4, 2, 6, 0], ![4, 2, 2, 4, 0, 6], ![4, 4, 6, 0, 0, 4], ![4, 4, 0, 6, 4, 0]]

theorem rMat67_7_spec (i j : Fin 6) : (r2 (thetaData67.L i j) 7 : ℤ) = rMat67_7 i j := by
  rw [show thetaData67.L = latAll67 from rfl, rep_latAll67 i j (by norm_num)]
  revert i j
  decide

/-- The representation numbers `r_ij(22)` (`B(11)_ij = r_ij(22)/(2 w_j)`). -/
def rMat67_11 : Fin 6 → Fin 6 → ℤ := ![![0, 0, 4, 4, 8, 8], ![0, 4, 4, 4, 6, 6], ![4, 4, 4, 6, 2, 6], ![4, 4, 6, 4, 6, 2], ![8, 6, 2, 6, 4, 2], ![8, 6, 6, 2, 2, 4]]

theorem rMat67_11_spec (i j : Fin 6) : (r2 (thetaData67.L i j) 11 : ℤ) = rMat67_11 i j := by
  rw [show thetaData67.L = latAll67 from rfl, rep_latAll67 i j (by norm_num)]
  revert i j
  decide

/-! ### The orbit `y^2 - y - 1` (`w_67 = -1`, root number `+1`) -/

/-- **The Brandt eigenvector of the orbit** in the basis `1, y, …`: `ψ(y) = Σ_k y^k v_k`. -/
def orbV67_1 : Fin 2 → Fin 6 → ℤ := ![![2, -4, 1, 1, 0, 0], ![0, 2, -2, -2, 1, 1]]

theorem orbV67_1_deg : ∀ k, ∑ j, orbV67_1 k j = 0 := by decide

/-- **The two newforms of the orbit**: the real roots `(1 ± √5)/2` of `y^2 - y - 1`. -/
noncomputable def orbRoots67_1 : Fin 2 → ℝ := quadRoots (1) 5

theorem orbRoots67_1_eq (m : Fin 2) : orbRoots67_1 m ^ 2 - orbRoots67_1 m - 1 = 0 := by
  have h := quadRoots_eq_int (1) 5 (-1) (by norm_num) m
  simp only [orbRoots67_1]
  push_cast at h
  linear_combination h

theorem orbRoots67_1_injective : Function.Injective orbRoots67_1 := quadRoots_injective (1) (by norm_num)

theorem irrational_orbRoots67_1 (m : Fin 2) : Irrational (orbRoots67_1 m) :=
  irrational_quadRoots (1) (by norm_num) m

/-- `a_2 = y - 1` on the orbit. -/
def orbA67_1_2 : ℝ → ℝ := fun x ↦ x - 1

/-- Multiplication by `a_2` in the basis `1, y, …` modulo `y^2 - y - 1`. -/
def orbM67_1_2 : Fin 2 → Fin 2 → ℤ := ![![-1, 1], ![1, 0]]

theorem orbM67_1_2_spec (x : ℝ) (hx : x ^ 2 - x - 1 = 0) (k : Fin 2) :
    orbA67_1_2 x * x ^ (k : ℕ) = ∑ t, (orbM67_1_2 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA67_1_2 orbM67_1_2
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx

theorem orbCoord67_1_2 : ∀ i t, ∑ j, rMat67_2 i j * orbV67_1 t j =
    2 * (w67 i : ℤ) * ∑ k, orbM67_1_2 t k * orbV67_1 k i := by
  decide

/-- **`B(2) φ = a_2(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen67_1_2 (m : Fin 2) (i : Fin 6) :
    ∑ j, ((thetaData67.bQ 2 i j : ℚ) : ℝ) * (thetaData67.w j * psiAt orbV67_1 (orbRoots67_1 m) j) =
      orbA67_1_2 (orbRoots67_1 m) * (thetaData67.w i * psiAt orbV67_1 (orbRoots67_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData67 2 rMat67_2 rMat67_2_spec _ _
    (rows_of_coords rMat67_2 w67 orbV67_1 orbM67_1_2 _ _
      (orbM67_1_2_spec _ (orbRoots67_1_eq m)) orbCoord67_1_2) i

/-- `a_3 = y` on the orbit. -/
def orbA67_1_3 : ℝ → ℝ := fun x ↦ x

/-- Multiplication by `a_3` in the basis `1, y, …` modulo `y^2 - y - 1`. -/
def orbM67_1_3 : Fin 2 → Fin 2 → ℤ := ![![0, 1], ![1, 1]]

theorem orbM67_1_3_spec (x : ℝ) (hx : x ^ 2 - x - 1 = 0) (k : Fin 2) :
    orbA67_1_3 x * x ^ (k : ℕ) = ∑ t, (orbM67_1_3 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA67_1_3 orbM67_1_3
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx

theorem orbCoord67_1_3 : ∀ i t, ∑ j, rMat67_3 i j * orbV67_1 t j =
    2 * (w67 i : ℤ) * ∑ k, orbM67_1_3 t k * orbV67_1 k i := by
  decide

/-- **`B(3) φ = a_3(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen67_1_3 (m : Fin 2) (i : Fin 6) :
    ∑ j, ((thetaData67.bQ 3 i j : ℚ) : ℝ) * (thetaData67.w j * psiAt orbV67_1 (orbRoots67_1 m) j) =
      orbA67_1_3 (orbRoots67_1 m) * (thetaData67.w i * psiAt orbV67_1 (orbRoots67_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData67 3 rMat67_3 rMat67_3_spec _ _
    (rows_of_coords rMat67_3 w67 orbV67_1 orbM67_1_3 _ _
      (orbM67_1_3_spec _ (orbRoots67_1_eq m)) orbCoord67_1_3) i

/-- `a_5 = -2 * y + 3` on the orbit. -/
def orbA67_1_5 : ℝ → ℝ := fun x ↦ -2 * x + 3

/-- Multiplication by `a_5` in the basis `1, y, …` modulo `y^2 - y - 1`. -/
def orbM67_1_5 : Fin 2 → Fin 2 → ℤ := ![![3, -2], ![-2, 1]]

theorem orbM67_1_5_spec (x : ℝ) (hx : x ^ 2 - x - 1 = 0) (k : Fin 2) :
    orbA67_1_5 x * x ^ (k : ℕ) = ∑ t, (orbM67_1_5 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA67_1_5 orbM67_1_5
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-2) * hx

theorem orbCoord67_1_5 : ∀ i t, ∑ j, rMat67_5 i j * orbV67_1 t j =
    2 * (w67 i : ℤ) * ∑ k, orbM67_1_5 t k * orbV67_1 k i := by
  decide

/-- **`B(5) φ = a_5(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen67_1_5 (m : Fin 2) (i : Fin 6) :
    ∑ j, ((thetaData67.bQ 5 i j : ℚ) : ℝ) * (thetaData67.w j * psiAt orbV67_1 (orbRoots67_1 m) j) =
      orbA67_1_5 (orbRoots67_1 m) * (thetaData67.w i * psiAt orbV67_1 (orbRoots67_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData67 5 rMat67_5 rMat67_5_spec _ _
    (rows_of_coords rMat67_5 w67 orbV67_1 orbM67_1_5 _ _
      (orbM67_1_5_spec _ (orbRoots67_1_eq m)) orbCoord67_1_5) i

/-- `a_7 = -y + 1` on the orbit. -/
def orbA67_1_7 : ℝ → ℝ := fun x ↦ -x + 1

/-- Multiplication by `a_7` in the basis `1, y, …` modulo `y^2 - y - 1`. -/
def orbM67_1_7 : Fin 2 → Fin 2 → ℤ := ![![1, -1], ![-1, 0]]

theorem orbM67_1_7_spec (x : ℝ) (hx : x ^ 2 - x - 1 = 0) (k : Fin 2) :
    orbA67_1_7 x * x ^ (k : ℕ) = ∑ t, (orbM67_1_7 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA67_1_7 orbM67_1_7
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx

theorem orbCoord67_1_7 : ∀ i t, ∑ j, rMat67_7 i j * orbV67_1 t j =
    2 * (w67 i : ℤ) * ∑ k, orbM67_1_7 t k * orbV67_1 k i := by
  decide

/-- **`B(7) φ = a_7(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen67_1_7 (m : Fin 2) (i : Fin 6) :
    ∑ j, ((thetaData67.bQ 7 i j : ℚ) : ℝ) * (thetaData67.w j * psiAt orbV67_1 (orbRoots67_1 m) j) =
      orbA67_1_7 (orbRoots67_1 m) * (thetaData67.w i * psiAt orbV67_1 (orbRoots67_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData67 7 rMat67_7 rMat67_7_spec _ _
    (rows_of_coords rMat67_7 w67 orbV67_1 orbM67_1_7 _ _
      (orbM67_1_7_spec _ (orbRoots67_1_eq m)) orbCoord67_1_7) i

/-- `a_11 = 1` on the orbit. -/
def orbA67_1_11 : ℝ → ℝ := fun _ ↦ 1

/-- Multiplication by `a_11` in the basis `1, y, …` modulo `y^2 - y - 1`. -/
def orbM67_1_11 : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![0, 1]]

theorem orbM67_1_11_spec (x : ℝ) (hx : x ^ 2 - x - 1 = 0) (k : Fin 2) :
    orbA67_1_11 x * x ^ (k : ℕ) = ∑ t, (orbM67_1_11 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA67_1_11 orbM67_1_11
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx

theorem orbCoord67_1_11 : ∀ i t, ∑ j, rMat67_11 i j * orbV67_1 t j =
    2 * (w67 i : ℤ) * ∑ k, orbM67_1_11 t k * orbV67_1 k i := by
  decide

/-- **`B(11) φ = a_11(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen67_1_11 (m : Fin 2) (i : Fin 6) :
    ∑ j, ((thetaData67.bQ 11 i j : ℚ) : ℝ) * (thetaData67.w j * psiAt orbV67_1 (orbRoots67_1 m) j) =
      orbA67_1_11 (orbRoots67_1 m) * (thetaData67.w i * psiAt orbV67_1 (orbRoots67_1 m) i) :=
  bQ_mulVec_eq_of_rows thetaData67 11 rMat67_11 rMat67_11_spec _ _
    (rows_of_coords rMat67_11 w67 orbV67_1 orbM67_1_11 _ _
      (orbM67_1_11_spec _ (orbRoots67_1_eq m)) orbCoord67_1_11) i

theorem orbV67_1_a0 (x : ℝ) : psiAt orbV67_1 x 0 = 2 := by
  unfold orbV67_1
  orbit_expand
  ring

theorem orbV67_1_a0_ne (x : ℝ) : psiAt orbV67_1 x 0 ≠ 0 := by
  rw [orbV67_1_a0]
  norm_num

theorem orbPsi67_1_ne_zero (m : Fin 2) : psiAt orbV67_1 (orbRoots67_1 m) ≠ 0 :=
  psiAt_ne_zero _ _ (orbV67_1_a0_ne _)

/-- **The newforms of the orbit**: the normalised theta series of `ψ(α)` at each root. -/
noncomputable def orbForm67_1 (m : Fin 2) : CuspForm ((Gamma0 67).map (mapGL ℝ)) 2 :=
  orbitForm thetaData67 (by norm_num) orbV67_1 orbV67_1_deg 0 (orbRoots67_1 m)

theorem orbForm67_1_ne_zero (m : Fin 2) : orbForm67_1 m ≠ 0 :=
  orbitForm_ne_zero thetaData67 _ orbV67_1 orbV67_1_deg 0 bQ67_one _ (orbV67_1_a0_ne _)

theorem coeff_one_orbForm67_1 (m : Fin 2) : (qExpansion 1 (orbForm67_1 m)).coeff 1 = 1 :=
  coeff_one_orbitForm thetaData67 _ orbV67_1 orbV67_1_deg 0 bQ67_one _ (orbV67_1_a0_ne _)

/-- The coefficient `a_2` of the orbit newform at `α` is `a_2(α)`. -/
theorem coeff_2_orbForm67_1 (m : Fin 2) :
    (qExpansion 1 (orbForm67_1 m)).coeff 2 = (orbA67_1_2 (orbRoots67_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData67 _ orbV67_1 orbV67_1_deg 0 2 _ _ (orbV67_1_a0_ne _)
    (orbEigen67_1_2 m 0)

/-- The coefficient `a_3` of the orbit newform at `α` is `a_3(α)`. -/
theorem coeff_3_orbForm67_1 (m : Fin 2) :
    (qExpansion 1 (orbForm67_1 m)).coeff 3 = (orbA67_1_3 (orbRoots67_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData67 _ orbV67_1 orbV67_1_deg 0 3 _ _ (orbV67_1_a0_ne _)
    (orbEigen67_1_3 m 0)

/-- The coefficient `a_5` of the orbit newform at `α` is `a_5(α)`. -/
theorem coeff_5_orbForm67_1 (m : Fin 2) :
    (qExpansion 1 (orbForm67_1 m)).coeff 5 = (orbA67_1_5 (orbRoots67_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData67 _ orbV67_1 orbV67_1_deg 0 5 _ _ (orbV67_1_a0_ne _)
    (orbEigen67_1_5 m 0)

/-- The coefficient `a_7` of the orbit newform at `α` is `a_7(α)`. -/
theorem coeff_7_orbForm67_1 (m : Fin 2) :
    (qExpansion 1 (orbForm67_1 m)).coeff 7 = (orbA67_1_7 (orbRoots67_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData67 _ orbV67_1 orbV67_1_deg 0 7 _ _ (orbV67_1_a0_ne _)
    (orbEigen67_1_7 m 0)

/-- The coefficient `a_11` of the orbit newform at `α` is `a_11(α)`. -/
theorem coeff_11_orbForm67_1 (m : Fin 2) :
    (qExpansion 1 (orbForm67_1 m)).coeff 11 = (orbA67_1_11 (orbRoots67_1 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData67 _ orbV67_1 orbV67_1_deg 0 11 _ _ (orbV67_1_a0_ne _)
    (orbEigen67_1_11 m 0)

/-- **The trace form of the orbit**: `Σ_α ⟨ψ(α), e⟩² = 0` iff every conjugate amplitude vanishes. -/
theorem orbTrace67_1 (e : Fin 6 → ℕ) :
    ∑ m, (psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ))) ^ 2 = 0 ↔
      ∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  rw [sum_sq_psiAt_natCast_eq_zero_iff _ orbRoots67_1_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots67_1_injective]

/-- **Galois conjugation**: one newform of the orbit has `e` on its hyperplane iff both do. -/
theorem orbOne67_1 (e : Fin 6 → ℕ) (m₀ : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m₀) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 ↔
      ∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  rw [psiAt_natCast_eq_zero_iff_of_irrational _ (irrational_orbRoots67_1 m₀),
    forall_psiAt_natCast_eq_zero_iff _ orbRoots67_1_injective]

/-! ### The orbit `y^2 - y - 1` (`w_67 = +1`, root number `-1`) -/

/-- **The Brandt eigenvector of the orbit** in the basis `1, y, …`: `ψ(y) = Σ_k y^k v_k`. -/
def orbV67_2 : Fin 2 → Fin 6 → ℤ := ![![0, 0, 1, -1, -1, 1], ![0, 0, 0, 0, 1, -1]]

theorem orbV67_2_deg : ∀ k, ∑ j, orbV67_2 k j = 0 := by decide

/-- **The two newforms of the orbit**: the real roots `(1 ± √5)/2` of `y^2 - y - 1`. -/
noncomputable def orbRoots67_2 : Fin 2 → ℝ := quadRoots (1) 5

theorem orbRoots67_2_eq (m : Fin 2) : orbRoots67_2 m ^ 2 - orbRoots67_2 m - 1 = 0 := by
  have h := quadRoots_eq_int (1) 5 (-1) (by norm_num) m
  simp only [orbRoots67_2]
  push_cast at h
  linear_combination h

theorem orbRoots67_2_injective : Function.Injective orbRoots67_2 := quadRoots_injective (1) (by norm_num)

theorem irrational_orbRoots67_2 (m : Fin 2) : Irrational (orbRoots67_2 m) :=
  irrational_quadRoots (1) (by norm_num) m

/-- `a_2 = y - 2` on the orbit. -/
def orbA67_2_2 : ℝ → ℝ := fun x ↦ x - 2

/-- Multiplication by `a_2` in the basis `1, y, …` modulo `y^2 - y - 1`. -/
def orbM67_2_2 : Fin 2 → Fin 2 → ℤ := ![![-2, 1], ![1, -1]]

theorem orbM67_2_2_spec (x : ℝ) (hx : x ^ 2 - x - 1 = 0) (k : Fin 2) :
    orbA67_2_2 x * x ^ (k : ℕ) = ∑ t, (orbM67_2_2 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA67_2_2 orbM67_2_2
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (1) * hx

theorem orbCoord67_2_2 : ∀ i t, ∑ j, rMat67_2 i j * orbV67_2 t j =
    2 * (w67 i : ℤ) * ∑ k, orbM67_2_2 t k * orbV67_2 k i := by
  decide

/-- **`B(2) φ = a_2(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen67_2_2 (m : Fin 2) (i : Fin 6) :
    ∑ j, ((thetaData67.bQ 2 i j : ℚ) : ℝ) * (thetaData67.w j * psiAt orbV67_2 (orbRoots67_2 m) j) =
      orbA67_2_2 (orbRoots67_2 m) * (thetaData67.w i * psiAt orbV67_2 (orbRoots67_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData67 2 rMat67_2 rMat67_2_spec _ _
    (rows_of_coords rMat67_2 w67 orbV67_2 orbM67_2_2 _ _
      (orbM67_2_2_spec _ (orbRoots67_2_eq m)) orbCoord67_2_2) i

/-- `a_3 = -y - 1` on the orbit. -/
def orbA67_2_3 : ℝ → ℝ := fun x ↦ -x - 1

/-- Multiplication by `a_3` in the basis `1, y, …` modulo `y^2 - y - 1`. -/
def orbM67_2_3 : Fin 2 → Fin 2 → ℤ := ![![-1, -1], ![-1, -2]]

theorem orbM67_2_3_spec (x : ℝ) (hx : x ^ 2 - x - 1 = 0) (k : Fin 2) :
    orbA67_2_3 x * x ^ (k : ℕ) = ∑ t, (orbM67_2_3 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA67_2_3 orbM67_2_3
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-1) * hx

theorem orbCoord67_2_3 : ∀ i t, ∑ j, rMat67_3 i j * orbV67_2 t j =
    2 * (w67 i : ℤ) * ∑ k, orbM67_2_3 t k * orbV67_2 k i := by
  decide

/-- **`B(3) φ = a_3(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen67_2_3 (m : Fin 2) (i : Fin 6) :
    ∑ j, ((thetaData67.bQ 3 i j : ℚ) : ℝ) * (thetaData67.w j * psiAt orbV67_2 (orbRoots67_2 m) j) =
      orbA67_2_3 (orbRoots67_2 m) * (thetaData67.w i * psiAt orbV67_2 (orbRoots67_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData67 3 rMat67_3 rMat67_3_spec _ _
    (rows_of_coords rMat67_3 w67 orbV67_2 orbM67_2_3 _ _
      (orbM67_2_3_spec _ (orbRoots67_2_eq m)) orbCoord67_2_3) i

/-- `a_5 = -3` on the orbit. -/
def orbA67_2_5 : ℝ → ℝ := fun _ ↦ -3

/-- Multiplication by `a_5` in the basis `1, y, …` modulo `y^2 - y - 1`. -/
def orbM67_2_5 : Fin 2 → Fin 2 → ℤ := ![![-3, 0], ![0, -3]]

theorem orbM67_2_5_spec (x : ℝ) (hx : x ^ 2 - x - 1 = 0) (k : Fin 2) :
    orbA67_2_5 x * x ^ (k : ℕ) = ∑ t, (orbM67_2_5 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA67_2_5 orbM67_2_5
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (0) * hx

theorem orbCoord67_2_5 : ∀ i t, ∑ j, rMat67_5 i j * orbV67_2 t j =
    2 * (w67 i : ℤ) * ∑ k, orbM67_2_5 t k * orbV67_2 k i := by
  decide

/-- **`B(5) φ = a_5(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen67_2_5 (m : Fin 2) (i : Fin 6) :
    ∑ j, ((thetaData67.bQ 5 i j : ℚ) : ℝ) * (thetaData67.w j * psiAt orbV67_2 (orbRoots67_2 m) j) =
      orbA67_2_5 (orbRoots67_2 m) * (thetaData67.w i * psiAt orbV67_2 (orbRoots67_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData67 5 rMat67_5 rMat67_5_spec _ _
    (rows_of_coords rMat67_5 w67 orbV67_2 orbM67_2_5 _ _
      (orbM67_2_5_spec _ (orbRoots67_2_eq m)) orbCoord67_2_5) i

/-- `a_7 = 3 * y - 2` on the orbit. -/
def orbA67_2_7 : ℝ → ℝ := fun x ↦ 3 * x - 2

/-- Multiplication by `a_7` in the basis `1, y, …` modulo `y^2 - y - 1`. -/
def orbM67_2_7 : Fin 2 → Fin 2 → ℤ := ![![-2, 3], ![3, 1]]

theorem orbM67_2_7_spec (x : ℝ) (hx : x ^ 2 - x - 1 = 0) (k : Fin 2) :
    orbA67_2_7 x * x ^ (k : ℕ) = ∑ t, (orbM67_2_7 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA67_2_7 orbM67_2_7
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (3) * hx

theorem orbCoord67_2_7 : ∀ i t, ∑ j, rMat67_7 i j * orbV67_2 t j =
    2 * (w67 i : ℤ) * ∑ k, orbM67_2_7 t k * orbV67_2 k i := by
  decide

/-- **`B(7) φ = a_7(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen67_2_7 (m : Fin 2) (i : Fin 6) :
    ∑ j, ((thetaData67.bQ 7 i j : ℚ) : ℝ) * (thetaData67.w j * psiAt orbV67_2 (orbRoots67_2 m) j) =
      orbA67_2_7 (orbRoots67_2 m) * (thetaData67.w i * psiAt orbV67_2 (orbRoots67_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData67 7 rMat67_7 rMat67_7_spec _ _
    (rows_of_coords rMat67_7 w67 orbV67_2 orbM67_2_7 _ _
      (orbM67_2_7_spec _ (orbRoots67_2_eq m)) orbCoord67_2_7) i

/-- `a_11 = -2 * y + 1` on the orbit. -/
def orbA67_2_11 : ℝ → ℝ := fun x ↦ -2 * x + 1

/-- Multiplication by `a_11` in the basis `1, y, …` modulo `y^2 - y - 1`. -/
def orbM67_2_11 : Fin 2 → Fin 2 → ℤ := ![![1, -2], ![-2, -1]]

theorem orbM67_2_11_spec (x : ℝ) (hx : x ^ 2 - x - 1 = 0) (k : Fin 2) :
    orbA67_2_11 x * x ^ (k : ℕ) = ∑ t, (orbM67_2_11 t k : ℝ) * x ^ (t : ℕ) := by
  unfold orbA67_2_11 orbM67_2_11
  fin_cases k
  · orbit_expand
    linear_combination (0) * hx
  · orbit_expand
    linear_combination (-2) * hx

theorem orbCoord67_2_11 : ∀ i t, ∑ j, rMat67_11 i j * orbV67_2 t j =
    2 * (w67 i : ℤ) * ∑ k, orbM67_2_11 t k * orbV67_2 k i := by
  decide

/-- **`B(11) φ = a_11(α) φ`** at every root `α` of the orbit, `φ_j = w_j ψ(α)_j`. -/
theorem orbEigen67_2_11 (m : Fin 2) (i : Fin 6) :
    ∑ j, ((thetaData67.bQ 11 i j : ℚ) : ℝ) * (thetaData67.w j * psiAt orbV67_2 (orbRoots67_2 m) j) =
      orbA67_2_11 (orbRoots67_2 m) * (thetaData67.w i * psiAt orbV67_2 (orbRoots67_2 m) i) :=
  bQ_mulVec_eq_of_rows thetaData67 11 rMat67_11 rMat67_11_spec _ _
    (rows_of_coords rMat67_11 w67 orbV67_2 orbM67_2_11 _ _
      (orbM67_2_11_spec _ (orbRoots67_2_eq m)) orbCoord67_2_11) i

theorem orbV67_2_a0 (x : ℝ) : psiAt orbV67_2 x 2 = 1 := by
  unfold orbV67_2
  orbit_expand
  ring

theorem orbV67_2_a0_ne (x : ℝ) : psiAt orbV67_2 x 2 ≠ 0 := by
  rw [orbV67_2_a0]
  norm_num

theorem orbPsi67_2_ne_zero (m : Fin 2) : psiAt orbV67_2 (orbRoots67_2 m) ≠ 0 :=
  psiAt_ne_zero _ _ (orbV67_2_a0_ne _)

/-- **The newforms of the orbit**: the normalised theta series of `ψ(α)` at each root. -/
noncomputable def orbForm67_2 (m : Fin 2) : CuspForm ((Gamma0 67).map (mapGL ℝ)) 2 :=
  orbitForm thetaData67 (by norm_num) orbV67_2 orbV67_2_deg 2 (orbRoots67_2 m)

theorem orbForm67_2_ne_zero (m : Fin 2) : orbForm67_2 m ≠ 0 :=
  orbitForm_ne_zero thetaData67 _ orbV67_2 orbV67_2_deg 2 bQ67_one _ (orbV67_2_a0_ne _)

theorem coeff_one_orbForm67_2 (m : Fin 2) : (qExpansion 1 (orbForm67_2 m)).coeff 1 = 1 :=
  coeff_one_orbitForm thetaData67 _ orbV67_2 orbV67_2_deg 2 bQ67_one _ (orbV67_2_a0_ne _)

/-- The coefficient `a_2` of the orbit newform at `α` is `a_2(α)`. -/
theorem coeff_2_orbForm67_2 (m : Fin 2) :
    (qExpansion 1 (orbForm67_2 m)).coeff 2 = (orbA67_2_2 (orbRoots67_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData67 _ orbV67_2 orbV67_2_deg 2 2 _ _ (orbV67_2_a0_ne _)
    (orbEigen67_2_2 m 2)

/-- The coefficient `a_3` of the orbit newform at `α` is `a_3(α)`. -/
theorem coeff_3_orbForm67_2 (m : Fin 2) :
    (qExpansion 1 (orbForm67_2 m)).coeff 3 = (orbA67_2_3 (orbRoots67_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData67 _ orbV67_2 orbV67_2_deg 2 3 _ _ (orbV67_2_a0_ne _)
    (orbEigen67_2_3 m 2)

/-- The coefficient `a_5` of the orbit newform at `α` is `a_5(α)`. -/
theorem coeff_5_orbForm67_2 (m : Fin 2) :
    (qExpansion 1 (orbForm67_2 m)).coeff 5 = (orbA67_2_5 (orbRoots67_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData67 _ orbV67_2 orbV67_2_deg 2 5 _ _ (orbV67_2_a0_ne _)
    (orbEigen67_2_5 m 2)

/-- The coefficient `a_7` of the orbit newform at `α` is `a_7(α)`. -/
theorem coeff_7_orbForm67_2 (m : Fin 2) :
    (qExpansion 1 (orbForm67_2 m)).coeff 7 = (orbA67_2_7 (orbRoots67_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData67 _ orbV67_2 orbV67_2_deg 2 7 _ _ (orbV67_2_a0_ne _)
    (orbEigen67_2_7 m 2)

/-- The coefficient `a_11` of the orbit newform at `α` is `a_11(α)`. -/
theorem coeff_11_orbForm67_2 (m : Fin 2) :
    (qExpansion 1 (orbForm67_2 m)).coeff 11 = (orbA67_2_11 (orbRoots67_2 m) : ℂ) :=
  coeff_orbitForm_of_eigen thetaData67 _ orbV67_2 orbV67_2_deg 2 11 _ _ (orbV67_2_a0_ne _)
    (orbEigen67_2_11 m 2)

/-- **The trace form of the orbit**: `Σ_α ⟨ψ(α), e⟩² = 0` iff every conjugate amplitude vanishes. -/
theorem orbTrace67_2 (e : Fin 6 → ℕ) :
    ∑ m, (psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ))) ^ 2 = 0 ↔
      ∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  rw [sum_sq_psiAt_natCast_eq_zero_iff _ orbRoots67_2_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots67_2_injective]

/-- **Galois conjugation**: one newform of the orbit has `e` on its hyperplane iff both do. -/
theorem orbOne67_2 (e : Fin 6 → ℕ) (m₀ : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m₀) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 ↔
      ∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  rw [psiAt_natCast_eq_zero_iff_of_irrational _ (irrational_orbRoots67_2 m₀),
    forall_psiAt_natCast_eq_zero_iff _ orbRoots67_2_injective]

/-- The orbit is odd under the mirror `σ = mirror67` (`w_67 = +1`). -/
theorem orbV67_2_odd : ∀ k j, orbV67_2 k (mirror67 j) = -orbV67_2 k j := by decide

/-- **An odd orbit contains every mirror-invariant `e`** in all its hyperplanes. -/
theorem orbOdd67_2 (e : Fin 6 → ℕ) (he : e ∘ mirror67 = e) (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 :=
  psiAt_natCast_eq_zero_of_odd orbV67_2 mirror67_involutive orbV67_2_odd e he _

/-! ### The equilibrium line and the eigenbasis -/

/-- The rational eigenvectors and the orbit vectors `v_k`. -/
def orbInt67 : Fin 5 → Fin 6 → ℤ := ![psi67_0, orbV67_1 0, orbV67_1 1, orbV67_2 0, orbV67_2 1]

theorem orbInt67_deg : ∀ k, ∑ j, orbInt67 k j = 0 := by decide

/-- The spanning certificate: `Σ_k X_ik orbInt_k = 10 (δ_i − δ_0)`. -/
def orbX67 : Fin 6 → Fin 5 → ℤ := ![![0, 0, 0, 0, 0], ![-2, -4, -2, 0, 0], ![-4, -3, -4, 5, 5], ![-4, -3, -4, -5, -5], ![-6, -2, -1, 0, 5], ![-6, -2, -1, 0, -5]]

theorem orbCert67 : ∀ i j, ∑ k, orbX67 i k * orbInt67 k j =
    10 * ((if j = i then 1 else 0) - if j = 0 then 1 else 0) := by
  decide

/-- **The equilibrium line from the amplitudes**: `e` is constant iff `⟨u, e⟩ = 0` for every
rational eigenvector and every orbit vector `v_k`. -/
theorem mem_eisLine_iff_amps_67 (e : Fin 6 → ℕ) :
    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 6 → ℚ)) ↔
      ∀ k, ∑ j, orbInt67 k j * (e j : ℤ) = 0 := by
  rw [mem_eisLine_iff_of_span (fun k j ↦ (orbInt67 k j : ℚ))
    (fun k ↦ intCast_mem_degZero (orbInt67_deg k))
    (degZero_le_span_of_cert orbInt67 0 orbX67 10 (by norm_num) orbCert67)]
  exact forall_congr' fun k ↦ natCast_dotProduct_eq_zero_iff (orbInt67 k) e

/-- **The equilibrium line is cut out by every newform of level 67, Galois conjugates included**:
`e` is constant iff `⟨ψ_g, e⟩ = 0` for every newform `g`. -/
theorem mem_eisLine_iff_orbits_67 (e : Fin 6 → ℕ) :
    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 6 → ℚ)) ↔
      ∑ j, psi67_0 j * (e j : ℤ) = 0 ∧
      (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) ∧
      (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) := by
  rw [mem_eisLine_iff_amps_67,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots67_1_injective,
    forall_psiAt_natCast_eq_zero_iff _ orbRoots67_2_injective]
  constructor
  · intro h
    exact ⟨h 0,
      (fun k ↦ by fin_cases k; exacts [h 1, h 2]),
      (fun k ↦ by fin_cases k; exacts [h 3, h 4])⟩
  · rintro ⟨h0, h1, h2⟩ k
    fin_cases k
    exacts [h0, h1 0, h1 1, h2 0, h2 1]

/-- **The 5 cusp eigenvectors over `ℝ`**: the rational ones and `ψ(α)` at every root of every orbit. -/
noncomputable def cuspBasis67 : Fin 5 → Fin 6 → ℝ :=
  ![fun j ↦ (psi67_0 j : ℝ),
    psiAt orbV67_1 (orbRoots67_1 0),
    psiAt orbV67_1 (orbRoots67_1 1),
    psiAt orbV67_2 (orbRoots67_2 0),
    psiAt orbV67_2 (orbRoots67_2 1)]

theorem cuspBasis67_deg : ∀ k, cuspBasis67 k ∈ (degZero : Submodule ℝ (Fin 6 → ℝ)) := by
  intro k
  rw [mem_degZero]
  fin_cases k
  · exact (show ∑ j, (psi67_0 j : ℝ) = 0 by exact_mod_cast (by decide : ∑ j, psi67_0 j = 0))
  · exact sum_psiAt orbV67_1 orbV67_1_deg (orbRoots67_1 0)
  · exact sum_psiAt orbV67_1 orbV67_1_deg (orbRoots67_1 1)
  · exact sum_psiAt orbV67_2 orbV67_2_deg (orbRoots67_2 0)
  · exact sum_psiAt orbV67_2 orbV67_2_deg (orbRoots67_2 1)

theorem orbRange67_1 : Set.range (fun m ↦ psiAt orbV67_1 (orbRoots67_1 m)) ⊆
    Set.range cuspBasis67 := by
  rintro _ ⟨m, rfl⟩
  fin_cases m
  exacts [⟨1, rfl⟩, ⟨2, rfl⟩]

theorem orbRange67_2 : Set.range (fun m ↦ psiAt orbV67_2 (orbRoots67_2 m)) ⊆
    Set.range cuspBasis67 := by
  rintro _ ⟨m, rfl⟩
  fin_cases m
  exacts [⟨3, rfl⟩, ⟨4, rfl⟩]

theorem degZero_le_span_cuspBasis67 :
    (degZero : Submodule ℝ (Fin 6 → ℝ)) ≤ Submodule.span ℝ (Set.range cuspBasis67) := by
  refine degZero_le_span_of_cert_of_mem cuspBasis67 orbInt67 0 orbX67 10 (by norm_num)
    orbCert67 fun k ↦ ?_
  fin_cases k
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.span_mono (orbRange67_1)
      (mem_span_psiAt orbV67_1 orbRoots67_1_injective 0)
  · exact Submodule.span_mono (orbRange67_1)
      (mem_span_psiAt orbV67_1 orbRoots67_1_injective 1)
  · exact Submodule.span_mono (orbRange67_2)
      (mem_span_psiAt orbV67_2 orbRoots67_2_injective 0)
  · exact Submodule.span_mono (orbRange67_2)
      (mem_span_psiAt orbV67_2 orbRoots67_2_injective 1)

/-- **The equilibrium line is the intersection of the 5 hyperplanes `ψ_g^⊥`**, `g` running
over all newforms of level 67, Galois conjugates included. -/
theorem eisLine_eq_iInf_67 :
    (eisLine : Submodule ℝ (Fin 6 → ℝ)) = ⨅ k, hyperplane (cuspBasis67 k) :=
  eisLine_eq_iInf_hyperplane cuspBasis67 cuspBasis67_deg degZero_le_span_cuspBasis67

/-- **The full eigenbasis**: the Eisenstein vector `ψ_E = 1/w` (`φ_E = 1`, row sums
`ThetaBrandtData.rowSum`) and the 5 cusp eigenvectors. -/
noncomputable def eigBasis67 : Fin 6 → Fin 6 → ℝ := Fin.cons (fun j ↦ ((w67 j : ℝ))⁻¹) cuspBasis67

/-- **The eigenvectors span `ℝ^6`.** -/
theorem span_eigBasis67 : Submodule.span ℝ (Set.range eigBasis67) = ⊤ := by
  refine eq_top_of_degZero_le (degZero_le_span_cuspBasis67.trans (Submodule.span_mono ?_))
    (Submodule.subset_span ⟨0, rfl⟩) ?_
  · rintro _ ⟨k, rfl⟩
    exact ⟨k.succ, rfl⟩
  · refine (Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty).ne'
    exact inv_pos.mpr (by exact_mod_cast w67_pos' j)

/-- **For a mirror-invariant `e`, the orbits with `w_67 = −1` cut out the equilibrium line.** -/
theorem mem_eisLine_iff_of_mirror_67 (e : Fin 6 → ℕ) (he : e ∘ mirror67 = e) :
    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 6 → ℚ)) ↔
      ∑ j, psi67_0 j * (e j : ℤ) = 0 ∧
      (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) := by
  rw [mem_eisLine_iff_orbits_67]
  have hodd : (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) :=
    orbOdd67_2 e he
  tauto

/-! ### The Gross points of the corpus's lists -/

/-- `⟨ψ(x), e(-4)⟩ = 4` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_neg_four (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-4) j : ℝ)) = 4 := by
  rw [emb67_neg_four]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-4)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = 4`. -/
theorem orbOff67_1_neg_four (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-4) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_neg_four]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination h
  norm_num at this

/-- `⟨ψ(x), e(-4)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_neg_four (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-4) j : ℝ)) = 0 := by
  rw [emb67_neg_four]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-4)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_neg_four (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-4) j : ℝ)) = 0 :=
  orbAmp67_2_neg_four _

/-- **`D = -4`**: `e = (2, 0, 0, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_neg_four :
    ∑ j, psi67_0 j * (emb67 (-4) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-4) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-4) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_neg_four]; decide),
    orbOff67_1_neg_four,
    orbOn67_2_neg_four⟩

/-- `⟨ψ(x), e(-19)⟩ = 4 * x - 8` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_m19 (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-19) j : ℝ)) = 4 * x - 8 := by
  rw [emb67_m19]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-19)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = 4 * x - 8`. -/
theorem orbOff67_1_m19 (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-19) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_m19]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination (-orbRoots67_1 m - 1) * h +
      (4) * orbRoots67_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-19)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_m19 (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-19) j : ℝ)) = 0 := by
  rw [emb67_m19]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-19)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_m19 (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-19) j : ℝ)) = 0 :=
  orbAmp67_2_m19 _

/-- **`D = -19`**: `e = (0, 2, 0, 0, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_m19 :
    ∑ j, psi67_0 j * (emb67 (-19) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-19) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-19) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_m19]; decide),
    orbOff67_1_m19,
    orbOn67_2_m19⟩

/-- `⟨ψ(x), e(-23)⟩ = -4 * x - 4` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_m23 (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-23) j : ℝ)) = -4 * x - 4 := by
  rw [emb67_m23]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-23)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = -4 * x - 4`. -/
theorem orbOff67_1_m23 (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-23) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_m23]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination (orbRoots67_1 m - 2) * h +
      (4) * orbRoots67_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-23)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_m23 (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-23) j : ℝ)) = 0 := by
  rw [emb67_m23]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-23)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_m23 (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-23) j : ℝ)) = 0 :=
  orbAmp67_2_m23 _

/-- **`D = -23`**: `e = (0, 2, 2, 2, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_m23 :
    ∑ j, psi67_0 j * (emb67 (-23) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-23) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-23) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_m23]; decide),
    orbOff67_1_m23,
    orbOn67_2_m23⟩

/-- `⟨ψ(x), e(-47)⟩ = -4` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_m47 (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-47) j : ℝ)) = -4 := by
  rw [emb67_m47]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-47)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = -4`. -/
theorem orbOff67_1_m47 (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-47) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_m47]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination (-1) * h
  norm_num at this

/-- `⟨ψ(x), e(-47)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_m47 (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-47) j : ℝ)) = 0 := by
  rw [emb67_m47]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-47)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_m47 (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-47) j : ℝ)) = 0 :=
  orbAmp67_2_m47 _

/-- **`D = -47`**: `e = (0, 2, 2, 2, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_m47 :
    ∑ j, psi67_0 j * (emb67 (-47) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-47) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-47) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_m47]; decide),
    orbOff67_1_m47,
    orbOn67_2_m47⟩

/-- `⟨ψ(x), e(-59)⟩ = 8 * x - 8` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_m59 (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-59) j : ℝ)) = 8 * x - 8 := by
  rw [emb67_m59]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-59)⟩ ≠ 0` at every root: `U A + V P = 8` with `A = 8 * x - 8`. -/
theorem orbOff67_1_m59 (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-59) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_m59]
  intro h
  have : (8 : ℝ) = 0 := by
    linear_combination (orbRoots67_1 m) * h +
      (-8) * orbRoots67_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-59)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_m59 (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-59) j : ℝ)) = 0 := by
  rw [emb67_m59]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-59)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_m59 (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-59) j : ℝ)) = 0 :=
  orbAmp67_2_m59 _

/-- **`D = -59`**: `e = (0, 2, 0, 0, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_m59 :
    ∑ j, psi67_0 j * (emb67 (-59) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-59) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-59) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_m59]; decide),
    orbOff67_1_m59,
    orbOn67_2_m59⟩

/-- `⟨ψ(x), e(-71)⟩ = 4 * x - 4` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_m71 (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-71) j : ℝ)) = 4 * x - 4 := by
  rw [emb67_m71]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-71)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = 4 * x - 4`. -/
theorem orbOff67_1_m71 (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-71) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_m71]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination (orbRoots67_1 m) * h +
      (-4) * orbRoots67_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-71)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_m71 (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-71) j : ℝ)) = 0 := by
  rw [emb67_m71]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-71)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_m71 (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-71) j : ℝ)) = 0 :=
  orbAmp67_2_m71 _

/-- **`D = -71`**: `e = (4, 4, 2, 2, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_m71 :
    ∑ j, psi67_0 j * (emb67 (-71) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-71) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-71) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_m71]; decide),
    orbOff67_1_m71,
    orbOn67_2_m71⟩

/-- `⟨ψ(x), e(-83)⟩ = 4 * x + 8` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_m83 (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-83) j : ℝ)) = 4 * x + 8 := by
  rw [emb67_m83]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-83)⟩ ≠ 0` at every root: `U A + V P = 20` with `A = 4 * x + 8`. -/
theorem orbOff67_1_m83 (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-83) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_m83]
  intro h
  have : (20 : ℝ) = 0 := by
    linear_combination (-orbRoots67_1 m + 3) * h +
      (4) * orbRoots67_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-83)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_m83 (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-83) j : ℝ)) = 0 := by
  rw [emb67_m83]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-83)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_m83 (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-83) j : ℝ)) = 0 :=
  orbAmp67_2_m83 _

/-- **`D = -83`**: `e = (4, 0, 0, 0, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_m83 :
    ∑ j, psi67_0 j * (emb67 (-83) j : ℤ) = 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-83) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-83) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_m83]; decide),
    orbOff67_1_m83,
    orbOn67_2_m83⟩

/-- `⟨ψ(x), e(-103)⟩ = -4` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_m103 (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-103) j : ℝ)) = -4 := by
  rw [emb67_m103]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-103)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = -4`. -/
theorem orbOff67_1_m103 (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-103) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_m103]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination (-1) * h
  norm_num at this

/-- `⟨ψ(x), e(-103)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_m103 (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-103) j : ℝ)) = 0 := by
  rw [emb67_m103]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-103)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_m103 (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-103) j : ℝ)) = 0 :=
  orbAmp67_2_m103 _

/-- **`D = -103`**: `e = (4, 4, 2, 2, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_m103 :
    ∑ j, psi67_0 j * (emb67 (-103) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-103) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-103) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_m103]; decide),
    orbOff67_1_m103,
    orbOn67_2_m103⟩

/-- `⟨ψ(x), e(-107)⟩ = -4 * x - 4` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_m107 (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-107) j : ℝ)) = -4 * x - 4 := by
  rw [emb67_m107]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-107)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = -4 * x - 4`. -/
theorem orbOff67_1_m107 (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-107) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_m107]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination (orbRoots67_1 m - 2) * h +
      (4) * orbRoots67_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-107)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_m107 (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-107) j : ℝ)) = 0 := by
  rw [emb67_m107]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-107)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_m107 (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-107) j : ℝ)) = 0 :=
  orbAmp67_2_m107 _

/-- **`D = -107`**: `e = (0, 2, 2, 2, 0, 0)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_m107 :
    ∑ j, psi67_0 j * (emb67 (-107) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-107) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-107) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_m107]; decide),
    orbOff67_1_m107,
    orbOn67_2_m107⟩

/-- `⟨ψ(x), e(-127)⟩ = -4` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_m127 (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-127) j : ℝ)) = -4 := by
  rw [emb67_m127]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-127)⟩ ≠ 0` at every root: `U A + V P = 4` with `A = -4`. -/
theorem orbOff67_1_m127 (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-127) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_m127]
  intro h
  have : (4 : ℝ) = 0 := by
    linear_combination (-1) * h
  norm_num at this

/-- `⟨ψ(x), e(-127)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_m127 (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-127) j : ℝ)) = 0 := by
  rw [emb67_m127]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-127)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_m127 (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-127) j : ℝ)) = 0 :=
  orbAmp67_2_m127 _

/-- **`D = -127`**: `e = (0, 2, 2, 2, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_m127 :
    ∑ j, psi67_0 j * (emb67 (-127) j : ℤ) ≠ 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-127) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-127) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_m127]; decide),
    orbOff67_1_m127,
    orbOn67_2_m127⟩

/-- `⟨ψ(x), e(-131)⟩ = -4 * x + 12` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_1_m131 (x : ℝ) :
    psiAt orbV67_1 x ⬝ᵥ (fun j ↦ (emb67 (-131) j : ℝ)) = -4 * x + 12 := by
  rw [emb67_m131]
  unfold orbV67_1
  orbit_expand
  ring

/-- `⟨ψ(α), e(-131)⟩ ≠ 0` at every root: `U A + V P = 20` with `A = -4 * x + 12`. -/
theorem orbOff67_1_m131 (m : Fin 2) :
    psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-131) j : ℝ)) ≠ 0 := by
  rw [orbAmp67_1_m131]
  intro h
  have : (20 : ℝ) = 0 := by
    linear_combination (orbRoots67_1 m + 2) * h +
      (4) * orbRoots67_1_eq m
  norm_num at this

/-- `⟨ψ(x), e(-131)⟩ = 0` on the orbit `y^2 - y - 1`. -/
theorem orbAmp67_2_m131 (x : ℝ) :
    psiAt orbV67_2 x ⬝ᵥ (fun j ↦ (emb67 (-131) j : ℝ)) = 0 := by
  rw [emb67_m131]
  unfold orbV67_2
  orbit_expand
  ring

/-- `⟨ψ(α), e(-131)⟩ = 0` at every root of `y^2 - y - 1`. -/
theorem orbOn67_2_m131 (m : Fin 2) :
    psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-131) j : ℝ)) = 0 :=
  orbAmp67_2_m131 _

/-- **`D = -131`**: `e = (4, 0, 2, 2, 2, 2)`; the hyperplanes containing `e(D)`. -/
theorem orbHyper67_m131 :
    ∑ j, psi67_0 j * (emb67 (-131) j : ℤ) = 0 ∧
    (∀ m, psiAt orbV67_1 (orbRoots67_1 m) ⬝ᵥ (fun j ↦ (emb67 (-131) j : ℝ)) ≠ 0) ∧
    (∀ m, psiAt orbV67_2 (orbRoots67_2 m) ⬝ᵥ (fun j ↦ (emb67 (-131) j : ℝ)) = 0) :=
  ⟨(by rw [emb67_m131]; decide),
    orbOff67_1_m131,
    orbOn67_2_m131⟩

/-! ### The L-function side -/

/-- **Gross's point at the equilibrium ⟺ every central product vanishes** (level 67): for
every negative fundamental `D` with `χ_D(67) = −1`, with Gross's Proposition 6.4 for `c_D` and
Gross's formula for every orbit newform (`GrossFormulaReal`, named hypotheses: B. Gross 1987,
Prop. 11.2 and Cor. 11.6, for every newform of prime level), `e(D)` lies on the equilibrium
line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g` of level 67. -/
theorem mem_eisLine_iff_L_67 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 67 latAll67 hD_fund (grossPoint w67 (emb67 D)))
    (hG1 : ∀ m, GrossFormulaReal (orbForm67_1 m) hD_fund w67
      (psiAt orbV67_1 (orbRoots67_1 m)) (emb67 D))
    (hG2 : ∀ m, GrossFormulaReal (orbForm67_2 m) hD_fund w67
      (psiAt orbV67_2 (orbRoots67_2 m)) (emb67 D)) :
    (fun i ↦ (emb67 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 6 → ℚ)) ↔
      ModularForm.L two_pos cusp67 1 * ModularForm.L two_pos (twistChiD 67 hD_fund cusp67) 1 = 0 ∧
      (∀ m, ModularForm.L two_pos (orbForm67_1 m) 1 *
        ModularForm.L two_pos (twistChiD 67 hD_fund (orbForm67_1 m)) 1 = 0) ∧
      (∀ m, ModularForm.L two_pos (orbForm67_2 m) 1 *
        ModularForm.L two_pos (twistChiD 67 hD_fund (orbForm67_2 m)) 1 = 0) := by
  rw [mem_eisLine_iff_orbits_67, mul_eq_zero_iff_mem_hyperplane_67 hD_neg hD_fund hχ hP,
    natCast_mem_hyperplane_iff]
  exact and_congr Iff.rfl (and_congr (forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm67_1_ne_zero m)
        hD_neg.ne w67_pos' (orbPsi67_1_ne_zero m) (hG1 m)).symm)
    ((forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm67_2_ne_zero m)
        hD_neg.ne w67_pos' (orbPsi67_2_ne_zero m) (hG2 m)).symm)))

/-- **At a mirror-invariant Gross point, the equilibrium is the vanishing of the central
products of the newforms with `w_67 = −1`** (level 67): for every negative fundamental `D`
with `e(D) ∘ σ = e(D)`, given Gross's formula for every orbit newform with `w_67 = −1`
(`GrossFormulaReal`, named hypotheses: B. Gross 1987, Prop. 11.2 and Cor. 11.6, true when
`χ_D(67) = −1`) and Gross's Proposition 6.4 for `c_D`, `e(D)` lies on the equilibrium line
iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for each of these newforms. The newforms with `w_67 = +1`
are odd under the mirror (`mem_eisLine_iff_of_mirror_67`) and drop out. -/
theorem mem_eisLine_iff_L_of_mirror_67 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 67 latAll67 hD_fund (grossPoint w67 (emb67 D)))
    (hG1 : ∀ m, GrossFormulaReal (orbForm67_1 m) hD_fund w67
      (psiAt orbV67_1 (orbRoots67_1 m)) (emb67 D))
    (he : emb67 D ∘ mirror67 = emb67 D) :
    (fun i ↦ (emb67 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 6 → ℚ)) ↔
      ModularForm.L two_pos cusp67 1 * ModularForm.L two_pos (twistChiD 67 hD_fund cusp67) 1 = 0 ∧
      (∀ m, ModularForm.L two_pos (orbForm67_1 m) 1 *
        ModularForm.L two_pos (twistChiD 67 hD_fund (orbForm67_1 m)) 1 = 0) := by
  rw [mem_eisLine_iff_of_mirror_67 _ he, mul_eq_zero_iff_mem_hyperplane_67 hD_neg hD_fund hχ hP,
    natCast_mem_hyperplane_iff]
  exact and_congr Iff.rfl ((forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm67_1_ne_zero m)
        hD_neg.ne w67_pos' (orbPsi67_1_ne_zero m) (hG1 m)).symm))

/-- **`L(g, 1) ≠ 0` for the newforms of the orbit `y^2 - y - 1`**, from Gross's formula at
`D = -4` (named hypothesis), where `⟨ψ(α), e(-4)⟩ ≠ 0`. -/
theorem L_one_ne_zero_orb67_1 (m : Fin 2)
    (hG : GrossFormulaReal (orbForm67_1 m) TauTrack.CentralValue32.isFundamentalDiscr_neg_four w67
      (psiAt orbV67_1 (orbRoots67_1 m)) (emb67 (-4))) :
    ModularForm.L two_pos (orbForm67_1 m) 1 ≠ 0 :=
  left_ne_zero_of_mul ((mul_eq_zero_iff_of_grossFormulaReal (orbForm67_1_ne_zero m)
    (by norm_num) w67_pos' (orbPsi67_1_ne_zero m) hG).not.mpr (orbOff67_1_neg_four m))

end TauTrack.Corners.Simplex.Q67
