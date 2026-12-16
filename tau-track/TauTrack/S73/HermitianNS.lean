import TauTrack.S51.ProductIntersection
import TauTrack.S41.SymplecticOrthogonal
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# `NS(E_i × E_i)` as the Hermitian matrices over `ℤ[i]`

S73 (`docs/S73-PLAN.md` §8.18). S43 found the Hodge classes of `A = E_i × E_i` (rank `4`, spanned
by the four curves `E × 0`, `0 × E`, `Δ`, `Γ_i`); S47 and S51 found the intersection form
`U ⊕ (ℤ[i], −2N)`. Here those classes are moved into S41's Plücker coordinates, where
`MukaiPairing.lean` has the Mukai pairing, and read as Hermitian matrices.

**Coordinates.**
* `toFin6`: S43's `Λ²ℤ⁴` in the complex-oriented basis `(e₁, e₃, e₂, e₄)` of `H₁(A, ℤ) = ℤ[i]²`
  (`1` and `i` on each factor). `pfPair_toFin6`: **S41's wedge pairing is S51's intersection
  number**. `mem_hodgeClasses_iff`: the Hodge classes are the `a` with `a₁₃ = a₂₄` and
  `a₁₄ + a₂₃ = 0` (`IsNS`).

**Hermitian matrices.**
* `nsClass α β φ`: the class `α[E × 0] + β[0 × E] + D_φ` of `H = [[α, φ̄], [φ, β]]`.
  `eq_nsClass_of_isNS`: every Néron–Severi class is one, so **`NS(A) ≅ Herm₂(ℤ[i])`**.
* `pf_nsClass`: **`C²/2 = det H = αβ − N(φ)`**; `pfPair_nsClass` is its polar form.
* `curveClass p q`: the class of the elliptic curve `{(pz, qz)}`, the rank-one matrix `v v*` for
  `v = (p, q)`. `pf_curveClass`: `C² = 0`. `pfPair_curveClass`: **`C · C′ = N(pq′ − qp′)`**, the
  degree of `E × E → A`, `(z, w) ↦ (pz + p′w, qz + q′w)`. S43's four curves are `v = (1, 0)`,
  `(0, 1)`, `(1, 1)`, `(1, i)` (`toFin6_classEx0`, `toFin6_class0xE`, `toFin6_classDiag`,
  `toFin6_classGraphI`).

**The transcendental lattice.**
* `transOf z`: `T(A) ≅ (ℤ[i], 2N)` (`pf_transOf`); S43's `tN₁ 1, tN₂ 1` are `z = 1, −i`
  (`toFin6_tN₁`, `toFin6_tN₂`). `isNS_iff_orth`: **`NS = T^⊥`**.
* `two_smul_eq_nsClass_add_transOf`: `2Λ² ⊂ NS ⊕ T`; `not_exists_nsClass_add_transOf`: `e₁₃` is
  not in `NS ⊕ T`. The two are glued along their discriminant groups.

**`End(A) = M₂(ℤ[i])`.**
* `realify g`: the `4 × 4` integer matrix of `g` on `H₁`; a ring map (`realify_one`,
  `realify_mul`) with **`det(realify g) = N(det g)`** (`det_realify`).
* `act_realify_nsClass`: **on `NS`, `g` acts by `H ↦ g H gᴴ`**. `act_realify_transOf`: **on `T`, by
  multiplication by `det g`**. `act_realify_E0`: the image of `E × 0` is the curve of the first
  column. So the four curves are one orbit of `GL₂(ℤ[i])` (`orbit_class0xE`, `orbit_classDiag`,
  `orbit_classGraphI`).

Reading. With `det`, `Herm₂(ℂ)` is Minkowski space `ℝ^{1,3}` and `H ↦ gHgᴴ` is the spinor map
`SL₂(ℂ) → SO⁺(1, 3)` `[memory]`. So `NS(A)_ℝ` is a Minkowski space (the Hodge index theorem),
elliptic curves are null rays, and `Aut(A)` acts on the ample cone modulo scaling (hyperbolic
`3`-space) through the Picard group `PSL₂(ℤ[i])` (Picard 1884 `[memory]`). Classical: the
Hermitian description of `NS(E × E)` and of its principal polarisations (Hayashida–Nishi 1965;
Kani 2016) `[memory]`; `T(A)` and binary forms (Shioda–Mitani 1974) `[memory]`.
-/

open TauTrack.S41.Wedge TauTrack.S42 TauTrack.S43 TauCeti.Hodge TauCeti.Hodge.StandardWeightOne
open Sum

namespace TauTrack.S73.HermitianNS

/-! ## From S43's coordinates to S41's -/

/-- **Complex-oriented Plücker coordinates**: S43's `x` in the basis `(e₁, e₃, e₂, e₄)`, as
`(a₁₂, a₁₃, a₁₄, a₂₃, a₂₄, a₃₄) = (x₁₃, x₁₂, x₁₄, −x₂₃, x₃₄, x₂₄)`. -/
def toFin6 (x : StandardWeightOne.Lattice (Fin 3)) : Fin 6 → ℤ :=
  ![x (inl 1), x (inl 0), x (inl 2), -x (inr 2), x (inr 0), x (inr 1)]

/-- The inverse of `toFin6`. -/
def ofFin6 (a : Fin 6 → ℤ) : StandardWeightOne.Lattice (Fin 3) :=
  Sum.elim ![a 1, a 0, a 2] ![a 4, a 5, -a 3]

theorem toFin6_ofFin6 (a : Fin 6 → ℤ) : toFin6 (ofFin6 a) = a := by
  funext k
  fin_cases k <;> simp [toFin6, ofFin6]

theorem ofFin6_toFin6 (x : StandardWeightOne.Lattice (Fin 3)) : ofFin6 (toFin6 x) = x := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [toFin6, ofFin6]

/-- **S41's wedge pairing is S51's intersection number.** -/
theorem pfPair_toFin6 (x y : StandardWeightOne.Lattice (Fin 3)) :
    pfPair (toFin6 x) (toFin6 y) = TauTrack.S51.inter x y := by
  rw [TauTrack.S51.inter_apply]
  simp [toFin6, pfPair]
  ring

/-- The Néron–Severi condition in S41's coordinates: `a₁₃ = a₂₄` and `a₁₄ + a₂₃ = 0`. -/
def IsNS (a : Fin 6 → ℤ) : Prop := a 1 = a 4 ∧ a 2 + a 3 = 0

/-- **The Hodge classes of `E_i × E_i` are the `IsNS` classes.** -/
theorem mem_hodgeClasses_iff (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ hodgeClasses hodgeI 1 ↔ IsNS (toFin6 x) := by
  rw [mem_hodgeClasses_omegaI]
  simp only [IsNS, toFin6]
  simp
  omega

/-! ## Hermitian matrices -/

/-- **The class of `[[α, φ̄], [φ, β]]`**: `α[E × 0] + β[0 × E] + D_φ`. -/
def nsClass (α β : ℤ) (φ : GaussianInt) : Fin 6 → ℤ := ![α, -φ.im, φ.re, -φ.re, -φ.im, β]

theorem isNS_nsClass (α β : ℤ) (φ : GaussianInt) : IsNS (nsClass α β φ) := by
  simp [IsNS, nsClass]

/-- **Every Néron–Severi class is Hermitian**: `NS(A) ≅ Herm₂(ℤ[i])`. -/
theorem eq_nsClass_of_isNS {a : Fin 6 → ℤ} (h : IsNS a) : a = nsClass (a 0) (a 5) ⟨a 2, -a 1⟩ := by
  obtain ⟨h1, h2⟩ := h
  funext k
  fin_cases k <;> simp [nsClass] <;> omega

theorem nsClass_injective {α β α' β' : ℤ} {φ φ' : GaussianInt}
    (h : nsClass α β φ = nsClass α' β' φ') : α = α' ∧ β = β' ∧ φ = φ' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h5 := congrFun h 5
  simp [nsClass] at h0 h1 h2 h5
  exact ⟨h0, h5, Zsqrtd.ext h2 h1⟩

/-- **`C²/2 = det H = αβ − N(φ)`.** -/
theorem pf_nsClass (α β : ℤ) (φ : GaussianInt) : pf (nsClass α β φ) = α * β - φ.norm := by
  simp [pf, nsClass, Zsqrtd.norm_def]
  ring

/-- The polar form: `H · H′ = αβ′ + βα′ − 2 Re(φ φ̄′)`. -/
theorem pfPair_nsClass (α β α' β' : ℤ) (φ φ' : GaussianInt) :
    pfPair (nsClass α β φ) (nsClass α' β' φ') = α * β' + β * α' - 2 * (φ * star φ').re := by
  simp [pfPair, nsClass, Zsqrtd.re_mul]
  ring

/-! ## Elliptic curves through the origin -/

/-- **The class of the curve `{(pz, qz)}`**: the rank-one matrix `v v*`, `v = (p, q)`. -/
def curveClass (p q : GaussianInt) : Fin 6 → ℤ := nsClass p.norm q.norm (star p * q)

/-- **Elliptic curves have `C² = 0`.** -/
theorem pf_curveClass (p q : GaussianInt) : pf (curveClass p q) = 0 := by
  simp [curveClass, pf, nsClass, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

/-- **`C · C′ = N(pq′ − qp′)`**, the degree of `(z, w) ↦ (pz + p′w, qz + q′w)`. -/
theorem pfPair_curveClass (p q p' q' : GaussianInt) :
    pfPair (curveClass p q) (curveClass p' q') = (p * q' - q * p').norm := by
  simp [curveClass, pfPair, nsClass, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

/-- `E × 0` is `v = (1, 0)`. -/
theorem toFin6_classEx0 : toFin6 classEx0 = curveClass 1 0 := by
  funext k
  fin_cases k <;> simp [toFin6, TauTrack.S51.classEx0_eq, curveClass, nsClass, Zsqrtd.norm_def]

/-- `0 × E` is `v = (0, 1)`. -/
theorem toFin6_class0xE : toFin6 class0xE = curveClass 0 1 := by
  funext k
  fin_cases k <;> simp [toFin6, TauTrack.S51.class0xE_eq, curveClass, nsClass, Zsqrtd.norm_def]

/-- The diagonal is `v = (1, 1)`. -/
theorem toFin6_classDiag : toFin6 classDiag = curveClass 1 1 := by
  funext k
  fin_cases k <;>
    simp [toFin6, classDiag, pluckerZ, e₁, e₂, e₃, e₄, curveClass, nsClass, Zsqrtd.norm_def]

/-- The graph of `i` is `v = (1, i)`. -/
theorem toFin6_classGraphI : toFin6 classGraphI = curveClass 1 ⟨0, 1⟩ := by
  funext k
  fin_cases k <;>
    simp [toFin6, classGraphI, pluckerZ, e₁, e₂, e₃, e₄, curveClass, nsClass, Zsqrtd.norm_def]

/-- In the Hermitian coordinates: `[[1, 0], [0, 0]]`, `[[0, 0], [0, 1]]`, `[[1, 1], [1, 1]]`,
`[[1, −i], [i, 1]]`. -/
theorem fourCurves_nsClass :
    curveClass 1 0 = nsClass 1 0 0 ∧ curveClass 0 1 = nsClass 0 1 0 ∧
      curveClass 1 1 = nsClass 1 1 1 ∧ curveClass 1 ⟨0, 1⟩ = nsClass 1 1 ⟨0, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [curveClass, Zsqrtd.norm_def]

/-! ## The transcendental lattice -/

/-- **`T(A) ≅ ℤ[i]`**: `z ↦ Re z · (e₂₄ − e₁₃) − Im z · (e₁₄ + e₂₃)`. The sign makes `End(A)` act
by `det g` (`act_realify_transOf`): S43's period `Ω = ω₁ ∧ ω₂` is `−(t₁ + i t₂)`, and `g` scales it
by `det g`. -/
def transOf (z : GaussianInt) : Fin 6 → ℤ := ![0, -z.re, -z.im, -z.im, z.re, 0]

theorem toFin6_tN₁ : toFin6 (tN₁ 1) = transOf 1 := by
  funext k
  fin_cases k <;> simp [toFin6, tN₁, transOf]

theorem toFin6_tN₂ : toFin6 (tN₂ 1) = transOf ⟨0, -1⟩ := by
  funext k
  fin_cases k <;> simp [toFin6, tN₂, transOf]

/-- **`T(A) ≅ (ℤ[i], 2N)`**: `t²/2 = N(z)`. -/
theorem pf_transOf (z : GaussianInt) : pf (transOf z) = z.norm := by
  simp [pf, transOf, Zsqrtd.norm_def]

theorem pfPair_transOf (z w : GaussianInt) :
    pfPair (transOf z) (transOf w) = 2 * (z * star w).re := by
  simp [pfPair, transOf, Zsqrtd.re_mul]
  ring

theorem pfPair_nsClass_transOf (α β : ℤ) (φ z : GaussianInt) :
    pfPair (nsClass α β φ) (transOf z) = 0 := by
  simp [pfPair, nsClass, transOf]

/-- **`NS = T^⊥`.** -/
theorem isNS_iff_orth (a : Fin 6 → ℤ) : IsNS a ↔ ∀ z, pfPair a (transOf z) = 0 := by
  constructor
  · intro h z
    rw [eq_nsClass_of_isNS h, pfPair_nsClass_transOf]
  · intro h
    have h1 := h 1
    have hi := h ⟨0, 1⟩
    simp [pfPair, transOf] at h1 hi
    exact ⟨by linarith, by linarith⟩

/-- **`2Λ² ⊂ NS ⊕ T`.** -/
theorem two_smul_eq_nsClass_add_transOf (a : Fin 6 → ℤ) :
    (2 : ℤ) • a = nsClass (2 * a 0) (2 * a 5) ⟨a 2 - a 3, -(a 1 + a 4)⟩ +
      transOf ⟨a 4 - a 1, -(a 2 + a 3)⟩ := by
  funext k
  fin_cases k <;> simp [nsClass, transOf] <;> ring

/-- **`NS ⊕ T ≠ Λ²`**: `e₁₃` is not a sum of a Néron–Severi and a transcendental class. -/
theorem not_exists_nsClass_add_transOf :
    ¬ ∃ α β φ z, (![0, 1, 0, 0, 0, 0] : Fin 6 → ℤ) = nsClass α β φ + transOf z := by
  rintro ⟨α, β, φ, z, h⟩
  have h1 := congrFun h 1
  have h4 := congrFun h 4
  simp [nsClass, transOf] at h1 h4
  omega

/-! ## `End(A) = M₂(ℤ[i])` -/

/-- **The integer matrix of `g ∈ M₂(ℤ[i])` on `H₁ = ℤ[i]²`**, in the basis `1, i, 1, i`. -/
def realify (g : Matrix (Fin 2) (Fin 2) GaussianInt) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![(g 0 0).re, -(g 0 0).im, (g 0 1).re, -(g 0 1).im;
    (g 0 0).im, (g 0 0).re, (g 0 1).im, (g 0 1).re;
    (g 1 0).re, -(g 1 0).im, (g 1 1).re, -(g 1 1).im;
    (g 1 0).im, (g 1 0).re, (g 1 1).im, (g 1 1).re]

theorem realify_one : realify 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realify]

/-- `realify` is multiplicative. -/
theorem realify_mul (g h : Matrix (Fin 2) (Fin 2) GaussianInt) :
    realify (g * h) = realify g * realify h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realify, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, Zsqrtd.re_mul,
      Zsqrtd.im_mul] <;> ring

/-- **`det(realify g) = N(det g)`.** -/
theorem det_realify (g : Matrix (Fin 2) (Fin 2) GaussianInt) :
    (realify g).det = g.det.norm := by
  rw [Matrix.det_fin_four, Matrix.det_fin_two]
  simp [realify, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

/-- For `g ∈ GL₂(ℤ[i])`, `realify g ∈ SL₄(ℤ)`. -/
theorem det_realify_of_isUnit {g : Matrix (Fin 2) (Fin 2) GaussianInt} (hg : IsUnit g.det) :
    (realify g).det = 1 := by
  rw [det_realify, Zsqrtd.norm_eq_one_iff' (by norm_num) g.det]
  exact hg

/-- The Hermitian matrix `[[α, φ̄], [φ, β]]`. -/
def herm (α β : ℤ) (φ : GaussianInt) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![(α : GaussianInt), star φ; φ, (β : GaussianInt)]

/-- **On `NS`, `g` acts by `H ↦ g H gᴴ`.** -/
theorem act_realify_nsClass (g : Matrix (Fin 2) (Fin 2) GaussianInt) (α β : ℤ)
    (φ : GaussianInt) :
    act (realify g) (nsClass α β φ) =
      nsClass ((g * herm α β φ * g.conjTranspose) 0 0).re
        ((g * herm α β φ * g.conjTranspose) 1 1).re ((g * herm α β φ * g.conjTranspose) 1 0) := by
  funext k
  fin_cases k <;>
    simp [act, coords, antisym, realify, nsClass, herm, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_four, Matrix.conjTranspose_apply, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- **On `T`, `g` acts by multiplication by `det g`.** -/
theorem act_realify_transOf (g : Matrix (Fin 2) (Fin 2) GaussianInt) (z : GaussianInt) :
    act (realify g) (transOf z) = transOf (g.det * z) := by
  rw [Matrix.det_fin_two]
  funext k
  fin_cases k <;>
    simp [act, coords, antisym, realify, transOf, Matrix.mul_apply, Fin.sum_univ_four,
      Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- `End(A)` preserves `NS`. -/
theorem isNS_act_realify (g : Matrix (Fin 2) (Fin 2) GaussianInt) {a : Fin 6 → ℤ} (h : IsNS a) :
    IsNS (act (realify g) a) := by
  rw [eq_nsClass_of_isNS h, act_realify_nsClass]
  exact isNS_nsClass _ _ _

/-- **The image of `E × 0` is the curve of the first column.** -/
theorem act_realify_E0 (g : Matrix (Fin 2) (Fin 2) GaussianInt) :
    act (realify g) (curveClass 1 0) = curveClass (g 0 0) (g 1 0) := by
  funext k
  fin_cases k <;>
    simp [act, coords, antisym, realify, curveClass, nsClass, Matrix.mul_apply,
      Fin.sum_univ_four, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- `0 × E` is the image of `E × 0` under the swap, of determinant `−1`. -/
theorem orbit_class0xE : act (realify !![0, 1; 1, 0]) (toFin6 classEx0) = toFin6 class0xE ∧
    IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) GaussianInt).det := by
  rw [toFin6_classEx0, act_realify_E0, toFin6_class0xE]
  refine ⟨by simp, ?_⟩
  rw [Matrix.det_fin_two_of]
  simp

/-- `Δ` is the image of `E × 0` under the shear `(z, w) ↦ (z, z + w)`. -/
theorem orbit_classDiag : act (realify !![1, 0; 1, 1]) (toFin6 classEx0) = toFin6 classDiag ∧
    IsUnit (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) GaussianInt).det := by
  rw [toFin6_classEx0, act_realify_E0, toFin6_classDiag]
  refine ⟨by simp, ?_⟩
  rw [Matrix.det_fin_two_of]
  simp

/-- `Γ_i` is the image of `E × 0` under the shear `(z, w) ↦ (z, iz + w)`. -/
theorem orbit_classGraphI :
    act (realify !![1, 0; ⟨0, 1⟩, 1]) (toFin6 classEx0) = toFin6 classGraphI ∧
      IsUnit (!![1, 0; ⟨0, 1⟩, 1] : Matrix (Fin 2) (Fin 2) GaussianInt).det := by
  rw [toFin6_classEx0, act_realify_E0, toFin6_classGraphI]
  refine ⟨by simp, ?_⟩
  rw [Matrix.det_fin_two_of]
  simp

end TauTrack.S73.HermitianNS
