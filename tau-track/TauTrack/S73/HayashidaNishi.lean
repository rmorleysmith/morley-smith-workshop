import TauTrack.S73.GenusTwoCurve

/-!
# Hayashida–Nishi at `m = 5, 6, 7`

S73 (`docs/S73-PLAN.md` §8.30). `E × E` for `E` with complex multiplication by the maximal order
of `ℚ(√−m)` carries a smooth genus-two curve exactly when `m ∉ {1, 3, 7, 15}` (Hayashida–Nishi,
1965, `[memory]`). §8.19 did `m = 2` over `ℤ[√−2]` (`GenusTwoCurve.lean`). Here: the class-number-
two cases `m = 5, 6` over `ℤ[√−m]`, where curves come from two elliptic curves `E` and `E_𝔞`, and
the exception `m = 7`, which needs the maximal order `ℤ[(1 + √−7)/2]`, not a `Zsqrtd`.

**Curves from `E_𝔞`.** For `𝔞 = (2, …)` of norm `2`, the curves of `E × E` isomorphic to
`E_𝔞 = ℂ/𝔞` are the images of `z ↦ (pz, qz)` with `p, q ∈ 𝔞⁻¹`. Precomposing with `E → E_𝔞`,
`z ↦ 2z` (degree `2`) gives the curve `(2p, 2q)` with `2p, 2q ∈ 2𝔞⁻¹ = 𝔞̄ = 𝔞` (ramified), so
**`L · C = 1` for such a curve means `L · C_{(p', q')} = 2` for some `p', q' ∈ 𝔞`** `[hand]`. Every
elliptic curve on `E × E` has lattice `ℂv ∩ ℤ[√−m]²`, an `ℤ[√−m]`-module of rank one, so it is `E`
or `E_𝔞` `[hand]`.

**`m = 6`.** `L₆ = [[2, 1 − √−6], [1 + √−6, 4]]`, `pf_L₆`: `L₆² = 2`.
* `pfPair_L₆_curveClassD_even`: `L₆ · C` is even for every curve from `E`;
* `pfPair_L₆_curveClassD_ne_two`: `L₆ · C ≡ 0 (mod 4)` for `p, q ∈ 𝔞 = (2, √−6)`, so no curve
  from `E_𝔞` meets `L₆` once either. **`L₆` is the theta divisor of a smooth genus-two curve.**

**`m = 5`.** `L₅ = [[2, −√−5], [√−5, 3]]`. Here `L₅ · C` takes odd values; the square
`2 L₅ · C = (2 Re q + 5 Im p)² + 5 (2 Im q − Re p)² + N(p)` (`two_mul_pfPair_L₅`) gives
`pfPair_L₅_curveClassD_ne_one` and, for `p, q ∈ 𝔞 = (2, 1 + √−5)`,
`pfPair_L₅_curveClassD_ne_two`.

`not_act_realifyD_L₆`, `not_act_realifyD_L₅`: neither is carried to the product polarisation by
any endomorphism, since the `(0, 0)` entry of `g H gᴴ` is the degree of a curve
(`re_mul_hermD_mul_conjTranspose`).

**The maximal order.** `QuadraticAlgebra ℤ a b` is `ℤ[ω]`, `ω² = a + bω` (Mathlib). `herm`,
`shear_herm`, `swap_herm`, `neg_herm` as over `ℤ[√d]`, with `2 Re` replaced by the trace. The
geometry of `GenusTwoCurve.lean` in the basis `(1, 0), (ω, 0), (0, 1), (0, ω)`: `nsClassQ`,
`curveClassQ_eq`, `act_realifyQ_nsClassQ`, `pfPair_nsClassQ_curveClassQ`
(`L · C = α N(q) + β N(p) − Tr(φ p q̄)`), and `act_omegaQ_iff`: the Néron–Severi lattice is the
`N(ω) = −a` eigenspace of `ω ∧ ω`.

**`m = 7`.** `O₇ = ℤ[ω]`, `ω² = ω − 2`. `forms_seven`: **every positive definite binary Hermitian
form over `O₇` of determinant `1` is `GL₂(O₇)`-equivalent to `1`**: a shear puts `|Im φ| ≤ α/2`
and `|2 Re φ + Im φ| ≤ α`, so `16 N(φ) ≤ 11 α²`, and `β ≥ α` forces `α = 1`.
`principal_polarisation_seven`: **every principal polarisation of `E × E`, `E = ℂ/O₇`, is the
product one up to an automorphism**, so `E × E` is not the Jacobian of a smooth genus-two curve:
the exception `m = 7` of Hayashida–Nishi.
-/

open TauTrack.S41.Wedge Matrix TauTrack.S73.GenusTwoCurve
open scoped QuadraticAlgebra

namespace TauTrack.S73.HayashidaNishi

/-! ## The `(0, 0)` entry is a degree -/

/-- **The `(0, 0)` entry of `g H gᴴ` is `L · C` for the curve `(−g₀₁, g₀₀)`.** -/
theorem re_mul_hermD_mul_conjTranspose {d : ℤ} (g : Matrix (Fin 2) (Fin 2) (Zsqrtd d))
    (α β : ℤ) (φ : Zsqrtd d) :
    ((g * hermD α β φ * g.conjTranspose) 0 0).re =
      pfPair (nsClassD d α β φ) (curveClassD d (-g 0 1) (g 0 0)) := by
  rw [pfPair_nsClassD_curveClassD]
  simp [hermD, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Zsqrtd.re_mul,
    Zsqrtd.im_mul, Zsqrtd.norm_def]
  ring

/-! ## `m = 6` -/

section RootSix

/-- `φ₆ = 1 + √−6`, of norm `7`. -/
def φ₆ : Zsqrtd (-6) := ⟨1, 1⟩

/-- **A genus-two polarisation on `E × E`, `E = ℂ/ℤ[√−6]`**: `[[2, 1 − √−6], [1 + √−6, 4]]`. -/
def L₆ : Fin 6 → ℤ := nsClassD (-6) 2 4 φ₆

theorem pf_L₆ : pf L₆ = 1 := by
  rw [L₆, pf_nsClassD]
  simp [φ₆, Zsqrtd.norm_def]

theorem isNSD_L₆ : IsNSD (-6) L₆ := isNSD_nsClassD _ _ _

theorem pfPair_L₆_curveClassD_zero_one : pfPair L₆ (curveClassD (-6) 0 1) = 2 := by
  rw [L₆, pfPair_nsClassD_curveClassD]
  simp [Zsqrtd.norm_def]

/-- `L₆ · C = 2 (N q + 2 N p − Re(φ₆ p q̄))`. -/
theorem pfPair_L₆_curveClassD (p q : Zsqrtd (-6)) :
    pfPair L₆ (curveClassD (-6) p q) = 2 * (q.norm + 2 * p.norm - (φ₆ * p * star q).re) := by
  rw [L₆, pfPair_nsClassD_curveClassD]
  ring

/-- **`L₆ · C` is even for every curve `z ↦ (pz, qz)` from `E`.** -/
theorem pfPair_L₆_curveClassD_even (p q : Zsqrtd (-6)) :
    Even (pfPair L₆ (curveClassD (-6) p q)) := by
  rw [pfPair_L₆_curveClassD]
  exact even_two_mul _

theorem pfPair_L₆_curveClassD_ne_one (p q : Zsqrtd (-6)) :
    pfPair L₆ (curveClassD (-6) p q) ≠ 1 := by
  rw [pfPair_L₆_curveClassD]
  omega

/-- **No curve from `E_𝔞`, `𝔞 = (2, √−6)`, meets `L₆` once**: for `p, q ∈ 𝔞` (even real part),
`L₆ · C_{(p, q)} ≡ 0 (mod 4)`. -/
theorem pfPair_L₆_curveClassD_ne_two {p q : Zsqrtd (-6)} (hp : 2 ∣ p.re) (hq : 2 ∣ q.re) :
    pfPair L₆ (curveClassD (-6) p q) ≠ 2 := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨z, hz⟩ := hq
  have key : pfPair L₆ (curveClassD (-6) p q) =
      4 * (2 * z ^ 2 + 3 * q.im ^ 2 + 4 * x ^ 2 + 6 * p.im ^ 2 - 2 * x * z - 3 * p.im * q.im +
        6 * p.im * z - 6 * x * q.im) := by
    rw [pfPair_L₆_curveClassD]
    simp only [φ₆, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star,
      Zsqrtd.im_star, hx, hz]
    ring
  rw [key]
  intro h
  have h4 : (4 : ℤ) ∣ 2 := ⟨_, h.symm⟩
  norm_num at h4

/-- **`L₆` is not the product polarisation**, not even after a non-invertible `g`. -/
theorem not_act_realifyD_L₆ (g : Matrix (Fin 2) (Fin 2) (Zsqrtd (-6))) :
    act (realifyD g) L₆ ≠ nsClassD (-6) 1 1 0 := by
  intro h
  have h0 := congrFun h 0
  rw [L₆, act_realifyD_nsClassD] at h0
  simp only [nsClassD, Matrix.cons_val_zero] at h0
  rw [re_mul_hermD_mul_conjTranspose] at h0
  exact pfPair_L₆_curveClassD_ne_one _ _ h0

end RootSix

/-! ## `m = 5` -/

section RootFive

/-- `φ₅ = √−5`, of norm `5`. -/
def φ₅ : Zsqrtd (-5) := ⟨0, 1⟩

/-- **A genus-two polarisation on `E × E`, `E = ℂ/ℤ[√−5]`**: `[[2, −√−5], [√−5, 3]]`. -/
def L₅ : Fin 6 → ℤ := nsClassD (-5) 2 3 φ₅

theorem pf_L₅ : pf L₅ = 1 := by
  rw [L₅, pf_nsClassD]
  simp [φ₅, Zsqrtd.norm_def]

theorem isNSD_L₅ : IsNSD (-5) L₅ := isNSD_nsClassD _ _ _

theorem pfPair_L₅_curveClassD_zero_one : pfPair L₅ (curveClassD (-5) 0 1) = 2 := by
  rw [L₅, pfPair_nsClassD_curveClassD]
  simp [Zsqrtd.norm_def]

/-- **Completing the square**: `2 L₅ · C = (2 Re q + 5 Im p)² + 5 (2 Im q − Re p)² + N(p)`. -/
theorem two_mul_pfPair_L₅ (p q : Zsqrtd (-5)) :
    2 * pfPair L₅ (curveClassD (-5) p q) =
      (2 * q.re + 5 * p.im) ^ 2 + 5 * (2 * q.im - p.re) ^ 2 + p.re ^ 2 + 5 * p.im ^ 2 := by
  rw [L₅, pfPair_nsClassD_curveClassD]
  simp only [φ₅, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
  ring

/-- **No curve from `E` meets `L₅` once.** -/
theorem pfPair_L₅_curveClassD_ne_one (p q : Zsqrtd (-5)) :
    pfPair L₅ (curveClassD (-5) p q) ≠ 1 := by
  intro h
  have key := two_mul_pfPair_L₅ p q
  rw [h] at key
  obtain ⟨a, b⟩ := p
  obtain ⟨c, e⟩ := q
  dsimp only at key
  have hb : b = 0 := by
    have : b < 1 := by nlinarith [sq_nonneg (2 * c + 5 * b), sq_nonneg (2 * e - a), sq_nonneg a]
    have : -1 < b := by nlinarith [sq_nonneg (2 * c + 5 * b), sq_nonneg (2 * e - a), sq_nonneg a]
    omega
  subst hb
  have ha : a = 2 * e := by
    have : 2 * e - a < 1 := by nlinarith [sq_nonneg (2 * c), sq_nonneg a]
    have : -1 < 2 * e - a := by nlinarith [sq_nonneg (2 * c), sq_nonneg a]
    omega
  subst ha
  have h4 : (4 : ℤ) ∣ 2 := ⟨c ^ 2 + e ^ 2, by linear_combination key⟩
  norm_num at h4

/-- **No curve from `E_𝔞`, `𝔞 = (2, 1 + √−5)`, meets `L₅` once**: for `p, q ∈ 𝔞`
(`Re ≡ Im (mod 2)`), `L₅ · C_{(p, q)} ≠ 2`. -/
theorem pfPair_L₅_curveClassD_ne_two {p q : Zsqrtd (-5)} (hp : 2 ∣ p.re - p.im)
    (hq : 2 ∣ q.re - q.im) : pfPair L₅ (curveClassD (-5) p q) ≠ 2 := by
  intro h
  have key := two_mul_pfPair_L₅ p q
  rw [h] at key
  obtain ⟨a, b⟩ := p
  obtain ⟨c, e⟩ := q
  dsimp only at key hp hq
  have hb : b = 0 := by
    have : b < 1 := by nlinarith [sq_nonneg (2 * c + 5 * b), sq_nonneg (2 * e - a), sq_nonneg a]
    have : -1 < b := by nlinarith [sq_nonneg (2 * c + 5 * b), sq_nonneg (2 * e - a), sq_nonneg a]
    omega
  subst hb
  have ha : a = 2 * e := by
    have : 2 * e - a < 1 := by nlinarith [sq_nonneg (2 * c), sq_nonneg a]
    have : -1 < 2 * e - a := by nlinarith [sq_nonneg (2 * c), sq_nonneg a]
    omega
  subst ha
  obtain ⟨k, hk⟩ := hq
  obtain rfl : c = 2 * k + e := by linarith
  have h4 : 4 * 1 = 4 * (2 * (e ^ 2 + 2 * e * k + 2 * k ^ 2)) := by linear_combination key
  have h1 : (1 : ℤ) = 2 * (e ^ 2 + 2 * e * k + 2 * k ^ 2) :=
    mul_left_cancel₀ (by norm_num) h4
  have h2 : (2 : ℤ) ∣ 1 := ⟨_, h1⟩
  norm_num at h2

/-- **`L₅` is not the product polarisation**, not even after a non-invertible `g`. -/
theorem not_act_realifyD_L₅ (g : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) :
    act (realifyD g) L₅ ≠ nsClassD (-5) 1 1 0 := by
  intro h
  have h0 := congrFun h 0
  rw [L₅, act_realifyD_nsClassD] at h0
  simp only [nsClassD, Matrix.cons_val_zero] at h0
  rw [re_mul_hermD_mul_conjTranspose] at h0
  exact pfPair_L₅_curveClassD_ne_one _ _ h0

end RootFive

/-! ## Hermitian forms over `ℤ[ω]`, `ω² = a + bω` -/

section FormsQ

variable {a b : ℤ}

/-- The Hermitian matrix `[[α, φ̄], [φ, β]]` over `ℤ[ω]`. -/
def herm (α β : ℤ) (φ : QuadraticAlgebra ℤ a b) : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b) :=
  !![(α : QuadraticAlgebra ℤ a b), star φ; φ, (β : QuadraticAlgebra ℤ a b)]

/-- The shear `(z, w) ↦ (z, tz + w)`. -/
def shear (t : QuadraticAlgebra ℤ a b) : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b) :=
  !![1, 0; t, 1]

/-- The swap `(z, w) ↦ (w, z)`. -/
def swap : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b) := !![0, 1; 1, 0]

theorem isUnit_det_shear (t : QuadraticAlgebra ℤ a b) : IsUnit (shear t).det := by
  simp [shear, det_fin_two_of]

theorem isUnit_det_swap : IsUnit (swap : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b)).det := by
  simp [swap, det_fin_two_of]

/-- **The shear moves `φ` to `φ + αt`**, and `β` to `β + α N(t) + Tr(φ t̄)`. -/
theorem shear_herm (t : QuadraticAlgebra ℤ a b) (α β : ℤ) (φ : QuadraticAlgebra ℤ a b) :
    shear t * herm α β φ * (shear t).conjTranspose =
      herm α (β + α * QuadraticAlgebra.norm t + QuadraticAlgebra.trace (φ * star t))
        (φ + (α : QuadraticAlgebra ℤ a b) * t) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [shear, herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def] <;> ring

/-- **The swap exchanges `α` and `β`.** -/
theorem swap_herm (α β : ℤ) (φ : QuadraticAlgebra ℤ a b) :
    swap * herm α β φ * swap.conjTranspose = herm β α (star φ) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [swap, herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem conj_mul_assocQ (g h H : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b)) :
    g * h * H * (g * h).conjTranspose = g * (h * H * h.conjTranspose) * g.conjTranspose := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

end FormsQ

/-! ## Geometry over `ℤ[ω]` -/

section GeometryQ

variable {a b : ℤ}

/-- The coordinates of `(p, q) ∈ ℤ[ω]²` in the basis `(1, 0), (ω, 0), (0, 1), (0, ω)`. -/
def vecQ (p q : QuadraticAlgebra ℤ a b) : Fin 4 → ℤ := ![p.re, p.im, q.re, q.im]

/-- `M₂(ℤ[ω])` on `ℤ[ω]² = ℤ⁴`: each entry `z` becomes `[[Re z, a Im z], [Im z, Re z + b Im z]]`,
multiplication by `z` in the basis `(1, ω)`. -/
def realifyQ (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b)) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![(g 0 0).re, a * (g 0 0).im, (g 0 1).re, a * (g 0 1).im;
    (g 0 0).im, (g 0 0).re + b * (g 0 0).im, (g 0 1).im, (g 0 1).re + b * (g 0 1).im;
    (g 1 0).re, a * (g 1 0).im, (g 1 1).re, a * (g 1 1).im;
    (g 1 0).im, (g 1 0).re + b * (g 1 0).im, (g 1 1).im, (g 1 1).re + b * (g 1 1).im]

theorem realifyQ_mulVec_vecQ (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b))
    (p q : QuadraticAlgebra ℤ a b) :
    realifyQ g *ᵥ vecQ p q = vecQ (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) := by
  funext k
  fin_cases k <;> simp [realifyQ, vecQ, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- The Hermitian matrix `[[α, φ̄], [φ, β]]` as a class in `Λ²ℤ⁴`. -/
def nsClassQ (a b : ℤ) (α β : ℤ) (φ : QuadraticAlgebra ℤ a b) : Fin 6 → ℤ :=
  ![α, a * φ.im, φ.re + b * φ.im, -φ.re, -φ.im, β]

/-- **The class of the elliptic curve `z ↦ (pz, qz)`**: `u ∧ ω·u` for `u = (p, q)`. -/
def curveClassQ (p q : QuadraticAlgebra ℤ a b) : Fin 6 → ℤ :=
  wedge (vecQ p q) (vecQ (⟨0, 1⟩ * p) (⟨0, 1⟩ * q))

theorem curveClassQ_eq (p q : QuadraticAlgebra ℤ a b) :
    curveClassQ p q =
      nsClassQ a b (QuadraticAlgebra.norm p) (QuadraticAlgebra.norm q) (star p * q) := by
  funext k
  fin_cases k <;> simp [curveClassQ, nsClassQ, wedge, vecQ, QuadraticAlgebra.norm_def] <;> ring

/-- **`g` carries the curve `(p, q)` to the curve `g (p, q)`.** -/
theorem act_realifyQ_curveClassQ (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b))
    (p q : QuadraticAlgebra ℤ a b) :
    act (realifyQ g) (curveClassQ p q) =
      curveClassQ (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) := by
  rw [curveClassQ, act_wedge, realifyQ_mulVec_vecQ, realifyQ_mulVec_vecQ, curveClassQ,
    show g 0 0 * (⟨0, 1⟩ * p) + g 0 1 * (⟨0, 1⟩ * q) =
      (⟨0, 1⟩ : QuadraticAlgebra ℤ a b) * (g 0 0 * p + g 0 1 * q) by ring,
    show g 1 0 * (⟨0, 1⟩ * p) + g 1 1 * (⟨0, 1⟩ * q) =
      (⟨0, 1⟩ : QuadraticAlgebra ℤ a b) * (g 1 0 * p + g 1 1 * q) by ring]

/-- **On classes, `g` acts by `H ↦ g H gᴴ`.** -/
theorem act_realifyQ_nsClassQ (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b)) (α β : ℤ)
    (φ : QuadraticAlgebra ℤ a b) :
    act (realifyQ g) (nsClassQ a b α β φ) =
      nsClassQ a b ((g * herm α β φ * g.conjTranspose) 0 0).re
        ((g * herm α β φ * g.conjTranspose) 1 1).re ((g * herm α β φ * g.conjTranspose) 1 0) := by
  funext k
  fin_cases k <;>
    simp [act, coords, antisym, realifyQ, nsClassQ, herm, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_four, conjTranspose_apply] <;> ring

/-- `L² / 2 = det H`. -/
theorem pf_nsClassQ (α β : ℤ) (φ : QuadraticAlgebra ℤ a b) :
    pf (nsClassQ a b α β φ) = α * β - QuadraticAlgebra.norm φ := by
  simp [pf, nsClassQ, QuadraticAlgebra.norm_def]
  ring

/-- **`L · C = α N(q) + β N(p) − Tr(φ p q̄)`.** -/
theorem pfPair_nsClassQ_curveClassQ (α β : ℤ) (φ p q : QuadraticAlgebra ℤ a b) :
    pfPair (nsClassQ a b α β φ) (curveClassQ p q) =
      α * QuadraticAlgebra.norm q + β * QuadraticAlgebra.norm p -
        QuadraticAlgebra.trace (φ * p * star q) := by
  rw [curveClassQ_eq]
  simp [pfPair, nsClassQ, QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def]
  ring

/-- **The Néron–Severi condition** over `ℤ[ω]`. -/
def IsNSQ (a b : ℤ) (x : Fin 6 → ℤ) : Prop := x 1 + a * x 4 = 0 ∧ x 2 + x 3 + b * x 4 = 0

/-- Multiplication by `ω` on both factors. -/
def omegaQ : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b) := !![⟨0, 1⟩, 0; 0, ⟨0, 1⟩]

theorem act_omegaQ (x : Fin 6 → ℤ) :
    act (realifyQ (omegaQ : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b))) x =
      ![-a * x 0, a ^ 2 * x 4, a * x 3 + a * b * x 4, a * x 2 + a * b * x 4,
        x 1 + b * x 2 + b * x 3 + b ^ 2 * x 4, -a * x 5] := by
  funext k
  fin_cases k <;>
    simp [act, coords, antisym, realifyQ, omegaQ, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **`IsNSQ` is the `N(ω) = −a` eigenspace of `ω ∧ ω`.** -/
theorem act_omegaQ_iff (ha : a ≠ 0) (x : Fin 6 → ℤ) :
    act (realifyQ (omegaQ : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b))) x = -a • x ↔
      IsNSQ a b x := by
  rw [act_omegaQ, IsNSQ]
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h1 h2
    refine ⟨?_, ?_⟩
    · have : a * (x 1 + a * x 4) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 this).resolve_left ha
    · have : a * (x 2 + x 3 + b * x 4) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left ha
  · rintro ⟨h1, h2⟩
    funext k
    fin_cases k <;> simp <;>
      first
        | linear_combination a * h1
        | linear_combination a * h2
        | linear_combination h1 + b * h2

theorem isNSQ_nsClassQ (α β : ℤ) (φ : QuadraticAlgebra ℤ a b) : IsNSQ a b (nsClassQ a b α β φ) := by
  simp [IsNSQ, nsClassQ]

theorem eq_nsClassQ_of_isNSQ {x : Fin 6 → ℤ} (hx : IsNSQ a b x) :
    x = nsClassQ a b (x 0) (x 5) ⟨-x 3, -x 4⟩ := by
  obtain ⟨h1, h2⟩ := hx
  funext k
  fin_cases k <;> simp [nsClassQ] <;> linarith

theorem isNSQ_curveClassQ (p q : QuadraticAlgebra ℤ a b) : IsNSQ a b (curveClassQ p q) := by
  rw [curveClassQ_eq]
  exact isNSQ_nsClassQ _ _ _

/-- The `(0, 0)` entry of `g H gᴴ` is `L · C` for the curve `(−g₀₁, g₀₀)`. -/
theorem re_mul_herm_mul_conjTranspose (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ a b))
    (α β : ℤ) (φ : QuadraticAlgebra ℤ a b) :
    ((g * herm α β φ * g.conjTranspose) 0 0).re =
      pfPair (nsClassQ a b α β φ) (curveClassQ (-g 0 1) (g 0 0)) := by
  rw [pfPair_nsClassQ_curveClassQ]
  simp [herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, QuadraticAlgebra.norm_def,
    QuadraticAlgebra.trace_def]
  ring

end GeometryQ

/-! ## `m = 7`: one class -/

section Seven

/-- `O₇ = ℤ[ω]`, `ω² = ω − 2`, `ω = (1 + √−7)/2`: the maximal order of `ℚ(√−7)`. -/
abbrev O₇ : Type := QuadraticAlgebra ℤ (-2) 1

/-- Rounding to the even multiples: some `u` has `|s + 2αu| ≤ α`. -/
theorem exists_sq_le_two_mul (s α : ℤ) (hα : 0 < α) : ∃ u : ℤ, (s + 2 * α * u) ^ 2 ≤ α ^ 2 := by
  refine ⟨-((s + α) / (2 * α)), ?_⟩
  have h := Int.mul_ediv_add_emod (s + α) (2 * α)
  have h0 := Int.emod_nonneg (s + α) (by omega : 2 * α ≠ 0)
  have h1 := Int.emod_lt_of_pos (s + α) (by omega : 0 < 2 * α)
  set m := (s + α) % (2 * α)
  set q := (s + α) / (2 * α)
  have e : s + 2 * α * -q = m - α := by linarith
  rw [e]
  nlinarith

/-- **Rounding in `ℤ[ω]`, `ω² = a + ω`**: some `t` has `|Im(φ + αt)| ≤ α/2` and
`|2 Re(φ + αt) + Im(φ + αt)| ≤ α`. -/
theorem exists_round_one {a : ℤ} (φ : QuadraticAlgebra ℤ a 1) {α : ℤ} (hα : 0 < α) :
    ∃ t : QuadraticAlgebra ℤ a 1, 4 * (φ + α * t).im ^ 2 ≤ α ^ 2 ∧
      (2 * (φ + α * t).re + (φ + α * t).im) ^ 2 ≤ α ^ 2 := by
  obtain ⟨v, hv⟩ := PrincipalPolarisation.exists_sq_le φ.im α hα
  obtain ⟨u, hu⟩ := exists_sq_le_two_mul (2 * φ.re + (φ.im + α * v)) α hα
  refine ⟨⟨u, v⟩, ?_, ?_⟩
  · simpa using hv
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      Int.cast_id]
    convert hu using 2
    ring

theorem norm_seven (z : O₇) :
    4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 7 * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- The last step: a reduced form over `O₇` is `1`. -/
theorem reduced_seven (α β : ℤ) (φ : O₇) (hα : 0 < α) (hαβ : α ≤ β)
    (him : 4 * φ.im ^ 2 ≤ α ^ 2) (hre : (2 * φ.re + φ.im) ^ 2 ≤ α ^ 2)
    (hdet : α * β - QuadraticAlgebra.norm φ = 1) : α = 1 ∧ β = 1 ∧ φ = 0 := by
  have hN := norm_seven φ
  have hα1 : α ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hαβ hα.le, sq_nonneg (2 * φ.re + φ.im),
      sq_nonneg φ.im]
  obtain rfl : α = 1 := by omega
  have hs : φ.im = 0 := by nlinarith [sq_nonneg φ.im]
  have hr : φ.re = 0 := by
    rw [hs] at hre
    nlinarith [sq_nonneg φ.re]
  have hφ : φ = 0 := QuadraticAlgebra.ext hr hs
  subst hφ
  refine ⟨rfl, ?_, rfl⟩
  simpa [QuadraticAlgebra.norm_def] using hdet

/-- **Unimodular positive definite binary Hermitian forms over `O₇` form one class.** -/
theorem exists_isUnit_herm_eq_one :
    ∀ (n : ℕ) (α β : ℤ) (φ : O₇), α = n → 0 < α → α * β - QuadraticAlgebra.norm φ = 1 →
      ∃ g : Matrix (Fin 2) (Fin 2) O₇, IsUnit g.det ∧ g * herm α β φ * g.conjTranspose = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α β φ hn hα hdet
  obtain ⟨t, him, hre⟩ := exists_round_one φ hα
  set φ' := φ + α * t with hφ'
  set β' := β + α * QuadraticAlgebra.norm t + QuadraticAlgebra.trace (φ * star t) with hβ'
  have hdet' : α * β' - QuadraticAlgebra.norm φ' = 1 := by
    have h0 := hdet
    simp only [hβ', hφ', QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at h0 ⊢
    linear_combination h0
  have hN := norm_seven φ'
  have hβpos : 0 < β' := by
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le (not_lt.mp h),
      sq_nonneg (2 * φ'.re + φ'.im), sq_nonneg φ'.im]
  have hS := shear_herm t α β φ
  by_cases hlt : β' < α
  · -- `β′ < α`: swap and descend
    have hdet'' : β' * α - QuadraticAlgebra.norm (star φ') = 1 := by
      have h0 := hdet'
      simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star] at h0 ⊢
      linear_combination h0
    obtain ⟨g', hg', hg'H⟩ := ih β'.toNat (by omega) β' α (star φ') (by omega) hβpos hdet''
    refine ⟨g' * swap * shear t, ?_, ?_⟩
    · rw [det_mul, det_mul]
      exact (hg'.mul isUnit_det_swap).mul (isUnit_det_shear t)
    · rw [conj_mul_assocQ, conj_mul_assocQ, hS, ← hβ', ← hφ', swap_herm]
      exact hg'H
  · -- `β′ ≥ α`: reduced, so the form is `1`
    obtain ⟨h1, h2, h3⟩ := reduced_seven α β' φ' hα (not_lt.mp hlt) him hre hdet'
    refine ⟨shear t, isUnit_det_shear t, ?_⟩
    rw [hS, ← hβ', ← hφ', h1, h2, h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [herm]

/-- **The product polarisation** `[E × 0] + [0 × E]` over `O₇`. -/
def product₇ : Fin 6 → ℤ := nsClassQ (-2) 1 1 1 0

theorem curveClassQ_add_curveClassQ_seven :
    curveClassQ (1 : O₇) 0 + curveClassQ (0 : O₇) 1 = product₇ := by
  rw [curveClassQ_eq, curveClassQ_eq]
  funext k
  fin_cases k <;> simp [product₇, nsClassQ, QuadraticAlgebra.norm_def]

/-- **Every principal polarisation of `E × E`, `E = ℂ/O₇`, is the product one up to an
automorphism**: a Néron–Severi class with `L² = 2` and `L · [0 × E] > 0` is carried to
`[E × 0] + [0 × E]` by some `g ∈ GL₂(O₇)`. -/
theorem principal_polarisation_seven {x : Fin 6 → ℤ} (hx : IsNSQ (-2) 1 x) (h1 : pf x = 1)
    (hpos : 0 < pfPair x (curveClassQ (0 : O₇) 1)) :
    ∃ g : Matrix (Fin 2) (Fin 2) O₇, IsUnit g.det ∧ act (realifyQ g) x = product₇ := by
  rw [eq_nsClassQ_of_isNSQ hx] at h1 hpos ⊢
  rw [pf_nsClassQ] at h1
  rw [pfPair_nsClassQ_curveClassQ] at hpos
  simp [QuadraticAlgebra.norm_def] at hpos
  obtain ⟨g, hg, hgH⟩ := exists_isUnit_herm_eq_one (x 0).toNat (x 0) (x 5) ⟨-x 3, -x 4⟩
    (by omega) hpos h1
  refine ⟨g, hg, ?_⟩
  rw [act_realifyQ_nsClassQ, hgH]
  funext k
  fin_cases k <;> simp [product₇, nsClassQ]

end Seven

end TauTrack.S73.HayashidaNishi
