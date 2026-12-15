import TauTrack.TernarySplit.PizerAux
import TauTrack.TernarySplit.GeneralCyclic

/-!
# The ternary split at `p = 2`: the Hurwitz order, and every prime

The Hurwitz order `O = ℤ⟨1, i, j, (1 + i + j + k)/2⟩` of `(−1, −1)` (ramified at `2` and `∞`) has
norm form `L` (`D₄`, determinant `4`, level `2`) and Gross lattice `S = ℤ⟨2i, 2j, i + j + k⟩` with
ternary form `(2a + e)² + (2b + e)² + e²` of determinant `16 = 4·2²`. The gluing
`x ∧ y ↦ (x ȳ − y x̄, x̄ y − ȳ x)` (`left_H`, `right_H`) has `κ = 8 = 4·2` and index
`4 = 2·2` (`index_range_H`), but at `q = 2` the cokernel is **cyclic of order 4**, not
`ℤ/2 × ℤ/2`: the image is `{v : 4 ∣ ν·v}` with `ν = (2, 2, 1, 2, 2, 1)` (`range_iff_H`), so
`TernaryGlue` (which asks `q ≠ 2`) does not apply. The reduction is now modulo `8`:
`N(u) ≡ 3·ν(u)² mod 8` (`sq_H₁`, `sq_H₂`), and this is what `CyclicGlue` needs (`glueH`).

* `orbitalSum_LH`: `S_L(−m) = ∑_{h² ∣ m} h·ε₂(m/h²)·R_S(m/h²)²`, with `ε₂(n) = 1` for `n` even
  and `1/2` for `n` odd;
* `exists_cyclicGlue`: **for every prime `p` there is a cyclic gluing at `p`** (`glueH` at `2`,
  `Pizer.exists_quatGlue` at odd `p`);
* `orbitalSum_eq_of_prime`: **for every prime `p`**, the norm form `L` of a maximal order of the
  quaternion algebra ramified at `p` and `∞` and its Gross lattice `S` (`det S = 4p²`) satisfy
  `S_L(−m) = ∑_{h² ∣ m} h·ε_p(m/h²)·R_S(m/h²)²` for all `m ≥ 1`.

Classical links (recalled): Hurwitz's order; Gross (1987) for the ternary lattice; the factor
`ε` and the divisor sum as in `Count.lean` (Böcherer–Schulze-Pillot, Eichler–Zagier).
-/

open Quaternion Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit.Hurwitz

open TauTrack.TernarySplit TauTrack.TernarySplit.General TauTrack.TernarySplit.Pizer
open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier
open TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.GrossZagier.PrimeLevelDuality

/-- The quaternion algebra `(−1, −1)`. -/
abbrev BH := ℍ[ℚ, -1, 0, -1]

/-- Hurwitz's basis `1, i, j, (1 + i + j + k)/2`. -/
def bH : Fin 4 → BH := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩]

/-- The basis `2i, 2j, i + j + k` of Gross's lattice (`τₘ = bₘ₊₁ − b̄ₘ₊₁`). -/
def τH : Fin 3 → BH := ![⟨0, 2, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 1, 1, 1⟩]

theorem τH_eq (m : Fin 3) : τH m = bH m.succ - star (bH m.succ) := by
  fin_cases m <;> ext <;> simp [τH, bH] <;> norm_num

/-- **`O` is an order.** -/
theorem bH_mul_mem (i j : Fin 4) :
    ∃ x : Fin 4 → ℤ, bH i * bH j = ∑ l, (x l : ℚ) • bH l := by
  fin_cases i <;> fin_cases j
  · exact ⟨![1, 0, 0, 0], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![0, 1, 0, 0], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![0, 0, 1, 0], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![0, 0, 0, 1], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![0, 1, 0, 0], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![-1, 0, 0, 0], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![-1, -1, -1, 2], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![-1, 0, -1, 1], by ext <;> simp [bH, Fin.sum_univ_four] <;> norm_num⟩
  · exact ⟨![0, 0, 1, 0], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![1, 1, 1, -2], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![-1, 0, 0, 0], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![0, 1, 1, -1], by ext <;> simp [bH, Fin.sum_univ_four] <;> norm_num⟩
  · exact ⟨![0, 0, 0, 1], by ext <;> simp [bH, Fin.sum_univ_four]⟩
  · exact ⟨![0, 1, 1, -1], by ext <;> simp [bH, Fin.sum_univ_four] <;> norm_num⟩
  · exact ⟨![-1, -1, 0, 1], by ext <;> simp [bH, Fin.sum_univ_four] <;> norm_num⟩
  · exact ⟨![-1, 0, 0, 1], by ext <;> simp [bH, Fin.sum_univ_four] <;> norm_num⟩

/-- The trace form `tr (bᵢ b̄ⱼ)` of `O` (the root lattice `D₄`). -/
def GH : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 0, 1; 0, 2, 0, 1; 0, 0, 2, 1; 1, 1, 1, 2]

/-- `2·G⁻¹`. -/
def AH : Matrix (Fin 4) (Fin 4) ℤ := !![2, 1, 1, -2; 1, 2, 1, -2; 1, 1, 2, -2; -2, -2, -2, 4]

theorem gram_H (i j : Fin 4) : (GH i j : ℚ) = 2 * qpolar (bH i) (bH j) := by
  fin_cases i <;> fin_cases j <;> simp [GH, bH, qpolar]
  norm_num

/-- **The norm form of the Hurwitz order**, an even quaternary lattice of level `2`. -/
def LH : EvenQuatGram 2 where
  G := GH
  A := AH
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp [GH]⟩
    · exact ⟨1, by simp [GH]⟩
    · exact ⟨1, by simp [GH]⟩
    · exact ⟨1, by simp [GH]⟩
  evenA := fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp [AH]⟩
    · exact ⟨1, by simp [AH]⟩
    · exact ⟨1, by simp [AH]⟩
    · exact ⟨2, by simp [AH]⟩
  mul := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GH, AH, Matrix.mul_apply, Fin.sum_univ_four]
  det := by
    rw [det_fin_four_eq]
    simp [GH]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 2) (d2 := 2) (d3 := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 0 (1 / 2) 0 (1 / 2) (1 / 2)) ?_
    simp [GH, Fin.sum_univ_four]
    ring

/-- Gross's ternary form `(2a + e)² + (2b + e)² + e²` of `O`. -/
def SH : Matrix (Fin 3) (Fin 3) ℤ := !![4, 0, 2; 0, 4, 2; 2, 2, 3]

theorem SH_isSymm : SH.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

theorem det_SH : SH.det = 4 * ((2 : ℕ) : ℤ) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [SH]

theorem norm_SH (y₀ y₁ y₂ : ℤ) :
    (tf SH y₀ y₁ y₂ : ℚ) = qnrd ((y₀ : ℚ) • τH 0 + (y₁ : ℚ) • τH 1 + (y₂ : ℚ) • τH 2) := by
  simp [LatticeCholesky.tf, SH, qnrd, τH]
  ring

theorem bound_SH (a b e : ℤ) : a ^ 2 + b ^ 2 + e ^ 2 ≤ ((2 : ℕ) : ℤ) * tf SH a b e := by
  simp [LatticeCholesky.tf, SH]
  nlinarith [sq_nonneg (7 * a + 4 * e), sq_nonneg (7 * b + 4 * e), sq_nonneg e]

/-- The gluing `x ∧ y ↦ (x ȳ − y x̄, x̄ y − ȳ x)` in the bases `τH`. -/
def ιH : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 1, 1, -1;
     0, -1, 0, 1, 1, 0;
     0, 0, -1, -2, -1, 1;
     1, 0, 0, 1, 0, -1;
     0, 1, 0, 1, 1, -1;
     0, 0, 1, -2, -1, 1]

theorem left_H (l : Fin 6) :
    uL (bH (pI l)) (bH (pJ l)) =
      (ιH 0 l : ℚ) • τH 0 + (ιH 1 l : ℚ) • τH 1 + (ιH 2 l : ℚ) • τH 2 := by
  fin_cases l <;> ext <;> simp [uL, bH, τH, ιH, pI, pJ] <;> norm_num

theorem right_H (l : Fin 6) :
    uR (bH (pI l)) (bH (pJ l)) =
      (ιH 3 l : ℚ) • τH 0 + (ιH 4 l : ℚ) • τH 1 + (ιH 5 l : ℚ) • τH 2 := by
  fin_cases l <;> ext <;> simp [uR, bH, τH, ιH, pI, pJ] <;> norm_num

/-- `4·ι⁻¹`. -/
def KH : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-2, 2, 1, 2, 2, 1;
     -2, -2, -1, -2, 2, -1;
     0, 0, -2, 0, 0, 2;
     -2, -2, -3, -2, -2, -3;
     0, 4, 2, 0, 4, 2;
     -4, 0, -2, -4, 0, -2]

/-- The functional mod `4` cutting out the image. -/
def nuH : Fin 6 → ℤ := ![2, 2, 1, 2, 2, 1]

/-- `KH ≡ aH·νᵀ mod 4`. -/
def aH : Fin 6 → ℤ := ![1, 3, 2, 1, 2, 2]

/-- `(KH − aH·νᵀ)/4`. -/
def CH : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 0, 0, 0;
     -2, -2, -1, -2, -1, -1;
     -1, -1, -1, -1, -1, 0;
     -1, -1, -1, -1, -1, -1;
     -1, 0, 0, -1, 0, 0;
     -2, -1, -1, -2, -1, -1]

theorem ιH_KH (w : Fin 6 → ℤ) : ιH *ᵥ (KH *ᵥ w) = (4 : ℤ) • w := by
  funext i
  fin_cases i <;> simp [ιH, KH, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring

theorem KH_ιH (w : Fin 6 → ℤ) : KH *ᵥ (ιH *ᵥ w) = (4 : ℤ) • w := by
  funext i
  fin_cases i <;> simp [ιH, KH, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring

theorem KH_eq (w : Fin 6 → ℤ) : KH *ᵥ w = (nuH ⬝ᵥ w) • aH + (4 : ℤ) • (CH *ᵥ w) := by
  funext i
  fin_cases i <;> simp [KH, CH, nuH, aH, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring

theorem nuH_ιH (w : Fin 6 → ℤ) : nuH ⬝ᵥ (ιH *ᵥ w) = 4 * (![0, 0, 0, 1, 1, -1] ⬝ᵥ w) := by
  simp [nuH, ιH, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  ring

/-- **The image of `ιH` is `{v : 4 ∣ ν·v}`**: the cokernel is cyclic of order `4`. -/
theorem range_iff_H (v : Fin 6 → ℤ) : (∃ p, ιH *ᵥ p = v) ↔ (4 : ℤ) ∣ nuH ⬝ᵥ v := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [nuH_ιH]
    exact dvd_mul_right _ _
  · rintro ⟨s, hs⟩
    refine ⟨s • aH + CH *ᵥ v, ?_⟩
    have hKv : KH *ᵥ v = (4 : ℤ) • (s • aH + CH *ᵥ v) := by
      rw [KH_eq, hs, smul_add, smul_smul]
    have := ιH_KH v
    rw [hKv, Matrix.mulVec_smul] at this
    exact smul_right_injective _ (by norm_num : (4 : ℤ) ≠ 0) this

theorem form_add_H (w : Fin 6 → ℤ) :
    N₁ SH (ιH *ᵥ w) + N₂ SH (ιH *ᵥ w) = 2 * (w ⬝ᵥ (wedge2Gram LH.G *ᵥ w)) := by
  simp only [N₁, N₂, LatticeCholesky.tf, SH, ιH, LH, GH, wedge2Gram, KleinQuadric.wedge2,
    KleinQuadric.pI, KleinQuadric.pJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply]
  simp
  ring

theorem form_sub_H (w : Fin 6 → ℤ) :
    N₁ SH (ιH *ᵥ w) - N₂ SH (ιH *ᵥ w) = 8 * pfInt w := by
  simp only [N₁, N₂, LatticeCholesky.tf, SH, ιH, pfInt, KleinQuadric.pf, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six, Matrix.of_apply]
  simp
  ring

/-- **The reduction mod `8`**: `N ≡ 3·ν² mod 8` on each half. -/
theorem sq_H₁ (v : Fin 6 → ℤ) : (8 : ℤ) ∣ N₁ SH v - 3 * muL nuH v ^ 2 :=
  ⟨-(v 0 ^ 2) - v 1 ^ 2 - 3 * v 0 * v 1 - v 0 * v 2 - v 1 * v 2,
    by simp [N₁, muL, nuH, LatticeCholesky.tf, SH]; ring⟩

theorem sq_H₂ (v : Fin 6 → ℤ) : (8 : ℤ) ∣ N₂ SH v - 3 * muR nuH v ^ 2 :=
  ⟨-(v 3 ^ 2) - v 4 ^ 2 - 3 * v 3 * v 4 - v 3 * v 5 - v 4 * v 5,
    by simp [N₂, muR, nuH, LatticeCholesky.tf, SH]; ring⟩

theorem two_dvd_iff_of_eight_dvd {N a : ℤ} (h : (8 : ℤ) ∣ N - 3 * a ^ 2) : 2 ∣ N ↔ 2 ∣ a := by
  obtain ⟨k, hk⟩ := h
  rcases Int.even_or_odd' a with ⟨r, rfl | rfl⟩
  · have e : N = 2 * (4 * k + 6 * r ^ 2) := by linear_combination hk
    exact ⟨fun _ ↦ ⟨r, rfl⟩, fun _ ↦ ⟨_, e⟩⟩
  · have e : N = 2 * (4 * k + 6 * r ^ 2 + 6 * r + 1) + 1 := by linear_combination hk
    generalize 4 * k + 6 * r ^ 2 + 6 * r + 1 = t at e
    omega

theorem diag_H (v : Fin 6 → ℤ) (hv : N₁ SH v = N₂ SH v) :
    (4 * ((2 : ℕ) : ℤ)) ∣ muL nuH v ^ 2 - muR nuH v ^ 2 := by
  have h1 := sq_H₁ v
  have h2 := sq_H₂ v
  rw [hv] at h1
  have h3 : (8 : ℤ) ∣ 3 * (muL nuH v ^ 2 - muR nuH v ^ 2) := by
    have := h2.sub h1
    rwa [show N₂ SH v - 3 * muR nuH v ^ 2 - (N₂ SH v - 3 * muL nuH v ^ 2) =
      3 * (muL nuH v ^ 2 - muR nuH v ^ 2) by ring] at this
  have h4 := (h3.mul_left 3).sub (dvd_mul_right 8 (muL nuH v ^ 2 - muR nuH v ^ 2))
  rw [show 3 * (3 * (muL nuH v ^ 2 - muR nuH v ^ 2)) - 8 * (muL nuH v ^ 2 - muR nuH v ^ 2) =
    muL nuH v ^ 2 - muR nuH v ^ 2 by ring] at h4
  norm_num
  exact h4

/-- **The Hurwitz order is a cyclic gluing at `q = 2`.** -/
def glueH : CyclicGlue 2 where
  L := LH
  S₁ := SH
  S₂ := SH
  ι := ιH
  q := 2
  κ := 8
  nu := nuH
  hq := Nat.prime_two
  hκ := by norm_num
  form_add := form_add_H
  form_sub := form_sub_H
  inj := injective_of_mulVec_left_inv KH_ιH (by norm_num)
  range_iff := fun v ↦ by rw [range_iff_H]; norm_num
  diag := diag_H
  zero₁ := fun v ↦ by push_cast; exact two_dvd_iff_of_eight_dvd (sq_H₁ v)
  zero₂ := fun v ↦ by push_cast; exact two_dvd_iff_of_eight_dvd (sq_H₂ v)
  d₁ := 2
  d₂ := 2
  bound₁ := bound_SH
  bound₂ := bound_SH

/-- **The image of `ιH` has index `4 = 2·2`** (from the Pfaffian side, `det_sq_of_form_sub`). -/
theorem index_range_H : (mulVecHom ιH).range.index = 4 := by
  rw [index_range_mulVecHom (injective_of_mulVec_left_inv KH_ιH (by norm_num))]
  have h := det_sq_of_form_sub SH_isSymm SH_isSymm form_sub_H
  rw [det_SH] at h
  have h2 : ιH.det ^ 2 = (4 : ℤ) ^ 2 := by push_cast at h; nlinarith
  have := Int.natAbs_eq_iff_sq_eq.mpr h2
  simpa using this

/-- **The orbital sums of the Hurwitz order**:
`S_L(−m) = ∑_{h² ∣ m} h·ε₂(m/h²)·R_S(m/h²)²`. -/
theorem orbitalSum_LH {m : ℕ} (hm : 0 < m) :
    orbitalSum LH.G (-(m : ℤ)) =
      ∑ h ∈ (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m),
        (h : ℚ) * (eps 2 (m / h ^ 2) * R SH (m / h ^ 2) * R SH (m / h ^ 2)) :=
  glueH.orbitalSum_eq hm

/-! ## Every prime -/

/-- **For every prime `p` there is a cyclic gluing at `p`** with equal ternary factors. -/
theorem exists_cyclicGlue {p : ℕ} (hp : p.Prime) : ∃ g : CyclicGlue p, g.q = p ∧ g.S₁ = g.S₂ := by
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨glueH, rfl, rfl⟩
  · obtain ⟨_, _, Q, hS⟩ := exists_quatGlue hp hp2
    exact ⟨Q.toTernaryGlue.toCyclicGlue, rfl, hS⟩

/-- **The ternary split of the orbital sums at every prime `p`**: the norm form `L` of a maximal
order in the quaternion algebra ramified at `p` and `∞`, and its Gross lattice `S`
(`det S = 4p²`), satisfy `S_L(−m) = ∑_{h² ∣ m} h·ε_p(m/h²)·R_S(m/h²)²` for all `m ≥ 1`. -/
theorem orbitalSum_eq_of_prime {p : ℕ} (hp : p.Prime) :
    ∃ (L : EvenQuatGram p) (S : Matrix (Fin 3) (Fin 3) ℤ), S.det = 4 * (p : ℤ) ^ 2 ∧
      ∀ m : ℕ, 0 < m → orbitalSum L.G (-(m : ℤ)) =
        ∑ h ∈ (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m),
          (h : ℚ) * (eps p (m / h ^ 2) * R S (m / h ^ 2) ^ 2) := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨LH, SH, det_SH, fun m hm ↦ ?_⟩
    rw [orbitalSum_LH hm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    ring
  · exact exists_orbitalSum_eq hp hp2

end TauTrack.TernarySplit.Hurwitz
