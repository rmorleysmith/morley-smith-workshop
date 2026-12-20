module

public import TauTrack.GrossZagier.PrimeLevelDuality.Basic
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Orbital sums as weighted counts on the Klein quadric

For a positive definite even quaternary Gram matrix `G` and `D < 0`, the corpus's orbital sum
`S_G(D) = ∑_{T ∈ reducedEvenForms D} r_G⁽²⁾(T) / #Aut⁺(T)` (`PrimeLevelDuality.orbitalSum`) counts
the `SL(2, ℤ)`-orbits of pairs `X = (X₀, X₁)` of lattice vectors with Gram determinant `−D`
(`KleinOrbitalBocherer.orbitalRepSum_eq_card_sl2Orbits`), and those fibre over the Plücker vectors
`p = X₀ ∧ X₁` on the Klein quadric shell `kleinShell G D = {pf p = 0, pᵀ (Λ² G) p = −D}`
(`KleinOrbitalBocherer.sl2OrbitSigmaEquiv`). This file counts the fibres and regroups the sum.

* `card_pluckerFiber_stdVec`: the pairs with `X₀ ∧ X₁ = n·e₀₁` modulo `SL(2, ℤ)` are the
  `2 × 2` integer matrices of determinant `n` modulo `SL(2, ℤ)`, so there are `σ₁(n)` of them
  (Tau Ceti's `FixedDetMatrices.ncard_reps`, the Hecke coset count).
* `card_pluckerFiber`: **every fibre over `p ≠ 0` with `pf p = 0` has `σ₁(gcd p)` orbits**.
* `orbitalSum_eq_sum_kleinShell`: **`S_G(D) = ∑_{p ∈ kleinShell G D} σ₁(gcd p)`**.
* `orbitalSum_eq_sum_kleinCount`: writing `σ₁(g) = ∑_{h ∣ g} h` and dividing by `h`,
  **`S_G(−m) = ∑_{h² ∣ m} h · #kleinShell G (−m/h²)`**, where `#kleinShell` counts all lattice
  points of the shell, primitive or not.

The count `σ₁(n)` of `SL(2, ℤ)\{det = n}` is Hermite's; the regrouping is the one behind the
Eichler–Zagier and Maass relations `A(T) = ∑_{h ∣ cont T} h^{k−1} c(det T/h²)`. No novelty is
claimed.
-/

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace TauTrack.TernarySplit

open TauTrack.Siegel TauTrack.Siegel.KleinQuadric
open TauTrack.GrossZagier.BochererBridge TauTrack.GrossZagier.KleinOrbitalBocherer
open TauTrack.GrossZagier.PrimeLevelDuality

/-! ## The fibre over `n·e₀₁` -/

/-- The Plücker vector `n·e₀₁`. -/
abbrev stdVec (n : ℤ) : Fin 6 → ℤ := ![n, 0, 0, 0, 0, 0]

/-- The `2 × 2` block `(Xᵢⱼ)_{i, j < 2}` of a pair of vectors of `ℤ⁴`. -/
def block (X : Fin 2 → Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![X 0 0, X 0 1; X 1 0, X 1 1]

/-- The pair of vectors with `2 × 2` block `A` and zero last two coordinates. -/
def ofBlock (A : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → Fin 4 → ℤ :=
  ![![A 0 0, A 0 1, 0, 0], ![A 1 0, A 1 1, 0, 0]]

theorem pluckerInt_ofBlock (A : Matrix (Fin 2) (Fin 2) ℤ) :
    pluckerInt (ofBlock A) = stdVec A.det := by
  ext k
  fin_cases k <;> simp [pluckerInt, pluckerVec, ofBlock, Matrix.det_fin_two]

theorem block_ofBlock (A : Matrix (Fin 2) (Fin 2) ℤ) : block (ofBlock A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem block_actMat2 (U : Matrix (Fin 2) (Fin 2) ℤ) (X : Fin 2 → Fin 4 → ℤ) :
    block (actMat2 U X) = Uᵀ * block X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, actMat2, Matrix.mul_apply, Fin.sum_univ_two]

/-- **A pair with `X₀ ∧ X₁ = n·e₀₁`, `n ≠ 0`, lies in the plane `e₀, e₁`.** -/
theorem eq_ofBlock_of_pluckerInt_eq {n : ℤ} (hn : n ≠ 0) {X : Fin 2 → Fin 4 → ℤ}
    (hX : pluckerInt X = stdVec n) : X = ofBlock (block X) := by
  have h k := congrFun hX k
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp [pluckerInt, pluckerVec] at h0 h1 h2 h3 h4 h5
  have e02 : n * X 0 2 = 0 := by linear_combination -(X 0 2 * h0) + X 0 1 * h1 - X 0 0 * h3
  have e12 : n * X 1 2 = 0 := by linear_combination -(X 1 2 * h0) + X 1 1 * h1 - X 1 0 * h3
  have e03 : n * X 0 3 = 0 := by linear_combination -(X 0 3 * h0) + X 0 1 * h2 - X 0 0 * h4
  have e13 : n * X 1 3 = 0 := by linear_combination -(X 1 3 * h0) + X 1 1 * h2 - X 1 0 * h4
  have z02 := (mul_eq_zero.mp e02).resolve_left hn
  have z12 := (mul_eq_zero.mp e12).resolve_left hn
  have z03 := (mul_eq_zero.mp e03).resolve_left hn
  have z13 := (mul_eq_zero.mp e13).resolve_left hn
  funext i k
  fin_cases i <;> fin_cases k <;> simp [ofBlock, block, z02, z12, z03, z13]

theorem det_block_of_pluckerInt_eq {n : ℤ} {X : Fin 2 → Fin 4 → ℤ}
    (hX : pluckerInt X = stdVec n) : (block X).det = n := by
  have h0 := congrFun hX 0
  simp [pluckerInt, pluckerVec] at h0
  rw [Matrix.det_fin_two]
  simpa [block] using h0

/-- The transpose of an element of `SL(2, ℤ)`. -/
def sl2Transpose (γ : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ, by rw [Matrix.det_transpose]; exact γ.2⟩

@[simp]
theorem coe_sl2Transpose (γ : SL(2, ℤ)) :
    ((sl2Transpose γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ :=
  rfl

/-- The representative `(a b; 0 d)` as a point of the fibre over `n·e₀₁`. -/
def repToFibre {n : ℤ} (A : FixedDetMatrices.reps n) :
    {X : Fin 2 → Fin 4 → ℤ // pluckerInt X = stdVec n} :=
  ⟨ofBlock A.1.1, by rw [pluckerInt_ofBlock, A.1.2]⟩

/-- **The fibre over `n·e₀₁` modulo `SL(2, ℤ)` is in bijection with Hermite's representatives.** -/
theorem bijective_repToFibre {n : ℤ} (hn : n ≠ 0) :
    Function.Bijective (fun A : FixedDetMatrices.reps n ↦
      Quotient.mk (pluckerFiberSetoid (stdVec n)) (repToFibre A)) := by
  constructor
  · intro A B hAB
    obtain ⟨γ, hγ⟩ := Quotient.exact hAB
    have hb := congrArg block hγ
    simp only [repToFibre, block_actMat2, block_ofBlock] at hb
    apply Subtype.ext
    refine FixedDetMatrices.eq_of_smul_eq_of_mem_reps (g := sl2Transpose γ) A.2 B.2 ?_
    apply Subtype.ext
    rw [FixedDetMatrices.smul_coe, coe_sl2Transpose]
    exact hb
  · intro q
    induction q using Quotient.inductionOn with
    | h X =>
      let A : FixedDetMatrix (Fin 2) ℤ n := ⟨block X.1, det_block_of_pluckerInt_eq X.2⟩
      obtain ⟨g, hg⟩ := FixedDetMatrices.exists_smul_mem_reps hn A
      refine ⟨⟨g • A, hg⟩, ?_⟩
      apply Quotient.sound
      refine ⟨sl2Transpose g⁻¹, ?_⟩
      show actMat2 _ (ofBlock (g • A).1) = X.1
      have hX : block (actMat2 ((sl2Transpose g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
          (ofBlock (g • A).1)) = block X.1 := by
        rw [block_actMat2, block_ofBlock, FixedDetMatrices.smul_coe, coe_sl2Transpose,
          Matrix.transpose_transpose, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
          inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
      have hpl : pluckerInt (actMat2 ((sl2Transpose g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
          (ofBlock (g • A).1)) = stdVec n := by
        rw [pluckerInt_actMat2_sl2, pluckerInt_ofBlock, (g • A).2]
      rw [eq_ofBlock_of_pluckerInt_eq hn hpl, hX, ← eq_ofBlock_of_pluckerInt_eq hn X.2]

/-- **`σ₁(n)` orbits over `n·e₀₁`.** -/
theorem card_pluckerFiber_stdVec {n : ℤ} (hn : n ≠ 0) :
    Nat.card (Quotient (pluckerFiberSetoid (stdVec n))) = ArithmeticFunction.sigma 1 n.natAbs := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_repToFibre hn)), Nat.card_coe_set_eq,
    FixedDetMatrices.ncard_reps]

/-- **Every fibre over a nonzero point of the Klein quadric has `σ₁(gcd p)` orbits.** -/
theorem card_pluckerFiber {p : Fin 6 → ℤ} (hp : p ≠ 0) (hpf : pfInt p = 0) :
    Nat.card (Quotient (pluckerFiberSetoid p)) = ArithmeticFunction.sigma 1 (gcd6 p) := by
  have hg : gcd6 p ≠ 0 := gcd6_ne_zero_of_ne_zero hp
  have hstd : pfInt (stdVec (gcd6 p : ℤ)) = 0 := by simp [pfInt, pf]
  rw [Nat.card_congr (pluckerFiberQuotEquiv_of_gcd6_eq hp hpf hstd (gcd6_stdBasis0 _).symm),
    card_pluckerFiber_stdVec (by exact_mod_cast hg), Int.natAbs_natCast]

/-! ## The orbital sum as a weighted count on the Klein quadric -/

/-- **`S_G(D) = ∑_{p ∈ kleinShell G D} σ₁(gcd p)`**, for a finite shell. -/
theorem orbitalSum_eq_sum_kleinShell {N : ℕ} [NeZero N] (c : EvenQuatGram N) {D : ℤ}
    (hD : D < 0) (hfin : (kleinShell c.G D).Finite) :
    orbitalSum c.G D = ∑ p ∈ hfin.toFinset, (ArithmeticFunction.sigma 1 (gcd6 p) : ℚ) := by
  have := hfin.fintype
  have hfib : ∀ p : kleinShell c.G D,
      Nat.card (Quotient (pluckerFiberSetoid p.1)) = ArithmeticFunction.sigma 1 (gcd6 p.1) :=
    fun p ↦ card_pluckerFiber (ne_zero_of_mem_kleinShell hD p.2) p.2.1
  have hfinite : ∀ p : kleinShell c.G D, Finite (Quotient (pluckerFiberSetoid p.1)) := by
    intro p
    have hpos : 0 < Nat.card (Quotient (pluckerFiberSetoid p.1)) := by
      rw [hfib p]
      exact ArithmeticFunction.sigma_pos _ _
        (gcd6_ne_zero_of_ne_zero (ne_zero_of_mem_kleinShell hD p.2))
    exact (Nat.card_pos_iff.mp hpos).2
  rw [orbitalSum, orbitalRepSum_eq_card_sl2Orbits c.symm c.even (Nat.pos_of_ne_zero
    (NeZero.ne N)) c.mul c.pos hD, Nat.card_congr (sl2OrbitSigmaEquiv c.G D), Nat.card_sigma]
  push_cast
  simp_rw [hfib]
  rw [← Finset.sum_coe_sort hfin.toFinset]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun p ↦ by simp) _ _ fun p ↦ rfl

/-- The number of lattice points of the shell `kleinShell G (−m)`. -/
noncomputable def kleinCount (G : Matrix (Fin 4) (Fin 4) ℤ) (m : ℕ) : ℕ :=
  Nat.card (kleinShell G (-(m : ℤ)))

theorem wedge2Gram_smul (G : Matrix (Fin 4) (Fin 4) ℤ) (h : ℤ) (p : Fin 6 → ℤ) :
    (h • p) ⬝ᵥ (wedge2Gram G *ᵥ (h • p)) = h ^ 2 * (p ⬝ᵥ (wedge2Gram G *ᵥ p)) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem pfInt_smul (h : ℤ) (p : Fin 6 → ℤ) : pfInt (h • p) = h ^ 2 * pfInt p := pf_smul h p

/-- `h² ∣ W(p)` when `h ∣ p`. -/
theorem sq_dvd_of_dvd_gcd6 {G : Matrix (Fin 4) (Fin 4) ℤ} {D : ℤ} {p : Fin 6 → ℤ}
    (hp : p ∈ kleinShell G D) {h : ℕ} (hh : h ∣ gcd6 p) : ((h : ℤ) ^ 2) ∣ -D := by
  obtain ⟨q, rfl⟩ : ∃ q : Fin 6 → ℤ, p = (h : ℤ) • q := by
    refine ⟨fun i ↦ p i / h, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' ((dvd_gcd6_iff.mp hh) i)).symm
  rw [← hp.2, wedge2Gram_smul]
  exact dvd_mul_right _ _

/-- **Dividing by `h`**: the points of `kleinShell G (−m)` divisible by `h` are `h` times the
points of `kleinShell G (−m/h²)`, when `h² ∣ m` and `h ≠ 0`. -/
def kleinShellDvdEquiv (G : Matrix (Fin 4) (Fin 4) ℤ) {m h : ℕ} (hh : h ≠ 0) (hm : h ^ 2 ∣ m) :
    {p : kleinShell G (-(m : ℤ)) // h ∣ gcd6 p.1} ≃ kleinShell G (-((m / h ^ 2 : ℕ) : ℤ)) where
  toFun p := ⟨fun i ↦ p.1.1 i / h, by
    have hq : p.1.1 = (h : ℤ) • (fun i ↦ p.1.1 i / h) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (Int.mul_ediv_cancel' ((dvd_gcd6_iff.mp p.2) i)).symm
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    rw [hq] at h1 h2
    rw [pfInt_smul] at h1
    rw [wedge2Gram_smul] at h2
    have hh2 : ((h : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hh)
    refine ⟨(mul_eq_zero.mp h1).resolve_left hh2, ?_⟩
    obtain ⟨k, hk⟩ := hm
    have hk' : m / h ^ 2 = k := by
      rw [hk, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero hh) 2)]
    have hmk : (m : ℤ) = (h : ℤ) ^ 2 * k := by exact_mod_cast hk
    rw [hk']
    apply mul_left_cancel₀ hh2
    linear_combination h2 + hmk⟩
  invFun q := ⟨⟨(h : ℤ) • q.1, by
    refine ⟨by rw [pfInt_smul, q.2.1, mul_zero], ?_⟩
    rw [wedge2Gram_smul, q.2.2]
    obtain ⟨k, hk⟩ := hm
    rw [hk, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero hh) 2)]
    push_cast
    ring⟩, by
    rw [dvd_gcd6_iff]
    intro i
    exact dvd_mul_right _ _⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' ((dvd_gcd6_iff.mp p.2) i)
  right_inv q := by
    apply Subtype.ext
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hh)

/-- **`S_G(−m) = ∑_{h² ∣ m} h · #kleinShell G (−m/h²)`**, for finite shells. -/
theorem orbitalSum_eq_sum_kleinCount {N : ℕ} [NeZero N] (c : EvenQuatGram N) {m : ℕ}
    (hm : 0 < m) (hfin : ∀ m' : ℕ, (kleinShell c.G (-(m' : ℤ))).Finite) :
    orbitalSum c.G (-(m : ℤ)) =
      ∑ h ∈ (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m),
        (h : ℚ) * (kleinCount c.G (m / h ^ 2) : ℚ) := by
  classical
  have hD : -(m : ℤ) < 0 := by omega
  rw [orbitalSum_eq_sum_kleinShell c hD (hfin m)]
  set K := (hfin m).toFinset with hK
  set H := (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m) with hH
  -- every divisor of `gcd p` lies in `H`
  have hsub : ∀ p ∈ K, ∀ h ∈ Nat.divisors (gcd6 p), h ∈ H := by
    intro p hp h hh
    have hpK : p ∈ kleinShell c.G (-(m : ℤ)) := (hfin m).mem_toFinset.mp hp
    have hdvd : h ∣ gcd6 p := Nat.dvd_of_mem_divisors hh
    have hsq := sq_dvd_of_dvd_gcd6 hpK hdvd
    rw [neg_neg] at hsq
    have hsq' : h ^ 2 ∣ m := by exact_mod_cast hsq
    rw [hH, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨(Dvd.intro_left _ rfl).trans hsq', hm.ne'⟩, hsq'⟩
  have hsig : ∀ p ∈ K, (ArithmeticFunction.sigma 1 (gcd6 p) : ℚ) =
      ∑ h ∈ H, if h ∣ gcd6 p then (h : ℚ) else 0 := by
    intro p hp
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext h
    simp only [Finset.mem_filter]
    constructor
    · intro hh
      exact ⟨hsub p hp h hh, Nat.dvd_of_mem_divisors hh⟩
    · rintro ⟨-, hh⟩
      have hpK : p ∈ kleinShell c.G (-(m : ℤ)) := (hfin m).mem_toFinset.mp hp
      exact Nat.mem_divisors.mpr ⟨hh, gcd6_ne_zero_of_ne_zero (ne_zero_of_mem_kleinShell hD hpK)⟩
  rw [Finset.sum_congr rfl hsig, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hhH
  rw [hH, Finset.mem_filter] at hhH
  have hh0 : h ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hhH.1)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  rw [kleinCount, ← Nat.card_congr (kleinShellDvdEquiv c.G hh0 hhH.2),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun p ↦ p ∈ kleinShell c.G (-(m : ℤ)))
      (fun p ↦ h ∣ gcd6 p))]
  have hset : {p : Fin 6 → ℤ | p ∈ kleinShell c.G (-(m : ℤ)) ∧ h ∣ gcd6 p} =
      ↑(K.filter fun p ↦ h ∣ gcd6 p) := by
    ext p
    simp [K]
  change _ = Nat.card ↥{p : Fin 6 → ℤ | p ∈ kleinShell c.G (-(m : ℤ)) ∧ h ∣ gcd6 p}
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

end TauTrack.TernarySplit
