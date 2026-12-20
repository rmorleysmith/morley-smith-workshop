module

public import TauTrack.ShimuraKohnen.LiftHecke
public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
public import TauCeti.Data.Nat.Factorization.PrimePowerProd.Basic

/-!
# The lift and `T(n)` for every `n`: `T(n) ∘ Φ = Φ ∘ T(n²)`

`LiftHecke.lean` proved `T(p)Φ(h) = Φ(T(p²)h)` at every prime. Here the relation is carried to
every `n ≥ 1` by multiplicativity on both sides.

* **`heckeTCuspLevelOne_mul_of_coprime`**: `T(mn) = T(m)T(n)` for coprime `m`, `n`, as operators
  on `S_K(SL(2, ℤ))`, checked on TauCeti's newform basis (`levelOneNewformBasis`) through the
  multiplicativity of normalised eigenform coefficients.
* **`heckeTAt_mul_eq_sum`**: **Hecke's multiplication rule**
  `T(m)T(n) = Σ_{d ∣ (m, n)} d^{K−1} T(mn/d²)`, the operator form of TauCeti's Hecke-ring identity
  `heckeTCompositeGamma0_mul_eq_sum_divisors_gcd`, again on the newform basis against
  `qExpansion_coeff_heckeTCuspLevelOne`.
* **`heckeTAt_eq_primePowerProd`**: TauCeti's `T(n)` is the ordered product of its prime-power
  blocks (`TauCeti.Nat.primePowerProd`), peeled at the least prime factor (`minFac_split`).
* **`kohnenTPow`**, **`kohnenTN`**: Kohnen's `T(n²)` on the plus space for every `n`, by Hecke's
  recursion `T(p^{2r+4}) = T(p²)T(p^{2r+2}) − p^{2k−3}T(p^{2r})` and the same ordered product.
  **`commute_kohnenTEnd`**, **`commute_kohnenTPow`**, **`kohnenTN_mul_of_coprime`**:
  `T(m²n²) = T(m²)T(n²)` for coprime `m`, `n`. **`kohnenTN_apply_of_eigen`**: a common
  `T(p²)`-eigenvector has `T(n²)`-eigenvalue the `n`-th coefficient of
  `Π_p (1 − λ(p)p^{−s} + p^{2k−3−2s})⁻¹` (`heckeAF`).
* **`liftLin`**: the lift `Φ` as a `ℂ`-linear map from the coefficient space of `J^cusp_{λ+1,1}`
  (Kohnen's plus space) to `S_{2λ}(SL(2, ℤ))`. **`liftLin_kohnenTN`**:
  **`Φ ∘ T(n²) = T(n) ∘ Φ`** for every `n ≥ 1`; **`heckeT_shkCusp_n`** in terms of plus forms.
* **`heckeT_shkCusp_n_of_eigen`**, **`heckeT_shkCusp_hTen_n`**: the lift of a common eigenform is a
  `T(n)`-eigenform for every `n`; for `φ_{10,1}`, `T(n)(ΔE₆) = τ₁₈(n)·ΔE₆` with `τ₁₈` the
  multiplicative extension of `c(3p²) + (−3/p)p⁸`.

**Links reached.** TauCeti's newform basis, its `primePowerProd`, the corpus's Kohnen operator
(`HeckePlus.lean`) and the `D = −4` lift (`LiftHecke.lean`) give Shimura's Hecke equivariance
`T(n) ∘ Φ = Φ ∘ T(n²)` at every `n`, and Hecke's multiplication rule as an operator identity. The
classical results reached: Hecke's rule `T(m)T(n) = Σ d^{k−1}T(mn/d²)` on level one, and the
multiplicativity of Kohnen's `T(n²)`.

Absence check, 8 Dec 2026: `grep -rn "heckeTCuspLevelOne_mul\|mul_of_coprime\|mul_eq_sum"` over
TauCeti's `NumberTheory/` finds the coprime and divisor-sum rules at Hecke-ring level
(`heckeTCompositeGamma0_mul_of_coprime`, `heckeTCompositeGamma0_mul_eq_sum_divisors_gcd`), on
modular symbols (`heckeTSymbol_mul_of_coprime`), and on `M_k(N, χ)` through the ring map
`heckeRingHomCharSpace` (used in `Nebentypus/CoefficientFormula.lean`); none for the level-one
operators `heckeTCuspLevelOne`.

Sources: Hecke, *Math. Ann.* 114 (1937); Serre, *A Course in Arithmetic*, VII §5; Shimura,
*Ann. of Math.* 97 (1973); Kohnen, *Math. Ann.* 248 (1980) `[memory]`. No named inputs. No novelty
is claimed.
-/

@[expose] public section

open Complex ModularForm ArithmeticFunction
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## TauCeti's `T(n)` for composite `n` -/

/-- **`T(mn) = T(m)T(n)` for coprime `m`, `n`** on `S_K(SL(2, ℤ))`, read off on TauCeti's newform
basis from the multiplicativity of newform coefficients. -/
theorem heckeTCuspLevelOne_mul_of_coprime (K : ℤ) {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) :
    TauCeti.heckeTCuspLevelOne K (m * n) =
      TauCeti.heckeTCuspLevelOne K m * TauCeti.heckeTCuspLevelOne K n :=
  (TauCeti.levelOneNewformBasis K).ext fun f ↦ by
    rw [mul_apply_eq_comp, TauCeti.heckeTCuspLevelOne_levelOneNewformBasis,
      TauCeti.heckeTCuspLevelOne_levelOneNewformBasis, map_smul,
      TauCeti.heckeTCuspLevelOne_levelOneNewformBasis, smul_smul]
    congr 1
    have h := f.toEigenformAwayFromLevel.qExpansion_coeff_mul f.isNorm
      (m := ⟨m, Nat.pos_of_neZero m⟩) (n := ⟨n, Nat.pos_of_neZero n⟩) hmn
      (Nat.coprime_one_right _) (Nat.coprime_one_right _)
    simp only [PNat.mk_coe] at h
    rw [h, mul_comm]

/-- `T(n)` on `S_K(SL(2, ℤ))`, with the junk value `1` at `n = 0`. -/
noncomputable def heckeTAt (K : ℤ) (n : ℕ) : Module.End ℂ (CuspForm 𝒮ℒ K) :=
  if h : n = 0 then 1 else haveI : NeZero n := ⟨h⟩; TauCeti.heckeTCuspLevelOne K n

theorem heckeTAt_eq (K : ℤ) (n : ℕ) [NeZero n] :
    heckeTAt K n = TauCeti.heckeTCuspLevelOne K n := by
  simp only [heckeTAt, NeZero.ne n, ↓reduceDIte]

theorem heckeTAt_one (K : ℤ) : heckeTAt K 1 = 1 := by
  rw [heckeTAt_eq, TauCeti.heckeTCuspLevelOne_one]

theorem heckeTAt_mul_of_coprime (K : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) : heckeTAt K (m * n) = heckeTAt K m * heckeTAt K n := by
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  rw [heckeTAt_eq, heckeTAt_eq, heckeTAt_eq, heckeTCuspLevelOne_mul_of_coprime K hmn]

/-- **Hecke's multiplication rule** on `S_K(SL(2, ℤ))`:
`T(m)T(n) = Σ_{d ∣ (m, n)} d^{K−1} T(mn/d²)` for `m, n ≥ 1`, checked on TauCeti's newform basis
against the coefficient formula `qExpansion_coeff_heckeTCuspLevelOne`. -/
theorem heckeTAt_mul_eq_sum (K : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    heckeTAt K m * heckeTAt K n =
      ∑ d ∈ (m.gcd n).divisors, ((d : ℂ) ^ (K - 1)) • heckeTAt K (m * n / d ^ 2) := by
  refine (TauCeti.levelOneNewformBasis K).ext fun f ↦ ?_
  set b := TauCeti.levelOneNewformBasis K f with hbdef
  set a : ℕ → ℂ := fun j ↦ (qExpansion 1 f.toCuspForm).coeff j with hadef
  have hb : ∀ j, j ≠ 0 → heckeTAt K j b = a j • b := fun j hj ↦ by
    have : NeZero j := ⟨hj⟩
    rw [heckeTAt_eq, hbdef, TauCeti.heckeTCuspLevelOne_levelOneNewformBasis]
  have hqb : ∀ j, (qExpansion 1 b).coeff j = a j := fun j ↦ by
    rw [hbdef, TauCeti.coe_levelOneNewformBasis_apply]
  have hcoef : a n * a m =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (K - 1) * a (m * n / d ^ 2) := by
    have : NeZero n := ⟨hn⟩
    have h := TauCeti.qExpansion_coeff_heckeTCuspLevelOne K n b m
    rw [hbdef, TauCeti.heckeTCuspLevelOne_levelOneNewformBasis, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
      ← hbdef, hqb] at h
    simp only [hqb, smul_eq_mul] at h
    exact h
  have hdiv : ∀ d ∈ (m.gcd n).divisors, m * n / d ^ 2 ≠ 0 := fun d hd ↦ by
    have hd' := Nat.dvd_of_mem_divisors hd
    have hdm : d ∣ m := hd'.trans (Nat.gcd_dvd_left m n)
    have hdn : d ∣ n := hd'.trans (Nat.gcd_dvd_right m n)
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hsq : d ^ 2 ∣ m * n := by rw [pow_two]; exact mul_dvd_mul hdm hdn
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hm hn)) hsq)
      (pow_pos hd0 2)).ne'
  rw [mul_apply_eq_comp, hb n hn, map_smul, hb m hm, smul_smul, hcoef, Finset.sum_smul,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [LinearMap.smul_apply, hb _ (hdiv d hd), smul_smul]

/-- The peeling step of `primePowerProd` on the natural numbers. -/
theorem minFac_split {n : ℕ} (hn : 1 < n) :
    n.minFac.Prime ∧ n.minFac ^ n.factorization n.minFac * (n / n.minFac ^ n.factorization n.minFac)
      = n ∧ (n.minFac ^ n.factorization n.minFac).Coprime (n / n.minFac ^ n.factorization n.minFac)
      ∧ n / n.minFac ^ n.factorization n.minFac < n ∧ n / n.minFac ^ n.factorization n.minFac ≠ 0
      := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hn0 : n ≠ 0 := by omega
  have hv : 0 < n.factorization n.minFac :=
    hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
  refine ⟨hp, Nat.ordProj_mul_ordCompl_eq_self n _, (Nat.coprime_ordCompl hp hn0).pow_left _,
    Nat.div_lt_self (by omega) (Nat.one_lt_pow hv.ne' hp.one_lt), ?_⟩
  exact (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n _))
    (pow_pos hp.pos _)).ne'

/-- **TauCeti's `T(n)` is the ordered product of its prime-power blocks** `T(p^{v_p(n)})`. -/
theorem heckeTAt_eq_primePowerProd (K : ℤ) {n : ℕ} (hn : n ≠ 0) :
    heckeTAt K n = TauCeti.Nat.primePowerProd (fun p r ↦ heckeTAt K (p ^ r)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_trichotomy n 1 with h | rfl | h
    · omega
    · rw [TauCeti.Nat.primePowerProd_one, heckeTAt_one]
    · obtain ⟨hp, hsplit, hcop, hlt, hne⟩ := minFac_split h
      rw [TauCeti.Nat.primePowerProd_of_one_lt _ h, ← ih _ hlt hne,
        ← heckeTAt_mul_of_coprime K (pow_ne_zero _ hp.ne_zero) hne hcop, hsplit]

/-- **Intertwining passes to ordered prime-power products.** -/
theorem comp_primePowerProd {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂]
    [Module ℂ M₂] (L : M₁ →ₗ[ℂ] M₂) (f : ℕ → ℕ → Module.End ℂ M₁)
    (g : ℕ → ℕ → Module.End ℂ M₂) (h : ∀ p, p.Prime → ∀ r, L ∘ₗ f p r = g p r ∘ₗ L) (n : ℕ) :
    L ∘ₗ TauCeti.Nat.primePowerProd f n = TauCeti.Nat.primePowerProd g n ∘ₗ L := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge 1 n with hn | hn
    · obtain ⟨hp, -, -, hlt, -⟩ := minFac_split hn
      rw [TauCeti.Nat.primePowerProd_of_one_lt _ hn, TauCeti.Nat.primePowerProd_of_one_lt _ hn,
        Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h _ hp,
        LinearMap.comp_assoc, ih _ hlt, LinearMap.comp_assoc]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;>
        simp [Module.End.one_eq_id]

/-- **Eigenvectors pass to ordered prime-power products**: if each block acts on `d` by `a(p^r)`
for a multiplicative `a`, then the product over `n` acts by `a(n)`. -/
theorem primePowerProd_apply_of_eigen {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : ℕ → ℕ → Module.End ℂ M) {a : ArithmeticFunction ℂ} (ha : a.IsMultiplicative) {d : M}
    (h : ∀ p, p.Prime → ∀ r, f p r d = a (p ^ r) • d) {n : ℕ} (hn : n ≠ 0) :
    TauCeti.Nat.primePowerProd f n d = a n • d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_trichotomy n 1 with h1 | rfl | h1
    · omega
    · simp [ha.map_one]
    · obtain ⟨hp, hsplit, hcop, hlt, hne⟩ := minFac_split h1
      rw [TauCeti.Nat.primePowerProd_of_one_lt _ h1, mul_apply_eq_comp, ih _ hlt hne,
        map_smul, h _ hp, smul_smul, ← ha.map_mul_of_coprime hcop.symm, mul_comm (n / _), hsplit]

/-! ## Kohnen's `T(n²)` for every `n` -/

section PlusSide

variable {k : ℤ} (hk1 : 1 ≤ k) (hke : Even k)

/-- `T(p^{2r})` on the plus space by Hecke's recursion: `T(1) = 1`, `T(p²)` Kohnen's operator,
`T(p^{2r+4}) = T(p²)T(p^{2r+2}) − p^{2k−3}T(p^{2r})`. -/
noncomputable def kohnenTPow (p : ℕ) : ℕ → Module.End ℂ (jacobiCuspCoeffs k)
  | 0 => 1
  | 1 => if hp : p.Prime then kohnenTEnd hk1 hke hp else 1
  | r + 2 => kohnenTPow p 1 * kohnenTPow p (r + 1) - ((p : ℂ) ^ (2 * k - 3)) • kohnenTPow p r

/-- **Kohnen's `T(n²)` for every `n ≥ 1`**: the ordered product of the prime-power blocks. -/
noncomputable def kohnenTN (n : ℕ) : Module.End ℂ (jacobiCuspCoeffs k) :=
  TauCeti.Nat.primePowerProd (kohnenTPow hk1 hke) n

theorem kohnenTPow_one {p : ℕ} (hp : p.Prime) : kohnenTPow hk1 hke p 1 = kohnenTEnd hk1 hke hp := by
  simp only [kohnenTPow, hp, ↓reduceDIte]

theorem kohnenTN_prime {p : ℕ} (hp : p.Prime) : kohnenTN hk1 hke p = kohnenTEnd hk1 hke hp := by
  rw [kohnenTN, TauCeti.Nat.primePowerProd_prime _ hp, kohnenTPow_one]

/-- **A common `T(p²)`-eigenvector is a `T(n²)`-eigenvector with eigenvalue `λ(n)`**, the
coefficients of the Hecke series `Π_p (1 − ev(p)p^{−s} + p^{2k−3−2s})⁻¹`. -/
theorem kohnenTN_apply_of_eigen {ev : ℕ → ℂ} {d : jacobiCuspCoeffs k}
    (hev : ∀ p (hp : p.Prime), kohnenTEnd hk1 hke hp d = ev p • d) {n : ℕ} (hn : n ≠ 0) :
    kohnenTN hk1 hke n d = heckeAF k ev n • d := by
  refine primePowerProd_apply_of_eigen _ (isMultiplicative_heckeAF k ev) (fun p hp r ↦ ?_) hn
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r, ih with
    | 0, _ => simp [kohnenTPow, (isMultiplicative_heckeAF k ev).map_one]
    | 1, _ => rw [kohnenTPow_one hk1 hke hp, hev p hp, pow_one, heckeAF_prime k ev hp]
    | r + 2, ih =>
      rw [kohnenTPow, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        ih (r + 1) (by omega), ih r (by omega), map_smul, kohnenTPow_one hk1 hke hp, hev p hp,
        heckeAF_rec k ev hp, smul_smul, smul_smul, ← sub_smul]
      ring_nf

/-- Kohnen's `T(p²)` and `T(q²)` commute on the coefficient space (`kohnenT_comm`). -/
theorem commute_kohnenTEnd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Commute (kohnenTEnd hk1 hke hp) (kohnenTEnd hk1 hke hq) :=
  LinearMap.ext fun d ↦ Subtype.ext <| by
    simp only [mul_apply_eq_comp, kohnenTEnd_apply]
    exact kohnenT_comm hp hq k d.2.2.1

/-- Whatever commutes with `T(p²)` commutes with every `T(p^{2r})`. -/
theorem commute_kohnenTPow {p : ℕ} {X : Module.End ℂ (jacobiCuspCoeffs k)}
    (h : ∀ hp : p.Prime, Commute X (kohnenTEnd hk1 hke hp)) (r : ℕ) :
    Commute X (kohnenTPow hk1 hke p r) := by
  have h1 : Commute X (kohnenTPow hk1 hke p 1) := by
    by_cases hp : p.Prime
    · rw [kohnenTPow_one hk1 hke hp]; exact h hp
    · simp only [kohnenTPow, hp, ↓reduceDIte]; exact Commute.one_right X
  suffices ∀ r, Commute X (kohnenTPow hk1 hke p r) ∧ Commute X (kohnenTPow hk1 hke p (r + 1)) from
    (this r).1
  intro r
  induction r with
  | zero => exact ⟨by simp only [kohnenTPow]; exact Commute.one_right X, h1⟩
  | succ r ih =>
    refine ⟨ih.2, ?_⟩
    simp only [kohnenTPow] at ih h1 ⊢
    exact Commute.sub_right (R := Module.End ℂ (jacobiCuspCoeffs k)) (h1.mul_right ih.2)
      (ih.1.smul_right _)

/-- **`T(m²n²) = T(m²)T(n²)` for coprime `m`, `n`** in the plus space. -/
theorem kohnenTN_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    kohnenTN hk1 hke (m * n) = kohnenTN hk1 hke m * kohnenTN hk1 hke n :=
  TauCeti.Nat.primePowerProd_mul_of_coprime _ hmn fun _ _ _ _ _ ↦
    commute_kohnenTPow hk1 hke (fun hq' ↦ (commute_kohnenTPow hk1 hke
      (fun hp' ↦ commute_kohnenTEnd hk1 hke hq' hp') _).symm) _

end PlusSide

/-! ## The lift as a linear map on the coefficient space -/

theorem twSum_add_smul (lam : ℕ) (a b : ℂ) (c c' : ℤ → ℂ) (n : ℕ) :
    twSum lam (a • c + b • c') n = a * twSum lam c n + b * twSum lam c' n := by
  simp only [twSum, sqCoeff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

section Lift

variable {lam : ℕ}

/-- **The lift is linear in the coefficients**: if `c'' = a c + b c'` then
`Φ(h'') = a Φ(h) + b Φ(h')`. -/
theorem shkCusp_linComb (hk : Even ((lam : ℤ) + 1)) {H H' H'' : PlusCuspForm ((lam : ℤ) + 1)}
    (a b : ℂ) (h : H''.coeff = a • H.coeff + b • H'.coeff) :
    shkCusp H'' hk = a • shkCusp H hk + b • shkCusp H' hk := by
  ext z
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  refine (hasSum_qParam_shkCusp H'' hk z).unique ?_
  convert ((hasSum_qParam_shkCusp H hk z).mul_left a).add
    ((hasSum_qParam_shkCusp H' hk z).mul_left b) using 1
  funext j
  rw [liftCoeff_eq_twSum _ hk, liftCoeff_eq_twSum _ hk, liftCoeff_eq_twSum _ hk, h,
    twSum_add_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem shkCusp_congr (hk : Even ((lam : ℤ) + 1)) {H H' : PlusCuspForm ((lam : ℤ) + 1)}
    (h : H.coeff = H'.coeff) : shkCusp H hk = shkCusp H' hk := by
  have := shkCusp_linComb hk (H := H') (H' := H') (H'' := H) 1 0 (by rw [h]; simp)
  rw [this, one_smul, zero_smul, add_zero]

variable {m : ℕ} (hkm : (lam : ℤ) + 1 = 2 * m) (hm : 2 ≤ m)
include hkm hm

/-- The plus form with a given coefficient function in `jacobiCuspCoeffs`. -/
noncomputable def plusOf (d : jacobiCuspCoeffs ((lam : ℤ) + 1)) : PlusCuspForm ((lam : ℤ) + 1) :=
  ((mem_jacobiCuspCoeffs_iff_plus hkm hm (d : ℤ → ℂ)).mp d.prop).choose

theorem plusOf_coeff (d : jacobiCuspCoeffs ((lam : ℤ) + 1)) :
    (plusOf hkm hm d).coeff = d :=
  ((mem_jacobiCuspCoeffs_iff_plus hkm hm (d : ℤ → ℂ)).mp d.prop).choose_spec

theorem coeff_mem_jacobiCuspCoeffs (H : PlusCuspForm ((lam : ℤ) + 1)) :
    H.coeff ∈ jacobiCuspCoeffs ((lam : ℤ) + 1) :=
  (mem_jacobiCuspCoeffs_iff_plus hkm hm _).mpr ⟨H, rfl⟩

omit hm in
theorem even_of_hkm : Even ((lam : ℤ) + 1) := ⟨m, by rw [hkm]; ring⟩

omit hkm hm in
theorem one_le_of_hkm : (1 : ℤ) ≤ (lam : ℤ) + 1 := by omega

/-- **The lift `Φ : S⁺_{λ+½} → S_{2λ}` as a `ℂ`-linear map** on the coefficient space. -/
noncomputable def liftLin :
    jacobiCuspCoeffs ((lam : ℤ) + 1) →ₗ[ℂ] CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ) where
  toFun d := shkCusp (plusOf hkm hm d) (even_of_hkm hkm)
  map_add' d e := shkCusp_linComb _ (H := plusOf hkm hm d) (H' := plusOf hkm hm e)
    (H'' := plusOf hkm hm (d + e)) 1 1 (by
      rw [plusOf_coeff, plusOf_coeff, plusOf_coeff, one_smul, one_smul, Submodule.coe_add])
      |>.trans (by rw [one_smul, one_smul])
  map_smul' a d := by
    rw [RingHom.id_apply]
    have h := shkCusp_linComb (even_of_hkm hkm) (H := plusOf hkm hm d) (H' := plusOf hkm hm d)
      (H'' := plusOf hkm hm (a • d)) a 0 (by
        rw [plusOf_coeff, plusOf_coeff, zero_smul, add_zero, Submodule.coe_smul])
    rw [h, zero_smul, add_zero]

theorem liftLin_apply (d : jacobiCuspCoeffs ((lam : ℤ) + 1)) :
    liftLin hkm hm d = shkCusp (plusOf hkm hm d) (even_of_hkm hkm) := rfl

theorem liftLin_coeff (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) :
    liftLin hkm hm ⟨H.coeff, coeff_mem_jacobiCuspCoeffs hkm hm H⟩ = shkCusp H hk :=
  shkCusp_congr _ (plusOf_coeff hkm hm _)

omit hkm hm in
theorem two_mul_sub_three_eq : 2 * ((lam : ℤ) + 1) - 3 = ((2 * lam : ℕ) : ℤ) - 1 := by
  push_cast
  ring

/-- `T(p) Φ = Φ T(p²)` on the coefficient space. -/
theorem liftLin_kohnenTEnd {p : ℕ} (hp : p.Prime) :
    liftLin hkm hm ∘ₗ kohnenTEnd one_le_of_hkm (even_of_hkm hkm) hp =
      heckeTAt ((2 * lam : ℕ) : ℤ) p ∘ₗ liftLin hkm hm := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine LinearMap.ext fun d ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, heckeTAt_eq, liftLin_apply, liftLin_apply,
    heckeT_shkCusp _ _ hkm hm hp]
  exact shkCusp_congr _ (by rw [plusOf_coeff, plusHecke_coeff, plusOf_coeff, kohnenTEnd_apply])

/-- `T(p^r) Φ = Φ T(p^{2r})`, by the two Hecke recursions. -/
theorem liftLin_kohnenTPow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    liftLin hkm hm ∘ₗ kohnenTPow one_le_of_hkm (even_of_hkm hkm) p r =
      heckeTAt ((2 * lam : ℕ) : ℤ) (p ^ r) ∘ₗ liftLin hkm hm := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r, ih with
    | 0, _ =>
      simp only [kohnenTPow, pow_zero, heckeTAt_one, Module.End.one_eq_id, LinearMap.comp_id,
        LinearMap.id_comp]
    | 1, _ => rw [kohnenTPow_one _ _ hp, pow_one, liftLin_kohnenTEnd hkm hm hp]
    | r + 2, ih =>
      have h1 := ih 1 (by omega)
      have hr1 := ih (r + 1) (by omega)
      have hr := ih r (by omega)
      rw [pow_one] at h1
      rw [heckeTAt_eq, TauCeti.heckeTCuspLevelOne_prime_pow_add_two, ← heckeTAt_eq,
        ← heckeTAt_eq, ← heckeTAt_eq, kohnenTPow, LinearMap.comp_sub, LinearMap.sub_comp,
        LinearMap.comp_smul, LinearMap.smul_comp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, hr1, ← LinearMap.comp_assoc, hr,
        two_mul_sub_three_eq]

/-- **Hecke equivariance for every `n ≥ 1`**: `T(n) Φ = Φ T(n²)`. -/
theorem liftLin_kohnenTN {n : ℕ} (hn : n ≠ 0) :
    liftLin hkm hm ∘ₗ kohnenTN one_le_of_hkm (even_of_hkm hkm) n =
      heckeTAt ((2 * lam : ℕ) : ℤ) n ∘ₗ liftLin hkm hm := by
  rw [heckeTAt_eq_primePowerProd _ hn, kohnenTN]
  exact comp_primePowerProd _ _ _ (fun p hp r ↦ liftLin_kohnenTPow hkm hm hp r) n

/-- **`T(n) Φ(h) = Φ(T(n²) h)`** for plus forms, every `n ≥ 1`, with TauCeti's `T(n)`. -/
theorem heckeT_shkCusp_n (H H' : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1))
    {n : ℕ} [NeZero n]
    (hH' : H'.coeff = kohnenTN one_le_of_hkm (even_of_hkm hkm) n
      ⟨H.coeff, coeff_mem_jacobiCuspCoeffs hkm hm H⟩) :
    TauCeti.heckeTCuspLevelOne ((2 * lam : ℕ) : ℤ) n (shkCusp H hk) = shkCusp H' hk := by
  have h := LinearMap.congr_fun (liftLin_kohnenTN hkm hm (NeZero.ne n))
    ⟨H.coeff, coeff_mem_jacobiCuspCoeffs hkm hm H⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, liftLin_coeff hkm hm H hk, heckeTAt_eq] at h
  rw [← h, liftLin_apply]
  exact shkCusp_congr _ (by rw [plusOf_coeff, hH'])

theorem exists_kohnenTN (H : PlusCuspForm ((lam : ℤ) + 1)) (n : ℕ) :
    ∃ H' : PlusCuspForm ((lam : ℤ) + 1), H'.coeff = kohnenTN one_le_of_hkm
      (even_of_hkm hkm) n ⟨H.coeff, coeff_mem_jacobiCuspCoeffs hkm hm H⟩ :=
  ⟨plusOf hkm hm _, plusOf_coeff hkm hm _⟩

/-- **The lift of a Kohnen eigenform is a `T(n)`-eigenform for every `n ≥ 1`**, with eigenvalue the
`n`-th coefficient `λ(n)` of the Hecke series of the `T(p²)`-eigenvalues. -/
theorem heckeT_shkCusp_n_of_eigen (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1))
    {ev : ℕ → ℂ} (hev : ∀ p : ℕ, p.Prime → kohnenT ((lam : ℤ) + 1) p H.coeff = ev p • H.coeff)
    {n : ℕ} [NeZero n] :
    TauCeti.heckeTCuspLevelOne ((2 * lam : ℕ) : ℤ) n (shkCusp H hk) =
      heckeAF ((lam : ℤ) + 1) ev n • shkCusp H hk := by
  set d : jacobiCuspCoeffs ((lam : ℤ) + 1) := ⟨H.coeff, coeff_mem_jacobiCuspCoeffs hkm hm H⟩
  have hd := kohnenTN_apply_of_eigen one_le_of_hkm (even_of_hkm hkm) (d := d)
    (fun p hp ↦ Subtype.ext (by rw [kohnenTEnd_apply, hev p hp]; rfl)) (NeZero.ne n)
  rw [heckeT_shkCusp_n hkm hm H (plusOf hkm hm _) hk (plusOf_coeff hkm hm _)]
  rw [← liftLin_coeff hkm hm H hk, ← map_smul, ← hd]
  rfl

end Lift

/-! ## The witness: `ΔE₆` is a normalised eigenform of every `T(n)` -/

/-- **`T(n)(ΔE₆) = τ₁₈(n)·ΔE₆`** for every `n ≥ 1`, through the lift of `φ_{10,1}`. -/
theorem heckeT_shkCusp_hTen_n {n : ℕ} [NeZero n] :
    TauCeti.heckeTCuspLevelOne ((2 * 9 : ℕ) : ℤ) n (shkCusp hTen even_nine_add_one) =
      dE6 n • shkCusp hTen even_nine_add_one := by
  rw [heckeT_shkCusp_n_of_eigen (m := 5) (by norm_num) (by norm_num) hTen even_nine_add_one
    hev_ten, heckeAF_evTen n (Nat.pos_of_neZero n)]

end TauTrack.ShimuraKohnen
