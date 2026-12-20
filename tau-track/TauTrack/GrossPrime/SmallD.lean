module

public import TauTrack.GrossPrime.Formula
public import TauTrack.CentralValue32.PeterssonNorm

/-!
# Gross's Proposition 6.4 by Sturm's bound for small `|D|`, and ternary boxes

Gross's Proposition 6.4 (Gross 1987) for a Gross point `c` is the identity
`heightForm L c c = tr_{N|D|→N}(Θ_K · V_N Θ_K)` in `M₂(Γ₀(N))`. The `q`-expansion of the trace is
known at every coefficient (`GrossTraceAllD.qExpansion_traceMF_thetaKProd_coeff`, Gross's
Prop. 8.3), so for a given `N` and `D` the identity is a finite check below Sturm's bound:

* `grossProp64_of_sturm`: **Prop. 6.4 from the coefficients `m < sturmN N`**.
* `grossTraceInterior_eq_zero_of_le`: **the interior sum of the trace is empty when
  `m|D| ≤ N`**: `n₁ + N n₂ = m|D|` has no solution with `n₁, n₂ ≥ 1`. Below Sturm's bound
  (`m ≤ (N + 1)/6`) this covers `D = −3` and `D = −4`, so there Prop. 6.4 reduces to
  `r_K(m)`: `grossTraceRHS N D m = 2 T r_K(m)`, `T = −B_{1,χ_D}/2` (`grossTraceRHS_of_small`).
* `D = −4`: `T = 1/4` (`thetaKConstTerm_neg_four`), `r_K(m) = Σ_{d|m} χ₋₄(d)`; `D = −3`:
  `T = 1/6` (`thetaKConstTerm_neg_three`), `r_K(m) = Σ_{d|m} χ₋₃(d)` (`chiD_neg_three_natCast`).
  `grossProp64_neg_four`, `grossProp64_neg_three`: **Prop. 6.4 from a table check** of the
  height form's first coefficients (`SmallDCheck`, decidable).
* `tf_box`: **the box of a positive definite ternary form**: `yᵀSy = n` forces
  `det S · y_k² ≤ A_kk · n` (`A = adj S`), from the identity
  `s₂₂ (det T · Q − det S · x²) = (s₂₂ w₀ − s₁₂ w₁)² + det T · w₁²` (`sq_lt_of_tern`), so the
  embedding numbers `e_i(D) = #{y : yᵀ S_i y = |D|}` are kernel counts over a box.

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),
Prop. 6.4 and Prop. 8.3; J. Sturm (1987); the Gauss–Dirichlet `r_K(m) = w_K Σ_{d|m} χ_D(d)/2`.
No novelty is claimed.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.GrossPrime

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.GrossZagier.GrossTraceAllD TauTrack.GrossZagier
open TauTrack.S75.TwistFricke (chiD)

/-! ## Ternary boxes -/

/-- **Cauchy–Schwarz for a ternary form**, as an identity:
`s₂₂ (det T · Q(x, y, z) − det S · x²) = (s₂₂ w₀ − s₁₂ w₁)² + det T · w₁²`, `T` the lower `2 × 2`
block and `w = T (y, z) + x (s₀₁, s₀₂)`; hence `x² < (b + 1)²` once `det T · n < det S (b + 1)²`. -/
theorem sq_lt_of_tern {s00 s01 s02 s11 s12 s22 x y z n d : ℤ} {b : ℕ}
    (hd : d = s00 * (s11 * s22 - s12 ^ 2) - s01 * (s01 * s22 - s12 * s02) +
      s02 * (s01 * s12 - s11 * s02))
    (hQ : s00 * x ^ 2 + s11 * y ^ 2 + s22 * z ^ 2 + 2 * s01 * x * y + 2 * s02 * x * z +
      2 * s12 * y * z = n)
    (h22 : 0 < s22) (hT : 0 < s11 * s22 - s12 ^ 2) (hdpos : 0 < d)
    (hb : (s11 * s22 - s12 ^ 2) * n < d * ((b : ℤ) + 1) ^ 2) : x ^ 2 < ((b : ℤ) + 1) ^ 2 := by
  have key : s22 * (s11 * s22 - s12 ^ 2) * n - s22 * d * x ^ 2 =
      (s22 * (s11 * y + s12 * z + s01 * x) - s12 * (s12 * y + s22 * z + s02 * x)) ^ 2 +
        (s11 * s22 - s12 ^ 2) * (s12 * y + s22 * z + s02 * x) ^ 2 := by
    rw [← hQ, hd]
    ring
  have h1 : s22 * d * x ^ 2 ≤ s22 * (s11 * s22 - s12 ^ 2) * n := by
    nlinarith [sq_nonneg (s22 * (s11 * y + s12 * z + s01 * x) - s12 * (s12 * y + s22 * z + s02 * x)),
      mul_nonneg hT.le (sq_nonneg (s12 * y + s22 * z + s02 * x))]
  have h2 : s22 * (s11 * s22 - s12 ^ 2) * n < s22 * (d * ((b : ℤ) + 1) ^ 2) := by
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left hb h22
  have h3 : (s22 * d) * x ^ 2 < (s22 * d) * ((b : ℤ) + 1) ^ 2 := by
    linarith [h1.trans_lt h2]
  exact lt_of_mul_lt_mul_left h3 (mul_pos h22 hdpos).le

/-- The determinant of a symmetric ternary matrix, from its upper triangle. -/
def tdet (S : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  S 0 0 * (S 1 1 * S 2 2 - S 1 2 ^ 2) - S 0 1 * (S 0 1 * S 2 2 - S 1 2 * S 0 2) +
    S 0 2 * (S 0 1 * S 1 2 - S 1 1 * S 0 2)

/-- **The box of a positive definite ternary form**: every `y` with `yᵀ S y = n` has
`|y_k| ≤ b_k` once `A_kk · n < det S · (b_k + 1)²`, `A_kk` the principal `2 × 2` minors. -/
theorem tf_box (S : Matrix (Fin 3) (Fin 3) ℤ) (n : ℤ) (b0 b1 b2 : ℕ)
    (hsym : S 1 0 = S 0 1 ∧ S 2 0 = S 0 2 ∧ S 2 1 = S 1 2) (h11 : 0 < S 1 1) (h22 : 0 < S 2 2)
    (hA : 0 < S 1 1 * S 2 2 - S 1 2 ^ 2 ∧ 0 < S 0 0 * S 2 2 - S 0 2 ^ 2 ∧
      0 < S 0 0 * S 1 1 - S 0 1 ^ 2)
    (hdet : 0 < tdet S)
    (hb : (S 1 1 * S 2 2 - S 1 2 ^ 2) * n < tdet S * ((b0 : ℤ) + 1) ^ 2 ∧
      (S 0 0 * S 2 2 - S 0 2 ^ 2) * n < tdet S * ((b1 : ℤ) + 1) ^ 2 ∧
      (S 0 0 * S 1 1 - S 0 1 ^ 2) * n < tdet S * ((b2 : ℤ) + 1) ^ 2) :
    ∀ a b c, tf S a b c = n →
      (-(b0 : ℤ) ≤ a ∧ a ≤ b0) ∧ (-(b1 : ℤ) ≤ b ∧ b ≤ b1) ∧ (-(b2 : ℤ) ≤ c ∧ c ≤ b2) := by
  intro a b c h
  obtain ⟨e10, e20, e21⟩ := hsym
  have hQ : S 0 0 * a ^ 2 + S 1 1 * b ^ 2 + S 2 2 * c ^ 2 + 2 * S 0 1 * a * b +
      2 * S 0 2 * a * c + 2 * S 1 2 * b * c = n := by
    rw [← h]
    unfold LatticeCholesky.tf
    rw [e10, e20, e21]
    ring
  refine ⟨abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_⟩
  · exact sq_lt_of_tern (s00 := S 0 0) (s01 := S 0 1) (s02 := S 0 2) (s11 := S 1 1)
      (s12 := S 1 2) (s22 := S 2 2) (y := b) (z := c) (by rw [tdet]) hQ h22 hA.1 hdet hb.1
  · exact sq_lt_of_tern (s00 := S 1 1) (s01 := S 0 1) (s02 := S 1 2) (s11 := S 0 0)
      (s12 := S 0 2) (s22 := S 2 2) (y := a) (z := c) (by rw [tdet]; ring)
      (by rw [← hQ]; ring) h22 hA.2.1 hdet hb.2.1
  · exact sq_lt_of_tern (s00 := S 2 2) (s01 := S 0 2) (s02 := S 1 2) (s11 := S 0 0)
      (s12 := S 0 1) (s22 := S 1 1) (y := a) (z := b) (by rw [tdet]; ring)
      (by rw [← hQ]; ring) h11 hA.2.2 hdet hb.2.2

/-! ## Proposition 6.4 by Sturm's bound -/

variable {N : ℕ} [NeZero N]

/-- **Gross's Prop. 6.4 from the coefficients below Sturm's bound**: both sides lie in
`M₂(Γ₀(N))`, and the trace's coefficients are `grossTraceRHS` (Gross's Prop. 8.3,
`qExpansion_traceMF_thetaKProd_coeff`). -/
theorem grossProp64_of_sturm (hN : N.Prime) {ι : Type*} [Fintype ι] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ : chiD hD_fund (N : ZMod D.natAbs) = -1) (L : ι → ι → EvenQuatGram N) (c : ι → ℚ)
    (h : ∀ m < sturmN N, (qExpansion 1 (heightForm L c c)).coeff m = grossTraceRHS N hD_fund m) :
    GrossProp64 N L hD_fund c := by
  have hND := coprime_of_chiD hD_fund hχ
  have hT := qExpansion_traceMF_thetaKProd_coeff N hD_neg hD_fund hND hχ
  have heq : traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKProd N hD_fund) =
      heightForm L c c := by
    rw [← sub_eq_zero]
    apply modFormN_eq_zero_of_coeff hN
    intro m hm
    rw [← coeffN_apply, map_sub, coeffN_apply, coeffN_apply, hT m, h m hm, sub_self]
  intro m
  rw [← heq, hT m]

omit [NeZero N] in
/-- **The interior sum of the trace vanishes when `m|D| ≤ N`.** -/
theorem grossTraceInterior_eq_zero_of_le {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) {m : ℕ} (h : m * D.natAbs ≤ N) :
    grossTraceInterior N hD_fund m = 0 := by
  unfold grossTraceInterior
  refine Finset.sum_eq_zero fun n₁ hn₁ ↦ ?_
  exfalso
  rw [Finset.mem_filter, Finset.mem_Icc] at hn₁
  obtain ⟨⟨h1, h2⟩, hdvd⟩ := hn₁
  have hpos : 0 < m * D.natAbs - n₁ := by omega
  have := Nat.le_of_dvd hpos hdvd
  omega

omit [NeZero N] in
/-- **The trace's coefficients for `0 < m`, `m|D| ≤ N`**: `2 T r_K(m)`. -/
theorem grossTraceRHS_of_small {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    (hD2 : 2 ≤ D.natAbs) {m : ℕ} (hm0 : m ≠ 0) (h : m * D.natAbs ≤ N) :
    grossTraceRHS N hD_fund m = 2 * thetaKConstTerm hD_fund * rK hD_fund m := by
  have hNm : ¬ N ∣ m := fun hd ↦ by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
    have : m * 2 ≤ m * D.natAbs := Nat.mul_le_mul_left m hD2
    omega
  rw [grossTraceRHS, ite_eq_right hm0, ite_eq_right hNm, grossTraceInterior_eq_zero_of_le hD_fund h]
  ring

/-! ## The table check -/

/-- `Σ_{d | m} χ(d)` for an integer-valued `χ`. -/
def rKInt (χ : ℕ → ℤ) (m : ℕ) : ℤ := ∑ d ∈ m.divisors, χ d

/-- **The check of Prop. 6.4 for `D = −3, −4`** on a table `sh i j = [r_ij(0), r_ij(2), …]`: the
height form of `c` has the coefficients `2T² ` at `0` and `2T r_K(m)` at `m`. -/
def SmallDCheck {n : ℕ} (sh : Fin n → Fin n → List ℕ) (c : Fin n → ℚ) (T : ℚ) (χ : ℕ → ℤ)
    (S : ℕ) : Prop :=
  ∀ m < S, (∑ i, ∑ j, c i * c j * ((sh i j).getD m 0 : ℚ) / 2) =
    if m = 0 then 2 * T ^ 2 else 2 * T * rKInt χ m

instance {n : ℕ} (sh : Fin n → Fin n → List ℕ) (c : Fin n → ℚ) (T : ℚ) (χ : ℕ → ℤ) (S : ℕ) :
    Decidable (SmallDCheck sh c T χ S) := by
  unfold SmallDCheck; infer_instance

/-- The height form's coefficients from a table of representation numbers. -/
theorem coeff_heightForm_of_table {n : ℕ} (L : Fin n → Fin n → EvenQuatGram N)
    (sh : Fin n → Fin n → List ℕ) {M : ℕ}
    (hrep : ∀ i j m, m ≤ M → r2 (L i j) m = (sh i j).getD m 0) (u v : Fin n → ℚ) {m : ℕ}
    (hm : m ≤ M) :
    (qExpansion 1 (heightForm L u v)).coeff m =
      ((∑ i, ∑ j, u i * v j * ((sh i j).getD m 0 : ℚ) / 2 : ℚ) : ℂ) := by
  rw [coeff_heightForm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hrep i j m hm]

/-- **Prop. 6.4 for small `|D|` from the table check.** -/
theorem grossProp64_of_smallDCheck (hN : N.Prime) {n : ℕ} {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ : chiD hD_fund (N : ZMod D.natAbs) = -1) (hD2 : 2 ≤ D.natAbs)
    (hS : (sturmN N - 1) * D.natAbs ≤ N) {T : ℚ} (hT : thetaKConstTerm hD_fund = T)
    {χ : ℕ → ℤ} (hrK : ∀ m, rK hD_fund m = (rKInt χ m : ℂ))
    (L : Fin n → Fin n → EvenQuatGram N) (sh : Fin n → Fin n → List ℕ) {M : ℕ}
    (hrep : ∀ i j m, m ≤ M → r2 (L i j) m = (sh i j).getD m 0) (hM : sturmN N - 1 ≤ M)
    (c : Fin n → ℚ) (hc : SmallDCheck sh c T χ (sturmN N)) : GrossProp64 N L hD_fund c := by
  refine grossProp64_of_sturm hN hD_neg hD_fund hχ L c fun m hm ↦ ?_
  rw [coeff_heightForm_of_table L sh hrep c c (by omega), hc m hm]
  by_cases hm0 : m = 0
  · subst hm0
    rw [ite_eq_left rfl, grossTraceRHS, ite_eq_left rfl, hT]
    push_cast
    ring
  · rw [ite_eq_right hm0, grossTraceRHS_of_small hD_fund hD2 hm0
      ((Nat.mul_le_mul_right _ (by omega : m ≤ sturmN N - 1)).trans hS), hT, hrK]
    push_cast
    ring

/-! ## `D = −4` -/

open TauTrack.CentralValue32 in
/-- `T = −B_{1,χ₋₄}/2 = 1/4`. -/
theorem thetaKConstTerm_neg_four :
    thetaKConstTerm TauTrack.CentralValue32.isFundamentalDiscr_neg_four = ((1 / 4 : ℚ) : ℂ) := by
  rw [thetaKConstTerm, generalizedBernoulli_one_chiD_neg_four]
  push_cast
  ring

open TauTrack.CentralValue32 in
/-- `r_K(m) = Σ_{d|m} χ₋₄(d)`. -/
theorem rK_neg_four (m : ℕ) :
    rK TauTrack.CentralValue32.isFundamentalDiscr_neg_four m = (rKInt chi4Int m : ℂ) := by
  rw [rK, rKInt]
  push_cast
  exact Finset.sum_congr rfl fun d _ ↦ chiD_neg_four_natCast d

open TauTrack.CentralValue32 in
/-- `χ₋₄(N) = −1` for `N ≡ 3 (mod 4)`. -/
theorem chiD_neg_four_of_mod {M : ℕ} (hM4 : M % 4 = 3) :
    chiD TauTrack.CentralValue32.isFundamentalDiscr_neg_four (M : ZMod (-4 : ℤ).natAbs) = -1 := by
  rw [chiD_neg_four_natCast, chi4Int, ite_eq_right (by omega), ite_eq_left hM4]
  norm_num

open TauTrack.CentralValue32 in
/-- **Gross's Prop. 6.4 for `D = −4`** at a prime level `N ≡ 3 (mod 4)` with
`4 (sturmN N − 1) ≤ N`, from the table check. -/
theorem grossProp64_neg_four (hN : N.Prime) (hN4 : N % 4 = 3) (hS : (sturmN N - 1) * 4 ≤ N)
    {n : ℕ} (L : Fin n → Fin n → EvenQuatGram N) (sh : Fin n → Fin n → List ℕ) {M : ℕ}
    (hrep : ∀ i j m, m ≤ M → r2 (L i j) m = (sh i j).getD m 0) (hM : sturmN N - 1 ≤ M)
    (c : Fin n → ℚ) (hc : SmallDCheck sh c (1 / 4) chi4Int (sturmN N)) :
    GrossProp64 N L TauTrack.CentralValue32.isFundamentalDiscr_neg_four c :=
  grossProp64_of_smallDCheck hN (by norm_num) _ (chiD_neg_four_of_mod hN4) (by decide) hS
    thetaKConstTerm_neg_four rK_neg_four L sh hrep hM c hc

/-! ## `D = −3` -/

/-- `−3` is a fundamental discriminant. -/
theorem isFundamentalDiscr_neg_three : Int.IsFundamentalDiscr (-3) :=
  Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by decide,
    Int.squarefree_natAbs.mp (show Squarefree (-3 : ℤ).natAbs from Nat.prime_three.squarefree)⟩)

instance : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩

instance : Fact (1 < (-3 : ℤ).natAbs) := ⟨by decide⟩

/-- The character `χ₋₃` on natural numbers, with integer values. -/
def chi3Int (d : ℕ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0

/-- `χ₋₃(d) = chi3Int d`. -/
theorem chiD_neg_three_natCast (d : ℕ) :
    chiD isFundamentalDiscr_neg_three ((d : ℕ) : ZMod (-3 : ℤ).natAbs) = (chi3Int d : ℂ) := by
  have h2 : chiD isFundamentalDiscr_neg_three ((2 : ℕ) : ZMod (-3 : ℤ).natAbs) = -1 := by
    dsimp [chiD]
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    have := TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_three_two
      isFundamentalDiscr_neg_three
    simpa using congrArg (Int.cast : ℤ → ℂ) this
  have h0 : chiD isFundamentalDiscr_neg_three ((0 : ℕ) : ZMod (-3 : ℤ).natAbs) = 0 := by
    refine MulChar.map_nonunit _ ?_
    rw [Nat.cast_zero]
    exact not_isUnit_zero
  have hmod : ((d : ℕ) : ZMod (-3 : ℤ).natAbs) = ((d % 3 : ℕ) : ZMod (-3 : ℤ).natAbs) :=
    (ZMod.natCast_mod d 3).symm
  have hlt : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rw [hmod, chi3Int]
  interval_cases h : d % 3
  · simpa using h0
  · simp
  · simpa using h2

/-- `χ₋₃(N) = −1` for `N ≡ 2 (mod 3)`. -/
theorem chiD_neg_three_of_mod {M : ℕ} (hM3 : M % 3 = 2) :
    chiD isFundamentalDiscr_neg_three (M : ZMod (-3 : ℤ).natAbs) = -1 := by
  rw [chiD_neg_three_natCast, chi3Int, ite_eq_right (by omega), ite_eq_left hM3]
  norm_num

/-- `B_{1, χ₋₃} = −1/3`. -/
theorem generalizedBernoulli_one_chiD_neg_three :
    (chiD isFundamentalDiscr_neg_three).generalizedBernoulli 1 = -1 / 3 := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one
    (TauTrack.CentralValue32.chiD_ne_one (by norm_num) isFundamentalDiscr_neg_three)]
  have hU : (Finset.univ : Finset (ZMod (-3 : ℤ).natAbs)) = {0, 1, 2} := by decide
  rw [hU]
  have h0 := chiD_neg_three_natCast 0
  have h1 := chiD_neg_three_natCast 1
  have h2 := chiD_neg_three_natCast 2
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  have hv1 : (1 : ZMod (-3 : ℤ).natAbs).val = 1 := by decide
  have hv2 : (2 : ZMod (-3 : ℤ).natAbs).val = 2 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1,
    h2, hv1, hv2]
  norm_num [chi3Int]

/-- `T = −B_{1,χ₋₃}/2 = 1/6`. -/
theorem thetaKConstTerm_neg_three :
    thetaKConstTerm isFundamentalDiscr_neg_three = ((1 / 6 : ℚ) : ℂ) := by
  rw [thetaKConstTerm, generalizedBernoulli_one_chiD_neg_three]
  push_cast
  ring

/-- `r_K(m) = Σ_{d|m} χ₋₃(d)`. -/
theorem rK_neg_three (m : ℕ) :
    rK isFundamentalDiscr_neg_three m = (rKInt chi3Int m : ℂ) := by
  rw [rK, rKInt]
  push_cast
  exact Finset.sum_congr rfl fun d _ ↦ chiD_neg_three_natCast d

/-- **Gross's Prop. 6.4 for `D = −3`** at a prime level `N ≡ 2 (mod 3)` with
`3 (sturmN N − 1) ≤ N`, from the table check. -/
theorem grossProp64_neg_three (hN : N.Prime) (hN3 : N % 3 = 2) (hS : (sturmN N - 1) * 3 ≤ N)
    {n : ℕ} (L : Fin n → Fin n → EvenQuatGram N) (sh : Fin n → Fin n → List ℕ) {M : ℕ}
    (hrep : ∀ i j m, m ≤ M → r2 (L i j) m = (sh i j).getD m 0) (hM : sturmN N - 1 ≤ M)
    (c : Fin n → ℚ) (hc : SmallDCheck sh c (1 / 6) chi3Int (sturmN N)) :
    GrossProp64 N L isFundamentalDiscr_neg_three c :=
  grossProp64_of_smallDCheck hN (by norm_num) _ (chiD_neg_three_of_mod hN3) (by decide) hS
    thetaKConstTerm_neg_three rK_neg_three L sh hrep hM c hc

/-! ## Nonvanishing -/

omit [NeZero N] in
/-- A normalised eigenform is nonzero. -/
theorem ne_zero_of_heckeSeq {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}
    (hh : IsWeightTwoHeckeSeq N (fun m ↦ (qExpansion 1 f).coeff m)) : f ≠ 0 := by
  rintro rfl
  have h1 := hh.one
  simp [qExpansion_zero] at h1

/-- **Gross's formula with `q ≠ 0` forces both central values to be nonzero.** -/
theorem central_values_ne_zero {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} (hf : f ≠ 0)
    {x a b : ℂ} {q : ℚ} (hq : q ≠ 0)
    (h : x * a * b = 2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
      (q : ℂ)) : a ≠ 0 ∧ b ≠ 0 := by
  have hP : peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) ≠ 0 :=
    (GrossProjections.peterssonInnerCosetsMF_self_pos hf).1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hR : 2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
      (q : ℂ) ≠ 0 := by
    have : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hpi)) hP) this
  rw [← h] at hR
  exact ⟨fun ha ↦ hR (by rw [ha]; ring), fun hb ↦ hR (by rw [hb]; ring)⟩

end TauTrack.GrossPrime
