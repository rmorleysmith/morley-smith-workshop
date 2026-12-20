module

public import TauTrack.ShimuraKohnen.GaussAllD
import all Mathlib.Computability.TuringMachine.Config
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.RingTheory.Coprime.Basic
import all Mathlib.Tactic.Linter.Style
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import all TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Character
import all TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic
import all TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Even
import all TauCeti.NumberTheory.Multiquadratic.Prime.Discriminants
import all TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.Basic
import all TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.BinaryForm
import all TauTrack.Braiding.Parity
import all TauTrack.Braiding.RankOneCondense
import all TauTrack.S54.Gauss32
import all TauTrack.S69.PairingWeight
import all TauTrack.ShimuraKohnen.GaussSign
import all TauTrack.ShimuraKohnen.KernelPoisson
import all TauTrack.ShimuraKohnen.PlusCuspBound
import all TauTrack.ShimuraKohnen.ThetaKernel
import all TauTrack.ShimuraKohnen.TwistAllD
import all TauTrack.ShimuraKohnen.TwistLocal
import all TauTrack.ShimuraKohnen.TwistPoisson
import all TauTrack.Siegel.PlusSpaceLevelFour
import all TauTrack.Siegel.PlusSpaceLevelImage
import all TauTrack.Siegel.PlusSpaceLevelRank
import TauCeti.Algebra.Group.Coprime
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Data.Int.Progression
import TauCeti.Data.ZMod.BinaryQuadraticForm
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Uniform positive fundamental discriminants `D > 0` (including `D = 1`)

Constructs the canonical even-parity twisted theta datum `kdDPos D hD hDpos : KDatumPos` uniformly
for EVERY positive fundamental discriminant `D > 0` (including `D = 1`), with zero new finite
`decide` tables: the 2-adic Weil intertwining (`what2_fourier_pos`) and `a = 0` evaluation
(`what2_zero_pos`) reduce directly via `v₂ ↦ −v₂` to `TwistLocal.what2_fourier` and
`GaussAllD.what2_zero`.

## Main exports

* **`TwistDatumPos`** and **`KDatumPos`**: positive-discriminant twist data supported on
  `b² − 4ac = D(μ + 4m)` with even parity `W_μ(−a, −b, −c) = +W_μ(a, b, c)` (so `twKerDPos`
  vanishes for odd `λ` and survives for even `λ`), `T`-law `T_μ(τ + 1) = I^μ T_μ(τ)`, and
  `S`-identity `SIdentityPos` with phase `+1`, giving `twThetaDPos_S_sqrt` and `twKerVDPos_S`
  matching `posRep 1` (phase `(1 − I)/2`).
* **`twThetaDPos`**, **`twKerDPos`**, **`twKerVDPos`** and their `S`/`T`/`SL₂(ℤ)` transformation
  laws in both `τ` (`twKerVDPos_T`, `twKerVDPos_S`, `posDensity_smul`) and `z`
  (`twThetaDPos_smul_z`, `twKerDPos_smul_z`, `twKerVDPos_smul_z`).
* **`PosFundData`**, **`posFundData`**, **`posFundData_one`**: canonical prime-discriminant
  factorization `D = D₂ · ∏_{p ∈ S} p*` for every fundamental `D > 0` (including `D = 1`, with
  `s = ∅`, `D₂ = 1`, `S = ∅`), putting `(D₂, t_odd mod 4) ∈ {(1, 1), (−4, 3), (8, 1), (−8, 3)}`.
* **`what2Pos`**, **`what2_fourier_pos`**: zero-new-table 2-adic Weil intertwining via `v₂ ↦ −v₂`
  reduction to `TwistLocal.what2_fourier`, and four-case root-number cancellation
  `sign_cancel_pos` (`= +1`).
* **`kdDPos`**: uniform `KDatumPos` for every fundamental `D > 0` (including `D = 1`).
* **`what2_zero_pos`**, **`what_zero_pos`**, **`gaussSum_chiD_pos`**: exact `a = 0` Fourier
  evaluation `Ŵ_μ(0, b, n) = [4D ∣ b² − Dμ] · χ_D(n) · (+√D)` and exact positive quadratic Gauss
  sum `∑_{a mod D} χ_D(a) e(a/D) = +√D` for EVERY fundamental `D > 0` (including `D = 1`).
* **`muDPos`** (`D % 2`) and **`kdDPos_W_splitTriangularForm`**: exact evaluation of
  `(kdDPos D hD hDpos).W (muDPos D.natAbs) 0 D c = χ_D(c)` on split triangular forms.

Sources: Gross–Kohnen–Zagier, *Math. Ann.* 278 (1987), §I.2; Bruinier–Ono, *Adv. Math.* 246
(2013), Prop. 3.2; Kohnen, *Math. Ann.* 271 (1985), §1.
-/

@[expose] public section

open Complex Filter Topology TauCeti TauCeti.BinaryQuadraticForm TauCeti.Multiquadratic
open scoped Real UpperHalfPlane MatrixGroups ComplexConjugate

namespace TauTrack.ShimuraKohnen.TwistPosAllD

open TauTrack.ShimuraKohnen
open TauTrack.Siegel.PlusSpace (thetaIndex thetaIndexTerm hasSum_thetaIndex sum_thetaIndex_S
  phase4N eq_sum_zmod_of_hasSum cpow_half_mul_one_add_I)
open TauTrack.S75.TwistFricke (chiD)

/-! ## Elementary phase and divisibility helpers -/

/-- `exp(π i μ / 2) = i^μ` for all `μ : ℤ`. -/
theorem cexp_pi_I_mul_div_two (μ : ℤ) : cexp (π * I * (μ : ℂ) / 2) = I ^ μ := by
  conv_rhs => rw [← Complex.exp_pi_div_two_mul_I]
  rw [← Complex.exp_intCast_mul]
  congr 1
  ring

/-- The branch identity for `posRep 1`: `(−iτ/2)^{1/2} = √τ · (1 − i)/2` on `ℍ`. -/
theorem cpow_half_eq_sqrt_mul_one_sub_I {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * (τ / 2)) ^ (1 / 2 : ℂ) = Complex.sqrt τ * ((1 - I) / 2) := by
  have h := cpow_half_mul_one_add_I hτ
  linear_combination ((1 - I) / 2) * h + ((-I * (τ / 2)) ^ (1 / 2 : ℂ) / 2) * I_sq

private theorem dvd_add_mul_iff (n x y : ℤ) : n ∣ x + n * y ↔ n ∣ x :=
  ⟨fun h ↦ by have := dvd_sub h (dvd_mul_right n y); rwa [add_sub_cancel_right] at this,
    fun h ↦ dvd_add h (dvd_mul_right n y)⟩

private theorem dvd_sub_mul_iff (n x y : ℤ) : n ∣ x - n * y ↔ n ∣ x :=
  ⟨fun h ↦ by have := dvd_add h (dvd_mul_right n y); rwa [sub_add_cancel] at this,
    fun h ↦ dvd_sub h (dvd_mul_right n y)⟩

private theorem sum_fin_eq_sum_zmod {m : ℕ} [NeZero m] (g : ℕ → ℂ) :
    ∑ x : Fin m, g x.val = ∑ x : ZMod m, g x.val := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => rfl

private theorem int_natAbs_eq_of_pos {D : ℤ} (hDpos : 0 < D) : (D.natAbs : ℤ) = D :=
  Int.natAbs_of_nonneg hDpos.le

private theorem real_natAbs_eq_of_pos {D : ℤ} (hDpos : 0 < D) : (D.natAbs : ℝ) = (D : ℝ) := by
  rw [← Int.cast_natCast, int_natAbs_eq_of_pos hDpos]

/-! ## Positive twist data (`TwistDatumPos`) -/

/-- **A positive-discriminant twist datum** for `D = +t > 0`: integer weights `W_μ(a, b, c)`
with `|W| ≤ 1`, `t`-periodic in `c`, `2t`-periodic in `b`, supported on forms with
`Δ = +t(μ + 4m)`. -/
structure TwistDatumPos where
  t : ℕ
  t_pos : 0 < t
  W : ℤ → ℤ → ℤ → ℤ → ℤ
  abs_le : ∀ μ a b c, |W μ a b c| ≤ 1
  add_c : ∀ μ a b c m, W μ a b (c + t * m) = W μ a b c
  add_b : ∀ μ a b c m, W μ a (b + 2 * t * m) c = W μ a b c
  supp : ∀ μ a b c, W μ a b c ≠ 0 → ∃ m : ℤ, b ^ 2 - 4 * a * c = (t : ℤ) * (μ + 4 * m)

namespace TwistDatumPos

variable (T : TwistDatumPos)

instance : NeZero T.t := ⟨T.t_pos.ne'⟩

theorem norm_W_le (μ a b c : ℤ) : ‖(T.W μ a b c : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]; exact_mod_cast T.abs_le μ a b c

private theorem norm_cexp_div_nat (n : ℤ) : ‖cexp (2 * π * I * n / T.t)‖ = 1 := by
  rw [show 2 * π * I * n / T.t = ((2 * π * n / T.t : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- **The finite Fourier transform in `c`**: `Ŵ_μ(a, b, d) = Σ_{c mod t} W_μ(a, b, c) e(cd/t)`. -/
noncomputable def what (μ a b d : ℤ) : ℂ :=
  ∑ r : Fin T.t, (T.W μ a b r : ℂ) * cexp (2 * π * I * ((r : ℕ) : ℤ) * d / T.t)

theorem norm_what_le (μ a b d : ℤ) : ‖T.what μ a b d‖ ≤ T.t := by
  unfold what
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ r : Fin T.t,
      ‖(T.W μ a b r : ℂ) * cexp (2 * π * I * ((r : ℕ) : ℤ) * d / T.t)‖ ≤ 1 := by
    intro r
    rw [norm_mul, show (2 * π * I * (((r : ℕ) : ℤ) : ℂ) * d / T.t) =
      2 * π * I * ((((r : ℕ) : ℤ) * d : ℤ) : ℂ) / T.t by push_cast; ring, norm_cexp_div_nat,
      mul_one]
    exact T.norm_W_le μ a b r
  calc ∑ r : Fin T.t, ‖(T.W μ a b r : ℂ) * cexp (2 * π * I * ((r : ℕ) : ℤ) * d / T.t)‖
      ≤ ∑ _r : Fin T.t, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ h1 r
    _ = T.t := by simp

theorem what_add_b (μ a b d m : ℤ) : T.what μ a (b + 2 * T.t * m) d = T.what μ a b d := by
  unfold what
  simp_rw [T.add_b]

private theorem cexp_phase_T {μ a b d r m : ℤ}
    (hm : b ^ 2 - 4 * a * r = (T.t : ℤ) * (μ + 4 * m)) :
    cexp (2 * π * I * (r : ℂ) * d / T.t) * phase4N T.t (b ^ 2) =
      I ^ μ * cexp (2 * π * I * (r : ℂ) * ((d + a : ℤ) : ℂ) / T.t) := by
  have ht : (T.t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.t_pos.ne'
  have hb : ((b : ℂ)) ^ 2 = 4 * a * r + T.t * μ + 4 * T.t * m := by
    have := congrArg (fun x : ℤ ↦ (x : ℂ)) hm
    push_cast at this
    linear_combination this
  rw [← cexp_pi_I_mul_div_two]
  unfold phase4N
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  push_cast
  rw [hb]
  field_simp
  ring

/-- **The `T`-law of the Fourier weights**: `Ŵ_μ(a, b, d) e(b²/4t) = i^μ Ŵ_μ(a, b, d + a)`. -/
theorem what_T (μ a b d : ℤ) :
    T.what μ a b d * phase4N T.t (b ^ 2) = I ^ μ * T.what μ a b (d + a) := by
  unfold what
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hW : T.W μ a b r = 0
  · simp [hW]
  obtain ⟨m, hm⟩ := T.supp μ a b r hW
  have key := T.cexp_phase_T (d := d) hm
  linear_combination ((T.W μ a b r : ℤ) : ℂ) * key

private def resT : Fin T.t × ℤ ≃ ℤ :=
  (Equiv.prodComm _ _).trans (Int.divModEquiv T.t).symm

private theorem resT_apply (r : Fin T.t) (m : ℤ) :
    T.resT (r, m) = ((r : ℕ) : ℤ) + T.t * m := by
  simp [resT]; ring

private theorem tsum_resT {g : ℤ → ℂ} (hg : Summable g) :
    ∑' c, g c = ∑ r : Fin T.t, ∑' m : ℤ, g (((r : ℕ) : ℤ) + T.t * m) := by
  rw [← T.resT.tsum_eq]
  rw [show (∑' c : Fin T.t × ℤ, g (T.resT c)) = ∑' c : Fin T.t × ℤ, (g ∘ T.resT) c from rfl,
    ((Equiv.summable_iff T.resT).mpr hg).tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ ?_
  rw [Function.comp_apply, resT_apply]

/-- **The twisted row**: Poisson summation in `c` with the `t`-periodic weight `W_μ`. -/
theorem twRowDPos {u v x y : ℝ} (hv : 0 < v) (hy : 0 < y) (s : ℂ) (μ a b : ℤ)
    (hc : Summable fun c : ℤ ↦ cexp (sgExp u v x y s a b c))
    (hd : Summable fun n : ℤ ↦ cexp (bExpC u v x y s a b ((n : ℂ) / T.t))) :
    ∑' c : ℤ, (T.W μ a b c : ℂ) * cexp (sgExp u v x y s a b c) =
      (((y / T.t) / Real.sqrt v : ℝ) : ℂ) *
        ∑' n : ℤ, T.what μ a b n * cexp (bExpC u v x y s a b ((n : ℂ) / T.t)) := by
  have hg : Summable fun c : ℤ ↦ (T.W μ a b c : ℂ) * cexp (sgExp u v x y s a b c) :=
    hc.norm.of_norm_bounded fun c ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (T.norm_W_le _ _ _ _)
  rw [T.tsum_resT hg]
  set pre : ℂ := (((y / T.t) / Real.sqrt v : ℝ) : ℂ)
  set f : Fin T.t → ℤ → ℂ := fun r n ↦ (T.W μ a b ((r : ℕ) : ℤ) : ℂ) *
    cexp (bExpC u v x y s a b ((n : ℂ) / T.t) + 2 * π * I * (((r : ℕ) : ℤ) : ℂ) * n / T.t)
    with hf
  have hrow : ∀ r : Fin T.t, ∑' m : ℤ, (T.W μ a b (((r : ℕ) : ℤ) + T.t * m) : ℂ) *
      cexp (sgExp u v x y s a b (((r : ℕ) : ℤ) + T.t * m)) = pre * ∑' n : ℤ, f r n := by
    intro r
    simp_rw [T.add_c]
    rw [tsum_mul_left, row_poissonT T.t T.t_pos hv hy, hf, tsum_mul_left]
    ring
  have hs : ∀ r ∈ (Finset.univ : Finset (Fin T.t)), Summable (f r) := by
    intro r _
    refine hd.norm.of_norm_bounded fun n ↦ ?_
    simp only [hf]
    rw [norm_mul, Complex.exp_add, norm_mul, show (2 * π * I * (((r : ℕ) : ℤ) : ℂ) * n / T.t) =
      2 * π * I * ((((r : ℕ) : ℤ) * n : ℤ) : ℂ) / T.t by push_cast; ring, norm_cexp_div_nat,
      mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (T.norm_W_le _ _ _ _)
  rw [Finset.sum_congr rfl fun r _ ↦ hrow r, ← Finset.mul_sum, ← Summable.tsum_finsetSum hs]
  congr 1
  refine tsum_congr fun n ↦ ?_
  simp only [hf, what]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.exp_add]
  ring

/-- **The twisted generating theta of a positive datum**, component `μ`: the Siegel theta at
`τ/t` weighted by `W_μ`. -/
noncomputable def twThetaDPos (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) *
    cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im s Q.a Q.b Q.c)

theorem im_div_t_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ / T.t).im := by
  rw [Complex.div_natCast_im]
  have : (0 : ℝ) < T.t := by exact_mod_cast T.t_pos
  positivity

/-- **Poisson summation in `c`, twisted**: `T_μ` as a sum over `(a, d)` of `b`-sums. -/
theorem twThetaDPos_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) :
    T.twThetaDPos μ τ z s = (((z.im / T.t) / Real.sqrt (τ / T.t).im : ℝ) : ℂ) *
      ∑' p : ℤ × ℤ, ∑' b : ℤ, T.what μ p.1 b p.2 *
        cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im s p.1 b ((p.2 : ℂ) / T.t)) := by
  have hτt := T.im_div_t_pos hτ
  have hy := z.im_pos
  set F : ℤ × ℤ × ℤ → ℂ := fun p ↦ (T.W μ p.1 p.2.1 p.2.2 : ℂ) *
    cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im s p.1 p.2.1 p.2.2) with hFdef
  set G : (ℤ × ℤ) × ℤ → ℂ := fun q ↦ T.what μ q.1.1 q.1.2 q.2 *
    cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im s q.1.1 q.1.2 ((q.2 : ℂ) / T.t)) with hGdef
  have hS := summable_sgExp hτt z s
  have hS' := (Equiv.summable_iff (Equiv.prodAssoc ℤ ℤ ℤ)).mpr hS
  have hB := summable_bExpC_T T.t T.t_pos (u := (τ / T.t).re) (x := z.re) hτt hy s
  have hB' := (Equiv.summable_iff (Equiv.prodAssoc ℤ ℤ ℤ)).mpr hB
  have hF : Summable F := hS.norm.of_norm_bounded fun p ↦ by
    simp only [hFdef]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (T.norm_W_le _ _ _ _)
  have hF' : Summable (F ∘ Equiv.prodAssoc ℤ ℤ ℤ) := (Equiv.summable_iff _).mpr hF
  have hG : Summable G := (hB'.norm.mul_left (T.t : ℝ)).of_norm_bounded fun q ↦ by
    simp only [hGdef, Function.comp_apply, Equiv.prodAssoc_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (T.norm_what_le _ _ _ _) (norm_nonneg _)
  have hG' : Summable (G ∘ swapAB) := (Equiv.summable_iff _).mpr hG
  have h1 : T.twThetaDPos μ τ z s = ∑' p, F p :=
    (TauCeti.BinaryQuadraticForm.equivProd (R := ℤ)).tsum_eq F
  have h2 : ∑' p, F p = ∑' ab : ℤ × ℤ, ∑' c : ℤ, F (ab.1, ab.2, c) := by
    rw [← (Equiv.prodAssoc ℤ ℤ ℤ).tsum_eq F]
    exact hF'.tsum_prod
  have h3 : ∀ ab : ℤ × ℤ, ∑' c : ℤ, F (ab.1, ab.2, c) =
      (((z.im / T.t) / Real.sqrt (τ / T.t).im : ℝ) : ℂ) * ∑' d : ℤ, G (ab, d) := fun ab ↦
    T.twRowDPos hτt hy s μ ab.1 ab.2 (hS'.prod_factor ab) (hB'.prod_factor ab)
  have h4 : ∑' ab : ℤ × ℤ, ∑' d : ℤ, G (ab, d) =
      ∑' p : ℤ × ℤ, ∑' b : ℤ, G ((p.1, b), p.2) := by
    rw [← hG.tsum_prod, ← swapAB.tsum_eq G]
    exact hG'.tsum_prod
  rw [h1, h2, tsum_congr h3, tsum_mul_left, h4]

/-- `κ = √t`. -/
noncomputable def kap : ℂ := ((Real.sqrt T.t : ℝ) : ℂ)

theorem sqrt_t_pos : 0 < Real.sqrt T.t := Real.sqrt_pos.mpr (by exact_mod_cast T.t_pos)

theorem kap_ne_zero : T.kap ≠ 0 := by
  unfold kap; exact_mod_cast T.sqrt_t_pos.ne'

theorem kap_sq : T.kap ^ 2 = T.t := by
  unfold kap
  rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), ofReal_natCast]

private theorem cexp_bExpC_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (a b d : ℤ) :
    cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im s a b ((d : ℂ) / T.t)) =
      cexp (pExpC τ.re τ.im z.re z.im (T.kap * s) (a / T.kap) (d / T.kap)) *
        thetaIndexTerm T.t b τ
          (xiC τ.re τ.im z.re z.im (T.kap * s) (a / T.kap) (d / T.kap) / T.kap) := by
  have h := TwistDatum.bExpC_rescale τ.re τ.im z.re z.im hτ.ne' z.im_pos.ne' T.sqrt_t_pos.ne'
    (Real.sq_sqrt (Nat.cast_nonneg T.t)) s a b d
  rw [ofReal_natCast, re_add_im_I] at h
  rw [div_natCast_re, div_natCast_im, thetaIndexTerm, ← Complex.exp_add]
  unfold kap
  rw [h]

private theorem thetaIndexTerm_eq_jt (b : ℤ) (τ w : ℂ) :
    thetaIndexTerm T.t b τ w = jacobiTheta₂_term b w (τ / (2 * T.t)) := by
  have ht : (T.t : ℂ) ≠ 0 := by exact_mod_cast T.t_pos.ne'
  unfold thetaIndexTerm jacobiTheta₂_term
  congr 1
  field_simp
  ring

private theorem summable_what_thetaIndexTerm {τ : ℂ} (hτ : 0 < τ.im) (μ a d : ℤ) (w : ℂ) :
    Summable fun b : ℤ ↦ T.what μ a b d * thetaIndexTerm T.t b τ w := by
  have him : 0 < (τ / (2 * T.t)).im := by
    rw [show (2 * (T.t : ℂ)) = ((2 * T.t : ℕ) : ℂ) by push_cast; ring, div_natCast_im]
    have : (0 : ℝ) < ((2 * T.t : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos two_pos T.t_pos
    positivity
  have h := ((summable_jacobiTheta₂_term_iff w (τ / (2 * T.t))).mpr him).norm.mul_left (T.t : ℝ)
  refine h.of_norm_bounded fun b ↦ ?_
  rw [norm_mul, thetaIndexTerm_eq_jt]
  exact mul_le_mul_of_nonneg_right (T.norm_what_le _ _ _ _) (norm_nonneg _)

/-- **The twisted `b`-sum**: `Σ_b Ŵ_μ(a, b, d) e^{bExpC} = e^{P(a/κ, d/κ)} Σ_{ρ mod 2t}
Ŵ_μ(a, ρ, d) θ_{t,ρ}(τ, ξ(a/κ, d/κ)/κ)`, at `κs`. -/
theorem twBsumDPos {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ a d : ℤ) :
    ∑' b : ℤ, T.what μ a b d *
        cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im s a b ((d : ℂ) / T.t)) =
      cexp (pExpC τ.re τ.im z.re z.im (T.kap * s) (a / T.kap) (d / T.kap)) *
        ∑ ρ : ZMod (2 * T.t), T.what μ a ρ.val d * thetaIndex T.t ρ.val τ
          (xiC τ.re τ.im z.re z.im (T.kap * s) (a / T.kap) (d / T.kap) / T.kap) := by
  set w := xiC τ.re τ.im z.re z.im (T.kap * s) (a / T.kap) (d / T.kap) / T.kap
  set P := pExpC τ.re τ.im z.re z.im (T.kap * s) (a / T.kap) (d / T.kap)
  have hterm : ∀ b : ℤ, T.what μ a b d *
      cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im s a b ((d : ℂ) / T.t)) =
      cexp P * (T.what μ a b d * thetaIndexTerm T.t b τ w) := by
    intro b
    rw [T.cexp_bExpC_div hτ z s a b d]
    ring
  rw [tsum_congr hterm, tsum_mul_left]
  congr 1
  refine eq_sum_zmod_of_hasSum T.t (T.summable_what_thetaIndexTerm hτ μ a d w).hasSum
    fun ρ ↦ ?_
  have h := (hasSum_thetaIndex T.t ρ.val hτ w).mul_left (T.what μ a ρ.val d)
  convert h using 1
  funext m
  rw [T.what_add_b]

/-- The `(a, d)`-term of the twisted Borcherds form. -/
noncomputable def twTermDPos (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  cexp (pExpC τ.re τ.im z.re z.im (T.kap * s) (p.1 / T.kap) (p.2 / T.kap)) *
    ∑ ρ : ZMod (2 * T.t), T.what μ p.1 ρ.val p.2 * thetaIndex T.t ρ.val τ
      (xiC τ.re τ.im z.re z.im (T.kap * s) (p.1 / T.kap) (p.2 / T.kap) / T.kap)

private theorem prefactor_div_t (y v : ℝ) :
    (y / T.t) / Real.sqrt (v / T.t) = (y / Real.sqrt T.t) / Real.sqrt v := by
  have h := TwistDatum.prefactor_div_sq y v T.sqrt_t_pos
  rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at h

/-- **Borcherds' form of the twisted theta** for positive `D`. -/
theorem twThetaDPos_eq {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) :
    T.twThetaDPos μ τ z s = (((z.im / Real.sqrt T.t) / Real.sqrt τ.im : ℝ) : ℂ) *
      ∑' p : ℤ × ℤ, T.twTermDPos μ τ z s p := by
  have h : ∀ p : ℤ × ℤ, ∑' b : ℤ, T.what μ p.1 b p.2 *
      cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im s p.1 b ((p.2 : ℂ) / T.t)) =
      T.twTermDPos μ τ z s p := fun p ↦ T.twBsumDPos hτ z s μ p.1 p.2
  rw [T.twThetaDPos_eq_tsum hτ z s μ, tsum_congr h, div_natCast_im, T.prefactor_div_t]

/-- The terms of the twisted Borcherds form are summable over `(a, d)`. -/
theorem summable_twTermDPos {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) :
    Summable (T.twTermDPos μ τ z s) := by
  have hτt := T.im_div_t_pos hτ
  have hB := summable_bExpC_T T.t T.t_pos (u := (τ / T.t).re) (x := z.re) hτt z.im_pos s
  have hB' := (Equiv.summable_iff (Equiv.prodAssoc ℤ ℤ ℤ)).mpr hB
  set G : (ℤ × ℤ) × ℤ → ℂ := fun q ↦ T.what μ q.1.1 q.1.2 q.2 *
    cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im s q.1.1 q.1.2 ((q.2 : ℂ) / T.t)) with hGdef
  have hG : Summable G := (hB'.norm.mul_left (T.t : ℝ)).of_norm_bounded fun q ↦ by
    simp only [hGdef]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (T.norm_what_le _ _ _ _) (norm_nonneg _)
  refine ((Equiv.summable_iff swapAB).mpr hG).prod.congr fun p ↦ ?_
  exact T.twBsumDPos hτ z s μ p.1 p.2

/-- **The termwise `T`-law**: `T^μ_{(a, d)}(τ + 1) = i^μ T^μ_{(a, d + a)}(τ)`. -/
theorem twTermDPos_T {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) (p : ℤ × ℤ) :
    T.twTermDPos μ (τ + 1) z s p = I ^ μ * T.twTermDPos μ τ z s (p.1, p.2 + p.1) := by
  obtain ⟨a, d⟩ := p
  unfold twTermDPos
  dsimp only
  rw [show (τ + 1).re = τ.re + 1 by simp, show (τ + 1).im = τ.im by simp, pExpC_T, xiC_T,
    show ((d : ℂ) / T.kap + (a : ℂ) / T.kap) = (((d + a : ℤ) : ℂ) / T.kap) by
      push_cast; ring]
  set ξ := xiC τ.re τ.im z.re z.im (T.kap * s) ((a : ℂ) / T.kap)
    (((d + a : ℤ) : ℂ) / T.kap)
  have hs : ∑ ρ : ZMod (2 * T.t),
        T.what μ a ρ.val d * thetaIndex T.t ρ.val (τ + 1) (ξ / T.kap) =
      I ^ μ * ∑ ρ : ZMod (2 * T.t),
        T.what μ a ρ.val (d + a) * thetaIndex T.t ρ.val τ (ξ / T.kap) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [thetaIndex_T T.t _ hτ, ← mul_assoc, T.what_T]
    ring
  rw [hs]
  ring

/-- Each `(a, d)`-term is entire in `s`. -/
theorem differentiable_twTermDPos {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) (p : ℤ × ℤ) :
    Differentiable ℂ fun s ↦ T.twTermDPos μ τ z s p := by
  have hks : Differentiable ℂ fun s : ℂ ↦ T.kap * s := differentiable_id.const_mul T.kap
  have hP : Differentiable ℂ fun s : ℂ ↦
      pExpC τ.re τ.im z.re z.im (T.kap * s) ((p.1 : ℂ) / T.kap) ((p.2 : ℂ) / T.kap) := by
    unfold pExpC
    exact (((((differentiable_const _).add (differentiable_const _)).sub
      (((hks.const_mul _).mul_const _).div_const _)).add
      ((((hks.const_mul _).mul_const _).mul_const _).div_const _)).add
      ((hks.pow 2).div_const _))
  have hξ : Differentiable ℂ fun s : ℂ ↦
      xiC τ.re τ.im z.re z.im (T.kap * s) ((p.1 : ℂ) / T.kap)
        ((p.2 : ℂ) / T.kap) / T.kap := by
    unfold xiC
    exact ((differentiable_const _).add (hks.div_const _)).div_const _
  unfold twTermDPos
  refine hP.cexp.mul ?_
  refine Differentiable.fun_sum fun ρ _ ↦ ?_
  exact (differentiable_const _).mul ((differentiable_thetaIndex T.t _ hτ).comp hξ)

/-- Uniform summable majorant of the `(a, d)`-terms on `‖s‖ ≤ S`. -/
theorem exists_twTermDPos_bound {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) (S : ℝ) :
    ∃ u : ℤ × ℤ → ℝ, Summable u ∧
      ∀ p w, ‖w‖ ≤ S → ‖T.twTermDPos μ τ z w p‖ ≤ u p := by
  have hτt := T.im_div_t_pos hτ
  have ht1 : (1 : ℝ) ≤ T.t := by exact_mod_cast T.t_pos
  obtain ⟨K, δ, hδ, h⟩ := re_bExpC_le_unif (u := (τ / T.t).re) (x := z.re) hτt z.im_pos S
  set ε := δ / (T.t : ℝ) ^ 2 with hε
  have hε0 : 0 < ε := by positivity
  set g : ℤ × ℤ × ℤ → ℝ := fun q ↦
    T.t * Real.exp (K - ε * ((q.1 : ℝ) ^ 2 + (q.2.1 : ℝ) ^ 2 + (q.2.2 : ℝ) ^ 2)) with hg
  have hgs : Summable g := by
    have := (summable_int3_of_re_le (E := fun q : ℤ × ℤ × ℤ ↦
      (((K - ε * ((q.1 : ℝ) ^ 2 + (q.2.1 : ℝ) ^ 2 + (q.2.2 : ℝ) ^ 2)) : ℝ) : ℂ))
      (K := K) (δ := ε) hε0 (fun q ↦ by rw [ofReal_re])).norm.mul_left (T.t : ℝ)
    refine this.congr fun q ↦ ?_
    simp only [hg, Complex.norm_exp, ofReal_re]
  have hslice : ∀ a d : ℤ, Summable fun b : ℤ ↦ g (a, d, b) := fun a d ↦
    hgs.comp_injective (fun b b' hb ↦ by simpa using hb)
  refine ⟨fun p ↦ ∑' b : ℤ, g (p.1, p.2, b),
    ((Equiv.prodAssoc ℤ ℤ ℤ).summable_iff.mpr hgs).prod, fun p w hw ↦ ?_⟩
  have e : T.twTermDPos μ τ z w p = ∑' b : ℤ, T.what μ p.1 b p.2 *
      cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im w p.1 b ((p.2 : ℂ) / T.t)) :=
    (T.twBsumDPos hτ z w μ p.1 p.2).symm
  rw [e]
  refine tsum_of_norm_bounded (hslice p.1 p.2).hasSum fun b ↦ ?_
  rw [norm_mul, Complex.norm_exp, bExpC_intCastT]
  have h1 := h w hw (p.1 : ℝ) (b : ℝ) ((p.2 : ℝ) / T.t)
  have h2 := T.norm_what_le μ p.1 b p.2
  have h3 : ε * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤
      δ * ((p.1 : ℝ) ^ 2 + (b : ℝ) ^ 2 + ((p.2 : ℝ) / T.t) ^ 2) := by
    have ht2 : (1 : ℝ) ≤ (T.t : ℝ) ^ 2 := one_le_pow₀ ht1
    have hA : (p.1 : ℝ) ^ 2 / (T.t : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 := div_le_self (sq_nonneg _) ht2
    have hB : (b : ℝ) ^ 2 / (T.t : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := div_le_self (sq_nonneg _) ht2
    have e1 : ε * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (b : ℝ) ^ 2) = δ * ((p.1 : ℝ) ^ 2 /
        (T.t : ℝ) ^ 2 + (b : ℝ) ^ 2 / (T.t : ℝ) ^ 2 + ((p.2 : ℝ) / T.t) ^ 2) := by
      rw [hε]; field_simp; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  calc ‖T.what μ p.1 b p.2‖ * Real.exp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im w
        ((p.1 : ℝ) : ℂ) ((b : ℝ) : ℂ) (((p.2 / T.t : ℝ)) : ℂ)).re
      ≤ T.t * Real.exp (K - ε * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (b : ℝ) ^ 2)) :=
        mul_le_mul h2 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = g (p.1, p.2, b) := rfl

/-! ### The `S`-law (phase `+1`) and `T`-law (`I^μ`) of `TwistDatumPos` -/

/-- **The finite intertwining identity of a positive twist datum** (phase `+1`, no factor of `I`):
for `μ ∈ {0, 1}`, all `a, d`, and `ρ mod 2t`,
`2√t Ŵ_μ(−d, ρ, a) = Σ_{ν mod 2t} e(ρν/2t) (Ŵ_0(a, ν, d) + (1 − 2μ) Ŵ_1(a, ν, d))`. -/
def SIdentityPos : Prop :=
  ∀ μ : ℤ, (μ = 0 ∨ μ = 1) → ∀ a d : ℤ, ∀ ρ : ZMod (2 * T.t),
    2 * T.kap * T.what μ (-d) ρ.val a =
      ∑ ν : ZMod (2 * T.t), phase4N T.t (2 * (ρ.val : ℤ) * (ν.val : ℤ)) *
        (T.what 0 a ν.val d + (1 - 2 * (μ : ℂ)) * T.what 1 a ν.val d)

private theorem cpow_half_four_t (τ : ℂ) :
    (-I * (2 * (T.t : ℂ) * τ)) ^ (1 / 2 : ℂ) = 2 * T.kap * (-I * (τ / 2)) ^ (1 / 2 : ℂ) := by
  have e : -I * (2 * (T.t : ℂ) * τ) = ((4 * T.t : ℝ) : ℂ) * (-I * (τ / 2)) := by
    push_cast; ring
  have h4 : (((4 * T.t : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = 2 * T.kap := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    unfold kap
    push_cast
    ring
  rw [e, ofReal_mul_cpow (by positivity), h4]

private theorem sum_what_thetaIndex_S (hS : T.SIdentityPos) {τ : ℂ} (hτ : 0 < τ.im) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) (a d : ℤ) (ξ : ℂ) :
    ∑ ρ : ZMod (2 * T.t), T.what μ (-d) ρ.val a *
        thetaIndex T.t ρ.val (-1 / τ) (ξ / T.kap / τ) =
      (-I * (τ / 2)) ^ (1 / 2 : ℂ) * cexp (2 * π * I * (ξ ^ 2 / τ)) *
        ∑ ν : ZMod (2 * T.t),
          (T.what 0 a ν.val d + (1 - 2 * (μ : ℂ)) * T.what 1 a ν.val d) *
          thetaIndex T.t ν.val τ (ξ / T.kap) := by
  have hk := T.kap_ne_zero
  have h2k : (2 * T.kap) ≠ 0 := mul_ne_zero two_ne_zero hk
  set w := ξ / T.kap
  set X : ZMod (2 * T.t) → ℂ := fun ν ↦
    T.what 0 a ν.val d + (1 - 2 * (μ : ℂ)) * T.what 1 a ν.val d
  have hE : cexp (2 * π * I * (T.t * w ^ 2 / τ)) = cexp (2 * π * I * (ξ ^ 2 / τ)) := by
    congr 1
    rw [← T.kap_sq]
    simp only [w]
    field_simp
  apply mul_left_cancel₀ h2k
  have e1 : ∀ ρ : ZMod (2 * T.t), 2 * T.kap * (T.what μ (-d) ρ.val a *
      thetaIndex T.t ρ.val (-1 / τ) (w / τ)) = ∑ ν : ZMod (2 * T.t), X ν *
        (phase4N T.t (2 * (ρ.val : ℤ) * (ν.val : ℤ)) *
          thetaIndex T.t ρ.val (-1 / τ) (w / τ)) := by
    intro ρ
    rw [← mul_assoc, hS μ hμ a d ρ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ ↦ by simp only [X]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun ρ _ ↦ e1 ρ, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun ν _ ↦ by rw [sum_thetaIndex_S T.t (ν.val : ℤ) hτ w],
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hE, T.cpow_half_four_t]
  simp only [X]
  ring

/-- **The `(a, d)`-term under `S`**, at the rotated index `(−d, a)`. -/
theorem twTermDPos_S (hS : T.SIdentityPos) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) (p : ℤ × ℤ) :
    T.twTermDPos μ (-1 / τ) z (s / τ) (-p.2, p.1) =
      (-I * (τ / 2)) ^ (1 / 2 : ℂ) *
        (T.twTermDPos 0 τ z s p + (1 - 2 * (μ : ℂ)) * T.twTermDPos 1 τ z s p) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hy := z.im_pos.ne'
  obtain ⟨a, d⟩ := p
  unfold twTermDPos
  dsimp only
  have e1 : T.kap * (s / τ) = (T.kap * s) / τ := by ring
  have e2 : (((-d : ℤ) : ℂ) / T.kap) = -((d : ℂ) / T.kap) := by push_cast; ring
  rw [e1, e2, xiC_S hτ0, pExpC_S hτ z.re z.im hy, sub_eq_add_neg, Complex.exp_add]
  set ξ := xiC τ.re τ.im z.re z.im (T.kap * s) ((a : ℂ) / T.kap) ((d : ℂ) / T.kap)
  set P := pExpC τ.re τ.im z.re z.im (T.kap * s) ((a : ℂ) / T.kap) ((d : ℂ) / T.kap)
  rw [show ξ / τ / T.kap = ξ / T.kap / τ by ring, T.sum_what_thetaIndex_S hS hτ μ hμ a d ξ]
  have he : cexp (-(2 * π * I * (ξ ^ 2 / τ))) * cexp (2 * π * I * (ξ ^ 2 / τ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  set S0 := ∑ ν : ZMod (2 * T.t), T.what 0 a ν.val d * thetaIndex T.t ν.val τ (ξ / T.kap)
  set S1 := ∑ ν : ZMod (2 * T.t), T.what 1 a ν.val d * thetaIndex T.t ν.val τ (ξ / T.kap)
  have hsplit : ∑ ν : ZMod (2 * T.t),
      (T.what 0 a ν.val d + (1 - 2 * (μ : ℂ)) * T.what 1 a ν.val d) *
        thetaIndex T.t ν.val τ (ξ / T.kap) = S0 + (1 - 2 * (μ : ℂ)) * S1 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [hsplit]
  linear_combination (cexp P * (-I * (τ / 2)) ^ (1 / 2 : ℂ) *
    (S0 + (1 - 2 * (μ : ℂ)) * S1)) * he

/-- **The `S`-law of the positive twisted theta**:
`T_μ(−1/τ, z; s/τ) = |τ| (−iτ/2)^{1/2} (T_0 + (1 − 2μ) T_1)(τ, z; s)`. -/
theorem twThetaDPos_S (hS : T.SIdentityPos) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) :
    T.twThetaDPos μ (-1 / τ) z (s / τ) =
      ‖τ‖ * (-I * (τ / 2)) ^ (1 / 2 : ℂ) *
        (T.twThetaDPos 0 τ z s + (1 - 2 * (μ : ℂ)) * T.twThetaDPos 1 τ z s) := by
  have hτ' : 0 < (-1 / τ).im := by rw [neg_one_div_im]; positivity
  rw [T.twThetaDPos_eq hτ' z, T.twThetaDPos_eq hτ z, T.twThetaDPos_eq hτ z, ← rotZ2.tsum_eq]
  simp only [rotZ2, Equiv.coe_fn_mk]
  simp_rw [T.twTermDPos_S hS hτ z s μ hμ]
  rw [tsum_mul_left, (T.summable_twTermDPos hτ z s 0).tsum_add
      ((T.summable_twTermDPos hτ z s 1).mul_left _), tsum_mul_left, prefactor_S hτ]
  push_cast
  ring

/-- **The `S`-law with `√τ`**: the constant is `√τ (1 − i)/2`, matching `posRep 1`. -/
theorem twThetaDPos_S_sqrt (hS : T.SIdentityPos) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) :
    T.twThetaDPos μ (-1 / τ) z (s / τ) =
      ‖τ‖ * (Complex.sqrt τ * ((1 - I) / 2)) *
        (T.twThetaDPos 0 τ z s + (1 - 2 * (μ : ℂ)) * T.twThetaDPos 1 τ z s) := by
  rw [T.twThetaDPos_S hS hτ z s μ hμ, cpow_half_eq_sqrt_mul_one_sub_I hτ]

/-- **The `T`-law of the positive twisted theta**: `T_μ(τ + 1) = i^μ T_μ(τ)` (`T = diag(1, +i)`). -/
theorem twThetaDPos_T (τ : ℂ) (z : ℍ) (s : ℂ) (μ : ℤ) :
    T.twThetaDPos μ (τ + 1) z s = I ^ μ * T.twThetaDPos μ τ z s := by
  rw [← cexp_pi_I_mul_div_two]
  unfold twThetaDPos
  rw [← tsum_mul_left]
  refine tsum_congr fun Q ↦ ?_
  have ht : (T.t : ℝ) ≠ 0 := by exact_mod_cast T.t_pos.ne'
  have hre : ((τ + 1) / T.t).re = (τ / T.t).re + 1 / T.t := by
    simp only [div_natCast_re, add_re, one_re]
    ring
  have him : ((τ + 1) / T.t).im = (τ / T.t).im := by simp
  rw [hre, him, sgExp_add_real, Complex.exp_add]
  by_cases h : T.W μ Q.a Q.b Q.c = 0
  · rw [h]; push_cast; ring
  · obtain ⟨m, hm⟩ := T.supp μ Q.a Q.b Q.c h
    have hmC : ((Q.b : ℂ)) ^ 2 - 4 * Q.a * Q.c = (T.t : ℂ) * (μ + 4 * m) := by
      exact_mod_cast hm
    have htC : (T.t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hX : (((1 / T.t : ℝ)) : ℂ) * (π * I * ((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) / 2) =
        π * I * μ / 2 + (m : ℂ) * (2 * π * I) := by
      rw [hmC]
      push_cast
      field_simp
      ring
    rw [hX, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    ring

end TwistDatumPos

/-! ## Positive Kohnen–Zagier datum (`KDatumPos`) and kernels `twKerDPos`, `twKerVDPos` -/

/-- **A positive Kohnen–Zagier datum**: a positive twist datum whose weights are EVEN under
`Q ↦ −Q` (`χ_D(−1) = +1` for `D > 0`), invariant under `T` and `S` on forms, and satisfy
`SIdentityPos`. No `zero_sum` field is imposed, so `D = 1` is a first-class instance. -/
structure KDatumPos extends TwistDatumPos where
  neg : ∀ μ a b c, W μ (-a) (-b) (-c) = W μ a b c
  formT : ∀ μ : ℤ, (μ = 0 ∨ μ = 1) → ∀ a b c, W μ a (2 * a + b) (a + b + c) = W μ a b c
  formS : ∀ μ : ℤ, (μ = 0 ∨ μ = 1) → ∀ a b c, W μ c (-b) a = W μ a b c
  sId : toTwistDatumPos.SIdentityPos

namespace KDatumPos

variable (T : KDatumPos)

/-- **The positive twisted theta is EVEN in `s`** (`Q ↦ −Q`). -/
theorem twThetaDPos_neg_s (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) :
    T.twThetaDPos μ τ z (-s) = T.twThetaDPos μ τ z s := by
  unfold TwistDatumPos.twThetaDPos
  rw [← (Equiv.neg BQF).tsum_eq]
  refine tsum_congr fun Q ↦ ?_
  simp only [Equiv.neg_apply, TauCeti.BinaryQuadraticForm.neg_a,
    TauCeti.BinaryQuadraticForm.neg_b, TauCeti.BinaryQuadraticForm.neg_c]
  rw [T.neg, sgExp_neg]

/-- **`s ↦ T_μ(τ, z; s)` is entire.** -/
theorem differentiable_twThetaDPos {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) :
    Differentiable ℂ (T.twThetaDPos μ τ z) := by
  intro s₀
  have hτt := T.im_div_t_pos hτ
  set S := ‖s₀‖ + 1
  have hδ : 0 < π * (τ / T.t).im / (4 * majK z) := by have := majK_pos z; positivity
  have hD : DifferentiableOn ℂ (T.twThetaDPos μ τ z) (Metric.ball 0 S) := by
    show DifferentiableOn ℂ (fun s ↦ ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) *
      cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im s Q.a Q.b Q.c)) _
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_gauss3 hδ).mul_left (Real.exp (S ^ 2 / (π * (τ / T.t).im * z.im ^ 2))))
      (fun Q ↦ ((differentiable_const _).mul
        (differentiable_sgExp _ _ _ _ _ _ _).cexp).differentiableOn) Metric.isOpen_ball ?_
    intro Q w hw
    rw [norm_mul]
    have hb := norm_sgTerm_le (w := (τ / T.t, z, w)) hτt z.im_pos
      ⟨le_rfl, le_rfl, le_rfl, (mem_ball_zero_iff.mp hw).le⟩ Q
    exact (mul_le_mul (T.norm_W_le _ _ _ _) hb (norm_nonneg _) zero_le_one).trans
      (le_of_eq (one_mul _))
  exact hD.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [S]))

/-- The `λ`-th `s`-derivative at `s = 0` of `T_μ(τ, z; s)`. -/
noncomputable def twKerDPos (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) : ℂ :=
  iteratedDeriv lam (T.twThetaDPos μ τ z) 0

/-- **The `S`-law of the positive twisted kernel**:
`K_μ(−1/τ) = τ^λ |τ| (−iτ/2)^{1/2} (K_0 + (1 − 2μ) K_1)(τ)`. -/
theorem twKerDPos_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    T.twKerDPos lam μ (-1 / τ) z = τ ^ lam * (‖τ‖ * (-I * (τ / 2)) ^ (1 / 2 : ℂ)) *
      (T.twKerDPos lam 0 τ z + (1 - 2 * (μ : ℂ)) * T.twKerDPos lam 1 τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ' : 0 < (-1 / τ).im := by rw [neg_one_div_im]; positivity
  set C := (‖τ‖ : ℂ) * (-I * (τ / 2)) ^ (1 / 2 : ℂ)
  set σ := 1 - 2 * (μ : ℂ)
  have hfun : (fun s ↦ T.twThetaDPos μ (-1 / τ) z (τ⁻¹ * s)) =
      fun s ↦ C * (T.twThetaDPos 0 τ z s + σ * T.twThetaDPos 1 τ z s) := by
    funext s
    rw [show τ⁻¹ * s = s / τ by field_simp, T.twThetaDPos_S T.sId hτ z s μ hμ]
  have h1 := congrFun (iteratedDeriv_comp_const_mul
    ((T.differentiable_twThetaDPos hτ' z μ).contDiff (n := lam)) τ⁻¹) 0
  have hc0 := (T.differentiable_twThetaDPos hτ z 0).contDiff (n := lam)
  have hc1 := (T.differentiable_twThetaDPos hτ z 1).contDiff (n := lam)
  rw [hfun, mul_zero, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add hc0.contDiffAt (contDiffAt_const.mul hc1.contDiffAt),
    iteratedDeriv_const_mul_field] at h1
  have hp : τ ^ lam * τ⁻¹ ^ lam = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ0, one_pow]
  unfold twKerDPos
  linear_combination (-τ ^ lam) * h1 - iteratedDeriv lam (T.twThetaDPos μ (-1 / τ) z) 0 * hp

/-- **The `T`-law of the positive twisted kernel**: `K_μ(τ + 1) = i^μ K_μ(τ)`. -/
theorem twKerDPos_T (τ : ℂ) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    T.twKerDPos lam μ (τ + 1) z = I ^ μ * T.twKerDPos lam μ τ z := by
  unfold twKerDPos
  have h : T.twThetaDPos μ (τ + 1) z = fun s ↦ I ^ μ * T.twThetaDPos μ τ z s :=
    funext fun s ↦ T.twThetaDPos_T τ z s μ
  rw [h, iteratedDeriv_const_mul_field]

/-- **Only even `λ`**: the odd Taylor coefficients of the positive twisted theta vanish. -/
theorem twKerDPos_odd_eq_zero {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) {lam : ℕ}
    (hl : Odd lam) : T.twKerDPos lam μ τ z = 0 := by
  have hc := (T.differentiable_twThetaDPos hτ z μ).contDiff (n := lam)
  have h1 := congrFun (iteratedDeriv_comp_const_mul hc (-1)) 0
  have hfun : (fun s ↦ T.twThetaDPos μ τ z (-1 * s)) = fun s ↦ T.twThetaDPos μ τ z s := by
    funext s; rw [neg_one_mul, twThetaDPos_neg_s]
  rw [hfun, mul_zero, hl.neg_one_pow] at h1
  unfold twKerDPos
  linear_combination (1 / 2 : ℂ) * h1

/-- The weight-`(λ + ½)` normalisation `√v K_μ(τ, z)`. -/
noncomputable def twKerVDPos (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) : ℂ :=
  (Real.sqrt τ.im : ℂ) * T.twKerDPos lam μ τ z

theorem twKerVDPos_odd_eq_zero {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) {lam : ℕ}
    (hl : Odd lam) : T.twKerVDPos lam μ τ z = 0 := by
  unfold twKerVDPos
  rw [T.twKerDPos_odd_eq_zero hτ z μ hl, mul_zero]

/-- **The kernel `√v K_μ` has weight `λ + ½` and `posRep 1` type (phase `(1 − i)/2`)**. -/
theorem twKerVDPos_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    T.twKerVDPos lam μ (-1 / τ) z = τ ^ lam * (Complex.sqrt τ * ((1 - I) / 2)) *
      (T.twKerVDPos lam 0 τ z + (1 - 2 * (μ : ℂ)) * T.twKerVDPos lam 1 τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hn : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hτ0)
  have hpre := prefactor_S hτ 1
  have hsq : Real.sqrt (-1 / τ).im = Real.sqrt τ.im / ‖τ‖ := by
    have h1 : 0 < Real.sqrt (-1 / τ).im := Real.sqrt_pos.mpr (by rw [neg_one_div_im]; positivity)
    have h2 : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr hτ
    have h3 : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
    rw [eq_div_iff h3.ne']
    rw [div_eq_iff h1.ne', one_div, mul_assoc, inv_mul_eq_div, eq_comm,
      mul_div_assoc', div_eq_one_iff_eq h2.ne'] at hpre
    linarith
  unfold twKerVDPos
  rw [T.twKerDPos_S hτ z lam μ hμ, hsq, cpow_half_eq_sqrt_mul_one_sub_I hτ]
  push_cast
  field_simp

/-- **The `T`-law of `√v K_μ`**: `√v K_μ(τ + 1, z) = i^μ √v K_μ(τ, z)`. -/
theorem twKerVDPos_T (τ : ℂ) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    T.twKerVDPos lam μ (τ + 1) z = I ^ μ * T.twKerVDPos lam μ τ z := by
  unfold twKerVDPos
  rw [T.twKerDPos_T, show (τ + 1).im = τ.im by simp]
  ring

/-- `T`-action on `τ : ℍ` for `twKerVDPos`. -/
theorem twKerVDPos_smulT_tau (lam : ℕ) (μ : ℤ) (τ z : ℍ) :
    T.twKerVDPos lam μ ((ModularGroup.T • τ : ℍ) : ℂ) z = I ^ μ * T.twKerVDPos lam μ τ z := by
  have hc : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  rw [hc, T.twKerVDPos_T]

/-- `S`-action on `τ : ℍ` for `twKerVDPos`. -/
theorem twKerVDPos_smulS_tau (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ z : ℍ) :
    T.twKerVDPos lam μ ((ModularGroup.S • τ : ℍ) : ℂ) z =
      (τ : ℂ) ^ lam * (Complex.sqrt τ * ((1 - I) / 2)) *
        (T.twKerVDPos lam 0 τ z + (1 - 2 * (μ : ℂ)) * T.twKerVDPos lam 1 τ z) := by
  have hc : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
  rw [hc, T.twKerVDPos_S τ.im_pos z lam μ hμ]

/-- **The `s`-derivatives of the positive twisted theta, termwise.** -/
theorem iteratedDeriv_twThetaDPos {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) (n : ℕ) :
    iteratedDeriv n (T.twThetaDPos μ τ z) = fun s ↦ ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) *
      (qz z.re z.im Q.a Q.b Q.c ^ n *
        cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im s Q.a Q.b Q.c)) := by
  induction n with
  | zero =>
    funext s
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have hτt := T.im_div_t_pos hτ
    set S := ‖s‖ + 1
    have hδ : 0 < π * (τ / T.t).im / (4 * majK z) := by have := majK_pos z; positivity
    have hsum := Complex.hasSum_deriv_of_summable_norm (U := Metric.ball 0 S) (z := s)
      (F := fun (Q : BQF) (w : ℂ) ↦ (T.W μ Q.a Q.b Q.c : ℂ) *
        (qz z.re z.im Q.a Q.b Q.c ^ n *
          cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im w Q.a Q.b Q.c)))
      (((summable_gauss3 hδ).mul_left
        (Real.exp ((S + 1) ^ 2 / (π * (τ / T.t).im * z.im ^ 2)))).mul_left (n.factorial : ℝ))
      (fun Q ↦ ((differentiable_const _).mul ((differentiable_const _).mul
        (differentiable_sgExp _ _ _ _ _ _ _).cexp)).differentiableOn)
      Metric.isOpen_ball (fun Q w hw ↦ ?_) (mem_ball_zero_iff.mpr (lt_add_one _))
    · beta_reduce at hsum
      rw [← hsum.tsum_eq]
      refine tsum_congr fun Q ↦ ?_
      have hd := (((hasDerivAt_sgExp (τ / T.t).re (τ / T.t).im z.re z.im Q.a Q.b Q.c
        s).cexp).const_mul (qz z.re z.im Q.a Q.b Q.c ^ n)).const_mul (T.W μ Q.a Q.b Q.c : ℂ)
      rw [hd.deriv]
      ring
    · rw [norm_mul]
      have hb := norm_qz_pow_mul_le (τ := τ / T.t) (w := w) hτt z.im_pos
        ⟨le_rfl, le_rfl, le_rfl, (mem_ball_zero_iff.mp hw).le⟩ n Q
      exact (mul_le_mul (T.norm_W_le _ _ _ _) hb (norm_nonneg _) zero_le_one).trans
        (le_of_eq (one_mul _))

/-- **The positive twisted kernel as a series**. -/
theorem twKerDPos_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    T.twKerDPos lam μ τ z = ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) *
      (qz z.re z.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im 0 Q.a Q.b Q.c)) := by
  unfold twKerDPos
  rw [T.iteratedDeriv_twThetaDPos hτ z μ lam]

/-- Uniform bound on `‖T.twKerDPos lam μ τ z‖` on `Im(τ/t) ≥ v₀`, `Im z ≥ y₀`, `majK z ≤ M`. -/
theorem norm_twKerDPos_le {v₀ y₀ M : ℝ} (hv₀ : 0 < v₀) (hy₀ : 0 < y₀) (hM : 0 < M) {τ : ℂ}
    {z : ℍ} (hτ : v₀ ≤ (τ / T.t).im) (hz : y₀ ≤ z.im) (hK : majK z ≤ M) (lam : ℕ) (μ : ℤ) :
    ‖T.twKerDPos lam μ τ z‖ ≤ lam.factorial * (Real.exp (1 / (π * v₀ * y₀ ^ 2)) *
      ∑' Q : BQF,
        Real.exp (-(π * v₀ / (4 * M)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) := by
  have hτ' : 0 < τ.im := by
    have h := hv₀.trans_le hτ
    rw [div_natCast_im] at h
    have ht : (0 : ℝ) < T.t := by exact_mod_cast T.t_pos
    exact (div_pos_iff_of_pos_right ht).mp h
  have hδ : 0 < π * v₀ / (4 * M) := by positivity
  have hs := ((summable_gauss3 hδ).mul_left
    (Real.exp (1 / (π * v₀ * y₀ ^ 2)))).mul_left (lam.factorial : ℝ)
  rw [T.twKerDPos_eq_tsum hτ' z lam μ, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_of_norm_bounded hs.hasSum fun Q ↦ ?_
  rw [norm_mul]
  have hb := norm_qz_pow_mul_le (τ := τ / T.t) (w := 0) (S := 0) hv₀ hy₀
    ⟨hτ, hz, hK, by simp⟩ lam Q
  rw [zero_add, one_pow] at hb
  exact (mul_le_mul (T.norm_W_le _ _ _ _) hb (norm_nonneg _) zero_le_one).trans
    (le_of_eq (one_mul _))

/-! ### `SL₂(ℤ)` transformation laws in `z` and `τ` -/

/-- **`T` in `z`**: `T_μ(τ, z + 1; s) = T_μ(τ, z; s)`. -/
theorem twThetaDPos_smulT (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) (s : ℂ) :
    T.twThetaDPos μ τ (ModularGroup.T • z) s = T.twThetaDPos μ τ z s := by
  unfold TwistDatumPos.twThetaDPos
  rw [smulT_re, smulT_im]
  simp_rw [sgExp_z_T]
  conv_rhs => rw [← ShimuraKohnen.formT.tsum_eq]
  refine tsum_congr fun Q ↦ ?_
  simp only [ShimuraKohnen.formT, Equiv.coe_fn_mk]
  rw [T.formT μ hμ Q.a Q.b Q.c]

/-- **`S` in `z`**: `T_μ(τ, −1/z; s) = T_μ(τ, z; s z̄²)`. -/
theorem twThetaDPos_smulS (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) (s : ℂ) :
    T.twThetaDPos μ τ (ModularGroup.S • z) s =
      T.twThetaDPos μ τ z (s * ((z.re : ℂ) - z.im * I) ^ 2) := by
  unfold TwistDatumPos.twThetaDPos
  rw [smulS_re, smulS_im]
  simp_rw [sgExp_z_S _ _ z.re z.im z.im_pos.ne']
  conv_rhs => rw [← ShimuraKohnen.formS.tsum_eq]
  refine tsum_congr fun Q ↦ ?_
  simp only [ShimuraKohnen.formS, Equiv.coe_fn_mk]
  rw [T.formS μ hμ Q.a Q.b Q.c]

theorem twKerDPos_smulT (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) :
    T.twKerDPos lam μ τ (ModularGroup.T • z) = T.twKerDPos lam μ τ z := by
  unfold twKerDPos
  rw [show T.twThetaDPos μ τ (ModularGroup.T • z) = T.twThetaDPos μ τ z from
    funext fun s ↦ T.twThetaDPos_smulT μ hμ τ z s]

/-- **Weight `(0, 2λ)` under `S` in `z`**: `K_μ(τ, −1/z) = z̄^{2λ} K_μ(τ, z)`. -/
theorem twKerDPos_smulS {τ : ℂ} (hτ : 0 < τ.im) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1)
    (z : ℍ) :
    T.twKerDPos lam μ τ (ModularGroup.S • z) =
      ((z.re : ℂ) - z.im * I) ^ (2 * lam) * T.twKerDPos lam μ τ z := by
  unfold twKerDPos
  have h : T.twThetaDPos μ τ (ModularGroup.S • z) =
      fun s ↦ T.twThetaDPos μ τ z (((z.re : ℂ) - z.im * I) ^ 2 * s) :=
    funext fun s ↦ by rw [T.twThetaDPos_smulS μ hμ τ z s, mul_comm]
  have h1 := congrFun (iteratedDeriv_comp_const_mul
    ((T.differentiable_twThetaDPos hτ z μ).contDiff (n := lam))
    (((z.re : ℂ) - z.im * I) ^ 2)) 0
  rw [h, h1, mul_zero, ← pow_mul]

theorem twKerVDPos_smulT (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) :
    T.twKerVDPos lam μ τ (ModularGroup.T • z) = T.twKerVDPos lam μ τ z := by
  unfold twKerVDPos
  rw [T.twKerDPos_smulT lam μ hμ]

theorem twKerVDPos_smulS {τ : ℂ} (hτ : 0 < τ.im) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1)
    (z : ℍ) :
    T.twKerVDPos lam μ τ (ModularGroup.S • z) =
      ((z.re : ℂ) - z.im * I) ^ (2 * lam) * T.twKerVDPos lam μ τ z := by
  unfold twKerVDPos
  rw [T.twKerDPos_smulS hτ lam μ hμ]
  ring

private theorem denom_mapGL_mul (g₁ g₂ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (g₁ * g₂)) z =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g₁) ((g₂ • z : ℍ) : ℂ) *
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g₂) z := by
  rw [map_mul, UpperHalfPlane.denom_cocycle_σ]
  have hσ : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ g₂) = .refl ℝ ℂ := by
    simp [UpperHalfPlane.σ]
  rw [hσ, ContinuousAlgEquiv.refl_apply]
  rfl

private theorem denom_mapGL_one (z : ℍ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (1 : SL(2, ℤ))) z = 1 := by
  simp [UpperHalfPlane.denom]

private theorem denom_mapGL_T (z : ℍ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) z = 1 := by
  simp [UpperHalfPlane.denom, ModularGroup.T]

private theorem denom_mapGL_S (z : ℍ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) z = (z : ℂ) := by
  simp [UpperHalfPlane.denom, ModularGroup.S]

/-- **Full `SL₂(ℤ)` transformation law in `z`** for the positive twisted theta:
`T_μ(τ, γ z; s) = T_μ(τ, z; s · conj(c z + d)²)`. -/
theorem twThetaDPos_smul_z (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (γ : SL(2, ℤ)) (z : ℍ)
    (s : ℂ) :
    T.twThetaDPos μ τ (γ • z) s =
      T.twThetaDPos μ τ z
        (s * conj (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ 2) := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∀ z : ℍ, ∀ s : ℂ,
        T.twThetaDPos μ τ (g • z) s =
          T.twThetaDPos μ τ z
            (s * conj (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z) ^ 2)}
      one_mem' := fun z s ↦ by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ z s ↦ by
        rw [mul_smul, h₁ (g₂ • z) s, h₂ z, denom_mapGL_mul, map_mul, mul_pow, mul_assoc]
      inv_mem' := fun {g} hg z s ↦ by
        have h1 := hg (g⁻¹ • z)
          (s * conj (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z) ^ 2)
        have hcoc :
            UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) ((g⁻¹ • z : ℍ) : ℂ) *
              UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z = 1 := by
          rw [← denom_mapGL_mul, mul_inv_cancel, denom_mapGL_one]
        have hcc :
            conj (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) z) ^ 2 *
              conj (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g)
                ((g⁻¹ • z : ℍ) : ℂ)) ^ 2 = 1 := by
          rw [← mul_pow, ← map_mul, mul_comm, hcoc, map_one, one_pow]
        rw [smul_inv_smul, mul_assoc, hcc, mul_one] at h1
        exact h1.symm }
  have hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤ H := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · intro z' s'
      rw [denom_mapGL_S, T.twThetaDPos_smulS μ hμ τ z' s']
      congr 2
      rw [show conj (z' : ℂ) = (z'.re : ℂ) - z'.im * I by
        apply Complex.ext <;> simp]
    · intro z' s'
      rw [denom_mapGL_T, map_one, one_pow, mul_one, T.twThetaDPos_smulT μ hμ τ z' s']
  rw [SpecialLinearGroup.SL2Z_generators] at hle
  exact hle (Subgroup.mem_top γ) z s

/-- **Full `SL₂(ℤ)` transformation law in `z`** for `twKerDPos`:
`K_μ^{(λ)}(τ, γ z) = conj(c z + d)^{2λ} K_μ^{(λ)}(τ, z)`. -/
theorem twKerDPos_smul_z {τ : ℂ} (hτ : 0 < τ.im) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1)
    (γ : SL(2, ℤ)) (z : ℍ) :
    T.twKerDPos lam μ τ (γ • z) =
      conj (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ (2 * lam) *
        T.twKerDPos lam μ τ z := by
  unfold twKerDPos
  have h : T.twThetaDPos μ τ (γ • z) =
      fun s ↦ T.twThetaDPos μ τ z
        (conj (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ 2 * s) :=
    funext fun s ↦ by rw [T.twThetaDPos_smul_z μ hμ τ γ z s, mul_comm]
  have h1 := congrFun (iteratedDeriv_comp_const_mul
    ((T.differentiable_twThetaDPos hτ z μ).contDiff (n := lam))
    (conj (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ 2)) 0
  rw [h, h1, mul_zero, ← pow_mul]

/-- **Full `SL₂(ℤ)` transformation law in `z`** for `twKerVDPos`:
`√v K_μ^{(λ)}(τ, γ z) = conj(c z + d)^{2λ} √v K_μ^{(λ)}(τ, z)`. -/
theorem twKerVDPos_smul_z {τ : ℂ} (hτ : 0 < τ.im) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1)
    (γ : SL(2, ℤ)) (z : ℍ) :
    T.twKerVDPos lam μ τ (γ • z) =
      conj (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ (2 * lam) *
        T.twKerVDPos lam μ τ z := by
  unfold twKerVDPos
  rw [T.twKerDPos_smul_z hτ lam μ hμ γ z]
  ring

/-- **Full `SL₂(ℤ)`-invariance in `τ`** of the Petersson pairing of `T.twKerVDPos` against any
pair `(h₀, h₁)` transforming with weight `λ + ½` and `posRep 1`. -/
theorem posDensity_smul {lam : ℕ} {h0 h1 : ℂ → ℂ}
    (h0T : ∀ τ : ℂ, 0 < τ.im → h0 (τ + 1) = h0 τ)
    (h1T : ∀ τ : ℂ, 0 < τ.im → h1 (τ + 1) = I * h1 τ)
    (h0S : ∀ τ : ℂ, 0 < τ.im →
      h0 (-1 / τ) = Complex.sqrt τ ^ (2 * lam + 1) * ((1 - I) / 2) * (h0 τ + h1 τ))
    (h1S : ∀ τ : ℂ, 0 < τ.im →
      h1 (-1 / τ) = Complex.sqrt τ ^ (2 * lam + 1) * ((1 - I) / 2) * (h0 τ - h1 τ))
    (z : ℍ) (g : SL(2, ℤ)) (τ : ℍ) :
    (h0 ((g • τ : ℍ) : ℂ) * conj (T.twKerVDPos lam 0 ((g • τ : ℍ) : ℂ) z) +
        h1 ((g • τ : ℍ) : ℂ) * conj (T.twKerVDPos lam 1 ((g • τ : ℍ) : ℂ) z)) *
      (((g • τ).im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) =
    (h0 τ * conj (T.twKerVDPos lam 0 τ z) +
        h1 τ * conj (T.twKerVDPos lam 1 τ z)) *
      ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  let F : ℍ → ℂ := fun w ↦
    (h0 w * conj (T.twKerVDPos lam 0 w z) + h1 w * conj (T.twKerVDPos lam 1 w z)) *
      ((w.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  change F (g • τ) = F τ
  have hT : ∀ w : ℍ, F (ModularGroup.T • w) = F w := fun w ↦ by
    have hc : ((ModularGroup.T • w : ℍ) : ℂ) = (w : ℂ) + 1 := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
    have hi : (ModularGroup.T • w).im = w.im := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im]
    simp only [F, hc, hi, h0T w w.im_pos, h1T w w.im_pos, T.twKerVDPos_T, zpow_zero, zpow_one,
      one_mul, map_mul, Complex.conj_I]
    set R := ((w.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
    linear_combination (-(h1 w * conj (T.twKerVDPos lam 1 w z) * R)) * I_sq
  have hS : ∀ w : ℍ, F (ModularGroup.S • w) = F w := fun w ↦ by
    have hw : 0 < (w : ℂ).im := w.im_pos
    have hw0 : (w : ℂ) ≠ 0 := fun h ↦ by simp [h] at hw
    set N := ‖(w : ℂ)‖ with hN
    have hNpos : 0 < N := norm_pos_iff.mpr hw0
    have hc : ((ModularGroup.S • w : ℍ) : ℂ) = -1 / (w : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
    have hi : (ModularGroup.S • w).im = w.im / N ^ 2 := by
      rw [← UpperHalfPlane.coe_im, hc, hN, ← Complex.normSq_eq_norm_sq, neg_div, one_div, neg_im,
        inv_im, neg_div, neg_neg, UpperHalfPlane.coe_im]
    set m : ℕ := 2 * lam + 1
    have hs : ‖Complex.sqrt w‖ ^ 2 = N := by rw [← norm_pow, Complex.sq_sqrt]
    have hz : ‖Complex.sqrt w ^ m‖ ^ 2 = N ^ m := by
      rw [norm_pow, ← pow_mul, mul_comm, pow_mul, hs]
    have hI : ‖(1 - I) / 2‖ ^ 2 = 1 / 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      norm_num
    have hr : (w.im / N ^ 2) ^ ((lam : ℝ) + 1 / 2) = w.im ^ ((lam : ℝ) + 1 / 2) / N ^ m := by
      rw [Real.div_rpow w.im_pos.le (sq_nonneg N), ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        show ((2 : ℕ) : ℝ) * ((lam : ℝ) + 1 / 2) = (m : ℝ) by push_cast [m]; ring,
        Real.rpow_natCast]
    have hNm : ((N : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hNpos.ne')
    set B : ℂ := Complex.sqrt w ^ m * ((1 - I) / 2)
    have hA : (w : ℂ) ^ lam * (Complex.sqrt w * ((1 - I) / 2)) = B := by
      simp only [B, m]
      rw [pow_succ, pow_mul, Complex.sq_sqrt]
      ring
    have hBB : B * conj B = (N : ℂ) ^ m / 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, hz, hI]
      push_cast
      ring
    have hV0 : T.twKerVDPos lam 0 (-1 / (w : ℂ)) z =
        B * (T.twKerVDPos lam 0 w z + T.twKerVDPos lam 1 w z) := by
      rw [T.twKerVDPos_S hw z lam 0 (Or.inl rfl), hA]; push_cast; ring
    have hV1 : T.twKerVDPos lam 1 (-1 / (w : ℂ)) z =
        B * (T.twKerVDPos lam 0 w z - T.twKerVDPos lam 1 w z) := by
      rw [T.twKerVDPos_S hw z lam 1 (Or.inr rfl), hA]; push_cast; ring
    have hinv : (N : ℂ) ^ m * ((N : ℂ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ hNm
    simp only [F, hc, hi, h0S w hw, h1S w hw, hV0, hV1, hr]
    simp only [map_mul, map_add, map_sub]
    push_cast
    set X := ((w.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
    set P := h0 w * conj (T.twKerVDPos lam 0 w z) + h1 w * conj (T.twKerVDPos lam 1 w z)
    linear_combination (2 * P * X * ((N : ℂ) ^ m)⁻¹) * hBB + (P * X) * hinv
  have hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤ invariantSubgroup F := by
    rw [Subgroup.closure_le]
    rintro γ (rfl | rfl)
    · exact hS
    · exact hT
  rw [SpecialLinearGroup.SL2Z_generators] at hle
  exact hle (Subgroup.mem_top g) τ

end KDatumPos

export TwistDatumPos (twThetaDPos twTermDPos)
export KDatumPos (twKerDPos twKerVDPos)

/-! ## Zero-new-table 2-adic intertwining via `v₂ ↦ −v₂` reduction -/

/-- Positive 2-adic local `c`-Fourier transform at `D₂ ∈ {1, −4, 8, −8}` with odd twist `v₂`. -/
noncomputable def what2Pos (D2 v2 μ a b d : ℤ) [NeZero D2.natAbs] : ℂ :=
  ∑ c : ZMod D2.natAbs,
    if ((4 * D2.natAbs : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c.val - (D2.natAbs : ℤ) * v2 * μ then
      (chiForm2 D2 a c.val : ℂ) * eRat D2.natAbs (v2 * c.val * d)
    else 0

/-- Direct sign-flip bridge to `TwistLocal.what2`:
`what2Pos D₂ v₂ μ a b d = what2 D₂ (−v₂) μ a b (−d)`. -/
theorem what2Pos_eq_what2_neg (D2 v2 μ a b d : ℤ) [NeZero D2.natAbs] :
    what2Pos D2 v2 μ a b d = what2 D2 (-v2) μ a b (-d) := by
  unfold what2Pos what2
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : b ^ 2 - 4 * a * (c.val : ℤ) - (D2.natAbs : ℤ) * v2 * μ =
      b ^ 2 - 4 * a * (c.val : ℤ) + (D2.natAbs : ℤ) * (-v2) * μ := by ring
  have h2 : v2 * (c.val : ℤ) * d = (-v2) * (c.val : ℤ) * (-d) := by ring
  rw [h1, h2]

private theorem primeDiscriminantCharFun_neg_eq_sign {D2 : ℤ}
    (hD2 : D2 = -4 ∨ D2 = 8 ∨ D2 = -8) (n : ℤ) :
    primeDiscriminantCharFun D2 (-n) = D2.sign * primeDiscriminantCharFun D2 n := by
  rcases hD2 with rfl | rfl | rfl
  · rw [primeDiscriminantCharFun_neg_four, primeDiscriminantCharFun_neg_four,
      show ((-n : ℤ) : ZMod 4) = (-1 : ZMod 4) * (n : ZMod 4) by push_cast; ring, map_mul]
    have h4 : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
    rw [h4]; rfl
  · rw [primeDiscriminantCharFun_eight, primeDiscriminantCharFun_eight,
      show ((-n : ℤ) : ZMod 8) = (-1 : ZMod 8) * (n : ZMod 8) by push_cast; ring, map_mul]
    have h8 : ZMod.χ₈ (-1 : ZMod 8) = 1 := by decide
    rw [h8]; rfl
  · rw [primeDiscriminantCharFun_neg_eight, primeDiscriminantCharFun_neg_eight,
      show ((-n : ℤ) : ZMod 8) = (-1 : ZMod 8) * (n : ZMod 8) by push_cast; ring, map_mul]
    have h8' : ZMod.χ₈' (-1 : ZMod 8) = -1 := by decide
    rw [h8']; rfl

private theorem chiForm2_neg_both {D2 : ℤ}
    (hD2 : D2 = 1 ∨ D2 = -4 ∨ D2 = 8 ∨ D2 = -8) (a c : ℤ) :
    chiForm2 D2 (-a) (-c) = D2.sign * chiForm2 D2 a c := by
  rcases hD2 with rfl | hD2'
  · simp [chiForm2]
  · have hne1 : D2 ≠ 1 := by rcases hD2' with rfl | rfl | rfl <;> norm_num
    unfold chiForm2
    simp only [hne1, ↓reduceIte, dvd_neg]
    split_ifs
    · exact primeDiscriminantCharFun_neg_eq_sign hD2' c
    · exact primeDiscriminantCharFun_neg_eq_sign hD2' a

/-- Second sign-flip bridge:
`what2 D₂ (−v₂) μ d (−ρ) a = sign(D₂) · what2Pos D₂ v₂ μ (−d) ρ a`. -/
theorem what2_neg_eq_sign_mul_what2Pos {D2 : ℤ}
    (hD2 : D2 = 1 ∨ D2 = -4 ∨ D2 = 8 ∨ D2 = -8) (v2 μ d ρ a : ℤ) [NeZero D2.natAbs] :
    what2 D2 (-v2) μ d (-ρ) a = (D2.sign : ℂ) * what2Pos D2 v2 μ (-d) ρ a := by
  unfold what2 what2Pos
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.neg (ZMod D2.natAbs))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Equiv.neg_apply]
  have hc_congr : ((((-c : ZMod D2.natAbs).val : ℕ) : ℤ) : ZMod D2.natAbs) =
      ((-(c.val : ℤ) : ℤ) : ZMod D2.natAbs) := by
    simp
  have hdvd_c : (D2.natAbs : ℤ) ∣ (((-c : ZMod D2.natAbs).val : ℕ) : ℤ) - (-(c.val : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ D2.natAbs).mp hc_congr.symm
  obtain ⟨k, hk⟩ := hdvd_c
  have hval : (((-c : ZMod D2.natAbs).val : ℕ) : ℤ) = -(c.val : ℤ) + (D2.natAbs : ℤ) * k := by
    linarith
  have hcond :
      (((4 * D2.natAbs : ℕ) : ℤ) ∣
        (-ρ) ^ 2 - 4 * d * (((-c : ZMod D2.natAbs).val : ℕ) : ℤ) +
          (D2.natAbs : ℤ) * (-v2) * μ) ↔
      (((4 * D2.natAbs : ℕ) : ℤ) ∣
        ρ ^ 2 - 4 * (-d) * (c.val : ℤ) - (D2.natAbs : ℤ) * v2 * μ) := by
    rw [hval]
    have hshift :
        (-ρ) ^ 2 - 4 * d * (-(c.val : ℤ) + (D2.natAbs : ℤ) * k) + (D2.natAbs : ℤ) * (-v2) * μ =
        (ρ ^ 2 - 4 * (-d) * (c.val : ℤ) - (D2.natAbs : ℤ) * v2 * μ) -
          ((4 * D2.natAbs : ℕ) : ℤ) * (d * k) := by
      push_cast; ring
    rw [hshift]
    exact dvd_sub_mul_iff _ _ _
  have hchi : chiForm2 D2 d (((-c : ZMod D2.natAbs).val : ℕ) : ℤ) =
      D2.sign * chiForm2 D2 (-d) (c.val : ℤ) := by
    rw [NegFundData.chiForm2_congr_c (D2 := D2) (a := d) hc_congr]
    have h2 := chiForm2_neg_both hD2 (-d) (c.val : ℤ)
    rwa [neg_neg] at h2
  have he : eRat D2.natAbs ((-v2) * (((-c : ZMod D2.natAbs).val : ℕ) : ℤ) * a) =
      eRat D2.natAbs (v2 * (c.val : ℤ) * a) := by
    refine eRat_congr (NeZero.ne D2.natAbs) ?_
    simp only [Int.cast_mul, Int.cast_neg, hc_congr, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  split_ifs with h1 h2 h2
  · rw [hchi, he, Int.cast_mul]; ring
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · ring

/-- **Zero-new-table positive 2-adic Weil intertwining**: deduced directly from
`TwistLocal.what2_fourier` via `v₂ ↦ −v₂`, `d ↦ −d`, `ρ ↦ −ρ`. -/
theorem what2_fourier_pos {D2 v2 μ : ℤ}
    (hD2 : (D2 = 1 ∧ v2 % 4 = 1) ∨ (D2 = -4 ∧ v2 % 4 = 3) ∨
      (D2 = 8 ∧ v2 % 4 = 1) ∨ (D2 = -8 ∧ v2 % 4 = 3))
    (hμ : μ = 0 ∨ μ = 1) (a d ρ : ℤ) [NeZero D2.natAbs] :
    ∑ ν : ZMod (2 * D2.natAbs),
        eRat (2 * D2.natAbs) (v2 * ρ * ν.val) *
          (what2Pos D2 v2 0 a ν.val d + (1 - 2 * (μ : ℂ)) * what2Pos D2 v2 1 a ν.val d) =
      (evenSign D2 (-v2) * (D2.sign : ℂ)) * (2 * (Real.sqrt D2.natAbs : ℂ)) *
        what2Pos D2 v2 μ (-d) ρ a := by
  have hD2_neg : (D2 = 1 ∧ (-v2) % 4 = 3) ∨ (D2 = -4 ∧ (-v2) % 4 = 1) ∨
      (D2 = 8 ∧ (-v2) % 4 = 3) ∨ (D2 = -8 ∧ (-v2) % 4 = 1) := by
    rcases hD2 with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
  have hD2_val : D2 = 1 ∨ D2 = -4 ∨ D2 = 8 ∨ D2 = -8 := by
    rcases hD2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  have h := what2_fourier hD2_neg hμ a (-d) (-ρ)
  have hlhs : ∀ ν : ZMod (2 * D2.natAbs),
      eRat (2 * D2.natAbs) (v2 * ρ * ν.val) *
        (what2Pos D2 v2 0 a ν.val d + (1 - 2 * (μ : ℂ)) * what2Pos D2 v2 1 a ν.val d) =
      eRat (2 * D2.natAbs) ((-v2) * (-ρ) * ν.val) *
        (what2 D2 (-v2) 0 a ν.val (-d) +
          (1 - 2 * (μ : ℂ)) * what2 D2 (-v2) 1 a ν.val (-d)) := fun ν ↦ by
    rw [what2Pos_eq_what2_neg, what2Pos_eq_what2_neg,
      show v2 * ρ * (ν.val : ℤ) = (-v2) * (-ρ) * (ν.val : ℤ) by ring]
  rw [Finset.sum_congr rfl fun ν _ ↦ hlhs ν, h, neg_neg,
    what2_neg_eq_sign_mul_what2Pos hD2_val]
  ring

private theorem what2Pos_congr_b {D2 v2 μ a b₁ b₂ d' : ℤ} [NeZero D2.natAbs]
    (hb : (b₁ : ZMod (2 * D2.natAbs)) = (b₂ : ZMod (2 * D2.natAbs))) :
    what2Pos D2 v2 μ a b₁ d' = what2Pos D2 v2 μ a b₂ d' := by
  rw [what2Pos_eq_what2_neg, what2Pos_eq_what2_neg]
  exact NegFundData.what2_congr_b hb

/-! ## Prime-discriminant factorization for positive fundamental discriminants `D > 0` -/

/-- Canonical prime-discriminant factorization of a positive fundamental discriminant `D > 0`
(including `D = 1`, with `s = ∅`, `D₂ = 1`, `S = ∅`). -/
structure PosFundData (D : ℤ) where
  s : Finset ℤ
  hs : ∀ P ∈ s, IsPrimeDiscriminant P
  heven : ∀ P ∈ s, ∀ Q ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant Q → P = Q
  hprod : ∏ P ∈ s, P = D
  D2 : ℤ
  S : Finset ℕ
  hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2
  hD2_cases :
    (D2 = 1 ∧ (∏ p ∈ S, p) % 4 = 1) ∨
    (D2 = -4 ∧ (∏ p ∈ S, p) % 4 = 3) ∨
    (D2 = 8 ∧ (∏ p ∈ S, p) % 4 = 1) ∨
    (D2 = -8 ∧ (∏ p ∈ S, p) % 4 = 3)
  hD_eq : D = D2 * ∏ p ∈ S, oddPrimeDiscriminant p
  hs_eq : s = (if D2 = 1 then ∅ else {D2}) ∪ S.image oddPrimeDiscriminant

/-- Explicit canonical instance for `D = 1` (`s = ∅`, `D₂ = 1`, `S = ∅`). -/
def posFundData_one : PosFundData 1 where
  s := ∅
  hs := fun _ h ↦ absurd h (Finset.notMem_empty _)
  heven := fun _ h ↦ absurd h (Finset.notMem_empty _)
  hprod := by simp
  D2 := 1
  S := ∅
  hS := fun _ h ↦ absurd h (Finset.notMem_empty _)
  hD2_cases := Or.inl ⟨rfl, by simp⟩
  hD_eq := by simp
  hs_eq := by simp

/-- Extract `PosFundData D` for EVERY fundamental discriminant `D > 0` (including `D = 1`). -/
noncomputable def posFundData {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    PosFundData D := by
  classical
  let s : Finset ℤ := Classical.choose hD.exists_finset_primeDiscriminant
  have hs_spec := Classical.choose_spec hD.exists_finset_primeDiscriminant
  have hs : ∀ P ∈ s, IsPrimeDiscriminant P := hs_spec.1
  have heven : ∀ P ∈ s, ∀ Q ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant Q → P = Q :=
    hs_spec.2.1
  have hprod : ∏ P ∈ s, P = D := hs_spec.2.2
  let sEv : Finset ℤ := s.filter IsEvenPrimeDiscriminant
  let sOdd : Finset ℤ := s.filter (fun P ↦ ¬ IsEvenPrimeDiscriminant P)
  let D2 : ℤ := ∏ P ∈ sEv, P
  let S : Finset ℕ := sOdd.image Int.natAbs
  have hP_odd : ∀ P ∈ sOdd, P.natAbs.Prime ∧ Odd P.natAbs ∧ P = oddPrimeDiscriminant P.natAbs := by
    intro P hP
    have hPs : P ∈ s := (Finset.mem_filter.mp hP).1
    have hnot : ¬ IsEvenPrimeDiscriminant P := (Finset.mem_filter.mp hP).2
    rcases isPrimeDiscriminant_iff.mp (hs P hPs) with hev | ⟨p, hp, hpo, rfl⟩
    · exact absurd hev hnot
    · rw [oddPrimeDiscriminant_natAbs]; exact ⟨hp, hpo, rfl⟩
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpr, hpo, _⟩ := hP_odd P hP
    exact ⟨hpr, fun h2 ↦ by rw [h2] at hpo; exact (by decide : ¬ Odd 2) hpo⟩
  have hS_img : S.image oddPrimeDiscriminant = sOdd := by
    ext P
    simp only [Finset.mem_image, S]
    constructor
    · rintro ⟨p, ⟨Q, hQ, rfl⟩, rfl⟩
      rwa [← (hP_odd Q hQ).2.2]
    · intro hP
      exact ⟨P.natAbs, ⟨P, hP, rfl⟩, (hP_odd P hP).2.2.symm⟩
  have hprod_odd : ∏ P ∈ sOdd, P = ∏ p ∈ S, oddPrimeDiscriminant p := by
    rw [← hS_img, Finset.prod_image]
    intro p _ q _ h
    have := congrArg Int.natAbs h
    simpa only [oddPrimeDiscriminant_natAbs] using this
  have hD_eq : D = D2 * ∏ p ∈ S, oddPrimeDiscriminant p := by
    rw [← hprod, ← Finset.prod_filter_mul_prod_filter_not s IsEvenPrimeDiscriminant, hprod_odd]
  have hsEv_cases :
      (sEv = ∅ ∧ D2 = 1) ∨ (∃ e : ℤ, IsEvenPrimeDiscriminant e ∧ sEv = {e} ∧ D2 = e) := by
    by_cases hne : sEv.Nonempty
    · right
      obtain ⟨e, he⟩ := hne
      have he_mem : e ∈ s := (Finset.mem_filter.mp he).1
      have he_ev : IsEvenPrimeDiscriminant e := (Finset.mem_filter.mp he).2
      have hsub : sEv = {e} := by
        ext P
        simp only [Finset.mem_singleton, Finset.mem_filter, sEv]
        exact ⟨fun ⟨hPs, hPev⟩ ↦ heven P hPs e he_mem hPev he_ev,
          fun h ↦ h ▸ ⟨he_mem, he_ev⟩⟩
      refine ⟨e, he_ev, hsub, ?_⟩
      simp [D2, hsub]
    · left
      have hemp : sEv = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      exact ⟨hemp, by simp [D2, hemp]⟩
  have hs_eq : s = (if D2 = 1 then ∅ else {D2}) ∪ S.image oddPrimeDiscriminant := by
    rw [hS_img]
    have hsplit : s = sEv ∪ sOdd := by
      ext P; simp only [Finset.mem_union, Finset.mem_filter, sEv, sOdd]; tauto
    rw [hsplit]
    congr 1
    rcases hsEv_cases with ⟨hemp, h1⟩ | ⟨e, hev, hsing, heeq⟩
    · simp [hemp, h1]
    · have hne1 : e ≠ 1 := by rcases hev with rfl | rfl | rfl <;> norm_num
      simp [hsing, heeq, hne1]
  have hDodd_natAbs : (∏ p ∈ S, oddPrimeDiscriminant p).natAbs = ∏ p ∈ S, p :=
    (map_prod Int.natAbsHom (fun p ↦ oddPrimeDiscriminant p) S).trans
      (Finset.prod_congr rfl fun p _ ↦ oddPrimeDiscriminant_natAbs p)
  have hDodd_mod4 : (∏ p ∈ S, oddPrimeDiscriminant p) % 4 = 1 :=
    prod_oddPrimeDiscriminant_mod_four_eq_one fun p hp ↦ (hS p hp).1.odd_of_ne_two (hS p hp).2
  set Dodd : ℤ := ∏ p ∈ S, oddPrimeDiscriminant p
  set tOdd : ℕ := ∏ p ∈ S, p
  have hD2_cases :
      (D2 = 1 ∧ tOdd % 4 = 1) ∨ (D2 = -4 ∧ tOdd % 4 = 3) ∨
      (D2 = 8 ∧ tOdd % 4 = 1) ∨ (D2 = -8 ∧ tOdd % 4 = 3) := by
    rcases hsEv_cases with ⟨_, h1⟩ | ⟨e, hev, _, heeq⟩
    · left
      refine ⟨h1, ?_⟩
      have hpos : 0 < Dodd := by rw [h1, one_mul] at hD_eq; omega
      have hval : Dodd = (tOdd : ℤ) := by
        rw [← hDodd_natAbs]; exact (Int.natAbs_of_nonneg hpos.le).symm
      omega
    · rw [heeq] at hD_eq ⊢
      rcases hev with rfl | rfl | rfl
      · right; left
        refine ⟨rfl, ?_⟩
        have hneg : Dodd < 0 := by nlinarith
        have hval : Dodd = -(tOdd : ℤ) := by
          rw [← hDodd_natAbs]; have := Int.ofNat_natAbs_of_nonpos hneg.le; omega
        omega
      · right; right; left
        refine ⟨rfl, ?_⟩
        have hpos : 0 < Dodd := by nlinarith
        have hval : Dodd = (tOdd : ℤ) := by
          rw [← hDodd_natAbs]; exact (Int.natAbs_of_nonneg hpos.le).symm
        omega
      · right; right; right
        refine ⟨rfl, ?_⟩
        have hneg : Dodd < 0 := by nlinarith
        have hval : Dodd = -(tOdd : ℤ) := by
          rw [← hDodd_natAbs]; have := Int.ofNat_natAbs_of_nonpos hneg.le; omega
        omega
  exact ⟨s, hs, heven, hprod, D2, S, hS, hD2_cases, hD_eq, hs_eq⟩

namespace PosFundData

variable {D : ℤ}

abbrev t2 (d : PosFundData D) : ℕ := d.D2.natAbs
abbrev tOdd (d : PosFundData D) : ℕ := ∏ p ∈ d.S, p
def t (_ : PosFundData D) : ℕ := D.natAbs

theorem t2_pos (d : PosFundData D) : 0 < d.t2 := by
  unfold t2
  rcases d.hD2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide

theorem tOdd_pos (d : PosFundData D) : 0 < d.tOdd :=
  Finset.prod_pos fun p hp ↦ (d.hS p hp).1.pos

theorem tOdd_odd (d : PosFundData D) : Odd d.tOdd :=
  Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun p hp ↦
    (d.hS p hp).1.odd_of_ne_two (d.hS p hp).2

theorem t_eq (d : PosFundData D) : d.t = d.t2 * d.tOdd := by
  change D.natAbs = d.D2.natAbs * ∏ p ∈ d.S, p
  rw [show D.natAbs = (d.D2 * ∏ p ∈ d.S, oddPrimeDiscriminant p).natAbs from
    congrArg Int.natAbs d.hD_eq, Int.natAbs_mul]
  congr 1
  exact (map_prod Int.natAbsHom (fun p ↦ oddPrimeDiscriminant p) d.S).trans
    (Finset.prod_congr rfl fun p _ ↦ oddPrimeDiscriminant_natAbs p)

theorem t_pos (d : PosFundData D) : 0 < d.t := by
  rw [d.t_eq]
  exact Nat.mul_pos d.t2_pos d.tOdd_pos

instance (d : PosFundData D) : NeZero d.D2.natAbs := ⟨d.t2_pos.ne'⟩
instance (d : PosFundData D) : NeZero d.tOdd := ⟨d.tOdd_pos.ne'⟩
instance (d : PosFundData D) : NeZero d.t := ⟨d.t_pos.ne'⟩

theorem not_dvd_t2 (d : PosFundData D) {p : ℕ} (hp : p ∈ d.S) : ¬ p ∣ d.t2 := by
  have hne2 : p ≠ 2 := (d.hS p hp).2
  have hpr : p.Prime := (d.hS p hp).1
  unfold t2
  rcases d.hD2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact fun hd ↦ hpr.ne_one (Nat.dvd_one.mp hd)
  · intro hd
    rw [show (-4 : ℤ).natAbs = 2 ^ 2 from rfl] at hd
    exact hne2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hd))
  · intro hd
    rw [show (8 : ℤ).natAbs = 2 ^ 3 from rfl] at hd
    exact hne2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hd))
  · intro hd
    rw [show (-8 : ℤ).natAbs = 2 ^ 3 from rfl] at hd
    exact hne2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hd))

theorem not_dvd_two_t2 (d : PosFundData D) {p : ℕ} (hp : p ∈ d.S) : ¬ p ∣ 2 * d.t2 := by
  intro hd
  rcases (d.hS p hp).1.dvd_mul.mp hd with h2 | ht2
  · exact (d.hS p hp).2 ((Nat.prime_dvd_prime_iff_eq (d.hS p hp).1 Nat.prime_two).mp h2)
  · exact d.not_dvd_t2 hp ht2

theorem coprime_four_t2_tOdd (d : PosFundData D) : Nat.Coprime (4 * d.t2) d.tOdd := by
  refine Nat.Coprime.prod_right fun p hp ↦ ?_
  refine ((d.hS p hp).1.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  rcases (d.hS p hp).1.dvd_mul.mp hd with h4 | ht2
  · have h2 : p ∣ 2 := (d.hS p hp).1.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4)
    exact (d.hS p hp).2 ((Nat.prime_dvd_prime_iff_eq (d.hS p hp).1 Nat.prime_two).mp h2)
  · exact d.not_dvd_t2 hp ht2

theorem coprime_t_div_p (d : PosFundData D) {p : ℕ} (hp : p ∈ d.S) : Nat.Coprime p (d.t / p) := by
  rw [d.t_eq, Nat.mul_div_assoc d.t2 (Finset.dvd_prod_of_mem _ hp)]
  refine Nat.Coprime.mul_right ((d.hS p hp).1.coprime_iff_not_dvd.mpr (d.not_dvd_t2 hp)) ?_
  have hmul : p * (d.tOdd / p) = d.tOdd := Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ hp)
  have hprod_er : d.tOdd / p = ∏ q ∈ d.S.erase p, q := by
    apply Nat.eq_of_mul_eq_mul_left (d.hS p hp).1.pos
    rw [hmul, Finset.mul_prod_erase d.S (fun x ↦ x) hp]
  rw [hprod_er]
  refine Nat.Coprime.prod_right fun q hq ↦ ?_
  exact (Nat.coprime_primes (d.hS p hp).1 (d.hS q (Finset.mem_of_mem_erase hq)).1).mpr
    (Ne.symm (Finset.ne_of_mem_erase hq))

/-- 2-adic Bézout inverse `v₂` with `v₂ · t_odd ≡ 1 (mod 4 t₂)`. -/
def v2 (d : PosFundData D) : ℤ :=
  ((ZMod.unitOfCoprime d.tOdd d.coprime_four_t2_tOdd.symm)⁻¹.val.val : ℤ)

theorem v2_mul_tOdd_four (d : PosFundData D) :
    (d.v2 : ZMod (4 * d.t2)) * (d.tOdd : ZMod (4 * d.t2)) = 1 := by
  have : NeZero (4 * d.t2) := ⟨by have := d.t2_pos; omega⟩
  unfold v2
  simpa only [ZMod.coe_unitOfCoprime, Int.cast_natCast, ZMod.natCast_zmod_val] using
    Units.inv_mul (ZMod.unitOfCoprime d.tOdd d.coprime_four_t2_tOdd.symm)

theorem v2_mul_tOdd_two (d : PosFundData D) :
    (d.v2 : ZMod (2 * d.t2)) * (d.tOdd : ZMod (2 * d.t2)) = 1 := by
  have h := congrArg (ZMod.castHom (show 2 * d.t2 ∣ 4 * d.t2 from ⟨2, by ring⟩) (ZMod (2 * d.t2)))
    d.v2_mul_tOdd_four
  simpa only [map_mul, map_one, map_intCast, map_natCast] using h

theorem v2_mul_tOdd (d : PosFundData D) :
    (d.v2 : ZMod d.t2) * (d.tOdd : ZMod d.t2) = 1 := by
  have h := congrArg (ZMod.castHom (show d.t2 ∣ 4 * d.t2 from ⟨4, by ring⟩) (ZMod d.t2))
    d.v2_mul_tOdd_four
  simpa only [map_mul, map_one, map_intCast, map_natCast] using h

theorem v2_mod_four (d : PosFundData D) : d.v2 % 4 = (d.tOdd : ℤ) % 4 := by
  have h := congrArg (ZMod.castHom (show 4 ∣ 4 * d.t2 from dvd_mul_right 4 d.t2) (ZMod 4))
    d.v2_mul_tOdd_four
  simp only [map_mul, map_one, map_intCast, map_natCast] at h
  have hdvd : (4 : ℤ) ∣ d.v2 * d.tOdd - 1 := by
    have h' : ((d.v2 * d.tOdd : ℤ) : ZMod 4) = ((1 : ℤ) : ZMod 4) := by
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_one]; exact h
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (d.v2 * d.tOdd) 4).mp h'.symm
  have ht4 : (d.tOdd : ℤ) % 4 = 1 ∨ (d.tOdd : ℤ) % 4 = 3 := by
    obtain ⟨k, hk⟩ := d.tOdd_odd
    omega
  have hv_mod : (d.v2 * (d.tOdd : ℤ)) % 4 = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    omega
  rw [Int.mul_emod] at hv_mod
  rcases ht4 with h1 | h3
  · rw [h1] at hv_mod; omega
  · rw [h3] at hv_mod; omega

theorem hD2_v2_cases (d : PosFundData D) :
    (d.D2 = 1 ∧ d.v2 % 4 = 1) ∨ (d.D2 = -4 ∧ d.v2 % 4 = 3) ∨
    (d.D2 = 8 ∧ d.v2 % 4 = 1) ∨ (d.D2 = -8 ∧ d.v2 % 4 = 3) := by
  have hv := d.v2_mod_four
  rcases d.hD2_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h2Z : (d.tOdd : ℤ) % 4 = 1 := by exact_mod_cast h2
    exact Or.inl ⟨h1, by omega⟩
  · have h2Z : (d.tOdd : ℤ) % 4 = 3 := by exact_mod_cast h2
    exact Or.inr (Or.inl ⟨h1, by omega⟩)
  · have h2Z : (d.tOdd : ℤ) % 4 = 1 := by exact_mod_cast h2
    exact Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))
  · have h2Z : (d.tOdd : ℤ) % 4 = 3 := by exact_mod_cast h2
    exact Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩))

/-- Odd-prime Bézout inverse `u_p` with `u_p · (t / p) ≡ 1 (mod p)`. -/
noncomputable def uP (d : PosFundData D) (p : ℕ) : ℤ :=
  if hp : p ∈ d.S then
    ((ZMod.unitOfCoprime (d.t / p) (d.coprime_t_div_p hp).symm)⁻¹.val.val : ℤ)
  else 1

theorem uP_mul_t_div (d : PosFundData D) {p : ℕ} (hp : p ∈ d.S) :
    (d.uP p : ZMod p) * ((d.t / p : ℕ) : ZMod p) = 1 := by
  have : NeZero p := ⟨(d.hS p hp).1.ne_zero⟩
  unfold uP
  simp only [hp, ↓reduceDIte]
  simpa only [ZMod.coe_unitOfCoprime, Int.cast_natCast, ZMod.natCast_zmod_val] using
    Units.inv_mul (ZMod.unitOfCoprime (d.t / p) (d.coprime_t_div_p hp).symm)

theorem not_dvd_uP (d : PosFundData D) {p : ℕ} (hp : p ∈ d.S) : ¬ ((p : ℤ) ∣ d.uP p) := by
  intro hd
  have h0 : (d.uP p : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have h1 := d.uP_mul_t_div hp
  rw [h0, zero_mul] at h1
  have : Fact p.Prime := ⟨(d.hS p hp).1⟩
  exact zero_ne_one h1

/-! ### Product formula for `binaryFormGenusChar` -/

private theorem genusCharFun_eq_prod (d : PosFundData D) (m : ℤ) :
    genusCharFun d.s m =
      (if d.D2 = 1 then 1 else primeDiscriminantCharFun d.D2 m) * ∏ p ∈ d.S, jacobiSym m p := by
  classical
  rw [genusCharFun_def, d.hs_eq]
  have hdisj : Disjoint (if d.D2 = 1 then ∅ else {d.D2}) (d.S.image oddPrimeDiscriminant) := by
    by_cases h1 : d.D2 = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨p, hp, hpeq⟩
      have hev : IsEvenPrimeDiscriminant d.D2 := by
        rcases d.hD2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h1
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rw [← hpeq] at hev
      exact not_isEvenPrimeDiscriminant_oddPrimeDiscriminant
        ((d.hS p hp).1.odd_of_ne_two (d.hS p hp).2) hev
  rw [Finset.prod_union hdisj]
  congr 1
  · by_cases h1 : d.D2 = 1 <;> simp [h1]
  · rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      exact primeDiscriminantCharFun_oddPrimeDiscriminant
        ((d.hS p hp).1.odd_of_ne_two (d.hS p hp).2) m
    · intro p _ q _ h
      have := congrArg Int.natAbs h
      simpa only [oddPrimeDiscriminant_natAbs] using this

/-- **Product formula for the genus character on forms** (including `D = 1`). -/
theorem binaryFormGenusChar_eq_prod_chiForm (d : PosFundData D) (a b c e : ℤ)
    (he : e % 4 = 0 ∨ e % 4 = 1)
    (hdisc : (⟨a, b, c⟩ : BinaryQuadraticForm ℤ).discrim = D * e) :
    binaryFormGenusChar d.s ⟨a, b, c⟩ = chiForm2 d.D2 a c * ∏ p ∈ d.S, chiFormP p a c := by
  classical
  set Q : BinaryQuadraticForm ℤ := ⟨a, b, c⟩
  have hQdisc : b ^ 2 - 4 * a * c = D * e := hdisc
  have hQprod : Q.discrim = (∏ P ∈ d.s, P) * e := by rw [d.hprod]; exact hdisc
  have hlocal : ∀ P ∈ d.s, ∀ x y : ℤ, IsCoprime (Q.eval x y) D →
      primeDiscriminantCharFun P (Q.eval x y) =
        if ((primeDiscriminantPrime P : ℕ) : ℤ) ∣ a then primeDiscriminantCharFun P c
        else primeDiscriminantCharFun P a := by
    intro P hP x y hcopD
    have hPD : IsPrimeDiscriminant P := d.hs P hP
    have hcopP : IsCoprime (Q.eval x y) P := by
      rw [← d.hprod] at hcopD
      exact hcopD.of_prod_right _ hP
    set eP : ℤ := (∏ P' ∈ d.s.erase P, P') * e
    have hQdiscP : Q.discrim = (∏ P' ∈ ({P} : Finset ℤ), P') * eP := by
      rw [Finset.prod_singleton, ← mul_assoc, Finset.mul_prod_erase d.s (fun x ↦ x) hP, d.hprod]
      exact hdisc
    have heP : eP % 4 = 0 ∨ eP % 4 = 1 := by
      have hrest : (∏ P' ∈ d.s.erase P, P') % 4 = 0 ∨ (∏ P' ∈ d.s.erase P, P') % 4 = 1 :=
        (isFundamentalDiscr_prod (D := id)
          (fun P' hP' ↦ d.hs P' (Finset.mem_of_mem_erase hP')) (Set.injOn_id _)
          (fun P' hP' Q' hQ' ↦
            d.heven P' (Finset.mem_of_mem_erase hP') Q' (Finset.mem_of_mem_erase hQ'))
          ).emod_four_eq_zero_or_one
      rw [Int.mul_emod]
      rcases hrest with h0 | h1 <;> rcases he with he0 | he1
      · left; rw [h0, he0]; rfl
      · left; rw [h0, he1]; rfl
      · left; rw [h1, he0]; rfl
      · right; rw [h1, he1]; rfl
    have hsing_t : ∀ P' ∈ ({P} : Finset ℤ), IsPrimeDiscriminant P' := by
      intro P' hP'; rw [Finset.mem_singleton.mp hP']; exact hPD
    have hsing_ev : ∀ P' ∈ ({P} : Finset ℤ), ∀ Q' ∈ ({P} : Finset ℤ),
        IsEvenPrimeDiscriminant P' → IsEvenPrimeDiscriminant Q' → P' = Q' := by
      intro P' hP' Q' hQ' _ _; rw [Finset.mem_singleton.mp hP', Finset.mem_singleton.mp hQ']
    have hval_xy : binaryFormGenusChar {P} Q = primeDiscriminantCharFun P (Q.eval x y) := by
      have := binaryFormGenusChar_eq_of_represents hsing_t hsing_ev heP hQdiscP
        (by simpa using hcopP)
      simpa [genusCharFun_singleton] using this
    set q : ℕ := primeDiscriminantPrime P
    have hq_pr : q.Prime := prime_primeDiscriminantPrime hPD
    have hq_dvd_P : (q : ℤ) ∣ P := primeDiscriminantPrime_dvd P
    have hcop_iff : ∀ n : ℤ, IsCoprime n P ↔ ¬ ((q : ℤ) ∣ n) := fun n ↦ by
      constructor
      · intro hcop hqn
        have hunit : IsUnit (q : ℤ) := hcop.isUnit_of_dvd' hqn hq_dvd_P
        exact (Nat.prime_iff_prime_int.mp hq_pr).not_isUnit hunit
      · intro hndvd
        rcases isPrimeDiscriminant_iff.mp hPD with hev | ⟨p, hp, hpo, hPeq⟩
        · have hq2 : q = 2 := by rcases hev with rfl | rfl | rfl <;> rfl
          rw [hq2] at hndvd
          have hcop2 : IsCoprime n 2 := (Int.prime_two.coprime_iff_not_dvd.mpr hndvd).symm
          rcases hev with rfl | rfl | rfl
          · exact (hcop2.pow_right (n := 2)).neg_right
          · exact hcop2.pow_right (n := 3)
          · exact (hcop2.pow_right (n := 3)).neg_right
        · have hqp : q = p := by
            subst hPeq
            exact ((natCast_dvd_primeDiscriminant_iff hPD hp).mp
              (dvd_oddPrimeDiscriminant_iff.mpr dvd_rfl)).symm
          rw [hqp] at hndvd
          have hcopp : IsCoprime n (p : ℤ) :=
            ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd).symm
          rw [hPeq]
          rcases Int.natAbs_eq (oddPrimeDiscriminant p) with hpos | hneg
          · rw [oddPrimeDiscriminant_natAbs] at hpos; rw [hpos]; exact hcopp
          · rw [oddPrimeDiscriminant_natAbs] at hneg; rw [hneg]; exact hcopp.neg_right
    by_cases hqa : (q : ℤ) ∣ a
    · simp only [hqa, ↓reduceIte]
      have hq_not_c : ¬ ((q : ℤ) ∣ c) := by
        intro hqc
        have hP_dvd_D : P ∣ D := by rw [← d.hprod]; exact Finset.dvd_prod_of_mem _ hP
        have hqb2 : (q : ℤ) ∣ b ^ 2 := by
          have hdvd : (q : ℤ) ∣ b ^ 2 - 4 * a * c :=
            dvd_trans hq_dvd_P (by rw [hQdisc]; exact dvd_mul_of_dvd_left hP_dvd_D e)
          have h4ac : (q : ℤ) ∣ 4 * a * c := dvd_mul_of_dvd_right hqc _
          have := dvd_add hdvd h4ac
          rwa [sub_add_cancel] at this
        have hqb : (q : ℤ) ∣ b := (Nat.prime_iff_prime_int.mp hq_pr).dvd_of_dvd_pow hqb2
        have hqeval : (q : ℤ) ∣ Q.eval x y := by
          show (q : ℤ) ∣ a * x ^ 2 + b * x * y + c * y ^ 2
          exact dvd_add (dvd_add (dvd_mul_of_dvd_left hqa _)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqb _) _)) (dvd_mul_of_dvd_left hqc _)
        exact (hcop_iff (Q.eval x y)).mp hcopP hqeval
      have hcopc : IsCoprime (Q.eval 0 1) (∏ P' ∈ ({P} : Finset ℤ), P') := by
        have hev01 : Q.eval 0 1 = c := by show a * 0 ^ 2 + b * 0 * 1 + c * 1 ^ 2 = c; ring
        rw [hev01, Finset.prod_singleton]
        exact (hcop_iff c).mpr hq_not_c
      have hval_c := binaryFormGenusChar_eq_of_represents hsing_t hsing_ev heP hQdiscP hcopc
      have hev01 : Q.eval 0 1 = c := by show a * 0 ^ 2 + b * 0 * 1 + c * 1 ^ 2 = c; ring
      rw [hev01, genusCharFun_singleton] at hval_c
      rw [← hval_xy, hval_c]
    · simp only [hqa, ↓reduceIte]
      have hcopa : IsCoprime (Q.eval 1 0) (∏ P' ∈ ({P} : Finset ℤ), P') := by
        have hev10 : Q.eval 1 0 = a := by show a * 1 ^ 2 + b * 1 * 0 + c * 0 ^ 2 = a; ring
        rw [hev10, Finset.prod_singleton]
        exact (hcop_iff a).mpr hqa
      have hval_a := binaryFormGenusChar_eq_of_represents hsing_t hsing_ev heP hQdiscP hcopa
      have hev10 : Q.eval 1 0 = a := by show a * 1 ^ 2 + b * 1 * 0 + c * 0 ^ 2 = a; ring
      rw [hev10, genusCharFun_singleton] at hval_a
      rw [← hval_xy, hval_a]
  by_cases hzero : binaryFormGenusChar d.s Q = 0
  · rw [hzero]
    have hnotcop : ¬ IsCoprime (Q.content : ℤ) D := by
      rw [← d.hprod]
      exact (binaryFormGenusChar_eq_zero_iff d.hs Q).mp hzero
    have hgcd_ne : Nat.gcd Q.content D.natAbs ≠ 1 := by
      intro h1
      apply hnotcop
      have hnat : IsCoprime (Q.content : ℤ) (D.natAbs : ℤ) := Nat.isCoprime_iff_coprime.mpr h1
      rcases Int.natAbs_eq D with hpos | hneg
      · rwa [hpos]
      · rw [hneg]; exact hnat.neg_right
    obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hgcd_ne
    have hq_cont : q ∣ Q.content := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hq_D : q ∣ D.natAbs := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
    have hq_a : (q : ℤ) ∣ a :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hq_cont) (BinaryQuadraticForm.content_dvd_a Q)
    have hq_c : (q : ℤ) ∣ c :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hq_cont) (BinaryQuadraticForm.content_dvd_c Q)
    rw [show D.natAbs = d.t from rfl, d.t_eq] at hq_D
    rcases hq_pr.dvd_mul.mp hq_D with hq_t2 | hq_tOdd
    · have hD2_ne1 : d.D2 ≠ 1 := by
        intro h1; unfold t2 at hq_t2; rw [h1] at hq_t2
        exact hq_pr.ne_one (Nat.dvd_one.mp hq_t2)
      have hq2 : q = 2 := by
        unfold t2 at hq_t2
        rcases d.hD2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hD2_ne1
        · rw [h] at hq_t2
          exact (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp
            (hq_pr.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hq_t2))
        · rw [h] at hq_t2
          exact (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp
            (hq_pr.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from hq_t2))
        · rw [h] at hq_t2
          exact (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp
            (hq_pr.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from hq_t2))
      rw [hq2] at hq_a hq_c
      have h2a : (2 : ℤ) ∣ a := by simpa using hq_a
      have h2c : (2 : ℤ) ∣ c := by simpa using hq_c
      have hchi0 : chiForm2 d.D2 a c = 0 := by
        unfold chiForm2
        simp only [hD2_ne1, h2a, ↓reduceIte]
        rcases d.hD2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hD2_ne1
        · rw [h, primeDiscriminantCharFun_neg_four, ← ZMod.intCast_mod c 4, Nat.cast_ofNat]
          obtain ⟨k, rfl⟩ := h2c
          have : (2 * k) % 4 = 0 ∨ (2 * k) % 4 = 2 := by omega
          rcases this with h0 | h0 <;> rw [h0] <;> decide
        · rw [h, primeDiscriminantCharFun_eight, ← ZMod.intCast_mod c 8, Nat.cast_ofNat]
          obtain ⟨k, rfl⟩ := h2c
          have : (2 * k) % 8 = 0 ∨ (2 * k) % 8 = 2 ∨ (2 * k) % 8 = 4 ∨ (2 * k) % 8 = 6 := by omega
          rcases this with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
        · rw [h, primeDiscriminantCharFun_neg_eight, ← ZMod.intCast_mod c 8, Nat.cast_ofNat]
          obtain ⟨k, rfl⟩ := h2c
          have : (2 * k) % 8 = 0 ∨ (2 * k) % 8 = 2 ∨ (2 * k) % 8 = 4 ∨ (2 * k) % 8 = 6 := by omega
          rcases this with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
      rw [hchi0, zero_mul]
    · obtain ⟨p, hpS, hqp⟩ := (Prime.dvd_finsetProd_iff hq_pr.prime _).mp hq_tOdd
      have hq_eq_p : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr (d.hS p hpS).1).mp hqp
      rw [hq_eq_p] at hq_a hq_c
      have hchi0 : chiFormP p a c = 0 := by
        unfold chiFormP
        simp only [hq_a, ↓reduceIte]
        have hdiv : p ∣ c.natAbs := Int.natCast_dvd.mp hq_c
        have hnotcop_c : ¬ Nat.Coprime c.natAbs p :=
          fun hc ↦ (d.hS p hpS).1.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hdiv dvd_rfl)
        exact jacobiSym.eq_zero_iff.mpr
          ⟨(d.hS p hpS).1.ne_zero, by simpa [Int.gcd] using hnotcop_c⟩
      rw [Finset.prod_eq_zero hpS hchi0, mul_zero]
  · obtain ⟨x, y, hcop⟩ : ∃ x y : ℤ, IsCoprime (Q.eval x y) (∏ P ∈ d.s, P) := by
      by_contra h
      exact hzero ((binaryFormGenusChar_eq_zero_iff_not_exists d.s Q).mpr h)
    have hcopD : IsCoprime (Q.eval x y) D := by rwa [← d.hprod]
    rw [binaryFormGenusChar_eq_of_represents d.hs d.heven he hQprod hcop, d.genusCharFun_eq_prod]
    congr 1
    · by_cases h1 : d.D2 = 1
      · simp [h1, chiForm2]
      · simp only [h1, ↓reduceIte]
        have hmem : d.D2 ∈ d.s := by rw [d.hs_eq]; simp [h1]
        have hq2 : primeDiscriminantPrime d.D2 = 2 := by
          rcases d.hD2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h h1
          · rw [h]; rfl
          · rw [h]; rfl
          · rw [h]; rfl
        have hloc := hlocal d.D2 hmem x y hcopD
        rw [hq2, Nat.cast_ofNat] at hloc
        rw [hloc, chiForm2, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hmem : oddPrimeDiscriminant p ∈ d.s := by
        rw [d.hs_eq]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
      have hpo : Odd p := (d.hS p hp).1.odd_of_ne_two (d.hS p hp).2
      have hqp : primeDiscriminantPrime (oddPrimeDiscriminant p) = p :=
        ((natCast_dvd_primeDiscriminant_iff
          (isPrimeDiscriminant_oddPrimeDiscriminant (d.hS p hp).1 hpo) (d.hS p hp).1).mp
          (dvd_oddPrimeDiscriminant_iff.mpr dvd_rfl)).symm
      have hloc := hlocal (oddPrimeDiscriminant p) hmem x y hcopD
      rw [hqp, primeDiscriminantCharFun_oddPrimeDiscriminant hpo,
        primeDiscriminantCharFun_oddPrimeDiscriminant hpo,
        primeDiscriminantCharFun_oddPrimeDiscriminant hpo] at hloc
      exact hloc

/-! ### The positive twist datum `toTwistDatumPos` and CRT factorization of `what` -/

/-- The genus-character weight `W_μ(a, b, c)` for any positive fundamental discriminant `D > 0`:
`χ_D([a, b, c])` when `μ ∈ {0, 1}` and `b² − 4ac − Dμ ≡ 0 (mod 4D)`, else `0`. -/
noncomputable def wOfData (d : PosFundData D) (μ a b c : ℤ) : ℤ :=
  if (μ = 0 ∨ μ = 1) ∧ ((4 * d.t : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c - (d.t : ℤ) * μ then
    binaryFormGenusChar d.s ⟨a, b, c⟩
  else 0

theorem wOfData_eq_prod (hDpos : 0 < D) (d : PosFundData D)
    {μ : ℤ} (hμ : μ = 0 ∨ μ = 1) (a b c : ℤ) :
    d.wOfData μ a b c =
      if ((4 * d.t : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c - (d.t : ℤ) * μ then
        chiForm2 d.D2 a c * ∏ p ∈ d.S, chiFormP p a c
      else 0 := by
  unfold wOfData
  simp only [hμ, true_and]
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have hD_eq_t : D = (d.t : ℤ) := (int_natAbs_eq_of_pos hDpos).symm
    have hdisc : (⟨a, b, c⟩ : BinaryQuadraticForm ℤ).discrim = D * (μ + 4 * k) := by
      show b ^ 2 - 4 * a * c = D * (μ + 4 * k)
      rw [hD_eq_t]
      push_cast at hk
      linear_combination hk
    have he : (μ + 4 * k) % 4 = 0 ∨ (μ + 4 * k) % 4 = 1 := by
      rcases hμ with rfl | rfl <;> omega
    exact d.binaryFormGenusChar_eq_prod_chiForm a b c (μ + 4 * k) he hdisc
  · rfl

/-- The `TwistDatumPos` attached to `d : PosFundData D` (`D > 0`). -/
noncomputable def toTwistDatumPos (hDpos : 0 < D) (d : PosFundData D) : TwistDatumPos where
  t := d.t
  t_pos := d.t_pos
  W := d.wOfData
  abs_le μ a b c := by
    unfold wOfData
    split_ifs
    · rcases binaryFormGenusChar_eq_one_or_eq_neg_one_or_eq_zero d.s ⟨a, b, c⟩ with
        h | h | h <;> simp [h]
    · simp
  add_c μ a b c m := by
    by_cases hμ : μ = 0 ∨ μ = 1
    · rw [d.wOfData_eq_prod hDpos hμ, d.wOfData_eq_prod hDpos hμ]
      have hdiv : (((4 * d.t : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * (c + d.t * m) - d.t * μ) ↔
          (((4 * d.t : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c - d.t * μ) := by
        have hshift : b ^ 2 - 4 * a * (c + d.t * m) - d.t * μ =
            (b ^ 2 - 4 * a * c - d.t * μ) - ((4 * d.t : ℕ) : ℤ) * (a * m) := by
          push_cast; ring
        rw [hshift]
        exact dvd_sub_mul_iff _ _ _
      have hc2 : chiForm2 d.D2 a (c + d.t * m) = chiForm2 d.D2 a c := by
        refine NegFundData.chiForm2_congr_c ?_
        have hdvd : (d.D2.natAbs : ℤ) ∣ (d.t : ℤ) := by
          rw [d.t_eq, Nat.cast_mul]; exact dvd_mul_right _ _
        have hz : ((d.t : ℤ) : ZMod d.D2.natAbs) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        simp only [Int.cast_add, Int.cast_mul, hz, zero_mul, add_zero]
      have hcP : ∀ p ∈ d.S, chiFormP p a (c + d.t * m) = chiFormP p a c := fun p hp ↦ by
        refine NegFundData.chiFormP_congr_c ?_
        have hdvd : (p : ℤ) ∣ (d.t : ℤ) := by
          rw [d.t_eq, Nat.cast_mul]
          exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hp)) _
        have hz : ((d.t : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        simp only [Int.cast_add, Int.cast_mul, hz, zero_mul, add_zero]
      simp only [hdiv, hc2]
      split_ifs
      · congr 1; exact Finset.prod_congr rfl hcP
      · rfl
    · unfold wOfData; simp [hμ]
  add_b μ a b c m := by
    by_cases hμ : μ = 0 ∨ μ = 1
    · rw [d.wOfData_eq_prod hDpos hμ, d.wOfData_eq_prod hDpos hμ]
      have hdiv : (((4 * d.t : ℕ) : ℤ) ∣ (b + 2 * d.t * m) ^ 2 - 4 * a * c - d.t * μ) ↔
          (((4 * d.t : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c - d.t * μ) := by
        have hshift : (b + 2 * d.t * m) ^ 2 - 4 * a * c - d.t * μ =
            (b ^ 2 - 4 * a * c - d.t * μ) + ((4 * d.t : ℕ) : ℤ) * (b * m + d.t * m ^ 2) := by
          push_cast; ring
        rw [hshift]
        exact dvd_add_mul_iff _ _ _
      simp only [hdiv]
    · unfold wOfData; simp [hμ]
  supp μ a b c h := by
    unfold wOfData at h
    by_cases hc : (μ = 0 ∨ μ = 1) ∧ ((4 * d.t : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c - (d.t : ℤ) * μ
    · obtain ⟨k, hk⟩ := hc.2
      refine ⟨k, ?_⟩
      push_cast at hk
      linear_combination hk
    · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' hc) h

theorem dvd_four_t_iff (d : PosFundData D) (μ a b c : ℤ) :
    (((4 * d.t : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c - (d.t : ℤ) * μ) ↔
      (((4 * d.t2 : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c - (d.t2 : ℤ) * d.v2 * μ) ∧
      ∀ p ∈ d.S, (p : ℤ) ∣ b ^ 2 - 4 * a * c := by
  have h4t : ((4 * d.t : ℕ) : ℤ) = ((4 * d.t2 : ℕ) : ℤ) * (d.tOdd : ℤ) := by
    rw [d.t_eq]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have hcop : IsCoprime ((4 * d.t2 : ℕ) : ℤ) (d.tOdd : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr d.coprime_four_t2_tOdd
  have hdiff2 : ((4 * d.t2 : ℕ) : ℤ) ∣ (d.t : ℤ) * μ - (d.t2 : ℤ) * d.v2 * μ := by
    have h4 : (4 : ℤ) ∣ (d.tOdd : ℤ) - d.v2 := by
      have hv := d.v2_mod_four
      omega
    obtain ⟨q, hq⟩ := h4
    refine ⟨q * μ, ?_⟩
    rw [d.t_eq]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    linear_combination (d.t2 : ℤ) * μ * hq
  have hiff2 : (((4 * d.t2 : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c - (d.t : ℤ) * μ) ↔
      (((4 * d.t2 : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c - (d.t2 : ℤ) * d.v2 * μ) := by
    have heq : b ^ 2 - 4 * a * c - (d.t : ℤ) * μ =
        (b ^ 2 - 4 * a * c - (d.t2 : ℤ) * d.v2 * μ) - ((d.t : ℤ) * μ - (d.t2 : ℤ) * d.v2 * μ) := by
      ring
    rw [heq]
    exact ⟨fun h ↦ by have := dvd_add h hdiff2; rwa [sub_add_cancel] at this,
      fun h ↦ dvd_sub h hdiff2⟩
  have hiffOdd : ((d.tOdd : ℤ) ∣ b ^ 2 - 4 * a * c - (d.t : ℤ) * μ) ↔
      ∀ p ∈ d.S, (p : ℤ) ∣ b ^ 2 - 4 * a * c := by
    have ht_dvd : (d.tOdd : ℤ) ∣ (d.t : ℤ) * μ := by
      rw [d.t_eq, Nat.cast_mul]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hsub : ((d.tOdd : ℤ) ∣ b ^ 2 - 4 * a * c - (d.t : ℤ) * μ) ↔
        ((d.tOdd : ℤ) ∣ b ^ 2 - 4 * a * c) :=
      ⟨fun h ↦ by have := dvd_add h ht_dvd; rwa [sub_add_cancel] at this,
        fun h ↦ dvd_sub h ht_dvd⟩
    rw [hsub]
    constructor
    · intro h p hp
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hp)) h
    · intro h
      have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, (p : ℤ) ∣ b ^ 2 - 4 * a * c) →
          ((∏ p ∈ T, p : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c := by
        intro T hTp hTd
        induction T using Finset.induction_on with
        | empty => simp
        | insert p s hp ih =>
          rw [Finset.prod_insert hp, Nat.cast_mul]
          have hcopN : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
            (Nat.coprime_primes (hTp p (Finset.mem_insert_self _ _))
              (hTp q (Finset.mem_insert_of_mem hq))).mpr fun h ↦ hp (h ▸ hq)
          exact (Nat.isCoprime_iff_coprime.mpr hcopN).mul_dvd
            (hTd p (Finset.mem_insert_self _ _))
            (ih (fun q hq ↦ hTp q (Finset.mem_insert_of_mem hq))
              (fun q hq ↦ hTd q (Finset.mem_insert_of_mem hq)))
      exact haux d.S (fun p hp ↦ (d.hS p hp).1) h
  rw [h4t]
  constructor
  · intro h
    exact ⟨hiff2.mp (dvd_trans (dvd_mul_right _ _) h),
      hiffOdd.mp (dvd_trans (dvd_mul_left _ _) h)⟩
  · rintro ⟨h2, hodd⟩
    exact hcop.mul_dvd (hiff2.mpr h2) (hiffOdd.mpr hodd)

/-- **CRT factorization of `Ŵ_μ(a, b, d)`** into `what2Pos` and odd-prime factors `whatP`. -/
theorem what_eq_prod (hDpos : 0 < D) (d : PosFundData D)
    {μ : ℤ} (hμ : μ = 0 ∨ μ = 1) (a b d' : ℤ) :
    (d.toTwistDatumPos hDpos).what μ a b d' =
      what2Pos d.D2 d.v2 μ a b d' * ∏ p ∈ d.S, NegFundData.whatP' p (d.uP p) a b d' := by
  classical
  let g2 : ℕ → ℂ := fun c ↦
    if ((4 * d.t2 : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * (c : ℤ) - (d.t2 : ℤ) * d.v2 * μ then
      (chiForm2 d.D2 a c : ℂ) * eRat d.t2 (d.v2 * (c : ℤ) * d')
    else 0
  let fP : ℕ → ℕ → ℂ := fun p c ↦
    if (p : ℤ) ∣ b ^ 2 - 4 * a * (c : ℤ) then
      (chiFormP p a c : ℂ) * eRat p (d.uP p * (c : ℤ) * d')
    else 0
  have hg2 : ∀ c₁ c₂ : ℕ, (c₁ : ZMod d.t2) = (c₂ : ZMod d.t2) → g2 c₁ = g2 c₂ := by
    intro c₁ c₂ hc
    have hcZ : ((c₁ : ℤ) : ZMod d.t2) = ((c₂ : ℤ) : ZMod d.t2) := by simpa using hc
    have hd : (d.t2 : ℤ) ∣ (c₁ : ℤ) - (c₂ : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (c₂ : ℤ) (c₁ : ℤ) d.t2).mp hcZ.symm
    obtain ⟨q, hq⟩ := hd
    have hdiv : (((4 * d.t2 : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * (c₁ : ℤ) - (d.t2 : ℤ) * d.v2 * μ) ↔
        (((4 * d.t2 : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * (c₂ : ℤ) - (d.t2 : ℤ) * d.v2 * μ) := by
      have heq : b ^ 2 - 4 * a * (c₁ : ℤ) - (d.t2 : ℤ) * d.v2 * μ =
          (b ^ 2 - 4 * a * (c₂ : ℤ) - (d.t2 : ℤ) * d.v2 * μ) - ((4 * d.t2 : ℕ) : ℤ) * (a * q) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]; linear_combination -4 * a * hq
      rw [heq]
      exact dvd_sub_mul_iff _ _ _
    have hchi : chiForm2 d.D2 a c₁ = chiForm2 d.D2 a c₂ := NegFundData.chiForm2_congr_c hcZ
    have he : eRat d.t2 (d.v2 * (c₁ : ℤ) * d') = eRat d.t2 (d.v2 * (c₂ : ℤ) * d') := by
      refine eRat_congr d.t2_pos.ne' ?_; simp [hc]
    simp only [g2, hdiv, hchi, he]
  have hfP : ∀ p ∈ d.S, ∀ c₁ c₂ : ℕ, (c₁ : ZMod p) = (c₂ : ZMod p) → fP p c₁ = fP p c₂ := by
    intro p hp c₁ c₂ hc
    have hcZ : ((c₁ : ℤ) : ZMod p) = ((c₂ : ℤ) : ZMod p) := by simpa using hc
    have hd : (p : ℤ) ∣ (c₁ : ℤ) - (c₂ : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (c₂ : ℤ) (c₁ : ℤ) p).mp hcZ.symm
    obtain ⟨q, hq⟩ := hd
    have hdiv : ((p : ℤ) ∣ b ^ 2 - 4 * a * (c₁ : ℤ)) ↔ ((p : ℤ) ∣ b ^ 2 - 4 * a * (c₂ : ℤ)) := by
      have heq : b ^ 2 - 4 * a * (c₁ : ℤ) =
          (b ^ 2 - 4 * a * (c₂ : ℤ)) - (p : ℤ) * (4 * a * q) := by linear_combination -4 * a * hq
      rw [heq]
      exact dvd_sub_mul_iff _ _ _
    have hchi : chiFormP p a c₁ = chiFormP p a c₂ := NegFundData.chiFormP_congr_c hcZ
    have he : eRat p (d.uP p * (c₁ : ℤ) * d') = eRat p (d.uP p * (c₂ : ℤ) * d') := by
      refine eRat_congr (d.hS p hp).1.ne_zero ?_; simp [hc]
    simp only [fP, hdiv, hchi, he]
  have hsum_eq : (d.toTwistDatumPos hDpos).what μ a b d' =
      ∑ c : Fin (d.t2 * d.tOdd), g2 c.val * ∏ p ∈ d.S, fP p c.val := by
    unfold TwistDatumPos.what
    refine Fintype.sum_equiv (finCongr d.t_eq) _ _ fun r ↦ ?_
    have hrval : ((finCongr d.t_eq r).val : ℕ) = (r : ℕ) := rfl
    rw [hrval]
    show ((d.wOfData μ a b (r : ℕ) : ℤ) : ℂ) * cexp (2 * π * I * ((r : ℕ) : ℤ) * d' / d.t) =
      g2 r.val * ∏ p ∈ d.S, fP p r.val
    rw [d.wOfData_eq_prod hDpos hμ]
    have hS' : ∀ p ∈ d.S, p.Prime ∧ ¬ p ∣ d.t2 := fun p hp ↦ ⟨(d.hS p hp).1, d.not_dvd_t2 hp⟩
    have hu' : ∀ p ∈ d.S, (d.uP p : ZMod p) * ((d.t2 * d.tOdd / p : ℕ) : ZMod p) = 1 :=
      fun p hp ↦ by rw [← d.t_eq]; exact d.uP_mul_t_div hp
    have heRat : cexp (2 * π * I * ((r : ℕ) : ℤ) * d' / d.t) =
        eRat d.t2 (d.v2 * ((r : ℕ) : ℤ) * d') *
          ∏ p ∈ d.S, eRat p (d.uP p * ((r : ℕ) : ℤ) * d') := by
      have h1 : cexp (2 * π * I * ((r : ℕ) : ℤ) * d' / d.t) =
          eRat (d.t2 * d.tOdd) (((r : ℕ) : ℤ) * d') := by
        unfold eRat; rw [← d.t_eq]; congr 1; push_cast; ring
      rw [h1, eRat_mul_prod_primes d.t2_pos.ne' d.S hS' d.v2_mul_tOdd hu' (((r : ℕ) : ℤ) * d')]
      simp only [mul_assoc]
    by_cases hcond : ((4 * d.t : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * (r : ℕ) - (d.t : ℤ) * μ
    · obtain ⟨h2, hodd⟩ := (d.dvd_four_t_iff μ a b r).mp hcond
      simp only [hcond, ↓reduceIte, Int.cast_mul, Int.cast_prod, heRat, g2, h2]
      have hprod_eq : ∏ p ∈ d.S, fP p r.val =
          ∏ p ∈ d.S, ((chiFormP p a r : ℂ) * eRat p (d.uP p * (r : ℤ) * d')) :=
        Finset.prod_congr rfl fun p hp ↦ by simp only [fP, hodd p hp, ↓reduceIte]
      rw [hprod_eq, Finset.prod_mul_distrib]
      ring
    · simp only [hcond, ↓reduceIte, Int.cast_zero, zero_mul]
      have hnot : ¬ ((((4 * d.t2 : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * (r : ℕ) - (d.t2 : ℤ) * d.v2 * μ) ∧
          ∀ p ∈ d.S, (p : ℤ) ∣ b ^ 2 - 4 * a * (r : ℕ)) :=
        fun h ↦ hcond ((d.dvd_four_t_iff μ a b r).mpr h)
      by_cases h2 : ((4 * d.t2 : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * (r : ℕ) - (d.t2 : ℤ) * d.v2 * μ
      · push Not at hnot
        obtain ⟨p, hpS, hnp⟩ := hnot h2
        have hp0 : fP p r.val = 0 := by simp only [fP, hnp, ↓reduceIte]
        rw [Finset.prod_eq_zero hpS hp0, mul_zero]
      · simp only [g2, h2, ↓reduceIte, zero_mul]
  rw [hsum_eq, sum_fin_mul_prod d.t2_pos.ne' d.S
    (fun p hp ↦ ⟨(d.hS p hp).1, d.not_dvd_t2 hp⟩) g2 hg2 fP hfP]
  congr 1
  · rw [sum_fin_eq_sum_zmod]; rfl
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have : NeZero p := ⟨(d.hS p hp).1.ne_zero⟩
    rw [NegFundData.whatP'_eq, sum_fin_eq_sum_zmod]
    rfl

/-! ### Four-case root-number cancellation (`= +1`) and uniform `SIdentityPos` -/

/-- **Four-case root-number cancellation for positive `D > 0`**:
`evenSign D₂ (−v₂) · sign(D₂) · (t₂ / t_odd) · oddConjSign t_odd = +1`. -/
theorem sign_cancel_pos {D2 v2 : ℤ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hD2 : (D2 = 1 ∧ (∏ q ∈ S, q) % 4 = 1) ∨
      (D2 = -4 ∧ (∏ q ∈ S, q) % 4 = 3) ∨
      (D2 = 8 ∧ (∏ q ∈ S, q) % 4 = 1) ∨
      (D2 = -8 ∧ (∏ q ∈ S, q) % 4 = 3))
    (hv : (v2 : ZMod (4 * D2.natAbs)) * ((∏ q ∈ S, q : ℕ) : ZMod (4 * D2.natAbs)) = 1) :
    evenSign D2 (-v2) * (D2.sign : ℂ) * (jacobiSym (D2.natAbs : ℤ) (∏ q ∈ S, q) : ℂ) *
      oddConjSign (∏ q ∈ S, q) = 1 := by
  set m : ℕ := ∏ q ∈ S, q
  have hm_odd : Odd m :=
    Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun q hq ↦
      (hS q hq).1.odd_of_ne_two (hS q hq).2
  have hjac2_sq : (jacobiSym 2 m : ℂ) ^ 2 = 1 := by
    have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      obtain ⟨k, hk⟩ := hm_odd; omega
    exact_mod_cast jacobiSym.sq_one (show ((2 : ℤ)).gcd m = 1 from hcop.gcd_eq_one)
  rcases hD2 with ⟨rfl, hm1⟩ | ⟨rfl, hm3⟩ | ⟨rfl, hm1⟩ | ⟨rfl, hm3⟩
  · simp [evenSign, oddConjSign, hm1]
  · have hjac4 : (jacobiSym ((-4 : ℤ).natAbs : ℤ) m : ℂ) = 1 := by
      rw [show ((-4 : ℤ).natAbs : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left, Int.cast_mul, ← sq]
      exact hjac2_sq
    simp only [evenSign, show (-4 : ℤ) ≠ 1 by norm_num, ↓reduceIte, hjac4, oddConjSign,
      show m % 4 ≠ 1 by omega, show (-4 : ℤ).sign = -1 by decide, Int.cast_neg, Int.cast_one]
    linear_combination -I_sq
  · have hv8 : (v2 : ZMod 8) * (m : ZMod 8) = 1 := by
      have h := congrArg (ZMod.castHom (show 8 ∣ 4 * (8 : ℤ).natAbs from ⟨4, rfl⟩) (ZMod 8)) hv
      simpa only [map_mul, map_one, map_intCast, map_natCast] using h
    have hχ8_prod : (ZMod.χ₈ (v2 : ZMod 8) : ℂ) * (ZMod.χ₈ (m : ZMod 8) : ℂ) = 1 := by
      have h1 : ZMod.χ₈ (v2 : ZMod 8) * ZMod.χ₈ (m : ZMod 8) = 1 := by
        rw [← map_mul, hv8, map_one]
      exact_mod_cast h1
    have hχ8_neg : ZMod.χ₈ ((-v2 : ℤ) : ZMod 8) = ZMod.χ₈ (v2 : ZMod 8) := by
      rw [show ((-v2 : ℤ) : ZMod 8) = (-1 : ZMod 8) * (v2 : ZMod 8) by push_cast; ring, map_mul]
      have h1 : ZMod.χ₈ (-1 : ZMod 8) = 1 := by decide
      rw [h1, one_mul]
    have hjac8 : (jacobiSym ((8 : ℤ).natAbs : ℤ) m : ℂ) = (ZMod.χ₈ (m : ZMod 8) : ℂ) := by
      rw [show ((8 : ℤ).natAbs : ℤ) = 2 * (2 * 2) by norm_num, jacobiSym.mul_left,
        jacobiSym.mul_left, Int.cast_mul, Int.cast_mul, ← mul_assoc, ← sq, hjac2_sq, one_mul,
        jacobiSym.at_two hm_odd]
    simp only [evenSign, show (8 : ℤ) ≠ 1 by norm_num, show (8 : ℤ) ≠ -4 by norm_num, ↓reduceIte,
      primeDiscriminantCharFun_eight, hχ8_neg, hjac8, oddConjSign, hm1,
      show (8 : ℤ).sign = 1 by decide, Int.cast_one]
    linear_combination hχ8_prod
  · have hv8 : (v2 : ZMod 8) * (m : ZMod 8) = 1 := by
      have h := congrArg (ZMod.castHom (show 8 ∣ 4 * (-8 : ℤ).natAbs from ⟨4, rfl⟩) (ZMod 8)) hv
      simpa only [map_mul, map_one, map_intCast, map_natCast] using h
    have hχ8'_prod : (ZMod.χ₈' (v2 : ZMod 8) : ℂ) * (ZMod.χ₈' (m : ZMod 8) : ℂ) = 1 := by
      have h1 : ZMod.χ₈' (v2 : ZMod 8) * ZMod.χ₈' (m : ZMod 8) = 1 := by
        rw [← map_mul, hv8, map_one]
      exact_mod_cast h1
    have hχ8'_neg : ZMod.χ₈' (-(v2 : ZMod 8)) = -ZMod.χ₈' (v2 : ZMod 8) := by
      rw [show -(v2 : ZMod 8) = (-1 : ZMod 8) * (v2 : ZMod 8) by ring, map_mul]
      have h1 : ZMod.χ₈' (-1 : ZMod 8) = -1 := by decide
      rw [h1, neg_one_mul]
    have hχ8'_eq : ZMod.χ₈ (m : ZMod 8) = -ZMod.χ₈' (m : ZMod 8) := by
      have h := ZMod.χ₈'_int_eq_χ₄_mul_χ₈ (m : ℤ)
      simp only [Int.cast_natCast] at h
      rw [h, ZMod.χ₄_nat_three_mod_four hm3]
      ring
    have hjac8 : (jacobiSym ((-8 : ℤ).natAbs : ℤ) m : ℂ) = -(ZMod.χ₈' (m : ZMod 8) : ℂ) := by
      rw [show ((-8 : ℤ).natAbs : ℤ) = 2 * (2 * 2) by norm_num, jacobiSym.mul_left,
        jacobiSym.mul_left, Int.cast_mul, Int.cast_mul, ← mul_assoc, ← sq, hjac2_sq, one_mul,
        jacobiSym.at_two hm_odd, hχ8'_eq, Int.cast_neg]
    simp only [evenSign, show (-8 : ℤ) ≠ 1 by norm_num, show (-8 : ℤ) ≠ -4 by norm_num,
      show (-8 : ℤ) ≠ 8 by norm_num, ↓reduceIte, primeDiscriminantCharFun_neg_eight, Int.cast_neg,
      hχ8'_neg, hjac8, oddConjSign, show m % 4 ≠ 1 by omega, show (-8 : ℤ).sign = -1 by decide,
      Int.cast_one]
    linear_combination (-I_sq) + (-I ^ 2) * hχ8'_prod

/-- **Uniform positive finite intertwining identity `TwistDatumPos.SIdentityPos`** for every
fundamental `D > 0` (including `D = 1`). -/
theorem sIdentityPos_toTwistDatumPos (hDpos : 0 < D) (d : PosFundData D) :
    (d.toTwistDatumPos hDpos).SIdentityPos := by
  classical
  set T := d.toTwistDatumPos hDpos
  intro μ hμ a d' ρ
  have h2t_eq : 2 * T.t = (2 * d.t2) * d.tOdd := by show 2 * d.t = _; rw [d.t_eq]; ring
  have h2t2_ne : 2 * d.t2 ≠ 0 := by have := d.t2_pos; omega
  have : NeZero (2 * d.t2) := ⟨h2t2_ne⟩
  have hS2 : ∀ p ∈ d.S, p.Prime ∧ ¬ p ∣ 2 * d.t2 := fun p hp ↦ ⟨(d.hS p hp).1, d.not_dvd_two_t2 hp⟩
  let u' : ℕ → ℤ := fun p ↦ if hp : p ∈ d.S then (((2 : ZMod p)⁻¹.val : ℕ) : ℤ) * d.uP p else 1
  have hu' : ∀ p ∈ d.S, (u' p : ZMod p) * (((2 * d.t2) * d.tOdd / p : ℕ) : ZMod p) = 1 := by
    intro p hp
    have : Fact p.Prime := ⟨(d.hS p hp).1⟩
    have h20 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      exact (d.hS p hp).2 ((Nat.prime_dvd_prime_iff_eq (d.hS p hp).1 Nat.prime_two).mp hd)
    have hdiv : (2 * d.t2) * d.tOdd / p = 2 * (d.t / p) := by
      rw [show (2 * d.t2) * d.tOdd = 2 * d.t by rw [d.t_eq]; ring,
        Nat.mul_div_assoc 2 (d.t_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) d.t2)]
    simp only [u', hp, ↓reduceDIte, hdiv, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      Nat.cast_mul, Nat.cast_ofNat]
    have h1 := d.uP_mul_t_div hp
    calc (2 : ZMod p)⁻¹ * (d.uP p : ZMod p) * (2 * ((d.t / p : ℕ) : ZMod p))
        = ((2 : ZMod p)⁻¹ * 2) * ((d.uP p : ZMod p) * ((d.t / p : ℕ) : ZMod p)) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ h20, h1]
      _ = 1 := one_mul 1
  let g2 : ℕ → ℂ := fun ν ↦
    eRat (2 * d.t2) (d.v2 * (ρ.val : ℤ) * (ν : ℤ)) *
      (what2Pos d.D2 d.v2 0 a ν d' + (1 - 2 * (μ : ℂ)) * what2Pos d.D2 d.v2 1 a ν d')
  let fP : ℕ → ℕ → ℂ := fun p ν ↦
    eRat p (u' p * (ρ.val : ℤ) * (ν : ℤ)) * NegFundData.whatP' p (d.uP p) a ν d'
  have hg2 : ∀ ν₁ ν₂ : ℕ, (ν₁ : ZMod (2 * d.t2)) = (ν₂ : ZMod (2 * d.t2)) → g2 ν₁ = g2 ν₂ := by
    intro ν₁ ν₂ hν
    have hνZ : ((ν₁ : ℤ) : ZMod (2 * d.t2)) = ((ν₂ : ℤ) : ZMod (2 * d.t2)) := by simpa using hν
    have he : eRat (2 * d.t2) (d.v2 * (ρ.val : ℤ) * (ν₁ : ℤ)) =
        eRat (2 * d.t2) (d.v2 * (ρ.val : ℤ) * (ν₂ : ℤ)) := by
      refine eRat_congr h2t2_ne ?_; simp [hν]
    simp only [g2, he, what2Pos_congr_b hνZ]
  have hfP : ∀ p ∈ d.S, ∀ ν₁ ν₂ : ℕ, (ν₁ : ZMod p) = (ν₂ : ZMod p) → fP p ν₁ = fP p ν₂ := by
    intro p hp ν₁ ν₂ hν
    have : NeZero p := ⟨(d.hS p hp).1.ne_zero⟩
    have hνZ : ((ν₁ : ℤ) : ZMod p) = ((ν₂ : ℤ) : ZMod p) := by simpa using hν
    have he : eRat p (u' p * (ρ.val : ℤ) * (ν₁ : ℤ)) =
        eRat p (u' p * (ρ.val : ℤ) * (ν₂ : ℤ)) := by
      refine eRat_congr (d.hS p hp).1.ne_zero ?_; simp [hν]
    simp only [fP, NegFundData.whatP'_eq, he, NegFundData.whatP_congr_b hνZ]
  have hsum_eq :
      ∑ ν : ZMod (2 * T.t),
          phase4N T.t (2 * (ρ.val : ℤ) * (ν.val : ℤ)) *
            (T.what 0 a ν.val d' + (1 - 2 * (μ : ℂ)) * T.what 1 a ν.val d') =
      ∑ ν : Fin ((2 * d.t2) * d.tOdd), g2 ν.val * ∏ p ∈ d.S, fP p ν.val := by
    have : NeZero (2 * T.t) := ⟨mul_ne_zero two_ne_zero d.t_pos.ne'⟩
    rw [← sum_fin_eq_sum_zmod (fun ν ↦
      phase4N T.t (2 * (ρ.val : ℤ) * (ν : ℤ)) *
        (T.what 0 a ν d' + (1 - 2 * (μ : ℂ)) * T.what 1 a ν d'))]
    refine Fintype.sum_equiv (finCongr h2t_eq) _ _ fun ν ↦ ?_
    have hνval : ((finCongr h2t_eq ν).val : ℕ) = (ν : ℕ) := rfl
    rw [hνval]
    have hphase : phase4N T.t (2 * (ρ.val : ℤ) * (ν.val : ℤ)) =
        eRat ((2 * d.t2) * d.tOdd) ((ρ.val : ℤ) * (ν.val : ℤ)) := by
      unfold phase4N eRat
      congr 1
      rw [← h2t_eq]
      push_cast
      ring
    have hw0 := d.what_eq_prod hDpos (Or.inl rfl) a ν.val d'
    have hw1 := d.what_eq_prod hDpos (Or.inr rfl) a ν.val d'
    have he :=
      eRat_mul_prod_primes h2t2_ne d.S hS2 d.v2_mul_tOdd_two hu' ((ρ.val : ℤ) * (ν.val : ℤ))
    rw [hphase, he, hw0, hw1]
    simp only [g2, fP, Finset.prod_mul_distrib, mul_assoc]
    ring
  rw [hsum_eq, sum_fin_mul_prod h2t2_ne d.S hS2 g2 hg2 fP hfP]
  have h2sum : ∑ ν2 : Fin (2 * d.t2), g2 ν2.val =
      (evenSign d.D2 (-d.v2) * (d.D2.sign : ℂ)) * (2 * (Real.sqrt d.t2 : ℂ)) *
        what2Pos d.D2 d.v2 μ (-d') ρ.val a := by
    rw [sum_fin_eq_sum_zmod]
    exact what2_fourier_pos d.hD2_v2_cases hμ a d' ρ.val
  have hPsum : ∀ p ∈ d.S, ∑ y : Fin p, fP p y.val =
      (jacobiSym (d.uP p) p : ℂ) * (oddConjSign p * (Real.sqrt p : ℂ)) *
        NegFundData.whatP' p (d.uP p) (-d') ρ.val a := by
    intro p hp
    have : Fact p.Prime := ⟨(d.hS p hp).1⟩
    have h20 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      exact (d.hS p hp).2 ((Nat.prime_dvd_prime_iff_eq (d.hS p hp).1 Nat.prime_two).mp hd)
    rw [sum_fin_eq_sum_zmod, NegFundData.whatP'_eq]
    have hreidx : ∑ y : ZMod p, fP p y.val =
        ∑ k : ZMod p,
          eRat p (d.uP p * (ρ.val : ℤ) * (k.val : ℤ)) * whatP p (d.uP p) a (2 * k.val) d' := by
      rw [← Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h20)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Equiv.mulLeft₀_apply, fP, NegFundData.whatP'_eq]
      have hep : eRat p (u' p * (ρ.val : ℤ) * ((2 * k).val : ℤ)) =
          eRat p (d.uP p * (ρ.val : ℤ) * (k.val : ℤ)) := by
        refine eRat_congr (d.hS p hp).1.ne_zero ?_
        simp only [u', hp, ↓reduceDIte, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        calc (2 : ZMod p)⁻¹ * (d.uP p : ZMod p) * (ρ.val : ZMod p) * (2 * k)
            = ((2 : ZMod p)⁻¹ * 2) * ((d.uP p : ZMod p) * (ρ.val : ZMod p) * k) := by ring
          _ = (d.uP p : ZMod p) * (ρ.val : ZMod p) * k := by rw [inv_mul_cancel₀ h20, one_mul]
      have hwp : whatP p (d.uP p) a ((2 * k).val : ℤ) d' =
          whatP p (d.uP p) a (2 * (k.val : ℤ)) d' := NegFundData.whatP_congr_b (by simp)
      rw [hep, hwp]
    rw [hreidx]
    exact whatP_fourier p (d.hS p hp).2 (d.not_dvd_uP hp) a d' ρ.val
  rw [h2sum, Finset.prod_congr rfl hPsum, Finset.prod_mul_distrib]
  have hu_jac : ∀ p ∈ d.S,
      jacobiSym (d.uP p) p = jacobiSym (d.t2 : ℤ) p * jacobiSym ((d.tOdd / p : ℕ) : ℤ) p := by
    intro p hp
    have hmul : d.t / p = d.t2 * (d.tOdd / p) := by
      rw [d.t_eq, Nat.mul_div_assoc d.t2 (Finset.dvd_prod_of_mem _ hp)]
    have hprod1 : jacobiSym (d.uP p) p * jacobiSym ((d.t / p : ℕ) : ℤ) p = 1 := by
      rw [← jacobiSym.mul_left]
      have hcon : (d.uP p * ((d.t / p : ℕ) : ℤ)) % (p : ℤ) = (1 : ℤ) % (p : ℤ) := by
        have hd : (p : ℤ) ∣ d.uP p * ((d.t / p : ℕ) : ℤ) - 1 := by
          have : ((d.uP p * ((d.t / p : ℕ) : ℤ) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
            simp only [Int.cast_mul, Int.cast_natCast, Int.cast_one]; exact d.uP_mul_t_div hp
          exact (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ p).mp this.symm
        obtain ⟨k, hk⟩ := hd
        have : d.uP p * ((d.t / p : ℕ) : ℤ) = 1 + (p : ℤ) * k := by linarith
        rw [this, Int.add_mul_emod_self_left]
      rw [jacobiSym.mod_left' hcon, jacobiSym.one_left]
    have hgcd1 : (((d.t / p : ℕ) : ℤ)).gcd p = 1 := (d.coprime_t_div_p hp).symm.gcd_eq_one
    have hsq : jacobiSym ((d.t / p : ℕ) : ℤ) p ^ 2 = 1 := jacobiSym.sq_one hgcd1
    calc jacobiSym (d.uP p) p
        = jacobiSym (d.uP p) p * jacobiSym ((d.t / p : ℕ) : ℤ) p ^ 2 := by rw [hsq, mul_one]
      _ = (jacobiSym (d.uP p) p * jacobiSym ((d.t / p : ℕ) : ℤ) p) *
          jacobiSym ((d.t / p : ℕ) : ℤ) p := by ring
      _ = jacobiSym ((d.t / p : ℕ) : ℤ) p := by rw [hprod1, one_mul]
      _ = jacobiSym (d.t2 : ℤ) p * jacobiSym ((d.tOdd / p : ℕ) : ℤ) p := by
          rw [hmul, Nat.cast_mul, jacobiSym.mul_left]
  have hodd_prod :
      ∏ p ∈ d.S, (jacobiSym (d.uP p) p : ℂ) * (oddConjSign p * (Real.sqrt p : ℂ)) =
        (jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) * (oddConjSign d.tOdd * (Real.sqrt d.tOdd : ℂ)) := by
    have hrew : ∀ p ∈ d.S,
        (jacobiSym (d.uP p) p : ℂ) * (oddConjSign p * (Real.sqrt p : ℂ)) =
          (jacobiSym (d.t2 : ℤ) p : ℂ) *
            ((jacobiSym ((d.tOdd / p : ℕ) : ℤ) p : ℂ) * (oddConjSign p * (Real.sqrt p : ℂ))) :=
      fun p hp ↦ by rw [hu_jac p hp, Int.cast_mul]; ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, prod_odd_gauss_reciprocity d.S d.hS]
    congr 1
    rw [← Int.cast_prod]
    congr 1
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        ∏ p ∈ T, jacobiSym (d.t2 : ℤ) p = jacobiSym (d.t2 : ℤ) (∏ p ∈ T, p) := by
      intro T hTp
      induction T using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        have : NeZero p := ⟨(hTp p (Finset.mem_insert_self _ _)).ne_zero⟩
        have : NeZero (∏ x ∈ s, x) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq ↦
          (hTp q (Finset.mem_insert_of_mem hq)).ne_zero⟩
        rw [Finset.prod_insert hp, Finset.prod_insert hp, jacobiSym.mul_right,
          ih (fun q hq ↦ hTp q (Finset.mem_insert_of_mem hq))]
    exact haux d.S (fun p hp ↦ (d.hS p hp).1)
  rw [hodd_prod, d.what_eq_prod hDpos hμ (-d') ρ.val a]
  have hsign := sign_cancel_pos d.hS d.hD2_cases d.v2_mul_tOdd_four
  have hkap : T.kap = (Real.sqrt d.t2 : ℂ) * (Real.sqrt d.tOdd : ℂ) := by
    unfold TwistDatumPos.kap
    show (Real.sqrt d.t : ℂ) = _
    rw [d.t_eq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg d.t2), ofReal_mul]
  rw [hkap]
  set W2 := what2Pos d.D2 d.v2 μ (-d') ρ.val a
  set WP := ∏ p ∈ d.S, NegFundData.whatP' p (d.uP p) (-d') ρ.val a
  linear_combination (-2 * (Real.sqrt d.t2 : ℂ) * (Real.sqrt d.tOdd : ℂ) * W2 * WP) * hsign

/-- **Uniform `KDatumPos` attached to `d : PosFundData D`** (`D > 0`, including `D = 1`). -/
noncomputable def toKDatumPos (hDpos : 0 < D) (d : PosFundData D) : KDatumPos where
  toTwistDatumPos := d.toTwistDatumPos hDpos
  neg μ a b c := by
    show d.wOfData μ (-a) (-b) (-c) = d.wOfData μ a b c
    unfold wOfData
    have hdisc_neg : (-b) ^ 2 - 4 * (-a) * (-c) = b ^ 2 - 4 * a * c := by ring
    rw [hdisc_neg]
    split_ifs with hc
    · obtain ⟨hμ, hdvd⟩ := hc
      obtain ⟨k, hk⟩ := hdvd
      have hD_eq_t : D = (d.t : ℤ) := (int_natAbs_eq_of_pos hDpos).symm
      have hQdisc : (⟨a, b, c⟩ : BinaryQuadraticForm ℤ).discrim = (∏ P ∈ d.s, P) * (μ + 4 * k) := by
        show b ^ 2 - 4 * a * c = (∏ P ∈ d.s, P) * (μ + 4 * k)
        rw [d.hprod, hD_eq_t]; push_cast at hk; linear_combination hk
      have he : (μ + 4 * k) % 4 = 0 ∨ (μ + 4 * k) % 4 = 1 := by
        rcases hμ with rfl | rfl <;> omega
      have hneg := binaryFormGenusChar_neg d.hs d.heven he hQdisc
      rw [d.hprod, Int.sign_eq_one_of_pos hDpos, one_mul] at hneg
      exact hneg
    · rfl
  formT μ _ a b c := by
    show d.wOfData μ a (2 * a + b) (a + b + c) = d.wOfData μ a b c
    unfold wOfData
    have hdisc : (2 * a + b) ^ 2 - 4 * a * (a + b + c) = b ^ 2 - 4 * a * c := by ring
    rw [hdisc]
    split_ifs
    · let γ : SL(2, ℤ) := ⟨!![1, -1; 0, 1], by decide⟩
      have hγ : γ • (⟨a, b, c⟩ : BinaryQuadraticForm ℤ) = ⟨a, 2 * a + b, a + b + c⟩ := by
        ext
        · rw [BinaryQuadraticForm.smul_a]; simp [γ]
        · rw [BinaryQuadraticForm.smul_b]; simp [γ]; ring
        · rw [BinaryQuadraticForm.smul_c]; simp [γ]
      rw [← hγ, binaryFormGenusChar_smul]
    · rfl
  formS μ _ a b c := by
    show d.wOfData μ c (-b) a = d.wOfData μ a b c
    unfold wOfData
    have hdisc : (-b) ^ 2 - 4 * c * a = b ^ 2 - 4 * a * c := by ring
    rw [hdisc]
    split_ifs
    · let γ : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by decide⟩
      have hγ : γ • (⟨a, b, c⟩ : BinaryQuadraticForm ℤ) = ⟨c, -b, a⟩ := by
        ext
        · rw [BinaryQuadraticForm.smul_a]; simp [γ]
        · rw [BinaryQuadraticForm.smul_b]; simp [γ]
        · rw [BinaryQuadraticForm.smul_c]; simp [γ]
      rw [← hγ, binaryFormGenusChar_smul]
    · rfl
  sId := d.sIdentityPos_toTwistDatumPos hDpos

end PosFundData

/-! ## Public `kdDPos` for EVERY fundamental discriminant `D > 0` (including `D = 1`) -/

/-- **Uniform positive Kohnen–Zagier datum `kdDPos`** for EVERY positive fundamental discriminant
`D > 0` (including `D = 1`). -/
noncomputable def kdDPos (D : ℤ) (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) : KDatumPos :=
  (posFundData hD hDpos).toKDatumPos hDpos

theorem kdDPos_t (D : ℤ) (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    (kdDPos D hD hDpos).t = D.natAbs := rfl

theorem kdDPos_one_t : (kdDPos 1 Int.isFundamentalDiscr_one zero_lt_one).t = 1 := rfl

/-- Explicit weight of `kdDPos 1`: `1` when `μ ∈ {0, 1}` and `4 ∣ b² − 4ac − μ`, else `0`. -/
theorem kdDPos_one_W (μ a b c : ℤ) :
    (kdDPos 1 Int.isFundamentalDiscr_one zero_lt_one).W μ a b c =
      if (μ = 0 ∨ μ = 1) ∧ 4 ∣ b ^ 2 - 4 * a * c - μ then 1 else 0 := by
  set d := posFundData Int.isFundamentalDiscr_one zero_lt_one
  have hs_empty : d.s = ∅ :=
    finset_primeDiscriminant_eq_of_prod_eq d.hs (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (by simpa using d.hprod)
  change d.wOfData μ a b c = _
  unfold PosFundData.wOfData
  have ht1 : d.t = 1 := rfl
  simp only [ht1, hs_empty, binaryFormGenusChar_empty, mul_one, Nat.cast_ofNat, Nat.cast_one,
    one_mul]

/-! ## Exact `a = 0` evaluation (`what_zero_pos`) and Gauss sum (`gaussSum_chiD_pos = +√D`) -/

/-- Product formula for `fundamentalDiscriminantChar` along `PosFundData D` (including `D = 1`). -/
theorem fundamentalDiscriminantChar_eq_prod_posFundData {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (d : PosFundData D) (n : ℤ) :
    fundamentalDiscriminantChar D hD n =
      (if d.D2 = 1 then 1 else primeDiscriminantCharFun d.D2 n) *
        ∏ p ∈ d.S, jacobiSym n p := by
  classical
  rw [fundamentalDiscriminantChar_apply_int hD d.hs d.hprod n, genusCharFun_def, d.hs_eq]
  have hdisj : Disjoint (if d.D2 = 1 then ∅ else {d.D2}) (d.S.image oddPrimeDiscriminant) := by
    by_cases h1 : d.D2 = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨p, hp, hpeq⟩
      have hev : IsEvenPrimeDiscriminant d.D2 := by
        rcases d.hD2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h1
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rw [← hpeq] at hev
      exact not_isEvenPrimeDiscriminant_oddPrimeDiscriminant
        ((d.hS p hp).1.odd_of_ne_two (d.hS p hp).2) hev
  rw [Finset.prod_union hdisj]
  congr 1
  · by_cases h1 : d.D2 = 1 <;> simp [h1]
  · rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      exact primeDiscriminantCharFun_oddPrimeDiscriminant
        ((d.hS p hp).1.odd_of_ne_two (d.hS p hp).2) n
    · intro p _ q _ h
      have := congrArg Int.natAbs h
      simpa only [oddPrimeDiscriminant_natAbs] using this

/-- **2-adic `a = 0` evaluation for positive `D > 0`**, deduced via `v₂ ↦ −v₂` from
`GaussAllD.what2_zero`. -/
theorem what2_zero_pos {D2 v2 μ b n : ℤ}
    (hD2v : (D2 = 1 ∧ v2 % 4 = 1) ∨ (D2 = -4 ∧ v2 % 4 = 3) ∨
      (D2 = 8 ∧ v2 % 4 = 1) ∨ (D2 = -8 ∧ v2 % 4 = 3))
    [NeZero D2.natAbs] :
    what2Pos D2 v2 μ 0 b n =
      if ((4 * D2.natAbs : ℕ) : ℤ) ∣ b ^ 2 - (D2.natAbs : ℤ) * v2 * μ then
        ((if D2 = 1 then (1 : ℤ) else primeDiscriminantCharFun D2 n) : ℂ) *
          conj (evenSign D2 (-v2) * (D2.sign : ℂ)) * (Real.sqrt D2.natAbs : ℂ)
      else 0 := by
  have hD2_neg : (D2 = 1 ∧ (-v2) % 4 = 3) ∨ (D2 = -4 ∧ (-v2) % 4 = 1) ∨
      (D2 = 8 ∧ (-v2) % 4 = 3) ∨ (D2 = -8 ∧ (-v2) % 4 = 1) := by
    rcases hD2v with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
  rw [what2Pos_eq_what2_neg, what2_zero hD2_neg]
  have hdiv : b ^ 2 + (D2.natAbs : ℤ) * (-v2) * μ = b ^ 2 - (D2.natAbs : ℤ) * v2 * μ := by ring
  rw [hdiv]
  have hchi : ((if D2 = 1 then (1 : ℤ) else primeDiscriminantCharFun D2 (-n)) : ℂ) =
      ((if D2 = 1 then (1 : ℤ) else primeDiscriminantCharFun D2 n) : ℂ) * (D2.sign : ℂ) := by
    rcases hD2v with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simp
    · simp only [show (-4 : ℤ) ≠ 1 by norm_num, ↓reduceIte,
        primeDiscriminantCharFun_neg_eq_sign (Or.inl rfl), Int.cast_mul]; ring
    · simp only [show (8 : ℤ) ≠ 1 by norm_num, ↓reduceIte,
        primeDiscriminantCharFun_neg_eq_sign (Or.inr (Or.inl rfl)), Int.cast_mul]; ring
    · simp only [show (-8 : ℤ) ≠ 1 by norm_num, ↓reduceIte,
        primeDiscriminantCharFun_neg_eq_sign (Or.inr (Or.inr rfl)), Int.cast_mul]; ring
  by_cases hdvd : ((4 * D2.natAbs : ℕ) : ℤ) ∣ b ^ 2 - (D2.natAbs : ℤ) * v2 * μ
  · simp only [hdvd, ↓reduceIte]
    rw [hchi, map_mul, map_intCast]
    ring
  · simp only [hdvd, ↓reduceIte]

private theorem prod_odd_quadGaussP_eq_pos {D : ℤ} (d : PosFundData D) :
    ∏ p ∈ d.S, (jacobiSym (d.uP p) p : ℂ) *
        (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0) =
      (jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) * conj (oddConjSign d.tOdd) *
        (Real.sqrt d.tOdd : ℂ) := by
  classical
  have hterm : ∀ p ∈ d.S,
      (jacobiSym (d.uP p) p : ℂ) * (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0) =
        (jacobiSym (d.t2 : ℤ) p : ℂ) *
          ((jacobiSym ((d.tOdd / p : ℕ) : ℤ) p : ℂ) *
            (conj (oddConjSign p) * (Real.sqrt p : ℂ))) := by
    intro p hp
    have hp_pr : p.Prime := (d.hS p hp).1
    have hp0 : p ≠ 0 := hp_pr.ne_zero
    have : Fact p.Prime := ⟨hp_pr⟩
    have : NeZero p := ⟨hp0⟩
    have hp_ne2 : p ≠ 2 := (d.hS p hp).2
    have hdite : (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0) = quadGaussP p := by
      split_ifs; rfl
    rw [hdite]
    have hq : quadGaussP p = conj (oddConjSign p) * (Real.sqrt p : ℂ) := by
      rw [quadGaussP_eq p hp_ne2, oddConjSign]
      by_cases h1 : p % 4 = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          map_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          map_neg, conj_I, neg_neg]
    have hjac : jacobiSym (d.uP p) p =
        jacobiSym (d.t2 : ℤ) p * jacobiSym ((d.tOdd / p : ℕ) : ℤ) p := by
      have hcop : Nat.Coprime (d.t / p) p := (d.coprime_t_div_p hp).symm
      have hsq : jacobiSym ((d.t / p : ℕ) : ℤ) p * jacobiSym ((d.t / p : ℕ) : ℤ) p = 1 := by
        rw [← sq]; exact jacobiSym.sq_one hcop.gcd_eq_one
      have hmul : jacobiSym (d.uP p) p * jacobiSym ((d.t / p : ℕ) : ℤ) p = 1 := by
        rw [← jacobiSym.mul_left]
        have h1 : jacobiSym (d.uP p * ((d.t / p : ℕ) : ℤ)) p = jacobiSym 1 p := by
          refine jacobiSym_eq_of_zmod_eq ?_
          simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using d.uP_mul_t_div hp
        rw [h1, jacobiSym.one_left]
      have hu_eq : jacobiSym (d.uP p) p = jacobiSym ((d.t / p : ℕ) : ℤ) p := by
        calc jacobiSym (d.uP p) p
            = jacobiSym (d.uP p) p * (jacobiSym ((d.t / p : ℕ) : ℤ) p *
                jacobiSym ((d.t / p : ℕ) : ℤ) p) := by rw [hsq, mul_one]
          _ = (jacobiSym (d.uP p) p * jacobiSym ((d.t / p : ℕ) : ℤ) p) *
                jacobiSym ((d.t / p : ℕ) : ℤ) p := by ring
          _ = jacobiSym ((d.t / p : ℕ) : ℤ) p := by rw [hmul, one_mul]
      rw [hu_eq, d.t_eq, Nat.mul_div_assoc d.t2 (Finset.dvd_prod_of_mem _ hp), Nat.cast_mul,
        jacobiSym.mul_left]
    rw [hq, hjac, Int.cast_mul]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  have hjac2 : ∏ p ∈ d.S, (jacobiSym (d.t2 : ℤ) p : ℂ) = (jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) := by
    rw [← Int.cast_prod]
    congr 1
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        ∏ p ∈ T, jacobiSym (d.t2 : ℤ) p = jacobiSym (d.t2 : ℤ) (∏ p ∈ T, p) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        have : NeZero p := ⟨(hT p (Finset.mem_insert_self p s)).ne_zero⟩
        have : NeZero (∏ q ∈ s, q) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq ↦
          (hT q (Finset.mem_insert_of_mem hq)).ne_zero⟩
        rw [Finset.prod_insert hp, Finset.prod_insert hp, jacobiSym.mul_right,
          ih (fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))]
    exact haux d.S (fun p hp ↦ (d.hS p hp).1)
  have hrec := congrArg conj (prod_odd_gauss_reciprocity d.S d.hS)
  simp only [map_prod, map_mul, map_intCast, Complex.conj_ofReal] at hrec
  rw [hjac2, mul_assoc]
  exact congrArg ((jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) * ·) hrec

/-- **Global `a = 0` evaluation of `Ŵ_μ(0, b, n)` for EVERY positive fundamental discriminant
`D > 0` (including `D = 1`)**:
`(kdDPos D hD hDpos).what μ 0 b n = [4D ∣ b² − Dμ] · χ_D(n) · (+√D)`. -/
theorem what_zero_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {μ : ℤ} (hμ : μ = 0 ∨ μ = 1) (b n : ℤ) :
    (kdDPos D hD hDpos).what μ 0 b n =
      if 4 * D ∣ b ^ 2 - D * μ then
        (fundamentalDiscriminantChar D hD n : ℂ) * (Real.sqrt (D : ℝ) : ℂ)
      else 0 := by
  classical
  set d := posFundData hD hDpos
  have hDt : (d.t : ℤ) = D := int_natAbs_eq_of_pos hDpos
  have h4Dt : ((4 * d.t : ℕ) : ℤ) = 4 * D := by rw [Nat.cast_mul, Nat.cast_ofNat, hDt]
  change (d.toTwistDatumPos hDpos).what μ 0 b n = _
  rw [d.what_eq_prod hDpos hμ, what2_zero_pos d.hD2_v2_cases]
  have hp_eval : ∀ p ∈ d.S,
      NegFundData.whatP' p (d.uP p) 0 b n =
        if (p : ℤ) ∣ b then
          (jacobiSym n p : ℂ) *
            ((jacobiSym (d.uP p) p : ℂ) * (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0))
        else 0 := by
    intro p hp
    have hp_pr : p.Prime := (d.hS p hp).1
    have hp0 : p ≠ 0 := hp_pr.ne_zero
    have : Fact p.Prime := ⟨hp_pr⟩
    have : NeZero p := ⟨hp0⟩
    rw [NegFundData.whatP'_eq, whatP_of_dvd_a p (d.hS p hp).2 (dvd_zero _)]
    split_ifs
    · simp only [jacobiSym.mul_left, Int.cast_mul]; ring
    · rfl
  rw [Finset.prod_congr rfl hp_eval]
  have hdvd_iff : (4 * D ∣ b ^ 2 - D * μ) ↔
      (((4 * d.t2 : ℕ) : ℤ) ∣ b ^ 2 - (d.t2 : ℤ) * d.v2 * μ) ∧
      ∀ p ∈ d.S, (p : ℤ) ∣ b := by
    have h0 := d.dvd_four_t_iff μ 0 b 0
    simp only [mul_zero, sub_zero, h4Dt, hDt] at h0
    refine h0.trans (and_congr Iff.rfl (forall₂_congr fun p hp ↦ ?_))
    exact ⟨fun h ↦ (Int.prime_iff_natAbs_prime.mpr (by simpa using (d.hS p hp).1)).dvd_of_dvd_pow h,
      fun h ↦ dvd_pow h two_ne_zero⟩
  by_cases hcond : 4 * D ∣ b ^ 2 - D * μ
  · obtain ⟨h2, hpS⟩ := hdvd_iff.mp hcond
    simp only [hcond, h2, ↓reduceIte]
    have hprod_eq : ∏ p ∈ d.S, (if (p : ℤ) ∣ b then
          (jacobiSym n p : ℂ) *
            ((jacobiSym (d.uP p) p : ℂ) * (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0))
        else 0) =
        (∏ p ∈ d.S, (jacobiSym n p : ℂ)) *
          ∏ p ∈ d.S, (jacobiSym (d.uP p) p : ℂ) *
            (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p hp ↦ by simp [hpS p hp]
    rw [hprod_eq, prod_odd_quadGaussP_eq_pos d]
    have hsign := congrArg conj (PosFundData.sign_cancel_pos d.hS d.hD2_cases d.v2_mul_tOdd_four)
    simp only [map_mul, map_intCast, map_one] at hsign
    have hsign' : conj (evenSign d.D2 (-d.v2) * (d.D2.sign : ℂ)) *
        (jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) * conj (oddConjSign d.tOdd) = 1 := by
      simpa only [map_mul, map_intCast] using hsign
    have hsqrt : (Real.sqrt d.t2 : ℂ) * (Real.sqrt d.tOdd : ℂ) = (Real.sqrt (D : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← d.t_eq]
      show (Real.sqrt (D.natAbs : ℝ) : ℂ) = _
      rw [real_natAbs_eq_of_pos hDpos]
    have hchi : (fundamentalDiscriminantChar D hD n : ℂ) =
        ((if d.D2 = 1 then (1 : ℤ) else primeDiscriminantCharFun d.D2 n) : ℂ) *
          ∏ p ∈ d.S, (jacobiSym n p : ℂ) := by
      rw [fundamentalDiscriminantChar_eq_prod_posFundData hD d n, Int.cast_mul, Int.cast_prod]
      by_cases h1 : d.D2 = 1 <;> simp [h1]
    rw [hchi]
    calc ((if d.D2 = 1 then (1 : ℤ) else primeDiscriminantCharFun d.D2 n) : ℂ) *
            conj (evenSign d.D2 (-d.v2) * (d.D2.sign : ℂ)) * (Real.sqrt d.t2 : ℂ) *
            ((∏ p ∈ d.S, (jacobiSym n p : ℂ)) *
              ((jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) * conj (oddConjSign d.tOdd) *
                (Real.sqrt d.tOdd : ℂ)))
        = (((if d.D2 = 1 then (1 : ℤ) else primeDiscriminantCharFun d.D2 n) : ℂ) *
            ∏ p ∈ d.S, (jacobiSym n p : ℂ)) *
            (((Real.sqrt d.t2 : ℂ) * (Real.sqrt d.tOdd : ℂ)) *
              (conj (evenSign d.D2 (-d.v2) * (d.D2.sign : ℂ)) *
                (jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) * conj (oddConjSign d.tOdd))) := by ring
      _ = _ := by rw [hsqrt, hsign', mul_one]
  · simp only [hcond, ↓reduceIte]
    have hnot := hdvd_iff.not.mp hcond
    rw [not_and_or] at hnot
    rcases hnot with h2 | hp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul]
    · push Not at hp
      obtain ⟨p, hpS, hpb⟩ := hp
      rw [Finset.prod_eq_zero hpS (by simp [hpb]), mul_zero]

/-- **Exact quadratic Gauss sum for EVERY positive fundamental discriminant `D > 0`
(including `D = 1`)**: `∑_{a mod D} χ_D(a) e(a / D) = +√D`. -/
theorem gaussSum_chiD_pos {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) :
    ∑ a : ZMod D.natAbs, (chiD hD a : ℂ) * (ZMod.stdAddChar : AddChar (ZMod D.natAbs) ℂ) a =
      (Real.sqrt (D : ℝ) : ℂ) := by
  set d := posFundData hD hDpos
  have h0 := what_zero_pos hD hDpos (Or.inl rfl) 0 1
  simp only [sq, mul_zero, sub_zero, dvd_zero, ↓reduceIte, Int.cast_one, map_one, one_mul] at h0
  rw [← h0]
  change ∑ a : ZMod D.natAbs, chiD hD a * ZMod.stdAddChar a =
    ∑ r : Fin D.natAbs, ((d.wOfData 0 0 0 (r : ℕ) : ℤ) : ℂ) *
      cexp (2 * ↑π * I * ((r : ℕ) : ℂ) * (1 : ℤ) / (D.natAbs : ℂ))
  refine Finset.sum_bij (fun (a : ZMod D.natAbs) _ ↦ (⟨a.val, ZMod.val_lt a⟩ : Fin D.natAbs))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ _ a₂ _ h ↦ by
      have hv : a₁.val = a₂.val := congrArg Fin.val h
      rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, hv])
    (fun r _ ↦ ⟨(r.val : ZMod D.natAbs), Finset.mem_univ _, Fin.ext (by
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt])⟩)
    (fun a _ ↦ ?_)
  have ha_eq : a = ((a.val : ℕ) : ZMod D.natAbs) := (ZMod.natCast_zmod_val a).symm
  have hchar : chiD hD a = ((d.wOfData 0 0 0 a.val : ℤ) : ℂ) := by
    conv_lhs => rw [ha_eq]
    have hw : d.wOfData 0 0 0 a.val = binaryFormGenusChar d.s ⟨0, 0, a.val⟩ := by
      unfold PosFundData.wOfData; simp
    rw [hw]
    have hbg : binaryFormGenusChar d.s ⟨0, 0, a.val⟩ =
        fundamentalDiscriminantChar D hD (a.val : ℤ) := by
      rw [d.binaryFormGenusChar_eq_prod_chiForm 0 0 a.val 0 (Or.inl rfl)
        (by show (0 : ℤ) ^ 2 - 4 * 0 * a.val = D * 0; ring),
        fundamentalDiscriminantChar_eq_prod_posFundData hD d (a.val : ℤ)]
      simp only [chiForm2, chiFormP, dvd_zero, ↓reduceIte]
    rw [hbg]
    simp only [chiD, fundamentalDiscriminantCharCast_apply, Int.cast_natCast]
  have hexp : (ZMod.stdAddChar : AddChar (ZMod D.natAbs) ℂ) a =
      cexp (2 * ↑π * I * ((a.val : ℕ) : ℂ) * (1 : ℤ) / (D.natAbs : ℂ)) := by
    conv_lhs => rw [ha_eq, ← Int.cast_natCast (R := ZMod D.natAbs) a.val]
    rw [ZMod.stdAddChar_coe (N := D.natAbs) (a.val : ℤ)]
    congr 1
    push_cast
    ring
  rw [hchar, hexp]

/-- `_root_.gaussSum` form of `gaussSum_chiD_pos`. -/
theorem gaussSum_chiD_pos_eq {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) :
    _root_.gaussSum (chiD hD) (ZMod.stdAddChar : AddChar (ZMod D.natAbs) ℂ) =
      (Real.sqrt (D : ℝ) : ℂ) :=
  gaussSum_chiD_pos hD hDpos

/-- Specialization of `what_zero_pos` at `D = 1`: `[4 ∣ b² − μ]`. -/
theorem what_zero_pos_one {μ : ℤ} (hμ : μ = 0 ∨ μ = 1) (b n : ℤ) :
    (kdDPos 1 Int.isFundamentalDiscr_one zero_lt_one).what μ 0 b n =
      if 4 ∣ b ^ 2 - μ then 1 else 0 := by
  rw [what_zero_pos Int.isFundamentalDiscr_one zero_lt_one hμ b n,
    fundamentalDiscriminantChar_eq_prod_posFundData Int.isFundamentalDiscr_one posFundData_one n]
  simp [posFundData_one]

/-- Specialization of `gaussSum_chiD_pos` at `D = 1`: the trivial Gauss sum equals `1 = √1`. -/
theorem gaussSum_chiD_one :
    ∑ a : ZMod (1 : ℤ).natAbs, (chiD Int.isFundamentalDiscr_one a : ℂ) *
        (ZMod.stdAddChar : AddChar (ZMod (1 : ℤ).natAbs) ℂ) a = 1 := by
  simpa using gaussSum_chiD_pos Int.isFundamentalDiscr_one zero_lt_one

/-! ## `a = 0, n = 0` vanishing for `D > 1` -/

/-- For fundamental `D > 1`, `Ŵ_μ(0, b, 0) = 0` (`χ_D` is nontrivial). -/
theorem kdDPos_what_zero_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hD1 : 1 < D)
    (μ b : ℤ) : (kdDPos D hD (by omega)).what μ 0 b 0 = 0 := by
  by_cases hμ : μ = 0 ∨ μ = 1
  · rw [what_zero_pos hD (by omega) hμ b 0]
    have h0 : fundamentalDiscriminantChar D hD (0 : ZMod D.natAbs) = 0 := by
      have hnotu : ¬ IsUnit (0 : ZMod D.natAbs) := by
        have : Nontrivial (ZMod D.natAbs) := by
          rw [ZMod.nontrivial_iff]
          omega
        exact not_isUnit_zero
      exact MulChar.map_nonunit _ hnotu
    simp [h0]
  · unfold TwistDatumPos.what
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    change (((posFundData hD (by omega)).wOfData μ 0 b (r : ℕ) : ℤ) : ℂ) * _ = 0
    unfold PosFundData.wOfData
    simp [hμ]

theorem kdDPos_zero_sum {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hD1 : 1 < D) (μ b : ℤ) :
    ∑ c : Fin (kdDPos D hD (by omega)).t, (kdDPos D hD (by omega)).W μ 0 b ((c : ℕ) : ℤ) = 0 := by
  suffices hC : ((∑ c : Fin (kdDPos D hD (by omega)).t,
      (kdDPos D hD (by omega)).W μ 0 b ((c : ℕ) : ℤ) : ℤ) : ℂ) = 0 by
    exact_mod_cast hC
  have hwhat : ((∑ c : Fin (kdDPos D hD (by omega)).t,
      (kdDPos D hD (by omega)).W μ 0 b ((c : ℕ) : ℤ) : ℤ) : ℂ) =
      (kdDPos D hD (by omega)).what μ 0 b 0 := by
    unfold TwistDatumPos.what
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [mul_zero, zero_div, Complex.exp_zero, mul_one]
  rw [hwhat, kdDPos_what_zero_zero hD hD1]

theorem kdDPos_twTermDPos_zero_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hD1 : 1 < D)
    (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) :
    (kdDPos D hD (by omega)).twTermDPos μ τ z s (0, 0) = 0 := by
  unfold TwistDatumPos.twTermDPos
  simp only [Int.cast_zero, zero_div, kdDPos_what_zero_zero hD hD1, zero_mul,
    Finset.sum_const_zero, mul_zero]

/-! ## Component index `muDPos` and split triangular form weight -/

/-- Component index `μ_D = D % 2` (`0` when `4 ∣ D`, `1` when `D ≡ 1 (mod 4)`). -/
def muDPos (D : ℕ) : ℤ := ((D % 2 : ℕ) : ℤ)

theorem muDPos_cases (D : ℕ) : muDPos D = 0 ∨ muDPos D = 1 := by
  unfold muDPos
  rcases Nat.mod_two_eq_zero_or_one D with h | h <;> simp [h]

theorem muDPos_eq_muD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    muDPos D.natAbs = muD D := by
  have h4 := hD.emod_four_eq_zero_or_one
  have hDt : (D.natAbs : ℤ) = D := int_natAbs_eq_of_pos hDpos
  unfold muDPos muD
  rcases h4 with h0 | h1
  · simp only [h0, ↓reduceIte]; omega
  · simp only [show D % 4 ≠ 0 by omega, ↓reduceIte]; omega

/-- For every fundamental `D > 0` (including `D = 1`), `4 D ∣ D² − D · muDPos |D|`. -/
theorem dvd_four_D_sq_sub_muDPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    4 * D ∣ D ^ 2 - D * muDPos D.natAbs := by
  have h4 := hD.emod_four_eq_zero_or_one
  have hDt : (D.natAbs : ℤ) = D := int_natAbs_eq_of_pos hDpos
  unfold muDPos
  rcases h4 with h0 | h1
  · have hm : D.natAbs % 2 = 0 := by omega
    rw [hm, Nat.cast_zero, mul_zero, sub_zero]
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
    exact ⟨k, by rw [hk]; ring⟩
  · have hm : D.natAbs % 2 = 1 := by omega
    rw [hm, Nat.cast_one, mul_one]
    have h4' : (4 : ℤ) ∣ D - 1 := by omega
    obtain ⟨k, hk⟩ := h4'
    exact ⟨k, by nlinarith⟩

/-- **Weight on split triangular forms `⟨0, D, c⟩`** (for `AdjointPosAllD`, including `D = 1`):
`(kdDPos D hD hDpos).W (muDPos |D|) 0 D c = χ_D(c)`. -/
theorem kdDPos_W_splitTriangularForm {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (c : ℤ) :
    (kdDPos D hD hDpos).W (muDPos D.natAbs) 0 D c = fundamentalDiscriminantChar D hD c := by
  set d := posFundData hD hDpos
  change d.wOfData (muDPos D.natAbs) 0 D c = _
  unfold PosFundData.wOfData
  have hDt : (d.t : ℤ) = D := int_natAbs_eq_of_pos hDpos
  have h4Dt : ((4 * d.t : ℕ) : ℤ) = 4 * D := by rw [Nat.cast_mul, Nat.cast_ofNat, hDt]
  have hcond : (muDPos D.natAbs = 0 ∨ muDPos D.natAbs = 1) ∧
      ((4 * d.t : ℕ) : ℤ) ∣ D ^ 2 - 4 * 0 * c - (d.t : ℤ) * muDPos D.natAbs := by
    refine ⟨muDPos_cases D.natAbs, ?_⟩
    rw [h4Dt, hDt, mul_zero, zero_mul, sub_zero]
    exact dvd_four_D_sq_sub_muDPos hD hDpos
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  have hdisc : (⟨0, D, c⟩ : BinaryQuadraticForm ℤ).discrim = D * D := by
    show D ^ 2 - 4 * 0 * c = D * D
    ring
  rw [d.binaryFormGenusChar_eq_prod_chiForm 0 D c D hD.emod_four_eq_zero_or_one hdisc,
    fundamentalDiscriminantChar_eq_prod_posFundData hD d c]
  simp only [chiForm2, chiFormP, dvd_zero, ↓reduceIte]

end TauTrack.ShimuraKohnen.TwistPosAllD
