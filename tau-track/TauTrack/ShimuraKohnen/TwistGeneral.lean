module

public import TauTrack.ShimuraKohnen.TwistPoisson
public import TauTrack.Siegel.PlusSpaceLevelImage

/-!
# Round 15, phase B: the twisted generating theta of a twist datum and its `S`-law

The `D = −4` construction of `TwistPoisson` (round 4) for any `t = |D|`.

**The datum.** `TwistDatum`: integer weights `W_μ(a, b, c)` (`μ ∈ {0, 1}`), `|W| ≤ 1`,
`t`-periodic in `c`, `2t`-periodic in `b`, supported on the forms with `Δ = −t(μ + 4m)`. The
twisted generating theta (`twThetaD`) is the Siegel theta of round 3 at `τ/t` weighted by `W_μ`:
`T_μ(τ, z; s) = Σ_Q W_μ(Q) exp(s Q(z,1)/y²) e(uΔ/4t) exp(−πv(Δ + 2Q_z²)/2t)`.

**Poisson along `c ≡ c₀ (mod t)`.** `sgExp_shiftT`, `dual_shiftT`, `row_poissonT`,
`summable_bExpC_T`; the finite Fourier transform `Ŵ_μ(a, b, d) = Σ_{c mod t} W_μ(a, b, c) e(cd/t)`
(`TwistDatum.what`); `twRowD`, `twThetaD_eq_tsum`.

**The `b`-sum: thetas of index `t`.** `bExpC_rescale` (with `κ = √t`):
`bExpC(τ/t; a, b, d/t; s) = P(a/κ, d/κ; τ, κs) + 2πi(b²τ/4t + b ξ/κ)`; so the `b`-sum is
`e^P Σ_{ρ mod 2t} Ŵ_μ(a, ρ, d) θ_{t,ρ}(τ, ξ/κ)` (`twBsumD`, with the corpus's `thetaIndex t`), and
**`twThetaD_eq`** (Borcherds' form):
`T_μ = (y/(√t √v)) Σ_{(a,d) ∈ ℤ²} e^{P(a/κ, d/κ; τ, κs)} Σ_ρ Ŵ_μ(a, ρ, d) θ_{t,ρ}(τ, ξ/κ)`.

**The `S`-law from one finite identity.** `TwistDatum.SIdentity`:
`2√t Ŵ_μ(−d, ρ, a) = i Σ_{ν mod 2t} e(ρν/2t) (Ŵ_0 + (1 − 2μ)Ŵ_1)(a, ν, d)`, the intertwining of
the Weil representation of `⟨2t⟩` (through `θ_{t,ρ}`) with the plus-space type `ρ*`. Given it,
`twTermD_S` (the `(a, d)`-term under `S` at `(−d, a)`, by `sum_thetaIndex_S`) and **`twThetaD_S`**:
`T_μ(−1/τ, z; s/τ) = |τ| i (−iτ/2)^{1/2} (T_0 + (1 − 2μ)T_1)(τ, z; s)`, the law of `TwistPoisson`
for every datum; **`twThetaD_T`**: `T_μ(τ + 1) = e(−μ/4) T_μ(τ)` from the support condition alone.

No named inputs: the finite identity is a hypothesis of `twThetaD_S`, discharged per `D`.
No novelty is claimed.

**Links reached.** Bruinier–Ono's twisted Siegel theta (Prop. 3.2): the genus character
intertwines the Weil representation of the rescaled lattice with the dual representation of
`⟨2⟩`; here the intertwining is a finite identity in the Fourier coefficients `Ŵ`.

Numerics (`scripts/numerics/shk_twist_general.py`, floats bounded only): the finite identity
holds for `D = −3, −4, −7, −8, −11, −15, −20, −23, −24`.

Sources: Borcherds, *Invent. Math.* 132 (1998), Thm 5.2; Bruinier–Ono, *Adv. Math.* 246 (2013),
Prop. 3.2; Kohnen, *Math. Ann.* 271 (1985) `[memory]`.
-/

@[expose] public section

open Complex TauCeti TauCeti.BinaryQuadraticForm
open scoped Real UpperHalfPlane

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel.PlusSpace (thetaIndex thetaIndexTerm hasSum_thetaIndex sum_thetaIndex_S
  phase4N eq_sum_zmod_of_hasSum cpow_half_mul_one_add_I)

/-! ## Poisson summation along `c ≡ c₀ (mod t)` -/

section PoissonT

variable (t : ℕ)

theorem sgExp_shiftT (ht : (t : ℝ) ≠ 0) (u v x y : ℝ) (hy : y ≠ 0) (s : ℂ) (a b c₀ m : ℤ) :
    sgExp u v x y s a b (c₀ + t * m) = sgExp u v x y s a b c₀ +
      (-π * ((v : ℂ) / ((y / t : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ 2 + 2 * π *
        (t * (s / (2 * π * y ^ 2) - I * u * a + v * a - v * (a * (x ^ 2 + y ^ 2) + b * x) / y ^ 2)
          - t * v * c₀ / y ^ 2) * m) := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold sgExp
  push_cast
  field_simp
  ring

theorem dual_shiftT (ht : (t : ℝ) ≠ 0) (u v x y : ℝ) (hv : v ≠ 0) (hy : y ≠ 0) (s : ℂ)
    (a b c₀ : ℤ) (n : ℤ) :
    sgExp u v x y s a b c₀ +
      -π / ((v : ℂ) / ((y / t : ℝ) : ℂ) ^ 2) * ((n : ℂ) + I *
        (t * (s / (2 * π * y ^ 2) - I * u * a + v * a - v * (a * (x ^ 2 + y ^ 2) + b * x) / y ^ 2)
          - t * v * c₀ / y ^ 2)) ^ 2 =
    bExpC u v x y s a b ((n : ℂ) / t) + 2 * π * I * c₀ * n / t := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold sgExp bExpC
  push_cast
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, I_pow_four]
  ring_nf

/-- **Poisson summation along `c ≡ c₀ (mod t)`**. -/
theorem row_poissonT (ht : 0 < t) {u v x y : ℝ} (hv : 0 < v) (hy : 0 < y) (s : ℂ) (a b c₀ : ℤ) :
    ∑' m : ℤ, cexp (sgExp u v x y s a b (c₀ + t * m)) =
      (((y / t) / Real.sqrt v : ℝ) : ℂ) *
        ∑' n : ℤ, cexp (bExpC u v x y s a b ((n : ℂ) / t) + 2 * π * I * c₀ * n / t) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hyt : 0 < y / t := by positivity
  have hA : 0 < ((v : ℂ) / ((y / t : ℝ) : ℂ) ^ 2).re := by
    rw [show (v : ℂ) / ((y / t : ℝ) : ℂ) ^ 2 = ((v / (y / t) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ofReal_re]
    positivity
  have h1 : ∀ m : ℤ, cexp (sgExp u v x y s a b (c₀ + t * m)) = cexp (sgExp u v x y s a b c₀) *
      cexp (-π * ((v : ℂ) / ((y / t : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ 2 + 2 * π *
        (t * (s / (2 * π * y ^ 2) - I * u * a + v * a - v * (a * (x ^ 2 + y ^ 2) + b * x) / y ^ 2)
          - t * v * c₀ / y ^ 2) * m) := fun m ↦ by
    rw [sgExp_shiftT t ht'.ne' u v x y hy.ne' s a b c₀, Complex.exp_add]
  rw [tsum_congr h1, tsum_mul_left, Complex.tsum_exp_neg_quadratic hA, one_div_cpow_half hv hyt,
    ← mul_assoc, mul_comm (cexp _), mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.exp_add, dual_shiftT t ht'.ne' u v x y hv.ne' hy.ne' s a b c₀ n]

theorem bExpC_intCastT (u v x y : ℝ) (s : ℂ) (a b d : ℤ) :
    bExpC u v x y s a b ((d : ℂ) / t) =
      bExpC u v x y s ((a : ℝ) : ℂ) ((b : ℝ) : ℂ) (((d / t : ℝ)) : ℂ) := by
  push_cast; rfl

/-- **Absolute convergence of the `1/t`-dual sum** over `(a, b, d) ∈ ℤ³`. -/
theorem summable_bExpC_T (ht : 0 < t) {u v x y : ℝ} (hv : 0 < v) (hy : 0 < y) (s : ℂ) :
    Summable fun p : ℤ × ℤ × ℤ ↦ cexp (bExpC u v x y s p.1 p.2.1 ((p.2.2 : ℂ) / t)) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨K, δ, hδ, h⟩ := re_bExpC_le (u := u) (x := x) hv hy s
  refine summable_int3_of_re_le (K := K) (δ := δ / (t : ℝ) ^ 2) (by positivity) fun p ↦ ?_
  rw [bExpC_intCastT]
  have hp := h p.1 p.2.1 (p.2.2 / t)
  have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  have htp : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
  have hsq : (p.2.2 / t : ℝ) ^ 2 = (p.2.2 : ℝ) ^ 2 / (t : ℝ) ^ 2 := by rw [div_pow]
  have hab : ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2) / (t : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 :=
    div_le_self (by positivity) ht2
  have key : δ / (t : ℝ) ^ 2 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ≤
      δ * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 / t : ℝ) ^ 2) := by
    rw [hsq]
    have e : δ / (t : ℝ) ^ 2 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) =
        δ * (((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2) / (t : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 / (t : ℝ) ^ 2) := by
      field_simp
    rw [e]
    gcongr
  linarith

end PoissonT

/-! ## Twist data -/

/-- **A twist datum** for `D = −t`: integer weights `W_μ(a, b, c)` with `|W| ≤ 1`, `t`-periodic
in `c`, `2t`-periodic in `b`, supported on the forms with `Δ = −t(μ + 4m)`. -/
structure TwistDatum where
  t : ℕ
  t_pos : 0 < t
  W : ℤ → ℤ → ℤ → ℤ → ℤ
  abs_le : ∀ μ a b c, |W μ a b c| ≤ 1
  add_c : ∀ μ a b c m, W μ a b (c + t * m) = W μ a b c
  add_b : ∀ μ a b c m, W μ a (b + 2 * t * m) c = W μ a b c
  supp : ∀ μ a b c, W μ a b c ≠ 0 → ∃ m : ℤ, b ^ 2 - 4 * a * c = -(t : ℤ) * (μ + 4 * m)

namespace TwistDatum

variable (T : TwistDatum)

instance : NeZero T.t := ⟨T.t_pos.ne'⟩

theorem norm_W_le (μ a b c : ℤ) : ‖(T.W μ a b c : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]; exact_mod_cast T.abs_le μ a b c

theorem norm_cexp_div_nat (n : ℤ) : ‖cexp (2 * π * I * n / T.t)‖ = 1 := by
  rw [show 2 * π * I * n / T.t = ((2 * π * n / T.t : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- **The finite Fourier transform in `c`**: `Ŵ_μ(a, b, d) = Σ_{c mod t} W_μ(a, b, c) e(cd/t)`. -/
noncomputable def what (μ a b d : ℤ) : ℂ :=
  ∑ r : Fin T.t, (T.W μ a b r : ℂ) * cexp (2 * π * I * ((r : ℕ) : ℤ) * d / T.t)

theorem norm_what_le (μ a b d : ℤ) : ‖T.what μ a b d‖ ≤ T.t := by
  unfold what
  refine (norm_sum_le _ _).trans ?_
  have : ∀ r : Fin T.t, ‖(T.W μ a b r : ℂ) * cexp (2 * π * I * ((r : ℕ) : ℤ) * d / T.t)‖ ≤ 1 := by
    intro r
    rw [norm_mul, show (2 * π * I * (((r : ℕ) : ℤ) : ℂ) * d / T.t) =
      2 * π * I * ((((r : ℕ) : ℤ) * d : ℤ) : ℂ) / T.t by push_cast; ring, norm_cexp_div_nat,
      mul_one]
    exact T.norm_W_le μ a b r
  calc ∑ r : Fin T.t, ‖(T.W μ a b r : ℂ) * cexp (2 * π * I * ((r : ℕ) : ℤ) * d / T.t)‖
      ≤ ∑ _r : Fin T.t, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ this r
    _ = T.t := by simp

theorem what_add_b (μ a b d m : ℤ) : T.what μ a (b + 2 * T.t * m) d = T.what μ a b d := by
  unfold what
  simp_rw [T.add_b]

/-- The parametrisation `(r, m) ↦ tm + r` of `ℤ`. -/
def resT : Fin T.t × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv T.t).symm

theorem resT_apply (r : Fin T.t) (m : ℤ) : T.resT (r, m) = ((r : ℕ) : ℤ) + T.t * m := by
  simp [resT]; ring

theorem tsum_resT {g : ℤ → ℂ} (hg : Summable g) :
    ∑' c, g c = ∑ r : Fin T.t, ∑' m : ℤ, g (((r : ℕ) : ℤ) + T.t * m) := by
  rw [← T.resT.tsum_eq]
  rw [show (∑' c : Fin T.t × ℤ, g (T.resT c)) = ∑' c : Fin T.t × ℤ, (g ∘ T.resT) c from rfl,
    ((Equiv.summable_iff T.resT).mpr hg).tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ ?_
  rw [Function.comp_apply, resT_apply]

/-- **The twisted row**: Poisson summation in `c` with the `t`-periodic weight `W_μ`. -/
theorem twRowD {u v x y : ℝ} (hv : 0 < v) (hy : 0 < y) (s : ℂ) (μ a b : ℤ)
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

/-- **The twisted generating theta of a datum**, component `μ`: the Siegel theta at `τ/t`
weighted by `W_μ`. -/
noncomputable def twThetaD (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) *
    cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im s Q.a Q.b Q.c)

theorem im_div_t_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ / T.t).im := by
  rw [Complex.div_natCast_im]
  have : (0 : ℝ) < T.t := by exact_mod_cast T.t_pos
  positivity

/-- **Poisson summation in `c`, twisted**: `T_μ` as a sum over `(a, d)` of `b`-sums. -/
theorem twThetaD_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) :
    T.twThetaD μ τ z s = (((z.im / T.t) / Real.sqrt (τ / T.t).im : ℝ) : ℂ) *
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
  have h1 : T.twThetaD μ τ z s = ∑' p, F p :=
    (TauCeti.BinaryQuadraticForm.equivProd (R := ℤ)).tsum_eq F
  have h2 : ∑' p, F p = ∑' ab : ℤ × ℤ, ∑' c : ℤ, F (ab.1, ab.2, c) := by
    rw [← (Equiv.prodAssoc ℤ ℤ ℤ).tsum_eq F]
    exact hF'.tsum_prod
  have h3 : ∀ ab : ℤ × ℤ, ∑' c : ℤ, F (ab.1, ab.2, c) =
      (((z.im / T.t) / Real.sqrt (τ / T.t).im : ℝ) : ℂ) * ∑' d : ℤ, G (ab, d) := fun ab ↦
    T.twRowD hτt hy s μ ab.1 ab.2 (hS'.prod_factor ab) (hB'.prod_factor ab)
  have h4 : ∑' ab : ℤ × ℤ, ∑' d : ℤ, G (ab, d) =
      ∑' p : ℤ × ℤ, ∑' b : ℤ, G ((p.1, b), p.2) := by
    rw [← hG.tsum_prod, ← swapAB.tsum_eq G]
    exact hG'.tsum_prod
  rw [h1, h2, tsum_congr h3, tsum_mul_left, h4]

/-! ## The `b`-sum: thetas of index `t` -/

/-- `κ = √t`. -/
noncomputable def kap : ℂ := ((Real.sqrt T.t : ℝ) : ℂ)

theorem sqrt_t_pos : 0 < Real.sqrt T.t := Real.sqrt_pos.mpr (by exact_mod_cast T.t_pos)

theorem kap_ne_zero : T.kap ≠ 0 := by
  unfold kap; exact_mod_cast T.sqrt_t_pos.ne'

theorem kap_sq : T.kap ^ 2 = T.t := by
  unfold kap
  rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), ofReal_natCast]

/-- **Rescaling**: `bExpC` at `τ/t` and `d/t` is `pExpC` at `τ`, `(a/κ, d/κ)` and `κs`, plus the
exponent of the term `e(b²τ/4t + b ξ/κ)` of a theta of index `t` (`κ² = t`). -/
theorem bExpC_rescale (u v x y : ℝ) (hv : v ≠ 0) (hy : y ≠ 0) {κ t : ℝ} (hκ : κ ≠ 0)
    (ht : κ ^ 2 = t) (s a b d : ℂ) :
    bExpC (u / t) (v / t) x y s a b (d / (t : ℂ)) =
      pExpC u v x y (κ * s) (a / κ) (d / κ) +
        2 * π * I * (b ^ 2 * ((u : ℂ) + v * I) / (4 * (t : ℂ)) +
          b * (xiC u v x y (κ * s) (a / κ) (d / κ) / κ)) := by
  subst ht
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold bExpC pExpC xiC
  push_cast
  field_simp
  ring

/-- The rescaled term: `e^{bExpC(τ/t; a, b, d/t)} = e^{P(a/κ, d/κ; τ, κs)} e(b²τ/4t + bξ/κ)`. -/
theorem cexp_bExpC_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (a b d : ℤ) :
    cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im s a b ((d : ℂ) / T.t)) =
      cexp (pExpC τ.re τ.im z.re z.im (T.kap * s) (a / T.kap) (d / T.kap)) *
        thetaIndexTerm T.t b τ
          (xiC τ.re τ.im z.re z.im (T.kap * s) (a / T.kap) (d / T.kap) / T.kap) := by
  have h := bExpC_rescale τ.re τ.im z.re z.im hτ.ne' z.im_pos.ne' T.sqrt_t_pos.ne'
    (Real.sq_sqrt (Nat.cast_nonneg T.t)) s a b d
  rw [ofReal_natCast, re_add_im_I] at h
  rw [div_natCast_re, div_natCast_im, thetaIndexTerm, ← Complex.exp_add]
  unfold kap
  rw [h]

theorem thetaIndexTerm_eq_jt (b : ℤ) (τ w : ℂ) :
    thetaIndexTerm T.t b τ w = jacobiTheta₂_term b w (τ / (2 * T.t)) := by
  have ht : (T.t : ℂ) ≠ 0 := by exact_mod_cast T.t_pos.ne'
  unfold thetaIndexTerm jacobiTheta₂_term
  congr 1
  field_simp
  ring

theorem summable_what_thetaIndexTerm {τ : ℂ} (hτ : 0 < τ.im) (μ a d : ℤ) (w : ℂ) :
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
theorem twBsumD {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ a d : ℤ) :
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
noncomputable def twTermD (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  cexp (pExpC τ.re τ.im z.re z.im (T.kap * s) (p.1 / T.kap) (p.2 / T.kap)) *
    ∑ ρ : ZMod (2 * T.t), T.what μ p.1 ρ.val p.2 * thetaIndex T.t ρ.val τ
      (xiC τ.re τ.im z.re z.im (T.kap * s) (p.1 / T.kap) (p.2 / T.kap) / T.kap)

theorem prefactor_div_sq (y v : ℝ) {r : ℝ} (hr : 0 < r) :
    (y / r ^ 2) / Real.sqrt (v / r ^ 2) = (y / r) / Real.sqrt v := by
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr.le]
  rcases (Real.sqrt_nonneg v).eq_or_lt with hv | hv
  · rw [← hv]; simp
  · field_simp

theorem prefactor_div_t (y v : ℝ) :
    (y / T.t) / Real.sqrt (v / T.t) = (y / Real.sqrt T.t) / Real.sqrt v := by
  have h := prefactor_div_sq y v T.sqrt_t_pos
  rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at h

/-- **Borcherds' form of the twisted theta**: `T_μ(τ, z; s) = (y/(√t √v)) Σ_{(a, d) ∈ ℤ²}
e^{P(a/κ, d/κ; τ, κs)} Σ_{ρ mod 2t} Ŵ_μ(a, ρ, d) θ_{t,ρ}(τ, ξ(a/κ, d/κ; τ, κs)/κ)`. -/
theorem twThetaD_eq {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) :
    T.twThetaD μ τ z s = (((z.im / Real.sqrt T.t) / Real.sqrt τ.im : ℝ) : ℂ) *
      ∑' p : ℤ × ℤ, T.twTermD μ τ z s p := by
  have h : ∀ p : ℤ × ℤ, ∑' b : ℤ, T.what μ p.1 b p.2 *
      cexp (bExpC (τ / T.t).re (τ / T.t).im z.re z.im s p.1 b ((p.2 : ℂ) / T.t)) =
      T.twTermD μ τ z s p := fun p ↦ T.twBsumD hτ z s μ p.1 p.2
  rw [T.twThetaD_eq_tsum hτ z s μ, tsum_congr h, div_natCast_im, T.prefactor_div_t]

/-- The terms of the twisted Borcherds form are summable over `(a, d)`. -/
theorem summable_twTermD {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) :
    Summable (T.twTermD μ τ z s) := by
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
  exact T.twBsumD hτ z s μ p.1 p.2

/-! ## The `S`-law from the finite identity -/

/-- **The finite identity of the datum** (the intertwining of the Weil representation of `⟨2t⟩`
with the plus-space type, in the Fourier coefficients `Ŵ`): for `μ ∈ {0, 1}`, all `a, d`, and
`ρ mod 2t`,
`2√t Ŵ_μ(−d, ρ, a) = i Σ_{ν mod 2t} e(ρν/2t) (Ŵ_0(a, ν, d) + (1 − 2μ) Ŵ_1(a, ν, d))`. -/
def SIdentity : Prop :=
  ∀ μ : ℤ, (μ = 0 ∨ μ = 1) → ∀ a d : ℤ, ∀ ρ : ZMod (2 * T.t),
    2 * T.kap * T.what μ (-d) ρ.val a =
      I * ∑ ν : ZMod (2 * T.t), phase4N T.t (2 * (ρ.val : ℤ) * (ν.val : ℤ)) *
        (T.what 0 a ν.val d + (1 - 2 * (μ : ℂ)) * T.what 1 a ν.val d)

theorem cpow_half_four_t (τ : ℂ) :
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

/-- The `ρ`-sum under `S`, from the finite identity and `sum_thetaIndex_S`. -/
theorem sum_what_thetaIndex_S (hS : T.SIdentity) {τ : ℂ} (hτ : 0 < τ.im) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) (a d : ℤ) (ξ : ℂ) :
    ∑ ρ : ZMod (2 * T.t), T.what μ (-d) ρ.val a * thetaIndex T.t ρ.val (-1 / τ) (ξ / T.kap / τ) =
      I * (-I * (τ / 2)) ^ (1 / 2 : ℂ) * cexp (2 * π * I * (ξ ^ 2 / τ)) *
        ∑ ν : ZMod (2 * T.t), (T.what 0 a ν.val d + (1 - 2 * (μ : ℂ)) * T.what 1 a ν.val d) *
          thetaIndex T.t ν.val τ (ξ / T.kap) := by
  have hk := T.kap_ne_zero
  have h2k : (2 * T.kap) ≠ 0 := mul_ne_zero two_ne_zero hk
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  set w := ξ / T.kap
  set X : ZMod (2 * T.t) → ℂ := fun ν ↦ T.what 0 a ν.val d + (1 - 2 * (μ : ℂ)) * T.what 1 a ν.val d
  have hE : cexp (2 * π * I * (T.t * w ^ 2 / τ)) = cexp (2 * π * I * (ξ ^ 2 / τ)) := by
    congr 1
    rw [← T.kap_sq]
    simp only [w]
    field_simp
  apply mul_left_cancel₀ h2k
  have e1 : ∀ ρ : ZMod (2 * T.t), 2 * T.kap * (T.what μ (-d) ρ.val a *
      thetaIndex T.t ρ.val (-1 / τ) (w / τ)) = ∑ ν : ZMod (2 * T.t), I * X ν *
        (phase4N T.t (2 * (ρ.val : ℤ) * (ν.val : ℤ)) * thetaIndex T.t ρ.val (-1 / τ) (w / τ)) := by
    intro ρ
    rw [← mul_assoc, hS μ hμ a d ρ, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ ↦ by simp only [X]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun ρ _ ↦ e1 ρ, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun ν _ ↦ by rw [sum_thetaIndex_S T.t (ν.val : ℤ) hτ w],
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hE, T.cpow_half_four_t]
  simp only [X]
  ring

/-- The `(a, d)`-term under `S`, at the rotated index `(−d, a)`. -/
theorem twTermD_S (hS : T.SIdentity) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) (p : ℤ × ℤ) :
    T.twTermD μ (-1 / τ) z (s / τ) (-p.2, p.1) =
      I * (-I * (τ / 2)) ^ (1 / 2 : ℂ) *
        (T.twTermD 0 τ z s p + (1 - 2 * (μ : ℂ)) * T.twTermD 1 τ z s p) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hy := z.im_pos.ne'
  obtain ⟨a, d⟩ := p
  unfold twTermD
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
  linear_combination (cexp P * (I * (-I * (τ / 2)) ^ (1 / 2 : ℂ)) *
    (S0 + (1 - 2 * (μ : ℂ)) * S1)) * he

/-- **The `S`-law of the twisted theta of a datum**, given its finite identity:
`T_μ(−1/τ, z; s/τ) = |τ| i (−iτ/2)^{1/2} (T_0 + (1 − 2μ) T_1)(τ, z; s)` for `μ ∈ {0, 1}`. -/
theorem twThetaD_S (hS : T.SIdentity) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) :
    T.twThetaD μ (-1 / τ) z (s / τ) =
      ‖τ‖ * (I * (-I * (τ / 2)) ^ (1 / 2 : ℂ)) *
        (T.twThetaD 0 τ z s + (1 - 2 * (μ : ℂ)) * T.twThetaD 1 τ z s) := by
  have hτ' : 0 < (-1 / τ).im := by rw [neg_one_div_im]; positivity
  rw [T.twThetaD_eq hτ' z, T.twThetaD_eq hτ z, T.twThetaD_eq hτ z, ← rotZ2.tsum_eq]
  simp only [rotZ2, Equiv.coe_fn_mk]
  simp_rw [T.twTermD_S hS hτ z s μ hμ]
  rw [tsum_mul_left, (T.summable_twTermD hτ z s 0).tsum_add
      ((T.summable_twTermD hτ z s 1).mul_left _), tsum_mul_left, prefactor_S hτ]
  push_cast
  ring

/-- The `S`-law with the square root: the constant is `√τ (1 + i)/2`. -/
theorem twThetaD_S_sqrt (hS : T.SIdentity) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) :
    T.twThetaD μ (-1 / τ) z (s / τ) =
      ‖τ‖ * (Complex.sqrt τ * ((1 + I) / 2)) *
        (T.twThetaD 0 τ z s + (1 - 2 * (μ : ℂ)) * T.twThetaD 1 τ z s) := by
  rw [T.twThetaD_S hS hτ z s μ hμ, ← cpow_half_mul_one_add_I hτ]
  set c := (-I * (τ / 2)) ^ (1 / 2 : ℂ)
  set X := T.twThetaD 0 τ z s + (1 - 2 * (μ : ℂ)) * T.twThetaD 1 τ z s
  linear_combination (-(‖τ‖ : ℂ) * c * X / 2) * I_sq

/-! ## The `T`-law from the support condition -/

/-- **The `T`-law of the twisted theta of a datum**: `T_μ(τ + 1) = e(−μ/4) T_μ(τ)`, since
`(b² − 4ac)/2t = −(μ + 4m)/2` on the support. -/
theorem twThetaD_T (τ : ℂ) (z : ℍ) (s : ℂ) (μ : ℤ) :
    T.twThetaD μ (τ + 1) z s = cexp (-(π * I * μ / 2)) * T.twThetaD μ τ z s := by
  unfold twThetaD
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
    have hmC : ((Q.b : ℂ)) ^ 2 - 4 * Q.a * Q.c = -(T.t : ℂ) * (μ + 4 * m) := by
      exact_mod_cast hm
    have htC : (T.t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hX : (((1 / T.t : ℝ)) : ℂ) * (π * I * ((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) / 2) =
        -(π * I * μ / 2) + ((-m : ℤ) : ℂ) * (2 * π * I) := by
      rw [hmC]
      push_cast
      field_simp
      ring
    rw [hX, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    ring

end TwistDatum

end TauTrack.ShimuraKohnen
