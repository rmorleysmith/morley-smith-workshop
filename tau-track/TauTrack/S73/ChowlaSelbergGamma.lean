import TauTrack.S73.EtaSqrtTwoLerch
import TauTrack.S42.ClassZeta
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import Mathlib.Tactic

/-!
# The Chowla–Selberg formula in Gamma form, for every imaginary quadratic field

Let `K` be an imaginary quadratic field of discriminant `−D`, with `h` ideal classes, `w` roots of
unity and quadratic character `χ = (−D/·)`. For points `τ_C` of the upper half-plane whose lattices
`ℤ + ℤ τ_C` are homothetic to ideals of the classes `C`,

`(1/h) Σ_C log(4π Im τ_C |η(τ_C)|⁴) = −½ log D + (w / 2h) Σ_{0 < a < D} χ(a) log Γ(a/D)`.

This is the formula of S. Chowla and A. Selberg (J. reine angew. Math. **227** (1967), 86–110),
in the class-mean form; it comes from three inputs.

* **Lerch at any level** (`LFunction_zero_eq_sum`, `hasDerivAt_LFunction_zero`): for a non-trivial
  character `χ` mod `N`, `L(0, χ) = −(1/N) Σ χ(j) j` and
  `L′(0, χ) = −log N · L(0, χ) + Σ χ(j) log Γ(j/N)`, from Mathlib's Hurwitz form of `L`,
  `ζ(0, a) = 1/2 − a` and Lerch's `∂ₛζ(0, a) = log Γ(a) − ½ log 2π`, proved in
  `Zeros/LerchStirling.lean` from Tau Ceti's Stirling remainder.
* **Dirichlet's class number formula at `s = 0`** (`LFunction_χK_zero`): `L(0, χ) = 2h/w`. S42
  wrote `ζ_K` as a sum over the classes of the partial zeta functions `N(J)^s/w · Z_J(s)`, with
  `Z_J` S41's continued Epstein zeta function of an ideal lattice, and `Z_J(0) = −1` for every
  lattice (`epsteinCont_zero`). With `ζ_K = ζ · L(·, χ)` (Tau Ceti) and `ζ(0) = −1/2`, the value
  at `0` is `−L(0, χ)/2 = −h/w`. Together with the first item this is Dirichlet's
  `h = −(w / 2D) Σ χ(a) a` (`classNumber_eq_sum`).
* **Tau Ceti's class mean** `γ + log(2π/√D) − L′/L(1, χ)` and the logarithmic functional equation
  `L′/L(1) + L′/L(0) = γ + log(2π/D)` (`EtaSqrtTwoLerch.logDeriv_LFunction_one_add_zero`).

The value `L(0, χ) = 2h/w` is what removes every case analysis: no Gauss sum and no root number
enter. The fields of class number one are in `ChowlaSelbergHeegner`.
-/

open Complex
open scoped Real

namespace TauTrack.S73.ChowlaSelbergGamma

/-! ### Lerch at any level -/

section Lerch

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- A non-trivial character mod `N` vanishes at `0`. -/
theorem map_zero_of_ne_one (hχ : χ ≠ 1) : χ 0 = 0 := by
  have hN : N ≠ 1 := by
    rintro rfl
    exact hχ (MulChar.ext' fun a => by rw [Subsingleton.elim a 1, map_one, map_one])
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN
  exact MulChar.map_zero χ

omit [NeZero N] in
variable {χ} in
/-- For `j ≠ 0` in `ZMod N`, the point `j/N` lies in `(0, 1]`. -/
theorem val_div_mem_Ioc [NeZero N] {j : ZMod N} (hj : j ≠ 0) :
    ((j.val : ℝ) / N) ∈ Set.Ioc (0 : ℝ) 1 := by
  have hpos : 0 < j.val := ZMod.val_pos.mpr hj
  have hlt := ZMod.val_lt j
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  refine ⟨div_pos (Nat.cast_pos.mpr hpos) hN, ?_⟩
  rw [div_le_one hN]
  exact_mod_cast hlt.le

/-- `χ(j) ζ(0, j/N) = χ(j) (1/2 − j/N)` for every `j`: `ζ(0, a) = 1/2 − a` for `a ∈ (0, 1]`, and
`χ(0) = 0`. -/
theorem mul_hurwitzZeta_zero (hχ : χ ≠ 1) (j : ZMod N) :
    χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) 0 =
      χ j * (1 / 2 - (((j.val : ℝ) / N : ℝ) : ℂ)) := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [map_zero_of_ne_one χ hχ, zero_mul, zero_mul]
  · rw [ZMod.toAddCircle_apply, HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioc (val_div_mem_Ioc hj)]

/-- **`L(0, χ) = −(1/N) Σ χ(j) j`** for a non-trivial character `χ` mod `N`. -/
theorem LFunction_zero_eq_sum (hχ : χ ≠ 1) :
    χ.LFunction 0 = -(∑ j : ZMod N, χ j * (j.val : ℂ)) / N := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [DirichletCharacter.LFunction, ZMod.LFunction, neg_zero, cpow_zero, one_mul]
  simp_rw [mul_hurwitzZeta_zero χ hχ]
  have hterm : ∀ j : ZMod N, χ j * (1 / 2 - (((j.val : ℝ) / N : ℝ) : ℂ)) =
      1 / 2 * χ j - χ j * (j.val : ℂ) / N := by
    intro j
    push_cast
    field_simp
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    MulChar.sum_eq_zero_of_ne_one hχ]
  ring

/-- **Lerch at level `N`**: `L′(0, χ) = −log N · L(0, χ) + Σ χ(j) log Γ(j/N)` for a non-trivial
character `χ` mod `N`. The terms `−½ log 2π` of Lerch's `∂ₛζ(0, a) = log Γ(a) − ½ log 2π` cancel,
since `Σ χ(j) = 0`. -/
theorem hasDerivAt_LFunction_zero (hχ : χ ≠ 1) :
    HasDerivAt χ.LFunction (-((Real.log N : ℝ) : ℂ) * χ.LFunction 0 +
      ∑ j : ZMod N, χ j * ((Real.log (Real.Gamma ((j.val : ℝ) / N)) : ℝ) : ℂ)) 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set F : ℂ → ℂ := fun s => ∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s
    with hFdef
  have hterm : ∀ j ∈ (Finset.univ : Finset (ZMod N)),
      HasDerivAt (fun s => χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s)
        (χ j * ((Real.log (Real.Gamma ((j.val : ℝ) / N)) - Real.log (2 * π) / 2 : ℝ) : ℂ)) 0 := by
    intro j _
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [map_zero_of_ne_one χ hχ, zero_mul]
      exact hasDerivAt_const _ _
    · have h := (HurwitzZeta.differentiableAt_hurwitzZeta (ZMod.toAddCircle j)
        (zero_ne_one (α := ℂ))).hasDerivAt
      have hd : deriv (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j)) 0 =
          ((Real.log (Real.Gamma ((j.val : ℝ) / N)) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
        rw [ZMod.toAddCircle_apply]
        exact TauTrack.Zeros.LerchStirling.deriv_hurwitzZeta_zero (val_div_mem_Ioc hj)
      rw [hd] at h
      exact h.const_mul (χ j)
  have hF := HasDerivAt.fun_sum hterm
  have hL : χ.LFunction = fun s => (N : ℂ) ^ (-s) * F s := by
    funext s
    rw [DirichletCharacter.LFunction, ZMod.LFunction]
  have hc := (hasDerivAt_id' (0 : ℂ)).neg.const_cpow (c := (N : ℂ)) (.inl hN)
  have hP := hc.mul hF
  rw [hL]
  convert hP using 1
  simp only [Pi.neg_apply, neg_zero, cpow_zero, one_mul, hFdef]
  have hsum : ∑ j : ZMod N,
      χ j * ((Real.log (Real.Gamma ((j.val : ℝ) / N)) - Real.log (2 * π) / 2 : ℝ) : ℂ) =
      ∑ j : ZMod N, χ j * ((Real.log (Real.Gamma ((j.val : ℝ) / N)) : ℝ) : ℂ) := by
    have h0 := MulChar.sum_eq_zero_of_ne_one hχ
    simp_rw [ofReal_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul,
      sub_zero]
  rw [hsum, Complex.natCast_log]
  ring

/-- `L′/L(0, χ) = −log N + Σ χ(j) log Γ(j/N) / L(0, χ)`. -/
theorem logDeriv_LFunction_zero (hχ : χ ≠ 1) (hL0 : χ.LFunction 0 ≠ 0) :
    logDeriv χ.LFunction 0 = -((Real.log N : ℝ) : ℂ) +
      (∑ j : ZMod N, χ j * ((Real.log (Real.Gamma ((j.val : ℝ) / N)) : ℝ) : ℂ)) /
        χ.LFunction 0 := by
  rw [logDeriv_apply, (hasDerivAt_LFunction_zero χ hχ).deriv]
  field_simp

/-- A sum over `ZMod N` of a function of `j.val` is a sum over `0 ≤ a < N`. -/
theorem sum_zmod_val {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ j : ZMod N, g j.val = ∑ a ∈ Finset.range N, g a := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact Fin.sum_univ_eq_sum_range g (n + 1)

end Lerch

/-! ### Dirichlet's class number formula at `s = 0`, from S41–S42's Epstein functions -/

section ClassNumberAtZero

open NumberField NumberField.Units NumberField.mixedEmbedding
open scoped NumberField nonZeroDivisors
open TauTrack.S73.EtaSqrtTwoClassMean (χK)

variable {K : Type*} [Field K] [NumberField K]

/-- **S41's continued Epstein zeta function is `−1` at `s = 0`**, here for the lattice of an
integral ideal: the `Λ₀/Γ` and pole terms carry the factor `1/Γ(0) = 0`, and `1/Γ(1) = 1` is
left. -/
theorem epsteinCont_zero [IsTotallyComplex K] (J : (Ideal (𝓞 K))⁰) :
    TauTrack.S41.epsteinCont (idealLattice K (FractionalIdeal.mk0 K J)) 0 = -1 := by
  simp [TauTrack.S41.epsteinCont, Complex.Gamma_zero, Complex.Gamma_one]

/-- `χ_K` is odd for an imaginary quadratic field: `χ_K(−1) = sign(d_K) = −1`. -/
theorem χK_odd (hK : Module.finrank ℚ K = 2) (hD : discr K < 0) : (χK hK).Odd := by
  rw [DirichletCharacter.Odd, MulChar.ringHomComp_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one, Int.sign_eq_neg_one_of_neg hD]
  simp

/-- **Dirichlet's class number formula at `s = 0`: `L(0, χ_K) = 2h/w`** for every imaginary
quadratic field. By S42, `ζ_K(s) = Σ_C N(J_C)^s/w · Z_{J_C}(s)` for `Re s > 1`; both this sum and
`ζ(s) L(s, χ_K)` are holomorphic off `s = 1`, so they agree at `s = 0`, where
`Z_J(0) = −1` and `ζ(0) = −1/2`. -/
theorem LFunction_χK_zero (hK : Module.finrank ℚ K = 2) (hD : discr K < 0) :
    (χK hK).LFunction 0 = 2 * (classNumber K : ℂ) / (torsionOrder K : ℂ) := by
  classical
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero hD hK
  let _ : Fintype (TauCeti.GlobalNumberFields.RayClassGroup
    (TauCeti.GlobalNumberFields.Modulus.one K)) := Fintype.ofFinite _
  obtain ⟨rep, hrep⟩ := TauTrack.S42.exists_classRep (K := K)
  have hne : χK hK ≠ 1 := TauTrack.S73.EtaSqrtTwoLerch.ne_one_of_odd (χK_odd hK hD)
  set f : ℂ → ℂ := fun s => ∑ c, TauTrack.S42.partialZeta (rep c) s with hf
  set F : ℂ → ℂ := fun s => riemannZeta s * (χK hK).LFunction s with hF
  have hfd : DifferentiableOn ℂ f {((1 : ℝ) : ℂ)}ᶜ := fun s hs =>
    (DifferentiableAt.fun_sum fun c _ => TauTrack.S42.differentiableAt_partialZeta hK (rep c)
      (by simpa using hs)).differentiableWithinAt
  have hFd : DifferentiableOn ℂ F {((1 : ℝ) : ℂ)}ᶜ := fun s hs =>
    ((differentiableAt_riemannZeta (by simpa using hs)).mul
      ((DirichletCharacter.differentiable_LFunction hne) s)).differentiableWithinAt
  have heq : ∀ t : ℝ, 1 < t → f t = F t := by
    intro t ht
    have ht' : 1 < ((t : ℂ)).re := by simpa using ht
    show (∑ c, TauTrack.S42.partialZeta (rep c) (t : ℂ)) = riemannZeta t * (χK hK).LFunction t
    rw [← TauTrack.S42.dedekindZeta_eq_sum_partialZeta rep hK hrep ht',
      TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction hK ht']
  have h0 := TauTrack.S41.eq_of_ofReal_gt hfd hFd heq (s := 0) (by simp)
  have hw : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hcard : (Fintype.card (TauCeti.GlobalNumberFields.RayClassGroup
      (TauCeti.GlobalNumberFields.Modulus.one K)) : ℂ) = classNumber K := by
    rw [classNumber, Fintype.card_congr
      (TauCeti.GlobalNumberFields.oneEquivClassGroup (K := K)).toEquiv]
  simp only [hf, hF, TauTrack.S42.partialZeta, cpow_zero, epsteinCont_zero, riemannZeta_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  rw [hcard] at h0
  field_simp at h0
  rw [eq_div_iff hw]
  linear_combination h0

/-- **Dirichlet's `h = −(w / 2D) Σ_{0 < a < D} χ(a) a`** for an imaginary quadratic field of
discriminant `−D`: Lerch's `L(0, χ) = −(1/D) Σ χ(a) a` and `L(0, χ_K) = 2h/w`. -/
theorem classNumber_eq_sum (hK : Module.finrank ℚ K = 2) (hD : discr K < 0) :
    (classNumber K : ℂ) = -(torsionOrder K : ℂ) / (2 * (discr K).natAbs) *
      ∑ j : ZMod (discr K).natAbs, χK hK j * (j.val : ℂ) := by
  have hne : χK hK ≠ 1 := TauTrack.S73.EtaSqrtTwoLerch.ne_one_of_odd (χK_odd hK hD)
  have h := LFunction_χK_zero hK hD
  rw [LFunction_zero_eq_sum _ hne] at h
  have hw : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hN : ((discr K).natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp at h ⊢
  linear_combination -h

end ClassNumberAtZero

/-! ### The Chowla–Selberg formula -/

section ChowlaSelberg

open NumberField NumberField.Units
open scoped NumberField nonZeroDivisors ModularForm
open TauTrack.S73.EtaSqrtTwoClassMean (χK)

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- `χ_K(j)` is the Kronecker symbol `(d_K / j)`. -/
theorem χK_apply [NumberField K] (hK : Module.finrank ℚ K = 2) (j : ZMod (discr K).natAbs) :
    χK hK j = ((TauCeti.kroneckerSym (discr K) j.val : ℤ) : ℂ) := by
  rw [MulChar.ringHomComp_apply]
  have hj : j = (((j.val : ℕ) : ℤ) : ZMod (discr K).natAbs) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [hj]
  rw [TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]
  rfl

/-- The `a = 0` term of the Gamma sum vanishes, since `log Γ(0) = log 0 = 0`. -/
theorem sum_range_eq_sum_Ico (D : ℤ) {N : ℕ} (hN : 0 < N) :
    ∑ a ∈ Finset.range N, (TauCeti.kroneckerSym D a : ℝ) * Real.log (Real.Gamma (a / N)) =
      ∑ a ∈ Finset.Ico 1 N, (TauCeti.kroneckerSym D a : ℝ) * Real.log (Real.Gamma (a / N)) := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
  simp [Real.Gamma_zero]

/-- The Gamma sum of `χ_K` as a complex number:
`Σ_j χ_K(j) log Γ(j/D) = Σ_{0<a<D} (d_K/a) log Γ(a/D)`. -/
theorem sum_χK_log_Gamma (hK : Module.finrank ℚ K = 2) :
    ∑ j : ZMod (discr K).natAbs, χK hK j *
        ((Real.log (Real.Gamma ((j.val : ℝ) / (discr K).natAbs)) : ℝ) : ℂ) =
      ((∑ a ∈ Finset.Ico 1 (discr K).natAbs, (TauCeti.kroneckerSym (discr K) a : ℝ) *
        Real.log (Real.Gamma (a / (discr K).natAbs)) : ℝ) : ℂ) := by
  simp_rw [χK_apply hK]
  rw [sum_zmod_val (fun a => ((TauCeti.kroneckerSym (discr K) a : ℤ) : ℂ) *
      ((Real.log (Real.Gamma ((a : ℝ) / (discr K).natAbs)) : ℝ) : ℂ)),
    ← sum_range_eq_sum_Ico _ (Nat.pos_of_ne_zero (NeZero.ne _))]
  push_cast
  rfl

/-- **The Chowla–Selberg formula** (class-mean form, Gamma side). Let `K` be an imaginary
quadratic field of discriminant `d_K = −D`, with `h` classes and `w` roots of unity, `σ` a complex
embedding, and `τ_C` points of the upper half-plane with `ℤ + ℤ τ_C` homothetic to the image of an
ideal of the class `C`. Then

`(1/h) Σ_C log(4π Im τ_C |η(τ_C)|⁴) = −½ log D + (w/2h) Σ_{0<a<D} (d_K/a) log Γ(a/D)`. -/
theorem chowlaSelberg_gamma (hK : Module.finrank ℚ K = 2) (hD : discr K < 0) (σ : K →+* ℂ)
    (τ : ClassGroup (𝓞 K) → UpperHalfPlane)
    (hτ : ∀ C, ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ClassGroup.mk K I = C ∧
      ∃ c : ℂ, c ≠ 0 ∧ σ '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
        (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ C : ℂ)} : Set ℂ)) :
    (∑ C, (τ C).logPeriod) / classNumber K =
      -(1 / 2) * Real.log (discr K).natAbs + torsionOrder K / (2 * classNumber K) *
        ∑ a ∈ Finset.Ico 1 (discr K).natAbs, (TauCeti.kroneckerSym (discr K) a : ℝ) *
          Real.log (Real.Gamma (a / (discr K).natAbs)) := by
  set N := (discr K).natAbs with hNdef
  have hne : χK hK ≠ 1 := TauTrack.S73.EtaSqrtTwoLerch.ne_one_of_odd (χK_odd hK hD)
  have hw : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hh : (classNumber K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL0 := LFunction_χK_zero hK hD
  have hL0ne : (χK hK).LFunction 0 ≠ 0 := by
    rw [hL0]; exact div_ne_zero (mul_ne_zero two_ne_zero hh) hw
  have hfe := TauTrack.S73.EtaSqrtTwoLerch.logDeriv_LFunction_one_add_zero
    (TauTrack.S73.EtaSqrtTwoLerch.χK_isPrimitive hK) (χK_odd hK hD)
    (TauTrack.S73.EtaSqrtTwoLerch.χK_inv hK) hL0ne
  have hl0 := logDeriv_LFunction_zero (χK hK) hne hL0ne
  have hcm := TauCeti.NumberField.chowlaSelberg_classMean_fundamentalDiscriminantChar hK σ τ hτ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hlog1 : Real.log (2 * π / √N) = Real.log (2 * π) - Real.log N / 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hNpos.le]
  have hlog2 : Real.log (2 * π / N) = Real.log (2 * π) - Real.log N :=
    Real.log_div (by positivity) hNpos.ne'
  rw [hlog1] at hcm
  rw [hlog2] at hfe
  rw [sum_χK_log_Gamma hK] at hl0
  apply Complex.ofReal_injective
  rw [hcm, ← logDeriv_apply, eq_sub_of_add_eq hfe, hl0, hL0]
  push_cast
  field_simp
  ring

/-- **Chowla–Selberg for class number one**: if `𝓞_K` itself is homothetic to `ℤ + ℤ z`, then
`log(4π Im z |η(z)|⁴) = −½ log D + (w/2) Σ_{0<a<D} (d_K/a) log Γ(a/D)`. -/
theorem logPeriod_of_classNumber_eq_one (hK : Module.finrank ℚ K = 2) (hD : discr K < 0)
    (hh : classNumber K = 1) (σ : K →+* ℂ) (z : UpperHalfPlane)
    (hz : σ '' ((1 : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
      (Submodule.span ℤ {(1 : ℂ), (z : ℂ)} : Set ℂ)) :
    z.logPeriod = -(1 / 2) * Real.log (discr K).natAbs + torsionOrder K / 2 *
      ∑ a ∈ Finset.Ico 1 (discr K).natAbs,
        (TauCeti.kroneckerSym (discr K) a : ℝ) * Real.log (Real.Gamma (a / (discr K).natAbs)) := by
  have hsub : Subsingleton (ClassGroup (𝓞 K)) :=
    Fintype.card_le_one_iff_subsingleton.mp hh.le
  have h := chowlaSelberg_gamma hK hD σ (fun _ => z) (fun C => ⟨1, Subsingleton.elim _ _, 1,
    one_ne_zero, by simpa using hz⟩)
  have hcard : (Finset.univ : Finset (ClassGroup (𝓞 K))).card = 1 := by
    rw [Finset.card_univ]; exact hh
  rw [Finset.sum_const, hcard, one_smul, hh, Nat.cast_one, div_one, mul_one] at h
  exact h

/-- **The product form**: `4π Im z |η(z)|⁴ = D^{−1/2} (Π_{0<a<D} Γ(a/D)^{(d_K/a)})^{w/2}` when
`𝓞_K` is homothetic to `ℤ + ℤ z`. -/
theorem eta_pow_four_of_classNumber_eq_one (hK : Module.finrank ℚ K = 2) (hD : discr K < 0)
    (hh : classNumber K = 1) (σ : K →+* ℂ) (z : UpperHalfPlane)
    (hz : σ '' ((1 : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
      (Submodule.span ℤ {(1 : ℂ), (z : ℂ)} : Set ℂ)) :
    4 * π * z.im * ‖η (z : ℂ)‖ ^ 4 =
      (∏ a ∈ Finset.Ico 1 (discr K).natAbs,
        Real.Gamma (a / (discr K).natAbs) ^ TauCeti.kroneckerSym (discr K) a) ^
          (torsionOrder K / 2) / √((discr K).natAbs) := by
  set N := (discr K).natAbs with hNdef
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hfac : ∀ a ∈ Finset.Ico 1 N, 0 < Real.Gamma (a / N) ^ TauCeti.kroneckerSym (discr K) a := by
    intro a ha
    have ha1 : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Ico.mp ha).1
    exact zpow_pos (Real.Gamma_pos_of_pos (div_pos ha1 hNpos)) _
  have hP : 0 < ∏ a ∈ Finset.Ico 1 N, Real.Gamma (a / N) ^ TauCeti.kroneckerSym (discr K) a :=
    Finset.prod_pos hfac
  have hL : 0 < 4 * π * z.im * ‖η (z : ℂ)‖ ^ 4 := by
    have := ModularForm.eta_ne_zero (z := (z : ℂ)) z.im_pos
    have := z.im_pos
    positivity
  have hw2 : ((torsionOrder K / 2 : ℕ) : ℝ) = (torsionOrder K : ℝ) / 2 := by
    rcases TauCeti.NumberField.Units.torsionOrder_eq_two_or_four_or_six hK.le with h | h | h <;>
      simp [h] <;> norm_num
  have hR : 0 < (∏ a ∈ Finset.Ico 1 N, Real.Gamma (a / N) ^ TauCeti.kroneckerSym (discr K) a) ^
      (torsionOrder K / 2) / √(N : ℝ) := div_pos (pow_pos hP _) (by positivity)
  rw [← Real.exp_log hL, ← Real.exp_log hR]
  congr 1
  have h := logPeriod_of_classNumber_eq_one hK hD hh σ z hz
  rw [UpperHalfPlane.logPeriod_def] at h
  rw [h, Real.log_div (pow_pos hP _).ne' (by positivity), Real.log_pow, Real.log_prod
    (fun a ha => (hfac a ha).ne'), Real.log_sqrt hNpos.le, hw2]
  simp_rw [Real.log_zpow]
  ring

end ChowlaSelberg

end TauTrack.S73.ChowlaSelbergGamma
