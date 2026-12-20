module

public import TauTrack.GrossPrime.Orthogonality
public import TauTrack.GrossZagier.GrossTraceAllD
public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# Gross's formula at a prime level from Proposition 6.4

Let `N` be prime and `D < 0` a fundamental discriminant with `χ_D(N) = −1`. Let
`D : ThetaBrandtData N (Fin n)` be theta data of `B_{N,∞}`, `ψ` an integer eigenline in Gross
coordinates with Eichler's identity `Σ_j (φ_j / 2w_j) θ_ij = φ_i f` (`φ_j = w_j ψ_j`), and
`c = c_D` the Gross point. Then

`√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 8π² · ⟨f, f⟩ · ⟨ψ, c⟩² / ⟨ψ, ψ⟩`

as soon as Gross's Proposition 6.4 holds for `c` (`GrossProp64`: the height form
`Σ_m ⟨c, t_m c⟩ qᵐ` has the coefficients `GrossTraceLocal.grossTraceRHS N hD m` of
`tr_{N|D| → N}(Θ_K · V_N Θ_K)`). **The constant is `c_N = 8π²` at every level**; the level enters
only through `⟨ψ, ψ⟩`.

* `GrossProp64`, `traceMF_eq_heightForm`: Prop 6.4 as an identity of modular forms.
* `heckeTCuspNat_eq_smul_of_heckeSeq`: a normalised eigenform (`IsWeightTwoHeckeSeq`) satisfies
  `T_ℓ f = a_ℓ(f) f` at every prime `ℓ ∤ N`.
* `eichler_smul_of_pointwise`: the generated form of Eichler's identity in the shape used by
  `HeightForm.heightForm_split`.
* `gross_formula_of_orth`: **the formula from Prop 6.4, Eichler's identity and orthogonality**.
* `grossPoint e = (e_i / 2w_i)_i` with `e_i = e_i(D)` the number of embeddings `O_D → O_i`, and
  `wpair_grossPoint`: `⟨ψ, c_D⟩ = (Σ_i ψ_i e_i) / 2`.
* `gross_formula`: **the formula for generated data**: the theta relation at the primes `ℓ_k` of
  the line certificate, the certificate, the eigenform, and Prop 6.4 give
  `√|D| L(f, 1) L(f ⊗ χ_D, 1) = 2π² ⟨f, f⟩ (Σ_i ψ_i e_i)² / ⟨ψ, ψ⟩`.

At 11 (`ψ = (1, −1)`, `w = (2, 3)`, `⟨ψ, ψ⟩ = 5`) and 37 (`ψ = (2, −1, −1)`, `w = (1, 1, 1)`,
`⟨ψ, ψ⟩ = 6`) these are `GrossDefiniteFormula.gross_definite_formula_11` and
`gross_definite_formula_37b` (`GrossPrime/Agree`).

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),
Prop. 11.2 and Cor. 11.6; J.-L. Waldspurger (1981); B. Gross and D. Zagier (1986); M. Eichler
(1955). No novelty is claimed.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.GrossPrime

open TauTrack.Siegel TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceLocal TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.S75.TwistFricke (chiD)

variable {N : ℕ} [NeZero N]

/-! ## Proposition 6.4 -/

/-- **Gross's Proposition 6.4 for the vector `c`**: the height form `heightForm L c c` has the
coefficients of `tr_{N|D| → N}(Θ_K · V_N Θ_K)`. -/
def GrossProp64 (N : ℕ) [NeZero N] {ι : Type*} [Fintype ι] (L : ι → ι → EvenQuatGram N)
    {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D) (c : ι → ℚ) : Prop :=
  ∀ m : ℕ, (qExpansion 1 (heightForm L c c)).coeff m = grossTraceRHS N hD_fund m

omit [NeZero N] in
/-- If `χ_D(N) = −1` then `gcd(N, |D|) = 1`. -/
theorem coprime_of_chiD {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    (hχN : chiD hD_fund (N : ZMod D.natAbs) = -1) : Nat.Coprime N D.natAbs := by
  rw [← ZMod.isUnit_iff_coprime]
  by_contra hnu
  have h0 := MulChar.map_nonunit (chiD hD_fund) hnu
  rw [hχN] at h0
  norm_num at h0

/-- **Prop 6.4 as an identity of modular forms**: `tr(Θ_K · V_N Θ_K) = heightForm L c c`. -/
theorem traceMF_eq_heightForm {ι : Type*} [Fintype ι] (L : ι → ι → EvenQuatGram N) {D : ℤ}
    [NeZero D.natAbs] (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ : chiD hD_fund (N : ZMod D.natAbs) = -1) {c : ι → ℚ} (hP : GrossProp64 N L hD_fund c) :
    traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKProd N hD_fund) =
      heightForm L c c := by
  apply modularForm_eq_of_coeff
  intro m
  rw [qExpansion_traceMF_thetaKProd_coeff N hD_neg hD_fund (coprime_of_chiD hD_fund hχ) hχ m, hP m]

/-! ## Eigenforms and Eichler's identity -/

/-- **A normalised eigenform is a `T_ℓ`-eigenvector with eigenvalue `a_ℓ`** at a prime `ℓ ∤ N`. -/
theorem heckeTCuspNat_eq_smul_of_heckeSeq (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq N (fun m ↦ (qExpansion 1 f).coeff m)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓN : ℓ.Coprime N) :
    heckeTCuspNat 2 ℓ (_hn := ⟨hℓ.ne_zero⟩)
        (CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f) =
      (qExpansion 1 f).coeff ℓ • CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f := by
  have hmem := restrict_mem_cuspFormCharSpace_one (N := N) (k := 2) f
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hℓ hℓN hmem]
  have hcoe : ∀ m, (qExpansion 1 (CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f)).coeff m =
      (qExpansion 1 f).coeff m := fun m ↦ by
    have h : (⇑(CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f) : ℍ → ℂ) = ⇑f := rfl
    rw [h]
  intro m
  simp only [hcoe, MonoidHom.one_apply, Units.val_one, one_mul,
    show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 f).coeff m with ha
  change a (ℓ * m) = a ℓ * a m - if ℓ ∣ m then (ℓ : ℂ) * a (m / ℓ) else 0
  have hℓN' : ¬ ℓ ∣ N := fun h ↦ hℓ.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hℓN h)
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hhecke.zero]
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm ℓ hℓ.ne_one
  have hcop : ∀ j, Nat.Coprime (ℓ ^ j) m' := fun j ↦
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hm')
  have hm'0 : m' ≠ 0 := by rintro rfl; exact hm' (dvd_zero ℓ)
  have hmul : ∀ j, a (ℓ ^ j * m') = a (ℓ ^ j) * a m' := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [hhecke.one]
    · exact hhecke.mul (pow_ne_zero j hℓ.ne_zero) hm'0 (hcop j)
  rw [show ℓ * (ℓ ^ e * m') = ℓ ^ (e + 1) * m' by ring, hmul, hmul]
  rcases e with _ | e
  · simp only [zero_add, pow_one, pow_zero, one_mul]
    rw [ite_eq_right hm', hhecke.one]
    ring
  · have hd : ℓ ∣ ℓ ^ (e + 1) * m' := dvd_mul_of_dvd_left (dvd_pow_self ℓ (Nat.succ_ne_zero e)) m'
    rw [ite_eq_left hd, show ℓ ^ (e + 1) * m' / ℓ = ℓ ^ e * m' by
      rw [pow_succ, mul_comm (ℓ ^ e) ℓ, mul_assoc, Nat.mul_div_cancel_left _ hℓ.pos], hmul,
      hhecke.prime_pow_add_two ℓ hℓ e, ite_eq_right hℓN']
    ring

omit [NeZero N] in
theorem sum_apply_modularForm {κ : Type*} (s : Finset κ)
    (g : κ → ModularForm ((Gamma0 N).map (mapGL ℝ)) 2) (τ : ℍ) :
    (∑ k ∈ s, g k) τ = ∑ k ∈ s, g k τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

/-- **Eichler's identity, from its generated pointwise form**: if
`Σ_j (φ_j / 2w_j) θ_ij = φ_i f` pointwise (`φ = phiOf ψ`), then
`Σ_j (ψ_j / 2) θ_ij = (w_i ψ_i) f` in `M₂(Γ₀(N))`. -/
theorem eichler_smul_of_pointwise {n : ℕ} (D : ThetaBrandtData N (Fin n)) (ψ : Fin n → ℤ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hE : ∀ i τ, ∑ j, ((D.phiOf ψ j : ℚ) : ℂ) / (2 * (D.w j : ℂ)) * (D.L i j).thetaForm τ =
      ((D.phiOf ψ i : ℚ) : ℂ) * f τ) (i : Fin n) :
    ∑ j, (((ψ j : ℚ) / 2 : ℚ) : ℂ) • (D.L i j).thetaForm =
      (((D.w i : ℚ) * (ψ i : ℚ) : ℚ) : ℂ) • CuspForm.toModularFormₗ f := by
  ext τ
  have h := hE i τ
  simp only [sum_apply_modularForm, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, CuspForm.toModularFormₗ_apply]
  have e : (((D.w i : ℚ) * (ψ i : ℚ) : ℚ) : ℂ) = ((D.phiOf ψ i : ℚ) : ℂ) := by
    simp [ThetaBrandtData.phiOf]
  rw [e, ← h]
  simp only [ThetaBrandtData.phiOf]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : (D.w j : ℂ) ≠ 0 := by exact_mod_cast (D.w_pos j).ne'
  field_simp

/-! ## Gross's formula -/

/-- **Gross's formula from Prop 6.4, Eichler's identity and orthogonality**:
`√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 8π² · ⟨f, f⟩ · ⟨ψ, c⟩² / ⟨ψ, ψ⟩`. -/
theorem gross_formula_of_orth (hN : N.Prime) {ι : Type*} [Fintype ι] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ : chiD hD_fund (N : ZMod D.natAbs) = -1)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq N (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (L : ι → ι → EvenQuatGram N) (w : ι → ℕ) (ψ : ι → ℚ) (hψ : wpair w ψ ψ ≠ 0)
    (hE : ∀ i, ∑ j, ((ψ j / 2 : ℚ) : ℂ) • (L i j).thetaForm =
      ((w i * ψ i : ℚ) : ℂ) • CuspForm.toModularFormₗ f)
    (c : ι → ℚ)
    (horth : ∀ x, wpair w ψ x = 0 → peterssonInnerCosetsMF f (heightForm L c x) = 0)
    (hP : GrossProp64 N L hD_fund c) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
        ModularForm.L two_pos (twistChiD N hD_fund f) 1 =
      8 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        ((wpair w ψ c ^ 2 / wpair w ψ ψ : ℚ) : ℂ) := by
  have hcop := coprime_of_chiD hD_fund hχ
  have hRS := petersson_trace_eq_central_L_product hD_neg hD_fund f hhecke hreal
  have htr := traceMF_thetaKE1Prod_eq_prime hN hD_fund hcop
  rw [htr, peterssonInnerCosetsMF_smul_right, traceMF_eq_heightForm L hD_neg hD_fund hχ hP] at hRS
  obtain ⟨hsplit, hperp⟩ := heightForm_split L w ψ _ hE hψ c
  rw [hsplit, peterssonInnerCosetsMF_add_right, peterssonInnerCosetsMF_smul_right,
    horth _ hperp, add_zero] at hRS
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [show (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
      ModularForm.L two_pos (twistChiD N hD_fund f) 1 = (8 * (Real.pi : ℂ) ^ 2 / N) *
      ((N : ℂ) / (8 * (Real.pi : ℂ) ^ 2) * (Real.sqrt (D.natAbs : ℝ) : ℂ) *
        ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N hD_fund f) 1) by
    field_simp, ← hRS]
  field_simp

/-- **The Gross point** `c_D = (e_i / 2w_i)_i`, from the numbers `e_i = e_i(D)` of embeddings
`O_D → O_i` (Gross 1987, §3: `c_D = Σ_i (h_i(D)/u) e_i`). -/
noncomputable def grossPoint {ι : Type*} (w : ι → ℕ) (e : ι → ℕ) : ι → ℚ :=
  fun i ↦ (e i : ℚ) / (2 * w i)

/-- `⟨ψ, c_D⟩ = (Σ_i ψ_i e_i) / 2`. -/
theorem wpair_grossPoint {ι : Type*} [Fintype ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i) (ψ : ι → ℚ)
    (e : ι → ℕ) : wpair w ψ (grossPoint w e) = (∑ i, ψ i * e i) / 2 := by
  simp only [wpair, grossPoint, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : (w i : ℚ) ≠ 0 := by exact_mod_cast (hw i).ne'
  field_simp

/-- **Gross's formula for generated theta data.** Inputs: the eigenform `f` (normalised, real
coefficients), Eichler's identity for the eigenline `ψ` (pointwise, as generated), the theta
relation at each prime `ℓ_k` of the line certificate, the eigenvalues `a_k = a_{ℓ_k}(f)`, the
line certificate, and Prop 6.4 for the Gross point of `e = (e_i(D))`. Output:
`√|D| L(f, 1) L(f ⊗ χ_D, 1) = 2π² ⟨f, f⟩ (Σ_i ψ_i e_i)² / ⟨ψ, ψ⟩`. -/
theorem gross_formula (hN : N.Prime) {n r : ℕ} {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (N : ZMod D.natAbs) = -1)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq N (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (Θ : ThetaBrandtData N (Fin n)) (ψ : Fin n → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓN : ∀ k, (ℓ k).Coprime N)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin n) (Fin n) ℤ} {d : ℤ} {a₀ : Fin n} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀)
    (e : Fin n → ℕ) (hP : GrossProp64 N Θ.L hD_fund (grossPoint Θ.w e)) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
        ModularForm.L two_pos (twistChiD N hD_fund f) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((∑ i, (ψ i : ℚ) * e i) ^ 2 / wpair Θ.w (fun j ↦ (ψ j : ℚ)) (fun j ↦ (ψ j : ℚ)) : ℚ) :
          ℂ) := by
  have hψψ : wpair Θ.w (fun j ↦ (ψ j : ℚ)) (fun j ↦ (ψ j : ℚ)) ≠ 0 :=
    wpair_self_ne_zero Θ.w_pos (i₀ := a₀) (by exact_mod_cast hψ₀)
  have hf : ∀ k, heckeTCuspNat 2 (ℓ k) (_hn := ⟨(hℓ k).ne_zero⟩)
      (CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f) =
      ((a k : ℤ) : ℂ) • CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f := fun k ↦ by
    rw [← ha k]
    exact heckeTCuspNat_eq_smul_of_heckeSeq f hhecke (hℓ k) (hℓN k)
  have h := gross_formula_of_orth hN hD_neg hD_fund hχ f hhecke hreal Θ.L Θ.w
    (fun j ↦ (ψ j : ℚ)) hψψ (eichler_smul_of_pointwise Θ ψ f hE) (grossPoint Θ.w e)
    (fun x hx ↦ petersson_heightForm_eq_zero Θ hℓ hℓN hT f hf hd hψ₀ hcert _ x hx) hP
  rw [h, wpair_grossPoint Θ.w_pos]
  push_cast
  ring

/-- **A newform of trivial character is a normalised Hecke eigenform** (TauCeti's
`Newform.toEigenform`), read on any cusp form on `Γ₀(N)` with the same function. -/
theorem isWeightTwoHeckeSeq_of_newform {N : ℕ} [NeZero N] (nf : Newform N 2)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (hcoe : ⇑nf.toCuspForm = ⇑f) (hχ : nf.χ = 1) :
    IsWeightTwoHeckeSeq N (fun n ↦ (qExpansion 1 f).coeff n) := by
  have h := isWeightTwoHeckeSeq_of_eigenform nf.toEigenform
    (Newform.toEigenform_qExpansion_coeff_one nf) (by rw [Newform.toEigenform_χ, hχ])
  have e : (⇑nf.toEigenform.toCuspForm : ℍ → ℂ) = ⇑f := by
    rw [Newform.toEigenform_toCuspForm, hcoe]
  rw [e] at h
  exact h

end TauTrack.GrossPrime
