module

public import TauTrack.FontaineLaffaille.WildGalois

/-!
# The truncated crystalline period `A_cris/(p, Fil^p) ≅ O_{ℚ̄_p}/p` with `Fil^i = p^{i/p}`

The rank-one period `wildPeriod` (`WildPeriod.lean`) has `φ_i(Fil^i) ⊆ Fil^i`, and so it cannot
see the non-split Fontaine–Laffaille extensions in rank two (S74 §3c). Fontaine's period
`A_cris/p` has `φ_1(ξ)` a unit. Its quotient by the image of `Fil^p A_cris` is
`O_{C♭}/(p♭)^p`, since `A_cris/p = (O_{C♭}/(p♭)^p)[δ_1, δ_2, …]/(δ_k^p)` with
`δ_k = γ_{p^k}(ξ)` and `Fil^p` generated mod `p` by the `δ_k`. Through Frobenius and `θ`,
`x ↦ θ(x^{1/p})`, `O_{C♭}/(p♭)^p ≅ O_C/p`, with `p♭ ↦ ϖ = p^{1/p}`. The filtration becomes
`Fil^i = ϖ^i (O/p)`, and `φ_i = p^{−i} φ` becomes `φ_i(ϖ^i y) = (−1)^i y^p`: the sign is
`φ_1(ξ) = [p♭]^p/p − 1 ≡ −1` modulo `(p, Fil^p)`. For `i ≤ p − 2`, `φ_i` kills `Fil^p` mod `p`.
This is Fontaine's truncation `x ↦ x^p/(−p)^i` of the valuation ring (TauCeti's
`Valuation.PeriodTruncation`, Fontaine 1993 §3.2), taken modulo `p` rather than modulo
`v₀ > r/(p − 1)`.

* `IsCrisPeriod p ϖ`: in an `𝔽_p`-algebra `R`, `ϖ^p = 0`, and `ϖ^{p−1} y = 0` forces `ϖ ∣ y`.
* `frobUnit`, `frobUnit_pow_mul`: `ϖ^n y ↦ (−1)^n y^p` is well defined for `n ≤ p − 1`
  (`ϖ^n(y − y′) = 0` gives `y − y′ ∈ ϖR`, so `(y − y′)^p = 0`).
* **`crisTrunc h`**: `R` with `Fil^i = ϖ^{max(i,0)} R`, `φ_i(ϖ^i y) = (−1)^i y^p` for
  `0 ≤ i < p`, zero otherwise, over `(𝔽_p, id, 0)`. Unlike `flPeriod`, `φ_i(ϖ^i) = (−1)^i` is a
  unit.
* **`crisTruncHom g v`**: a ring endomorphism with `g ϖ = v ϖ`, `v^p = 1`, is an endomorphism.
* `exists_pow_eq_p`, `isCrisPeriod_mk`: `ϖ ∈ O` with `ϖ^p = p` exists, and its class in `O/p`
  satisfies `IsCrisPeriod` (`‖ϖ^{p−1} y‖ ≤ ‖p‖` forces `‖y‖ ≤ ‖ϖ‖`).
* **`crisPeriod hϖ`**: the truncated crystalline period on `O_{ℚ̄_p}/p`.
* `exists_galInteger_eq_mul_of_pow`, **`crisPeriodGal σ hϖ`**: `σ ∈ G_{ℚ_p}` sends `ϖ` to `ζϖ`
  with `ζ^p = 1`, so it is an endomorphism of `crisPeriod hϖ` (underlying map `galWild σ`).

Classical: Fontaine, *Le corps des périodes p-adiques* (Astérisque 223, 1994) for `A_cris`;
Fontaine–Laffaille (1982); Fontaine, *Schémas propres et lisses sur Z* (1993) §3.2 for the
truncated period; Breuil's `R/𝔪^{≥ep}` for Breuil modules mod `p` is the same ring for `e = 1`.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

universe u

/-! ## The divided Frobenius `ϖ^n y ↦ (−1)^n y^p` -/

section frobUnit

variable {R : Type u} [CommRing R]

/-- **A crystalline period datum** in a ring `R`: `ϖ^p = 0`, and `ϖ^{p−1} y = 0` forces `ϖ ∣ y`.
The model is `ϖ = p^{1/p}` in `O_{ℚ̄_p}/p` (`isCrisPeriod_mk`). -/
structure IsCrisPeriod (p : ℕ) (ϖ : R) : Prop where
  pow_eq_zero : ϖ ^ p = 0
  dvd_of_mul_eq_zero : ∀ y : R, ϖ ^ (p - 1) * y = 0 → ϖ ∣ y

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- `ϖ^n y ↦ (−1)^n y^p`, defined on all of `R` by a choice of `y` (zero off `ϖ^n R`). -/
noncomputable def frobUnit (ϖ : R) (n : ℕ) (x : R) : R :=
  open Classical in
  if h : ∃ y, ϖ ^ n * y = x then (-1) ^ n * h.choose ^ p else 0

variable {p}

/-- `ϖ^n y = ϖ^n y′` with `n ≤ p − 1` forces `y^p = y′^p`. -/
theorem IsCrisPeriod.pow_eq_of_mul_eq {ϖ : R} (h : IsCrisPeriod p ϖ) {n : ℕ} (hn : n ≤ p - 1)
    {y y' : R} (hy : ϖ ^ n * y = ϖ ^ n * y') : y ^ p = y' ^ p := by
  have h0 : ϖ ^ (p - 1) * (y - y') = 0 := by
    rw [show p - 1 = (p - 1 - n) + n by omega, pow_add, mul_assoc, mul_sub, hy, sub_self,
      mul_zero]
  obtain ⟨w, hw⟩ := h.dvd_of_mul_eq_zero _ h0
  have h1 : (y - y') ^ p = 0 := by rw [hw, mul_pow, h.pow_eq_zero, zero_mul]
  rw [sub_pow_char, sub_eq_zero] at h1
  exact h1

theorem frobUnit_pow_mul {ϖ : R} (h : IsCrisPeriod p ϖ) {n : ℕ} (hn : n ≤ p - 1) (y : R) :
    frobUnit p ϖ n (ϖ ^ n * y) = (-1) ^ n * y ^ p := by
  unfold frobUnit
  split_ifs with h'
  · rw [h.pow_eq_of_mul_eq hn h'.choose_spec]
  · exact absurd ⟨y, rfl⟩ h'

theorem frobUnit_add {ϖ : R} (h : IsCrisPeriod p ϖ) {n : ℕ} (hn : n ≤ p - 1) (y y' : R) :
    frobUnit p ϖ n (ϖ ^ n * y + ϖ ^ n * y') =
      frobUnit p ϖ n (ϖ ^ n * y) + frobUnit p ϖ n (ϖ ^ n * y') := by
  rw [← mul_add, frobUnit_pow_mul h hn, frobUnit_pow_mul h hn, frobUnit_pow_mul h hn,
    add_pow_char]
  ring

theorem frobUnit_smul [Algebra (ZMod p) R] {ϖ : R} (h : IsCrisPeriod p ϖ) {n : ℕ}
    (hn : n ≤ p - 1) (c : ZMod p) (y : R) :
    frobUnit p ϖ n (c • (ϖ ^ n * y)) = c • frobUnit p ϖ n (ϖ ^ n * y) := by
  rw [← mul_smul_comm, frobUnit_pow_mul h hn, frobUnit_pow_mul h hn, smul_pow, ZMod.pow_card,
    mul_smul_comm]

end frobUnit

/-! ## The period object -/

section period

variable {p : ℕ} [hp : Fact p.Prime]
variable {R : Type u} [CommRing R] [Algebra (ZMod p) R] [CharP R p]

/-- The divided Frobenius `φ_i` on `Fil^i = ϖ^{max(i,0)} R`, for `i < p`. -/
noncomputable def crisPhi {ϖ : R} (h : IsCrisPeriod p ϖ) (i : ℤ) (hi : i < p) :
    flPeriodFil (p := p) R ϖ i →ₗ[ZMod p] R where
  toFun x := frobUnit p ϖ i.toNat x
  map_add' x x' := by
    obtain ⟨y, hy⟩ := mem_flPeriodFil.1 x.2
    obtain ⟨y', hy'⟩ := mem_flPeriodFil.1 x'.2
    simp only [Submodule.coe_add, ← hy, ← hy', frobUnit_add h (show i.toNat ≤ p - 1 by omega)]
  map_smul' c x := by
    obtain ⟨y, hy⟩ := mem_flPeriodFil.1 x.2
    simp only [SetLike.val_smul, ← hy, frobUnit_smul h (show i.toNat ≤ p - 1 by omega),
      RingHom.id_apply]

/-- **The truncated crystalline period object**: `R` with `Fil^i = ϖ^{max(i,0)} R` and
`φ_i(ϖ^i y) = (−1)^i y^p` for `0 ≤ i < p` (zero otherwise), over `(𝔽_p, id, 0)`. The axiom
`φ_i = 0` on `Fil^{i+1}` is `(ϖ y)^p = 0`. -/
noncomputable def crisTrunc {ϖ : R} (h : IsCrisPeriod p ϖ) :
    FilteredFrobeniusModule.{u} (RingHom.id (ZMod p)) (0 : ZMod p) where
  toModuleCat := ModuleCat.of (ZMod p) R
  fil := flPeriodFil R ϖ
  fil_antitone i j hij x hx := by
    obtain ⟨y, rfl⟩ := mem_flPeriodFil.1 hx
    refine mem_flPeriodFil.2 ⟨ϖ ^ (j.toNat - i.toNat) * y, ?_⟩
    rw [← mul_assoc, ← pow_add, show i.toNat + (j.toNat - i.toNat) = j.toNat by omega]
  iSup_fil := top_le_iff.1 (le_iSup_of_le 0 fun x _ ↦ mem_flPeriodFil.2 ⟨x, by simp⟩)
  iInf_fil := by
    refine le_bot_iff.1 (iInf_le_of_le (p : ℤ) fun x hx ↦ ?_)
    obtain ⟨y, rfl⟩ := mem_flPeriodFil.1 hx
    simp [h.pow_eq_zero]
  phi i := if hi : 0 ≤ i ∧ i < p then crisPhi h i hi.2 else 0
  phi_succ i x hx := by
    rw [zero_smul]
    split_ifs with hi
    · obtain ⟨w, rfl⟩ := mem_flPeriodFil.1 hx
      show frobUnit p ϖ i.toNat (ϖ ^ (i + 1).toNat * w) = 0
      rw [show (i + 1).toNat = i.toNat + 1 by omega, pow_succ, mul_assoc,
        frobUnit_pow_mul h (by omega), mul_pow, h.pow_eq_zero, zero_mul, mul_zero]
    · rfl

variable {ϖ : R} {h : IsCrisPeriod p ϖ}

theorem crisTrunc_mem_fil {i : ℤ} {x : R} :
    x ∈ (crisTrunc h).fil i ↔ ∃ y, ϖ ^ i.toNat * y = x := mem_flPeriodFil

theorem crisTrunc_phi_pow_mul {i : ℤ} (hi : 0 ≤ i) (hip : i < p) (y : R) (hx) :
    (crisTrunc h).phi i ⟨ϖ ^ i.toNat * y, hx⟩ = (-1) ^ i.toNat * y ^ p := by
  show (if hi : 0 ≤ i ∧ i < (p : ℤ) then crisPhi h i hi.2 else 0) _ = _
  simp only [show 0 ≤ i ∧ i < (p : ℤ) from ⟨hi, hip⟩]
  exact frobUnit_pow_mul h (by omega) y

theorem crisTrunc_phi_eq {i : ℤ} (hi : 0 ≤ i) (hip : i < p) {x z : R}
    (hxz : x = ϖ ^ i.toNat * z) (hx : x ∈ (crisTrunc h).fil i) :
    (crisTrunc h).phi i ⟨x, hx⟩ = (-1) ^ i.toNat * z ^ p := by
  subst hxz
  exact crisTrunc_phi_pow_mul hi hip z hx

theorem crisTrunc_phi_of_not {i : ℤ} (hi : ¬ (0 ≤ i ∧ i < p)) (x) :
    (crisTrunc h).phi i x = 0 := by
  show (if hi : 0 ≤ i ∧ i < (p : ℤ) then crisPhi h i hi.2 else 0) x = 0
  simp only [hi, ↓reduceDIte]
  rfl

/-- `φ_i(ϖ^i) = (−1)^i`: the divided Frobenius maps hit units. -/
theorem crisTrunc_phi_pow {i : ℕ} (hi : i < p) (hx) :
    (crisTrunc h).phi i ⟨ϖ ^ i, hx⟩ = ((-1 : R) ^ i : R) := by
  have e : ϖ ^ i = ϖ ^ (i : ℤ).toNat * 1 := by rw [Int.toNat_natCast, mul_one]
  rw [crisTrunc_phi_eq (Int.natCast_nonneg i) (by exact_mod_cast hi) e]
  show ((-1 : R) ^ (i : ℤ).toNat * 1 ^ p : R) = (-1 : R) ^ i
  rw [one_pow, mul_one, Int.toNat_natCast]

end period

/-! ## Ring endomorphisms -/

section galois

variable {p : ℕ} [hp : Fact p.Prime]
variable {R : Type u} [CommRing R] [Algebra (ZMod p) R] [CharP R p]

omit [CharP R p] in
theorem crisFil_ringHom_mem {ϖ : R} (g : R →+* R) (v : R) (hg : g ϖ = v * ϖ) {i : ℤ} {x : R}
    (hx : x ∈ flPeriodFil (p := p) R ϖ i) : g x ∈ flPeriodFil (p := p) R ϖ i := by
  obtain ⟨y, rfl⟩ := mem_flPeriodFil.1 hx
  refine mem_flPeriodFil.2 ⟨v ^ i.toNat * g y, ?_⟩
  rw [map_mul, map_pow, hg, mul_pow]
  ring

theorem crisTrunc_phi_ringHom {ϖ : R} {h : IsCrisPeriod p ϖ} (g : R →+* R) (v : R)
    (hg : g ϖ = v * ϖ) (hv : v ^ p = 1) (i : ℤ) (x : R) (hx : x ∈ (crisTrunc h).fil i)
    (hgx : g x ∈ (crisTrunc h).fil i) :
    g ((crisTrunc h).phi i ⟨x, hx⟩) = (crisTrunc h).phi i ⟨g x, hgx⟩ := by
  by_cases hi : 0 ≤ i ∧ i < p
  · obtain ⟨y, rfl⟩ := crisTrunc_mem_fil.1 hx
    have e : g (ϖ ^ i.toNat * y) = ϖ ^ i.toNat * (v ^ i.toNat * g y) := by
      rw [map_mul, map_pow, hg, mul_pow]
      ring
    rw [crisTrunc_phi_pow_mul hi.1 hi.2 y hx, crisTrunc_phi_eq hi.1 hi.2 e]
    show g ((-1) ^ i.toNat * y ^ p : R) = ((-1) ^ i.toNat * (v ^ i.toNat * g y) ^ p : R)
    simp only [map_mul, map_pow, map_neg, map_one, mul_pow]
    rw [← pow_mul, mul_comm i.toNat p, pow_mul, hv, one_pow, one_mul]
  · rw [crisTrunc_phi_of_not hi, crisTrunc_phi_of_not hi]
    exact map_zero g

/-- **Ring endomorphisms of the period**: `g` with `g ϖ = v ϖ` and `v^p = 1` preserves
`Fil^i` and commutes with every `φ_i`, as `(v^i)^p = 1`. -/
noncomputable def crisTruncHom {ϖ : R} {h : IsCrisPeriod p ϖ} (g : R →+* R) (v : R)
    (hg : g ϖ = v * ϖ) (hv : v ^ p = 1) : crisTrunc h ⟶ crisTrunc h where
  hom := ringHomLinear (R := R) g
  map_fil _ _ hx := crisFil_ringHom_mem g v hg hx
  hom_phi i x hx := crisTrunc_phi_ringHom g v hg hv i x hx _

theorem crisTruncHom_hom_apply {ϖ : R} {h : IsCrisPeriod p ϖ} (g : R →+* R) (v : R)
    (hg : g ϖ = v * ϖ) (hv : v ^ p = 1) (x : R) :
    (crisTruncHom (h := h) g v hg hv).hom x = g x := rfl

end galois

/-! ## The genuine period on `O_{ℚ̄_p}/p` -/

section wild

variable {p : ℕ} [hp : Fact p.Prime]

/-- `X^p − p` has a root in `O`. -/
theorem exists_pow_eq_p : ∃ ϖ : 𝒪[PadicAlgCl p], ϖ ^ p = (p : 𝒪[PadicAlgCl p]) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hp.out.pos
  have hzn : ‖z‖ ^ p = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hz]
  have hz1 : ‖z‖ ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (norm_nonneg z) hp.out.ne_zero).1 ?_
    rw [hzn]
    exact norm_natCast_p_lt_one.le
  exact ⟨⟨z, Valued.integer.mem_iff.2 hz1⟩, Subtype.ext (by simpa using hz)⟩

variable {ϖ : 𝒪[PadicAlgCl p]}

theorem norm_varpi_pow (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) :
    ‖(ϖ : PadicAlgCl p)‖ ^ p = ‖(p : PadicAlgCl p)‖ := by
  rw [← norm_pow, ← SubmonoidClass.coe_pow, hϖ]
  simp

theorem norm_varpi_pos (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) : 0 < ‖(ϖ : PadicAlgCl p)‖ := by
  refine (norm_nonneg _).lt_of_ne fun h ↦ ?_
  have := norm_varpi_pow hϖ
  rw [← h, zero_pow hp.out.ne_zero] at this
  exact norm_natCast_p_pos.ne this

theorem varpi_ne_zero (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) : ϖ ≠ 0 := by
  rintro rfl
  have := norm_varpi_pos hϖ
  simp at this

/-- The class of `ϖ = p^{1/p}` in `O/p` is a crystalline period datum. -/
theorem isCrisPeriod_mk (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) :
    IsCrisPeriod p (Ideal.Quotient.mk (pIdeal p) ϖ) where
  pow_eq_zero := by
    rw [← map_pow, hϖ, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  dvd_of_mul_eq_zero y hy := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, ← map_mul, mk_eq_zero_iff, Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul,
      norm_pow] at hy
    have e : ‖(ϖ : PadicAlgCl p)‖ ^ p =
        ‖(ϖ : PadicAlgCl p)‖ ^ (p - 1) * ‖(ϖ : PadicAlgCl p)‖ := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [← norm_varpi_pow hϖ, e] at hy
    have hyle : ‖(y : PadicAlgCl p)‖ ≤ ‖(ϖ : PadicAlgCl p)‖ :=
      le_of_mul_le_mul_left hy (pow_pos (norm_varpi_pos hϖ) _)
    obtain ⟨w, hw⟩ : ϖ ∣ y := Valued.integer.dvd_iff_norm_le.2 hyle
    exact ⟨Ideal.Quotient.mk _ w, by rw [hw, map_mul]⟩

/-- **The truncated crystalline period on `O_{ℚ̄_p}/p`**: `Fil^i = ϖ^i (O/p)` with `ϖ^p = p`, and
`φ_i(ϖ^i y) = (−1)^i y^p` for `0 ≤ i ≤ p − 1`. -/
noncomputable def crisPeriod (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) :
    FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p) :=
  crisTrunc (isCrisPeriod_mk hϖ)

theorem crisPeriod_mem_fil (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) {i : ℤ} {x : WildPeriod p} :
    x ∈ (crisPeriod hϖ).fil i ↔ ∃ y, Ideal.Quotient.mk (pIdeal p) ϖ ^ i.toNat * y = x :=
  crisTrunc_mem_fil

theorem crisPeriod_phi_eq (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) {i : ℤ} (hi : 0 ≤ i)
    (hip : i < p) {x z : WildPeriod p} (hxz : x = Ideal.Quotient.mk (pIdeal p) ϖ ^ i.toNat * z)
    (hx : x ∈ (crisPeriod hϖ).fil i) :
    (crisPeriod hϖ).phi i ⟨x, hx⟩ = (-1) ^ i.toNat * z ^ p :=
  crisTrunc_phi_eq hi hip hxz hx

/-! ## `G_{ℚ_p}` on the period -/

variable (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)

/-- If `σ` fixes `x^n` (`x ≠ 0`), then `σ x = x η` with `η ∈ O` an `n`-th root of unity. -/
theorem exists_galInteger_eq_mul_of_pow {x : 𝒪[PadicAlgCl p]} (hx : x ≠ 0) {n : ℕ}
    (hσx : σ ((x : PadicAlgCl p) ^ n) = (x : PadicAlgCl p) ^ n) :
    ∃ η : 𝒪[PadicAlgCl p], galInteger σ x = x * η ∧ η ^ n = 1 := by
  have hxK : (x : PadicAlgCl p) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  obtain ⟨η, hη⟩ : x ∣ galInteger σ x := by
    rw [Valued.integer.dvd_iff_norm_le, coe_galInteger_apply, AlgEquiv.norm_apply]
  have hηK : σ x = x * η := by
    rw [← coe_galInteger_apply, hη, Subring.coe_mul]
  refine ⟨η, hη, ?_⟩
  have h1 : (x : PadicAlgCl p) ^ n * (η : PadicAlgCl p) ^ n = (x : PadicAlgCl p) ^ n * 1 := by
    rw [← mul_pow, ← hηK, ← map_pow, hσx, mul_one]
  have h2 := mul_left_cancel₀ (pow_ne_zero _ hxK) h1
  exact Subtype.ext (by simpa using h2)

/-- `σ(ϖ) = v ϖ` in `O/p` with `v^p = 1`. -/
theorem exists_galWild_mk_varpi (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) :
    ∃ v : WildPeriod p, galWild σ (Ideal.Quotient.mk (pIdeal p) ϖ) =
      v * Ideal.Quotient.mk (pIdeal p) ϖ ∧ v ^ p = 1 := by
  obtain ⟨η, hσ, hη⟩ := exists_galInteger_eq_mul_of_pow σ (varpi_ne_zero hϖ) (n := p) (by
    rw [← SubmonoidClass.coe_pow, hϖ]
    simp)
  refine ⟨Ideal.Quotient.mk (pIdeal p) η, ?_, ?_⟩
  · rw [galWild_mk, hσ, map_mul, mul_comm]
  · rw [← map_pow, hη, map_one]

/-- **`σ ∈ G_{ℚ_p}` as an endomorphism of the truncated crystalline period**: its underlying map
is `galWild σ` (`crisPeriodGal_hom_apply`). -/
noncomputable def crisPeriodGal (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) :
    crisPeriod hϖ ⟶ crisPeriod hϖ :=
  crisTruncHom (galWild σ) (exists_galWild_mk_varpi σ hϖ).choose
    (exists_galWild_mk_varpi σ hϖ).choose_spec.1 (exists_galWild_mk_varpi σ hϖ).choose_spec.2

theorem crisPeriodGal_hom_apply (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) (x : WildPeriod p) :
    (crisPeriodGal σ hϖ).hom x = galWild σ x := rfl

end wild

end TauTrack.FontaineLaffaille
