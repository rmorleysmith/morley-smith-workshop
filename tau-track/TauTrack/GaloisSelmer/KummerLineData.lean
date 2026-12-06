import TauTrack.GaloisSelmer.KummerLine

/-!
# The Selmer line: data and the two examples (S74 §3j)

For `5.4.a.a` mod 13 (`ψ = ω⁹`) and `11.4.a.a` mod 61 (`ψ = ω⁵⁷`) the `ω⁻³` plane
`H¹(G_{ℚ,S}, κ(ψ))` is spanned by the Kummer classes `c₁`, `c₂` of
`W₁ = kummerW ℓ 4 P₁ ζ` and `W₂ = kummerW ℓ 4 P₂ ζ` (`KummerPlane.lean`). Here the Selmer group
strict at `ℓ` is located inside that plane: it is the line `⟨[x c₁ + c₂]⟩`, with `x = 3` for
`ℓ = 13` and `x = 31` for `ℓ = 61`.

The arithmetic input is one congruence each: `W₂ W₁ˣ gˡ ≡ 1` modulo `ℓ λ²`, `λ = 1 − ζ`, with
`g = 3` (`ℓ = 13`) and `g = 25` (`ℓ = 61`), written as `1 + ℓ (1 − ζ)² β(ζ)` modulo `ℓ²`. It is
checked by the kernel on lists of residues modulo `ℓ²` (`thirteen_line_lists`,
`sixtyOne_line_lists`; the `ℓ = 61` case is split into its two Kummer products, about eighty seconds
each).

## Main results

* `selmerH1_strict_five_four_nine`: `Sel_strict = ⟨[3 c₁ + c₂]⟩`, of order `13`.
* `selmerH1_strict_eleven_four_fiftySeven`: `Sel_strict = ⟨[31 c₁ + c₂]⟩`, of order `61`.
* `natCard_selmerH1_strict_five_four_nine`, `natCard_selmerH1_strict_eleven_four_fiftySeven`: the
  orders, with no hypothesis on a nonzero class.
-/

open NumberField TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology IsDedekindDomain

open scoped Pointwise IntermediateField

namespace TauTrack.GaloisSelmer

section Data

/-- `β` for `ℓ = 13`: `W₂ W₁³ 3¹³ = 1 + 13 (1 − ζ)² β(ζ)` modulo `169`. -/
def thirteenLineβ : List ℕ := [8, 10, 2, 10, 6, 9, 0, 5, 4, 4, 7, 0, 0]

/-- **The congruence for `ℓ = 13`**, on lists of residues modulo `169` and `ζ¹³ − 1`. -/
theorem thirteen_line_lists :
    lMulMod 13 169 (lMulMod 13 169 (lKummer 13 169 4 thirteenP₂)
      (lPow 13 169 6 (lKummer 13 169 4 thirteenP₁) 3)) (lPow 13 169 6 [3] 13) =
    lMod 169 (lAdd [1] (lMulMod 13 169 [13, 143, 13] thirteenLineβ)) := by
  decide +kernel

/-- `W₁ = kummerW 61 4 (1 + ζ)` modulo `61²` and `ζ⁶¹ − 1`. -/
def sixtyOneW₁ : List ℕ :=
  [2520, 1706, 1440, 3054, 2188, 654, 654, 1954, 494, 999, 3217, 1706, 3217, 3404, 135, 860,
    1954, 2188, 860, 2063, 419, 3404, 1440, 999, 419, 3337, 2063, 494, 3054, 135, 3337, 3337,
    135, 3054, 494, 2063, 3337, 419, 999, 1440, 3404, 419, 2063, 860, 2188, 1954, 860, 135,
    3404, 3217, 1706, 3217, 999, 494, 1954, 654, 654, 2188, 3054, 1440, 1706]

/-- `W₂ = kummerW 61 4 (η₀ − 1)` modulo `61²` and `ζ⁶¹ − 1`. -/
def sixtyOneW₂ : List ℕ :=
  [2468, 1346, 3352, 2614, 1895, 703, 703, 3571, 2993, 1239, 648, 1346, 648, 804, 3185, 878,
    3571, 1895, 878, 386, 449, 804, 3352, 1239, 449, 186, 386, 2993, 2614, 3185, 186, 186, 3185,
    2614, 2993, 386, 186, 449, 1239, 3352, 804, 449, 386, 878, 1895, 3571, 878, 3185, 804, 648,
    1346, 648, 1239, 2993, 3571, 703, 703, 1895, 2614, 3352, 1346]


/-- `β` for `ℓ = 61`: `W₂ W₁³¹ 25⁶¹ = 1 + 61 (1 − ζ)² β(ζ)` modulo `3721`. -/
def sixtyOneLineβ : List ℕ :=
  [6, 19, 45, 28, 12, 10, 22, 25, 35, 58, 31, 11, 2, 13, 54, 40, 17, 56, 40, 58, 56, 13, 44, 27,
    51, 20, 23, 33, 0, 58, 0, 9, 48, 44, 47, 23, 5, 28, 3, 52, 60, 48, 9, 37, 5, 25, 51, 46, 0,
    26, 59, 42, 38, 41, 35, 43, 4, 27, 7, 0, 0]

theorem sixtyOne_lKummer₁ : lKummer 61 3721 4 sixtyOneP₁ = sixtyOneW₁ := by
  decide +kernel

theorem sixtyOne_lKummer₂ : lKummer 61 3721 4 sixtyOneP₂ = sixtyOneW₂ := by
  decide +kernel

/-- **The congruence for `ℓ = 61`**, on lists of residues modulo `3721` and `ζ⁶¹ − 1`. -/
theorem sixtyOne_line_lists :
    lMulMod 61 3721 (lMulMod 61 3721 (lKummer 61 3721 4 sixtyOneP₂)
      (lPow 61 3721 6 (lKummer 61 3721 4 sixtyOneP₁) 31)) (lPow 61 3721 6 [25] 61) =
    lMod 3721 (lAdd [1] (lMulMod 61 3721 [61, 3599, 61] sixtyOneLineβ)) := by
  rw [sixtyOne_lKummer₁, sixtyOne_lKummer₂]
  decide +kernel

end Data

section Examples

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeThirteenLine : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOneLine : Fact (Nat.Prime 61) := ⟨by norm_num⟩

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- **`5.4.a.a` mod 13: the Selmer line.** With `S = {5, 13}`, `κ ≅ 𝔽₁₃` and `ψ = ω⁹`, let `c₁`,
`c₂` be Kummer cocycles of the `ω⁴`-projections `W₁`, `W₂` of `1 + ζ` and
`π = 2 + ζ² + ζ³ + ζ¹⁰ + ζ¹¹`. The Selmer group strict at `13` is the line `⟨[3 c₁ + c₂]⟩`, and it
has `13` elements: `W₂ W₁³ 3¹³ ≡ 1` modulo `13 λ²`. -/
theorem selmerH1_strict_five_four_nine {κ : Type} [Field κ] [CharP κ 13] [Finite κ]
    (hκ : Nat.card κ = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {13} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] {ζ : F₀} (hζ : IsPrimitiveRoot ζ 13) {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0)
    (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ 13 = algebraMap (𝓞 F₀) Ω (kummerW 13 4 thirteenP₁ hζ.toInteger))
    (hX₂ : X₂ ^ 13 = algebraMap (𝓞 F₀) Ω (kummerW 13 4 thirteenP₂ hζ.toInteger))
    (c₁ c₂ : Z1 G_S (CharMod ψ))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup, (c₁ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 13) κ (kummerLog 13 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup, (c₂ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 13) κ (kummerLog 13 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₂ n)) :
    selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ) =
      AddSubgroup.zmultiples ((3 • c₁ + c₂ : Z1 G_S (CharMod ψ)) : H1 G_S (CharMod ψ)) ∧
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ)) =
      13 := by
  have := finite_H1_charMod_rat S (finite_of_forall_natGenerator hS) ψ
  have ht := hζ.toInteger_isPrimitiveRoot
  obtain ⟨r, hr⟩ := exists_kummerW_mul_pow_eq (ℓ := 13) (m := 169) (by norm_num) (by norm_num)
    (x := 3) (g := 3) (d := 143) (by norm_num) (by norm_num) thirteenLineβ thirteen_line_lists
  refine selmerH1_strictAtCond_eq_zmultiples (by norm_num) ht (fun n hn ↦ ?_) τ
    (natCard_selmerH1_five_four_nine S hκ hS hψ τ (strictAtCond S 13 τ)
      fun _ hv ↦ ite_eq_left hv).1
    (thirteen_indep hζ) hX₁0 hX₂0 hX₁ hX₂ c₁ c₂ hc₁ hc₂ (by norm_num) thirteenLineβ r
    ((hr _ ht.pow_eq_one).trans (by push_cast; ring))
  rw [hψ, cycloPow_apply, cycloCharIn_apply,
    (mem_fixingSubgroup_iff_cycloCharMod (ℓ := 13)).1 hn]
  simp

/-- **The strict Selmer group of `5.4.a.a` mod 13 has `13` elements**, with no hypothesis on a
nonzero class: the Kummer cocycles exist (`exists_kummerClass`) and span the line. -/
theorem natCard_selmerH1_strict_five_four_nine {κ : Type} [Field κ] [CharP κ 13] [Finite κ]
    (hκ : Nat.card κ = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) (τ : ∀ v, SepClosureEmb ℚ v) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ)) =
      13 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω 13
  let F₀ : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {13} ℚ F₀ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField F₀ := IsCyclotomicExtension.numberField {13} ℚ F₀
  have : IsGalois ℚ F₀ := IsCyclotomicExtension.isGalois {13} ℚ F₀
  have hℓS : ∀ v ∉ S, ((13 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := fun v hv ↦
    natCast_notMem_asIdeal_rat (by norm_num) fun h ↦ hv ((hS v).2 (Or.inr h))
  have hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S :=
    le_maxUnramifiedOutside_iff.2 fun v hv Q _ _ ↦
      IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F₀ 13 (hℓS v hv) Q
  have hζ' := IsCyclotomicExtension.zeta_spec 13 ℚ F₀
  have ht := hζ'.toInteger_isPrimitiveRoot
  obtain ⟨X₁, hX₁0, hX₁, c₁, hc₁⟩ := exists_kummerClass hF₀S ht hℓS (a := 4) (j := 9)
    (by norm_num) hψ thirteenP₁ thirteenB₁ 1 one_ne_zero
    (evalSparse_mul_of_forall ht thirteen_cofactor₁)
    (fun v _ h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h)))
  obtain ⟨X₂, hX₂0, hX₂, c₂, hc₂⟩ := exists_kummerClass hF₀S ht hℓS (a := 4) (j := 9)
    (by norm_num) hψ thirteenP₂ thirteenB₂ 5 (by norm_num)
    (evalSparse_mul_of_forall ht thirteen_cofactor₂)
    (fun v hv ↦ by
      simpa using natCast_notMem_asIdeal_rat (v := v) (ℓ := 5) (by norm_num)
        fun h ↦ hv ((hS v).2 (Or.inl h)))
  exact (selmerH1_strict_five_four_nine S hκ hS hψ τ hζ' hX₁0 hX₂0 hX₁ hX₂ c₁ c₂ hc₁
    hc₂).2

/-- **`11.4.a.a` mod 61: the Selmer line.** With `S = {11, 61}`, `κ ≅ 𝔽₆₁` and `ψ = ω⁵⁷`, let `c₁`,
`c₂` be Kummer cocycles of the `ω⁴`-projections `W₁`, `W₂` of `1 + ζ` and
`η₀ − 1 = ζ + ζ¹¹ + ζ⁵⁰ + ζ⁶⁰ − 1`. The Selmer group strict at `61` is the line
`⟨[31 c₁ + c₂]⟩`, and it has `61` elements: `W₂ W₁³¹ 25⁶¹ ≡ 1` modulo `61 λ²`. -/
theorem selmerH1_strict_eleven_four_fiftySeven {κ : Type} [Field κ] [CharP κ 61] [Finite κ]
    (hκ : Nat.card κ = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {61} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] {ζ : F₀} (hζ : IsPrimitiveRoot ζ 61) {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0)
    (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ 61 = algebraMap (𝓞 F₀) Ω (kummerW 61 4 sixtyOneP₁ hζ.toInteger))
    (hX₂ : X₂ ^ 61 = algebraMap (𝓞 F₀) Ω (kummerW 61 4 sixtyOneP₂ hζ.toInteger))
    (c₁ c₂ : Z1 G_S (CharMod ψ))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup, (c₁ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 61) κ (kummerLog 61 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup, (c₂ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 61) κ (kummerLog 61 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₂ n)) :
    selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ) =
      AddSubgroup.zmultiples ((31 • c₁ + c₂ : Z1 G_S (CharMod ψ)) : H1 G_S (CharMod ψ)) ∧
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ)) =
      61 := by
  have := finite_H1_charMod_rat S (finite_of_forall_natGenerator hS) ψ
  have ht := hζ.toInteger_isPrimitiveRoot
  obtain ⟨r, hr⟩ := exists_kummerW_mul_pow_eq (ℓ := 61) (m := 3721) (by norm_num) (by norm_num)
    (x := 31) (g := 25) (d := 3599) (by norm_num) (by norm_num) sixtyOneLineβ sixtyOne_line_lists
  refine selmerH1_strictAtCond_eq_zmultiples (by norm_num) ht (fun n hn ↦ ?_) τ
    (natCard_selmerH1_eleven_four_fiftySeven S hκ hS hψ τ (strictAtCond S 61 τ)
      fun _ hv ↦ ite_eq_left hv).1
    (sixtyOne_indep hζ) hX₁0 hX₂0 hX₁ hX₂ c₁ c₂ hc₁ hc₂ (by norm_num) sixtyOneLineβ r
    ((hr _ ht.pow_eq_one).trans (by push_cast; ring))
  rw [hψ, cycloPow_apply, cycloCharIn_apply,
    (mem_fixingSubgroup_iff_cycloCharMod (ℓ := 61)).1 hn]
  simp

/-- **The strict Selmer group of `11.4.a.a` mod 61 has `61` elements**, with no hypothesis on a
nonzero class: the Kummer cocycles exist (`exists_kummerClass`) and span the line. -/
theorem natCard_selmerH1_strict_eleven_four_fiftySeven {κ : Type} [Field κ] [CharP κ 61]
    [Finite κ]
    (hκ : Nat.card κ = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) (τ : ∀ v, SepClosureEmb ℚ v) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ)) =
      61 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω 61
  let F₀ : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {61} ℚ F₀ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField F₀ := IsCyclotomicExtension.numberField {61} ℚ F₀
  have : IsGalois ℚ F₀ := IsCyclotomicExtension.isGalois {61} ℚ F₀
  have hℓS : ∀ v ∉ S, ((61 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := fun v hv ↦
    natCast_notMem_asIdeal_rat (by norm_num) fun h ↦ hv ((hS v).2 (Or.inr h))
  have hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S :=
    le_maxUnramifiedOutside_iff.2 fun v hv Q _ _ ↦
      IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F₀ 61 (hℓS v hv) Q
  have hζ' := IsCyclotomicExtension.zeta_spec 61 ℚ F₀
  have ht := hζ'.toInteger_isPrimitiveRoot
  obtain ⟨X₁, hX₁0, hX₁, c₁, hc₁⟩ := exists_kummerClass hF₀S ht hℓS (a := 4) (j := 57)
    (by norm_num) hψ sixtyOneP₁ sixtyOneB₁ 1 one_ne_zero
    (evalSparse_mul_of_forall ht sixtyOne_cofactor₁)
    (fun v _ h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h)))
  obtain ⟨X₂, hX₂0, hX₂, c₂, hc₂⟩ := exists_kummerClass hF₀S ht hℓS (a := 4) (j := 57)
    (by norm_num) hψ sixtyOneP₂ sixtyOneB₂ 11 (by norm_num)
    (evalSparse_mul_of_forall ht sixtyOne_cofactor₂)
    (fun v hv ↦ by
      simpa using natCast_notMem_asIdeal_rat (v := v) (ℓ := 11) (by norm_num)
        fun h ↦ hv ((hS v).2 (Or.inl h)))
  have := finite_H1_charMod_rat S (finite_of_forall_natGenerator hS) ψ
  obtain ⟨r, hr⟩ := exists_kummerW_mul_pow_eq (ℓ := 61) (m := 3721) (by norm_num) (by norm_num)
    (x := 31) (g := 25) (d := 3599) (by norm_num) (by norm_num) sixtyOneLineβ sixtyOne_line_lists
  refine (selmerH1_strictAtCond_eq_zmultiples (by norm_num) ht (fun n hn ↦ ?_) τ
    (natCard_selmerH1_eleven_four_fiftySeven S hκ hS hψ τ (strictAtCond S 61 τ)
      fun _ hv ↦ ite_eq_left hv).1
    (sixtyOne_indep hζ') hX₁0 hX₂0 hX₁ hX₂ c₁ c₂ hc₁ hc₂ (by norm_num) sixtyOneLineβ r
    ((hr _ ht.pow_eq_one).trans (by push_cast; ring))).2
  rw [hψ, cycloPow_apply, cycloCharIn_apply,
    (mem_fixingSubgroup_iff_cycloCharMod (ℓ := 61)).1 hn]
  simp

end Examples

end TauTrack.GaloisSelmer
