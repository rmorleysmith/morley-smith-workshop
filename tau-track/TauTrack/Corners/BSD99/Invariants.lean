module

public import TauTrack.Corners.Twists.Twist99
public import TauTrack.S56.BSD27Local
public import TauTrack.S48.Tamagawa11
public import TauTrack.GenusOneBSD.PrimeLevelInvariants

/-!
# Tamagawa numbers and torsion of `E₉₉ : y² − 3y = x³ + 3x² − 9`

`Δ(E₉₉) = −3⁶·11`, so `E₉₉` has good reduction away from 3 and 11.

* **`c₃ = 1`, type `I₀*`** (`tamagawaNumberAt_E99_primeThree`). The change `(1, 0, 0, 6)` gives
  `y² + 9y = x³ + 3x² − 27`, the normal form of Step 6 of Tate's algorithm: `3 ∣ a₂`, `3² ∣ a₃`,
  `3³ ∣ a₆`, and the cubic `T³ + 3T² − 27` has discriminant `−3⁶·23`, not divisible by `3⁷`. The
  residue cubic `T³ + T² − 1` has no root in `𝔽₃`, so none of the three non-identity components
  of the special fibre is defined over `𝔽₃`: `c₃ = 1 + #{roots in 𝔽₃} = 1`.
* **`c₁₁ = 1`, type `I₁`** (`tamagawaNumberAt_E99_primeEleven`): the change `(1, 9, 0, 7)` moves
  the node `(9, 7)` modulo 11 to the origin, and `v₁₁(Δ) = 1`.
* **`∏_p c_p = 1`** (`tamagawaProduct_E99`).
* **`E₉₉(ℚ)_tors = 0`** (`card_torsion_E99`): `#E₉₉(𝔽₅) = 7` and `#E₉₉(𝔽₇) = 10` are coprime,
  and the torsion injects into both reductions.

The residue fields of `ℚ₃` are reached through TauCeti's identification of the residue field of
`ℚ_v` with `ℤ/v` (`residueFieldEquivAdicCompletion`): every integer of `ℚ_v` is congruent to a
rational integer modulo a uniformiser (`exists_intCast_dvd_sub`).

Classical source: Tate, *Algorithm for determining the type of a singular fiber in an elliptic
pencil* (1975); the values agree with PARI's `elllocalred`
(`scripts/numerics/corners/bsd99/bsd99_invariants.py`).
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti Polynomial
open scoped WithZero

namespace TauTrack.Corners.BSD99

open TauTrack.Corners.Twists.Twist99
open TauTrack.S48 (exists_integer_adicCompletion primeEleven primeEleven_asIdeal
  eq_primeEleven_of_mem irreducible_eleven_integer)
open TauTrack.S56 (primeThree primeThree_asIdeal eq_primeThree_of_mem irreducible_three_integer)

/-- The algebra structure `ℚ → ℚ_v` of the completion. -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletion99
    (v : HeightOneSpectrum ℤ) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

local instance finiteQuotientInt99 (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-! ### Generic facts at a prime of `ℤ` -/

/-- **Every integer of `ℚ_v` is congruent to a rational integer modulo a uniformiser.** -/
theorem exists_intCast_dvd_sub (v : HeightOneSpectrum ℤ) {ϖ : 𝒪[v.adicCompletion ℚ]}
    (hϖ : IsLocalRing.maximalIdeal 𝒪[v.adicCompletion ℚ] = Ideal.span {ϖ})
    (x : 𝒪[v.adicCompletion ℚ]) : ∃ n : ℤ, ϖ ∣ x - n := by
  obtain ⟨q, hq⟩ := (v.residueFieldEquivAdicCompletion (K := ℚ)).surjective
    (IsLocalRing.residue _ x)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨a, ?_⟩
  rw [HeightOneSpectrum.residueFieldEquivAdicCompletion_apply_mk] at hq
  have ha : (⟨algebraMap ℤ (v.adicCompletion ℚ) a,
      v.algebraMap_mem_integer_adicCompletion (K := ℚ) a⟩ : 𝒪[v.adicCompletion ℚ]) =
      (a : 𝒪[v.adicCompletion ℚ]) := by
    apply Subtype.ext
    simp
  rw [ha] at hq
  have h0 : IsLocalRing.residue _ (x - (a : 𝒪[v.adicCompletion ℚ])) = 0 := by
    rw [map_sub, hq, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, hϖ, Ideal.mem_span_singleton] at h0
  exact h0

/-- **Good reduction gives `c_v = 1`**: an integral model whose discriminant is a unit at `v`. -/
theorem tamagawaNumberAt_eq_one_of_Δ_notMem (W : WeierstrassCurve ℤ) (v : HeightOneSpectrum ℤ)
    (hv : W.Δ ∉ v.asIdeal) : (W.baseChange ℚ).tamagawaNumberAt v = 1 := by
  have hI : IsIntegral 𝒪[v.adicCompletion ℚ]
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)) := by
    refine isIntegral_of_exists_lift _ ?_ ?_ ?_ ?_ ?_ <;>
      simpa [WeierstrassCurve.baseChange, eq_intCast] using
        exists_integer_adicCompletion v _
  have hΔ' : v.valuation ℚ (W.baseChange ℚ).Δ = 1 := by
    have h1 : (W.baseChange ℚ).Δ = algebraMap ℤ ℚ W.Δ := by
      rw [show (W.baseChange ℚ).Δ = (W.map (algebraMap ℤ ℚ)).Δ from rfl, map_Δ]
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact hv
  have hE : (integralModel 𝒪[v.adicCompletion ℚ]
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic := by
    rw [isElliptic_iff]
    exact (isUnit_integer_adicCompletion_iff_valuation_eq_one ℤ v
      (by rw [integralModel_Δ_eq, show ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).Δ =
        ((W.baseChange ℚ).map (algebraMap ℚ (v.adicCompletion ℚ))).Δ from rfl, map_Δ])).mpr hΔ'
  have : ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).HasGoodReduction
      𝒪[v.adicCompletion ℚ] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ _ _).2 ((isElliptic_iff _).1 hE)
  exact (W.baseChange ℚ).tamagawaNumberAt_eq_one_of_hasGoodReduction v

/-- **The Tamagawa number at `v` is Tate's local index** of an integral equation on which the
algorithm stops after a change of variables over `ℤ`, when `p` is a uniformiser at `v`. -/
theorem tamagawaNumberAt_eq_tateLocalIndex_int (W : WeierstrassCurve ℤ)
    [(W.baseChange ℚ).IsElliptic] (v : HeightOneSpectrum ℤ) {p : ℕ} (hp : p.Prime)
    (h : Irreducible (p : 𝒪[v.adicCompletion ℚ])) (C₀ : VariableChange ℤ) {s : ReductionSymbol}
    (hW : (C₀ • W).IsTateTerminal (p : ℤ) s) :
    (W.baseChange ℚ).tamagawaNumberAt v =
      ((C₀ • W).map (Int.castRingHom 𝒪[v.adicCompletion ℚ])).tateLocalIndex
        (p : 𝒪[v.adicCompletion ℚ]) s := by
  classical
  let Kv := v.adicCompletion ℚ
  let O := 𝒪[v.adicCompletion ℚ]
  let W₀ : WeierstrassCurve O := (C₀ • W).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(p : O)} := h.maximalIdeal_eq
  have hW' : W₀.baseChange Kv = (C₀.map (algebraMap ℤ Kv)) • ((W.baseChange ℚ).baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, e1, e2,
      map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C₀.map (algebraMap ℤ Kv)), ← hW']
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (v.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[v.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField (valuation (v.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[v.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW']
    infer_instance
  have hdvd := hp.pow_dvd_intCast_iff (R := O) (.of_ne_zero h.ne_zero) h.not_isUnit
  have htermO : W₀.IsTateTerminal (p : O) s := by
    have h' := (isTateTerminal_map_iff (W := C₀ • W) (ϖ := (p : ℤ))
      (Int.castRingHom O) (s := s) (fun n x ↦ by simpa using hdvd n x)).2 hW
    simpa [W₀] using h'
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal (p : O) s := by
    rw [hint]
    exact htermO
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv) (valuation (v.adicCompletion ℚ)) hϖ
    (s := s) hterm]
  change (integralModel O (W₀.baseChange Kv)).tateLocalIndex (p : O) s =
    W₀.tateLocalIndex (p : O) s
  rw [hint]

/-! ### Good reduction away from 3 and 11 -/

/-- **`c_v(E₉₉) = 1` for `v ∌ 3, 11`.** -/
theorem tamagawaNumberAt_E99_of_notMem (v : HeightOneSpectrum ℤ) (h3 : (3 : ℤ) ∉ v.asIdeal)
    (h11 : (11 : ℤ) ∉ v.asIdeal) : E99.tamagawaNumberAt v = 1 := by
  refine tamagawaNumberAt_eq_one_of_Δ_notMem curve99 v fun h ↦ ?_
  rw [Δ_curve99_eq, neg_mem_iff, pow_one] at h
  rcases v.isPrime.mem_or_mem h with h | h
  · exact h11 h
  · exact h3 (v.isPrime.mem_of_pow_mem 6 h)

/-! ### The prime 3: type `I₀*` -/

/-- The change of variables `(1, 0, 0, 6)`: `y² − 3y = x³ + 3x² − 9` becomes
`y² + 9y = x³ + 3x² − 27`. -/
def C3 : VariableChange ℤ := ⟨1, 0, 0, 6⟩

theorem C3_smul : C3 • curve99 = ⟨0, 3, 9, 0, -27⟩ := by
  ext <;> simp [C3, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆]

/-- **Tate's algorithm stops at `I₀*` at 3**: the cubic `T³ + 3T² − 27` has discriminant
`−3⁶·23`. -/
theorem isTateTerminal_C3 : (C3 • curve99).IsTateTerminal ((3 : ℕ) : ℤ) (.IStar 0) := by
  rw [C3_smul, isTateTerminal_IStar_zero]
  simp only [Cubic.discr]
  norm_num

theorem irreducible_natCast_three :
    Irreducible ((3 : ℕ) : 𝒪[primeThree.adicCompletion ℚ]) := by
  rw [Nat.cast_ofNat]
  exact irreducible_three_integer

/-- **`c₃(E₉₉) = 1`**: the residue cubic `T³ + T² − 1` has no root in `𝔽₃`. -/
theorem tamagawaNumberAt_E99_primeThree : E99.tamagawaNumberAt primeThree = 1 := by
  rw [tamagawaNumberAt_eq_tateLocalIndex_int curve99 primeThree Nat.prime_three
    irreducible_natCast_three C3 isTateTerminal_C3]
  have h := irreducible_natCast_three
  have hR := exists_intCast_dvd_sub primeThree h.maximalIdeal_eq
  rw [tateLocalIndex_IStar_zero, add_eq_left, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨t, ht⟩ ↦ ?_⟩
  obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [mk_mem_tateCubicRoots_iff (b₂ := 1) (b₄ := 0) (b₆ := -1) h.ne_zero
    (by simp [C3_smul]) (by simp [C3_smul]) (by simp [C3_smul]; norm_num)] at ht
  exact Nat.Prime.not_dvd_eval_map_of_forall_ne_zero (p := 3) (f := X ^ 3 + X ^ 2 - C 1)
    Nat.prime_three h.not_isUnit hR
    (by simpa using (by decide : ∀ x : ZMod 3, x ^ 3 + x ^ 2 - 1 ≠ 0)) t₀
    (by convert ht using 1; simp; ring)

/-! ### The prime 11: type `I₁` -/

/-- The change of variables `(1, 9, 0, 7)` moving the node `(9, 7)` modulo 11 to the origin:
`y² + 11y = x³ + 30x² + 297x + 935`. -/
def C11 : VariableChange ℤ := ⟨1, 9, 0, 7⟩

/-- **Tate's algorithm stops at `I₁` at 11**: `11 ∣ a₃, a₄, a₆`, `11 ∤ b₂ = 120`,
`v₁₁(Δ) = 1`. -/
theorem isTateTerminal_C11 : (C11 • curve99).IsTateTerminal ((11 : ℕ) : ℤ) (.I 1) := by
  simp only [C11, isTateTerminal_I_add_one, variableChange_def, Δ, b₂, b₄, b₆, b₈]
  norm_num

theorem irreducible_natCast_eleven' :
    Irreducible ((11 : ℕ) : 𝒪[primeEleven.adicCompletion ℚ]) := by
  rw [Nat.cast_ofNat]
  exact irreducible_eleven_integer

/-- **`c₁₁(E₉₉) = 1`**: type `I₁`. -/
theorem tamagawaNumberAt_E99_primeEleven : E99.tamagawaNumberAt primeEleven = 1 := by
  rw [tamagawaNumberAt_eq_tateLocalIndex_int curve99 primeEleven (by norm_num)
    irreducible_natCast_eleven' C11 isTateTerminal_C11]
  exact tateLocalIndex_I_one

/-! ### The Tamagawa product -/

theorem primeThree_ne_primeEleven : primeThree ≠ primeEleven := by
  intro h
  have h3 : (3 : ℤ) ∈ primeEleven.asIdeal := h ▸ (by
    rw [primeThree_asIdeal]
    exact Ideal.mem_span_singleton_self 3)
  rw [primeEleven_asIdeal, Ideal.mem_span_singleton] at h3
  norm_num at h3

/-- **`∏_p c_p(E₉₉) = 1`.** -/
theorem tamagawaProduct_E99 : E99.tamagawaProduct (R := ℤ) = 1 := by
  classical
  rw [tamagawaProduct_eq_prod _ {primeThree, primeEleven} fun v hv ↦
    tamagawaNumberAt_E99_of_notMem v
      (fun h ↦ hv (by simp [eq_primeThree_of_mem v h]))
      (fun h ↦ hv (by simp [eq_primeEleven_of_mem v h])),
    Finset.prod_pair primeThree_ne_primeEleven, tamagawaNumberAt_E99_primeThree,
    tamagawaNumberAt_E99_primeEleven, mul_one]

/-! ### The rational torsion -/

theorem curve99_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve99.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 - 3 * y = x ^ 3 + 3 * x ^ 2 - 9 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

theorem card_point_curve99_zmod (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ curve99.Δ) :
    Nat.card (curve99.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Nat.card {xy : ZMod p × ZMod p //
        xy.2 ^ 2 - 3 * xy.2 = xy.1 ^ 3 + 3 * xy.1 ^ 2 - 9} + 1 := by
  have : (curve99.map (Int.castRingHom (ZMod p))).IsElliptic := by
    rw [isElliptic_iff, map_Δ]
    refine (Ne.isUnit fun h ↦ hp ?_)
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod p × ZMod p ↦
      curve99_equation_iff p xy.1 xy.2)]

theorem card_point_curve99_zmod_five :
    Nat.card (curve99.map (Int.castRingHom (ZMod 5))).toAffine.Point = 7 := by
  rw [@card_point_curve99_zmod 5 ⟨by norm_num⟩ (by rw [Δ_curve99]; norm_num),
    Nat.card_eq_fintype_card]
  decide

theorem card_point_curve99_zmod_seven :
    Nat.card (curve99.map (Int.castRingHom (ZMod 7))).toAffine.Point = 10 := by
  rw [@card_point_curve99_zmod 7 ⟨by norm_num⟩ (by rw [Δ_curve99]; norm_num),
    Nat.card_eq_fintype_card]
  decide

/-- **`E₉₉(ℚ)_tors = 0`**: `#E₉₉(𝔽₅) = 7` and `#E₉₉(𝔽₇) = 10` are coprime. -/
theorem card_torsion_E99 : Nat.card (AddCommGroup.torsion E99.toAffine.Point) = 1 := by
  have h5 : Nat.card (AddCommGroup.torsion E99.toAffine.Point) ∣ 7 := by
    rw [← card_point_curve99_zmod_five]
    exact TauTrack.GenusOneBSD.card_torsion_dvd_card_zmod curve99 (q := 5) (by norm_num)
      (by norm_num) (by rw [Δ_curve99]; norm_num)
  have h7 : Nat.card (AddCommGroup.torsion E99.toAffine.Point) ∣ 10 := by
    rw [← card_point_curve99_zmod_seven]
    exact TauTrack.GenusOneBSD.card_torsion_dvd_card_zmod curve99 (q := 7) (by norm_num)
      (by norm_num) (by rw [Δ_curve99]; norm_num)
  exact Nat.dvd_one.mp (by simpa using Nat.dvd_gcd h5 h7)

end TauTrack.Corners.BSD99
