module

public import TauTrack.Corners.BSD99.Invariants
public import TauTrack.Kolyvagin.LocalTorsion
public import TauTrack.Szpiro.Tamagawa11
public import TauTrack.LocalTamagawa.DescentVanishing

/-!
# Kolyvagin's local condition for `E₉₉` at every place, for `p ∉ {2, 3, 11}`

Let `K` be an imaginary quadratic field in which `3` and `11` split (for instance `ℚ(√−2)`). For
every prime `p ≠ 2, 3, 11` and every finite place `w` of `K`, the descent classes of `E₉₉` over
ring class fields of conductor prime to `w` vanish at `w` (`descentClassesVanishAt_E99`). This is
the hypothesis `hloc` of `LocalTamagawa.kolyvagin_over_rat_of_sign_neg_one_of_vanishing`.

* **`w ∤ 33`**: good reduction (`Kolyvagin.descentClassesVanishAt_of_good`).
* **`w ∣ 3`**, type `I₀*`, `c₃ = 1`: `K_w ≅ ℚ₃`, and `E(ℚ₃)[p] = 0` for `p ≠ 3`. The model
  `y² − 3y = x³ + 3x² − 9` is minimal at `3` (`v₃(Δ) = 6`), its reduction is the cusp `y² = x³`,
  whose nonsingular points form a group of order `3` (`card_point_curve99_zmod_three`), and
  `[E(ℚ₃) : E₀(ℚ₃)] = c₃ = 1` (`tamagawaNumberAt_E99_place3`).
* **`w ∣ 11`**, type `I₁` nonsplit, `c₁₁ = 1`: `K_w ≅ ℚ₁₁`, and `E(ℚ₁₁)[p] = 0` for
  `p ∤ 2 · 3 · 11`: the nonsingular points of the reduction form a group of order
  `12 = 11 + 1` (`card_point_curve99_zmod_eleven`), and `c₁₁ = 1`.

Both local statements come from `Kolyvagin.LocalTorsion.eq_zero_of_nsmul_eq_zero_of_coprime`
(reduction is injective on torsion prime to the residue characteristic inside `E₀`, Silverman AEC
VII.3.1), carried to `K_w` along `ℚ_ℓ ≃ K_w` (`adicCompletionEquiv_of_jacobiSym_eq_one`).

The primes left out are those where these arguments stop: `p = 3` (the residue characteristic at
`w ∣ 3`, and `3 ∣ 12` at `w ∣ 11`) and `p = 11` (the residue characteristic at `w ∣ 11`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, VII.3.1 and VII.6.
* J. Tate, *Algorithm for determining the type of a singular fiber in an elliptic pencil* (1975).
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain NumberField ValuativeRel TauCeti TauTrack.Kolyvagin Polynomial
open TauTrack.Corners.Twists.Twist99 (curve99 E99 Δ_curve99)
open TauTrack.Szpiro.Places (place irreducible_natCast_place)
open scoped NumberField

namespace TauTrack.Corners.BSD99

/-! ### Tamagawa numbers at the places of `𝓞 ℚ` -/

/-- The prime `3`. -/
def primeThreeN : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- The prime `11`. -/
def primeElevenN : Nat.Primes := ⟨11, by norm_num⟩

/-- **Every integer of `ℚ_v` is congruent to a rational integer modulo a uniformiser**, at a
place of `𝓞 ℚ`. -/
theorem exists_intCast_dvd_sub_place (v : HeightOneSpectrum (𝓞 ℚ)) {ϖ : 𝒪[v.adicCompletion ℚ]}
    (hϖ : IsLocalRing.maximalIdeal 𝒪[v.adicCompletion ℚ] = Ideal.span {ϖ})
    (x : 𝒪[v.adicCompletion ℚ]) : ∃ n : ℤ, ϖ ∣ x - n := by
  obtain ⟨q, hq⟩ := (v.residueFieldEquivAdicCompletion (K := ℚ)).surjective
    (IsLocalRing.residue _ x)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : 𝓞 ℚ) = a :=
    ⟨Rat.ringOfIntegersEquiv a, by
      rw [← map_intCast Rat.ringOfIntegersEquiv.symm, Int.cast_id, RingEquiv.symm_apply_apply]⟩
  refine ⟨n, ?_⟩
  rw [HeightOneSpectrum.residueFieldEquivAdicCompletion_apply_mk] at hq
  have ha : (⟨_, v.algebraMap_mem_integer_adicCompletion (K := ℚ) (n : 𝓞 ℚ)⟩ :
      𝒪[v.adicCompletion ℚ]) = (n : 𝒪[v.adicCompletion ℚ]) := by
    apply Subtype.ext
    simp
  rw [ha] at hq
  have h0 : IsLocalRing.residue _ (x - (n : 𝒪[v.adicCompletion ℚ])) = 0 := by
    rw [map_sub, hq, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, hϖ, Ideal.mem_span_singleton] at h0
  exact h0

instance isElliptic_E99 : E99.IsElliptic :=
  TauTrack.LargeImage.isElliptic_Q curve99 (by rw [Δ_curve99]; norm_num)

/-- **`c₃(E₉₉) = 1`** at the place `3` of `𝓞 ℚ`: type `I₀*`, and the residue cubic
`T³ + T² − 1` has no root in `𝔽₃`. -/
theorem tamagawaNumberAt_E99_place3 : E99.tamagawaNumberAt (place primeThreeN) = 1 := by
  have h : Irreducible ((3 : ℕ) : 𝒪[(place primeThreeN).adicCompletion ℚ]) :=
    irreducible_natCast_place primeThreeN
  rw [TauTrack.Szpiro.Tamagawa.tamagawaNumberAt_eq_tateLocalIndex (place primeThreeN) (p := 3)
    Nat.prime_three h curve99 C3 isTateTerminal_C3]
  have hR := exists_intCast_dvd_sub_place (place primeThreeN) h.maximalIdeal_eq
  rw [tateLocalIndex_IStar_zero, add_eq_left, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨t, ht⟩ ↦ ?_⟩
  obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [mk_mem_tateCubicRoots_iff (b₂ := 1) (b₄ := 0) (b₆ := -1) h.ne_zero
    (by simp [C3_smul]) (by simp [C3_smul]) (by simp [C3_smul]; norm_num)] at ht
  exact Nat.Prime.not_dvd_eval_map_of_forall_ne_zero (p := 3) (f := X ^ 3 + X ^ 2 - C 1)
    Nat.prime_three h.not_isUnit hR
    (by simpa using (by decide : ∀ x : ZMod 3, x ^ 3 + x ^ 2 - 1 ≠ 0)) t₀
    (by convert ht using 1; simp; ring)

/-- **`c₁₁(E₉₉) = 1`** at the place `11` of `𝓞 ℚ`: type `I₁`. -/
theorem tamagawaNumberAt_E99_place11 : E99.tamagawaNumberAt (place primeElevenN) = 1 := by
  have h : Irreducible ((11 : ℕ) : 𝒪[(place primeElevenN).adicCompletion ℚ]) :=
    irreducible_natCast_place primeElevenN
  rw [TauTrack.Szpiro.Tamagawa.tamagawaNumberAt_eq_tateLocalIndex (place primeElevenN) (p := 11)
    (by norm_num) h curve99 C11 isTateTerminal_C11]
  exact tateLocalIndex_I_one

/-! ### The nonsingular points of the reductions -/

/-- **`#E_ns(𝔽₃) = 3`**: the reduction `y² = x³` is a cusp, and its nonsingular points are
`(t², t³)`, `t ≠ 0`, with the point at infinity. -/
theorem card_point_curve99_zmod_three :
    Nat.card (curve99.baseChange (ZMod 3)).toAffine.Point = 3 := by
  rw [@card_point_zmod_nonsingular 3 ⟨Nat.prime_three⟩ (curve99.baseChange (ZMod 3))]
  decide +kernel

/-- **`#E_ns(𝔽₁₁) = 12 = 11 + 1`**: nonsplit multiplicative reduction. -/
theorem card_point_curve99_zmod_eleven :
    Nat.card (curve99.baseChange (ZMod 11)).toAffine.Point = 12 := by
  rw [@card_point_zmod_nonsingular 11 ⟨by norm_num⟩ (curve99.baseChange (ZMod 11))]
  decide +kernel

/-! ### Local torsion at `3` and `11` -/

section LocalTorsionRat

attribute [-instance] DivisionRing.toRatAlgebra

/-- **`E₉₉(ℚ₃)[p] = 0`** for every prime `p ≠ 3`. -/
theorem eq_zero_of_nsmul_eq_zero_E99_place3 {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3)
    [DecidableEq ((place primeThreeN).adicCompletion ℚ)]
    (P : (curve99.map (Int.castRingHom ((place primeThreeN).adicCompletion ℚ))).toAffine.Point)
    (hP : p • P = 0) : P = 0 := by
  have hbase : (curve99.baseChange ℚ).baseChange ((place primeThreeN).adicCompletion ℚ) =
      curve99.map (Int.castRingHom ((place primeThreeN).adicCompletion ℚ)) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg curve99.map (RingHom.ext_int _ _)
  let e : ((curve99.baseChange ℚ).baseChange
      ((place primeThreeN).adicCompletion ℚ)).toAffine.Point ≃+
      (curve99.map (Int.castRingHom ((place primeThreeN).adicCompletion ℚ))).toAffine.Point :=
    AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hbase
  have hcop3 : p.Coprime 3 := (Nat.coprime_primes hp.out Nat.prime_three).mpr hp3
  apply e.symm.injective
  rw [map_zero]
  refine LocalTorsion.eq_zero_of_nsmul_eq_zero_of_coprime primeThreeN curve99
    (by rw [Δ_curve99]; decide) (fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      hp.out).mp h).symm) (by rw [tamagawaNumberAt_E99_place3]; exact Nat.coprime_one_right p)
    (eq_zero_of_nsmul_eq_zero_of_coprime_card _ (by
      rw [show primeThreeN = (⟨3, Nat.prime_three⟩ : Nat.Primes) from rfl]
      change p.Coprime (Nat.card (curve99.baseChange (ZMod 3)).toAffine.Point)
      rw [card_point_curve99_zmod_three]
      exact hcop3)) (e.symm P) (by rw [← map_nsmul, hP, map_zero])

/-- **`E₉₉(ℚ₁₁)[p] = 0`** for every prime `p ∤ 2 · 3 · 11`. -/
theorem eq_zero_of_nsmul_eq_zero_E99_place11 {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hp11 : p ≠ 11) [DecidableEq ((place primeElevenN).adicCompletion ℚ)]
    (P : (curve99.map (Int.castRingHom ((place primeElevenN).adicCompletion ℚ))).toAffine.Point)
    (hP : p • P = 0) : P = 0 := by
  have hbase : (curve99.baseChange ℚ).baseChange ((place primeElevenN).adicCompletion ℚ) =
      curve99.map (Int.castRingHom ((place primeElevenN).adicCompletion ℚ)) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg curve99.map (RingHom.ext_int _ _)
  let e : ((curve99.baseChange ℚ).baseChange
      ((place primeElevenN).adicCompletion ℚ)).toAffine.Point ≃+
      (curve99.map (Int.castRingHom ((place primeElevenN).adicCompletion ℚ))).toAffine.Point :=
    AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hbase
  have hcop12 : p.Coprime 12 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]
    exact (((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2).pow_right 2).mul_right
      ((Nat.coprime_primes hp.out Nat.prime_three).mpr hp3)
  apply e.symm.injective
  rw [map_zero]
  refine LocalTorsion.eq_zero_of_nsmul_eq_zero_of_coprime primeElevenN curve99
    (by rw [Δ_curve99]; decide) (fun h ↦ hp11 ((Nat.prime_dvd_prime_iff_eq primeElevenN.2
      hp.out).mp h).symm) (by rw [tamagawaNumberAt_E99_place11]; exact Nat.coprime_one_right p)
    (eq_zero_of_nsmul_eq_zero_of_coprime_card _ (by
      change p.Coprime (Nat.card (curve99.baseChange (ZMod 11)).toAffine.Point)
      rw [card_point_curve99_zmod_eleven]
      exact hcop12)) (e.symm P) (by rw [← map_nsmul, hP, map_zero])

end LocalTorsionRat

/-! ### The local condition at every place of `K` -/

/-- **Kolyvagin's local condition for `E₉₉` at every finite place** of a quadratic Galois field
`K` in which `3` and `11` split, for every prime `p ≠ 2, 3, 11`. -/
theorem descentClassesVanishAt_E99 {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : Module.finrank ℚ K = 2) (h3 : jacobiSym (NumberField.discr K) 3 = 1)
    (h11 : jacobiSym (NumberField.discr K) 11 = 1)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp11 : p ≠ 11)
    (w : HeightOneSpectrum (𝓞 K)) : DescentClassesVanishAt E99 p w := by
  refine LocalTamagawa.descentClassesVanishAt_of_good_or_torsion_or_vanishing hK E99 w ?_
  set q := Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) with hq_def
  have hw_of (r : Nat.Primes) (hr : q = r) : w.under (𝓞 ℚ) = place r :=
    Rat.HeightOneSpectrum.primesEquiv.injective
      (hr.trans (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply r).symm)
  have hpw (hpq : p ≠ (q : ℕ)) : (p : 𝓀[w.adicCompletion K]) ≠ 0 := fun hp0 ↦
    hpq (primesEquiv_under_eq_of_residue_natCast_eq_zero hp0).symm
  by_cases hq3 : q = primeThreeN
  · right; left
    refine ⟨hpw (by rw [hq3]; exact hp3), fun Q hQ ↦ ?_⟩
    let _ : DecidableEq ((place primeThreeN).adicCompletion ℚ) := Classical.decEq _
    exact eq_zero_of_nsmul_eq_zero_of_ringEquiv curve99
      (adicCompletionEquiv_of_jacobiSym_eq_one hK primeThreeN (by decide) h3 w (hw_of _ hq3))
      (eq_zero_of_nsmul_eq_zero_E99_place3 hp3) Q hQ
  by_cases hq11 : q = primeElevenN
  · right; left
    refine ⟨hpw (by rw [hq11]; exact hp11), fun Q hQ ↦ ?_⟩
    let _ : DecidableEq ((place primeElevenN).adicCompletion ℚ) := Classical.decEq _
    exact eq_zero_of_nsmul_eq_zero_of_ringEquiv curve99
      (adicCompletionEquiv_of_jacobiSym_eq_one hK primeElevenN (by decide) h11 w (hw_of _ hq11))
      (eq_zero_of_nsmul_eq_zero_E99_place11 hp2 hp3 hp11) Q hQ
  · left
    refine hasGoodReduction_over_K_of_not_dvd curve99 w ?_
    rw [Δ_curve99]
    intro hdvd
    have hqp : (q : ℕ).Prime := q.2
    have hdvd' : (q : ℕ) ∣ 8019 := by
      have h' := Int.natCast_dvd.mp hdvd
      norm_num at h'
      exact h'
    have h8019 : (8019 : ℕ) = 3 ^ 6 * 11 := by norm_num
    rw [h8019] at hdvd'
    rcases (Nat.Prime.dvd_mul hqp).mp hdvd' with h | h
    · exact hq3 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp
        (hqp.dvd_of_dvd_pow h)))
    · exact hq11 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hqp primeElevenN.2).mp h))

end TauTrack.Corners.BSD99
