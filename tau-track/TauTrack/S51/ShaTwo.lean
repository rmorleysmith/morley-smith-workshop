import TauTrack.S51.Rank389Exact
import TauTrack.S51.Rank5077Exact
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.EtaleTwoDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.GroupTheory.Index.NSmul
import Mathlib.Tactic

/-!
# S51 stage 9(e)(i): `Ш[2]` from an explicit Selmer count

TauCeti defines the Shafarevich–Tate group `W.sha` of an elliptic curve over a number field `K`
as the classes in `H¹(G_K, E(Kˢ))` that vanish at every completion, finite and infinite, and
proves that the `2`-descent sequence

`0 → E(K)/2E(K) → Sel₂(τ) → Ш[2] → 0`

is exact, where `Sel₂(τ)` is the cohomological `2`-Selmer group at all places. It also identifies
the cohomological `2`-Selmer group at the finite places of `𝓞 K` and at a family `Loc` of fields
with the explicit group `selmerGroup₂ (𝓞 K) Loc` of square classes in `(K[X]/(f))ˣ`.

This file joins the two. At all places the cohomological group is the intersection of the one at
the finite places and the one at the infinite places (`selmerGroup_place_eq_inf`), so its order is
the order of the explicit group with `Loc` the infinite completions
(`card_selmerGroup_two_place`). If that order is at most `2^r · #E(K)[2] = #(E(K)/2E(K))`, the
Kummer map onto `Sel₂` is a bijection, and exactness forces `Ш[2] = 0`
(`sha_torsionBy_two_eq_bot`). The exact descent identity
`#Sel₂ = 2^r · #E(K)[2] · #Ш[2]` is `card_selmerGroup₂_eq`.

The explicit counts of stage 9(d) hold for every auxiliary family `Loc`, so they give
`Ш(389a1)[2] = 0` and `Ш(5077a1)[2] = 0` for the short models of 389a1 and 5077a1.

## Main results

* `TauTrack.S51.ShaTwo.card_selmerGroup₂_eq`: `#Sel₂ = 2^r · #E(K)[2] · #Ш(E/K)[2]`.
* `TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot`: an explicit count `#Sel₂ ≤ 2^r · #E(K)[2]`
  gives `Ш(E/K)[2] = 0`.
* `TauTrack.S51.sha_torsionBy_two_curve389Model`, `TauTrack.S51.sha_torsionBy_two_curve5077Model`:
  `Ш[2] = 0` for 389a1 and 5077a1.
-/

open NumberField IsDedekindDomain TauCeti TauCeti.GlobalNumberFields Module
open scoped NumberField

namespace TauTrack.S51

namespace ShaTwo

variable {K : Type*} [Field K] [NumberField K]

/-- The completion of `K` at an infinite place `w`: the entry at `.inr w` of TauCeti's family
`Place.Completion` of all completions, which is `w.Completion`. The separate name fixes its field
and algebra instances as those of `Place.Completion`; matching them against the instances that
instance search finds on `w.Completion` directly is a slow unification. -/
def InfCompletion (w : InfinitePlace K) : Type _ := Place.Completion (K := K) (.inr w)

noncomputable instance (w : InfinitePlace K) : Field (InfCompletion w) :=
  Place.instFieldCompletion (.inr w)

noncomputable instance (w : InfinitePlace K) : Algebra K (InfCompletion w) :=
  Place.instAlgebraCompletion (.inr w)

variable (W : WeierstrassCurve K)

/-- **The `m`-Selmer group at all places is the intersection** of the one at the finite places
(the adic completions of `K` at the height-one primes of `𝓞 K`) and the one at the infinite
places. -/
theorem selmerGroup_place_eq_inf
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion) (m : ℕ) :
    W.selmerGroup τ m =
      W.selmerGroup (L := fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
          (fun v ↦ τ (.inl v)) m ⊓
        W.selmerGroup (L := InfCompletion) (fun w ↦ τ (.inr w)) m := by
  refine le_antisymm (le_inf (W.selmerGroup_le_comp τ m Sum.inl)
    (W.selmerGroup_le_comp τ m Sum.inr)) fun c hc => ?_
  obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.1 hc
  have h1' := (W.mem_shafarevichTateGroup_iff _).1 ((W.mem_selmerGroup_iff _ m).1 h1)
  have h2' := (W.mem_shafarevichTateGroup_iff _).1 ((W.mem_selmerGroup_iff _ m).1 h2)
  refine (W.mem_selmerGroup_iff τ m).2 ((W.mem_shafarevichTateGroup_iff τ).2 ?_)
  rintro (v | w)
  · exact h1' v
  · exact h2' w

variable [W.IsElliptic] [W.toAffine.IsCharNeTwoNF]

/-- **The cohomological `2`-Selmer group at all places has the order of the explicit one**, the
explicit local conditions being those at the infinite completions. -/
theorem card_selmerGroup_two_place (h2 : IsUnit ((2 : ℕ) : K))
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    Nat.card (W.selmerGroup τ 2) =
      Nat.card (W.toAffine.selmerGroup₂ (𝓞 K) (InfCompletion (K := K))) := by
  rw [selmerGroup_place_eq_inf W τ 2]
  exact Nat.card_congr (W.selmerGroupTwoMulEquivSelmerGroup₂ h2 (𝓞 K)
    InfCompletion (fun v ↦ τ (.inl v)) (fun w ↦ τ (.inr w))).toEquiv

omit [W.toAffine.IsCharNeTwoNF] in
/-- The order of `E(K)/2E(K)` is `2^r · #E(K)[2]`. -/
theorem card_quotient_two [DecidableEq K] :
    Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range) =
      2 ^ finrank ℤ W.toAffine.Point *
        Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker := by
  have := WeierstrassCurve.Affine.fg_point_of_numberField (W := W.toAffine)
  exact AddSubgroup.index_range_nsmul_of_fg W.toAffine.Point 2

/-- **The `2`-descent identity** `#Sel₂ = 2^r · #E(K)[2] · #Ш(E/K)[2]`, with `Sel₂` the explicit
`2`-Selmer group at the infinite completions. -/
theorem card_selmerGroup₂_eq [DecidableEq K] (h2 : IsUnit ((2 : ℕ) : K)) :
    Nat.card (W.toAffine.selmerGroup₂ (𝓞 K) (InfCompletion (K := K))) =
      2 ^ finrank ℤ W.toAffine.Point *
          Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker *
        Nat.card (AddSubgroup.torsionBy W.sha 2) := by
  let τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion :=
    fun _ ↦ IsSepClosed.lift
  have hsha : W.sha = W.shafarevichTateGroup τ := W.sha_eq_shafarevichTateGroup τ
  rw [← card_selmerGroup_two_place W h2 τ, ← card_quotient_two W, hsha]
  set f := W.selmerShaMap τ 2
  set g := W.kummerSelmerMap τ h2
  have hex : f.ker = g.range := by
    ext c
    exact W.exact_kummerSelmerMap_selmerShaMap τ h2 c
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f
      (W.selmerShaMap_surjective τ h2)).toEquiv, hex,
    Nat.card_congr (AddMonoidHom.ofInjective (W.kummerSelmerMap_injective τ h2)).toEquiv.symm]
  rfl

/-- **An explicit Selmer count gives `Ш[2] = 0`**: if the explicit `2`-Selmer group at the
infinite completions has order at most `2^r · #E(K)[2]`, then `Ш(E/K)[2] = 0`. -/
theorem sha_torsionBy_two_eq_bot [DecidableEq K] (h2 : IsUnit ((2 : ℕ) : K))
    (h : Nat.card (W.toAffine.selmerGroup₂ (𝓞 K) (InfCompletion (K := K))) ≤
      2 ^ finrank ℤ W.toAffine.Point *
        Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker) :
    AddSubgroup.torsionBy W.sha 2 = ⊥ := by
  have : Finite (AddSubgroup.torsionBy W.sha 2) := W.finite_torsionBy_sha 2
  let τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion :=
    fun _ ↦ IsSepClosed.lift
  have := W.finite_selmerGroup_place 2 τ
  -- `E(K)/2E(K)` injects into the finite Selmer group, so its order is positive
  have := Finite.of_injective _ (W.kummerSelmerMap_injective τ h2)
  have hpos : 0 < 2 ^ finrank ℤ W.toAffine.Point *
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker := by
    rw [← card_quotient_two W]
    exact Nat.card_pos
  rw [card_selmerGroup₂_eq W h2] at h
  have h1 : Nat.card (AddSubgroup.torsionBy W.sha 2) ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by rwa [mul_one]) hpos
  have : Subsingleton (AddSubgroup.torsionBy W.sha 2) := Finite.card_le_one_iff_subsingleton.1 h1
  exact AddSubgroup.eq_bot_of_subsingleton _

end ShaTwo

/-! ### `Ш[2] = 0` for 389a1 and 5077a1 -/

/-- **`Ш(389a1)[2] = 0`**, for the short model `y² = x³ + x² − 2x + 1/4` of 389a1: the explicit
count `#Sel₂ = 4 = 2² · 1` leaves no room for `Ш[2]`. -/
theorem sha_torsionBy_two_curve389Model : AddSubgroup.torsionBy curve389Model.sha 2 = ⊥ := by
  refine ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [card_selmerGroup₂_curve389Model_eq_four, finrank_point_curve389Model,
    card_ker_nsmul_two_curve389Model]
  norm_num

/-- **`Ш(5077a1)[2] = 0`**, for the short model `y² = x³ − 7x + 25/4` of 5077a1: the explicit
count `#Sel₂ = 8 = 2³ · 1` leaves no room for `Ш[2]`. -/
theorem sha_torsionBy_two_curve5077Model : AddSubgroup.torsionBy curve5077Model.sha 2 = ⊥ := by
  refine ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [card_selmerGroup₂_curve5077Model_eq_eight, finrank_point_curve5077Model,
    card_ker_nsmul_two_curve5077Model]
  norm_num

end TauTrack.S51
