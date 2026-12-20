module

public import TauTrack.S51.ShaTwo
public import TauTrack.S56.ShaTransfer

/-!
# `Ш[2] = 0` on the Cremona models of 37a1, 389a1, 5077a1; `Ш[n]` along an isogeny

S51 (`ShaTwo.lean`) proves `Ш[2] = 0` from explicit `2`-Selmer counts on the short models
`y² = x³ − x + 1/4`, `y² = x³ + x² − 2x + 1/4`, `y² = x³ − 7x + 25/4`. The Cremona (minimal)
equations `y² + y = x³ − x`, `y² + y = x³ + x² − 2x`, `y² + y = x³ − 7x + 6` are carried to them by
`y ↦ y − 1/2` (`variableChange37`, `variableChange389`, `variableChange5077`), and a change of
variables induces an isomorphism on `Ш` (S56 `ShaTransfer`).

* `sha_torsionBy_two_curve37a1`, `sha_torsionBy_two_curve389a1`,
  `sha_torsionBy_two_curve5077a1`: **`Ш[2] = 0` for the Cremona models**, as TauCeti's BSD
  statement reads `Ш` (`WeierstrassCurve.sha`).

For an isogeny `f : W₁ → W₂` of degree `d` over a number field, `f ∘ f̂ = [d]` and `f̂ ∘ f = [d]`
on `Ш` (TauCeti `Hom.shaMap_dual_shaMap`, `Hom.dual_shaMap_shaMap`). So for `n` prime to `d` a
class of `Ш(W₂)[n]` is killed by `n` and by `d` once `Ш(W₁)[n] = 0` (Silverman X.4 `[memory]`):

* `eq_zero_of_nsmul_of_coprime`: `n • c = 0`, `d • c = 0`, `gcd(n, d) = 1` give `c = 0`.
* `torsionBy_sha_eq_bot_of_hom`: **`Ш(W₁)[n] = 0 → Ш(W₂)[n] = 0` for `gcd(n, deg f) = 1`.**
* `torsionBy_sha_eq_bot_of_hom_dual`: the same from `W₂` to `W₁`.

No named inputs.

(S77, 7 Dec 2026)
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Isogeny TauCeti.WorkedExamples

namespace TauTrack.BSDLadder

open TauTrack.S51 TauTrack.S56

/-! ### Cremona models -/

/-- **`Ш(37a1)[2] = 0`** for the Cremona model `y² + y = x³ − x`. -/
theorem sha_torsionBy_two_curve37a1 :
    AddSubgroup.torsionBy (curve37a1.baseChange ℚ).sha 2 = ⊥ :=
  ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange37 variableChange37_smul 2
    sha_torsionBy_two_curve37Model

/-- **`Ш(389a1)[2] = 0`** for the Cremona model `y² + y = x³ + x² − 2x`. -/
theorem sha_torsionBy_two_curve389a1 :
    AddSubgroup.torsionBy (curve389a1.baseChange ℚ).sha 2 = ⊥ :=
  ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange389 variableChange389_smul 2
    sha_torsionBy_two_curve389Model

/-- **`Ш(5077a1)[2] = 0`** for the Cremona model `y² + y = x³ − 7x + 6`. -/
theorem sha_torsionBy_two_curve5077a1 :
    AddSubgroup.torsionBy (curve5077a1.baseChange ℚ).sha 2 = ⊥ :=
  ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange5077
    variableChange5077_smul 2 sha_torsionBy_two_curve5077Model

/-! ### `Ш[n]` along an isogeny of degree prime to `n` -/

/-- An element killed by two coprime integers is zero. -/
theorem eq_zero_of_nsmul_of_coprime {G : Type*} [AddCommGroup G] {n d : ℕ} (hnd : n.Coprime d)
    {c : G} (hn : n • c = 0) (hd : d • c = 0) : c = 0 := by
  have h : addOrderOf c ∣ 1 := hnd.gcd_eq_one ▸
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hn) (addOrderOf_dvd_of_nsmul_eq_zero hd)
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp h)

section Isogeny

variable {K : Type*} [Field K] [NumberField K] {W₁ W₂ : WeierstrassCurve K}
  [W₁.IsElliptic] [W₂.IsElliptic]

/-- **`Ш[n]` vanishes on the target of an isogeny of degree prime to `n` if it vanishes on the
source**: for `c ∈ Ш(W₂)[n]`, `f̂(c) ∈ Ш(W₁)[n] = 0`, so `deg f · c = f(f̂(c)) = 0`. -/
theorem torsionBy_sha_eq_bot_of_hom (f : Hom W₁.toAffine W₂.toAffine) {n : ℕ}
    (hn : n.Coprime f.degree) (h : AddSubgroup.torsionBy W₁.sha n = ⊥) :
    AddSubgroup.torsionBy W₂.sha n = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun c hc ↦ ?_
  rw [AddSubgroup.torsionBy.nsmul_iff] at hc
  have hd : f.dual.shaMap c ∈ AddSubgroup.torsionBy W₁.sha n := by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, hc, map_zero]
  rw [h, AddSubgroup.mem_bot] at hd
  have hdeg : f.degree • c = 0 := by rw [← Hom.shaMap_dual_shaMap, hd, map_zero]
  exact eq_zero_of_nsmul_of_coprime hn hc hdeg

/-- The same transfer from the target to the source, through the dual isogeny. -/
theorem torsionBy_sha_eq_bot_of_hom_dual (f : Hom W₁.toAffine W₂.toAffine) {n : ℕ}
    (hn : n.Coprime f.degree) (h : AddSubgroup.torsionBy W₂.sha n = ⊥) :
    AddSubgroup.torsionBy W₁.sha n = ⊥ :=
  torsionBy_sha_eq_bot_of_hom f.dual (by rwa [Hom.degree_dual]) h

end Isogeny

end TauTrack.BSDLadder
