module

public import TauTrack.FontaineLaffaille.RankTwoInertia
public import TauTrack.S73.RibetWalk
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic

/-!
# From `T*(E)` to S74's `ResSplit`: the Fontaine–Laffaille input reduced to the comparison

S74 (§3b) reads `FLSplit` on the Galois side through a cited Fontaine–Laffaille functor: an
extension with Galois sub `1` and quotient `ω^j` coming from a crystalline lattice splits. On our
period `crisPeriod` the functor and its splitting are theorems
(`exists_galois_retraction_of_ker_le_fil`).
What remains cited is the comparison: the reduction of the lattice is `T*(E) = Hom(E, crisPeriod)`
as a Galois module, for an FL module `E` in `FLSplit`'s orientation. Here that comparison is the
only input, and the conclusion is S74's `ResSplit`, the condition `ribet_class_selmer` turns into
the vanishing of the local restriction of the Ribet class.

* **`resSplit_of_stable_addSubgroup`**: if `k = O/ϖ` is a prime field and an additive subgroup
  `B ⊆ k²`, stable under the reduction of `σ`, meets the line `k e₀` only in `0` and is nonzero,
  then the reduction of `σ` splits (`ResSplit σ`).
* **`resSplit_of_flComparison`**: let `E` satisfy `FLSplit`'s hypotheses onto `M_j(u)`
  (`0 ≤ j ≤ p − 2`, `u ≠ 0`), and let `Φ : k² ≃ T*(E)` be additive and equivariant along
  `κ : H → G_{ℚ_p}`, with `#k = p`. Then `ResSplit σ`. The stable pieces `T*(q)(T*(M_j(u)))`
  and `ker r` of `exists_galois_retraction_of_ker_le_fil` are both nonzero (`#T*(E) = p²`,
  `#T*(M_j(u)) = p`) and meet in `0`, so one of them meets `k e₀` only in `0`.
* **`not_resSplit_of_flComparison`**: the converse direction. If instead `Φ : k² ≃ T*(M)` for the
  extension `M` with `c ≠ 0` (`1 ≤ j ≤ p − 2`), and `κ` reaches all of inertia, then the
  reduction does not split: a split gives an inertia-stable line of `T*(M)` restricting
  nontrivially to `M_0(u₀)`, against `not_exists_inertia_splitting`.

Classical: Fontaine–Laffaille (1982), the comparison `T_cris(L)/ℓ ≅ T*(L ⊗ 𝔽_ℓ)` for lattices
with Hodge–Tate weights in `[0, ℓ − 2]`, and `A_cris/(p, Fil^p)` as the period (cited).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing Matrix
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer TauTrack.S73.RibetWalk

section split

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖO : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O

/-- **A stable subgroup off the line `k e₀` splits the reduction.** Take `w ∈ B` nonzero, so
`w₁ ≠ 0`. For each `h`, `σ̄(h) w − s w ∈ B` with `s = (σ̄(h) w)₁ / w₁` (an integer, as `k` is a
prime field) has second coordinate `0`, so it is `0`: `w` is an eigenvector. -/
theorem resSplit_of_stable_addSubgroup (hϖ : Irreducible ϖO) {H : Type*} [Monoid H]
    (σ : H →* M₂) (hc : ∀ h, ϖO ∣ σ h 1 0)
    (hk : ∀ s : ResidueField O, ∃ n : ℤ, (n : ResidueField O) = s)
    (B : AddSubgroup (Fin 2 → ResidueField O))
    (hB : ∀ h, ∀ w ∈ B, (σ h).map (residue O) *ᵥ w ∈ B)
    (hB0 : ∀ w ∈ B, w 1 = 0 → w = 0) {w : Fin 2 → ResidueField O} (hw : w ∈ B)
    (hw0 : w ≠ 0) : ResSplit σ := by
  have hw1 : w 1 ≠ 0 := fun h ↦ hw0 (hB0 w hw h)
  rw [resSplit_iff hϖ σ hc]
  refine ⟨w 0 / w 1, fun h ↦ ?_⟩
  set A := (σ h).map (residue O)
  obtain ⟨n, hn⟩ := hk ((A *ᵥ w) 1 / w 1)
  have hw' : A *ᵥ w - n • w ∈ B := sub_mem (hB h w hw) (zsmul_mem hw n)
  have h1 : (A *ᵥ w - n • w) 1 = 0 := by
    rw [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul, hn, div_mul_cancel₀ _ hw1, sub_self]
  have heq : A *ᵥ w = ((A *ᵥ w) 1 / w 1) • w := by
    have := hB0 _ hw' h1
    rw [sub_eq_zero, ← Int.cast_smul_eq_zsmul (ResidueField O), hn] at this
    exact this
  obtain ⟨t, ht⟩ : ∃ t : ResidueField O, A *ᵥ w = t • w := ⟨_, heq⟩
  refine ⟨t, ?_⟩
  have hx : ![w 0 / w 1, 1] = (w 1)⁻¹ • w := by
    ext i
    fin_cases i <;> simp [div_eq_inv_mul, hw1]
  rw [hx, mulVec_smul, ht, smul_comm]

end split

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖO : O}
variable {p : ℕ} [hp : Fact p.Prime] {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

/-- **The Fontaine–Laffaille splitting as `ResSplit`, from the comparison alone.** If the
reduction of `σ : H → GL₂(O)` (with `#(O/ϖ) = p`) is `T*(E)` through an additive equivariant
bijection `Φ`, along `κ : H → G_{ℚ_p}`, and `E` satisfies `FLSplit`'s hypotheses onto `M_j(u)`,
then the reduction of `σ` splits. -/
theorem resSplit_of_flComparison (hϖO : Irreducible ϖO) {H : Type*} [Monoid H]
    (σ : H →* Matrix (Fin 2) (Fin 2) O) (hc : ∀ h, ϖO ∣ σ h 1 0)
    (hk : Nat.card (ResidueField O) = p) (κ : H →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    {E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {u : ZMod p}
    (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    (q : E ⟶ concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ))
    (hsurj : ∀ v : ZMod p, ∃ x ∈ E.fil (j : ℤ), q.hom x = v)
    (hker : ∀ x : E, q.hom x = 0 → x ∈ E.fil ((j : ℤ) + 1))
    (Φ : (Fin 2 → ResidueField O) ≃ (E ⟶ crisPeriod hϖ)) (hΦ : ∀ v w, Φ (v + w) = Φ v + Φ w)
    (hΦσ : ∀ h v, Φ ((σ h).map (residue O) *ᵥ v) = Φ v ≫ crisPeriodGal (κ h) hϖ) :
    ResSplit σ := by
  classical
  have hp2 := hp.out.two_le
  -- `k` is the prime field
  have hk' : ∀ s : ResidueField O, ∃ n : ℤ, (n : ResidueField O) = s := fun s ↦ by
    have htop := zmultiples_eq_top_of_prime_card hk (g := (1 : ResidueField O)) one_ne_zero
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (htop ▸ AddSubgroup.mem_top s)
    exact ⟨n, by rw [← hn, zsmul_one]⟩
  -- the retraction of `T*(q)`
  have hψ : Function.Bijective (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) := by
    refine ⟨fun a b h ↦ mul_left_cancel₀ hu (by simpa using h), fun y ↦ ⟨u⁻¹ * y, ?_⟩⟩
    simp [← mul_assoc, mul_inv_cancel₀ hu]
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_galois_retraction_of_ker_le_fil hϖ _ hψ (j : ℤ) q hsurj hker
  let Φ' : (Fin 2 → ResidueField O) →+ (E ⟶ crisPeriod hϖ) := AddMonoidHom.mk' Φ hΦ
  let qs := Preadditive.leftComp (crisPeriod hϖ) q
  let BI := qs.range.comap Φ'
  let BN := r.ker.comap Φ'
  have hΦ0 : ∀ v, Φ v = 0 → v = 0 := fun v hv ↦
    Φ.injective (hv.trans (map_zero Φ').symm)
  have hIN : ∀ v ∈ BI, v ∈ BN → v = 0 := by
    rintro v ⟨g, hg⟩ hv
    have hg' : q ≫ g = Φ v := hg
    have h0 : r (Φ v) = 0 := hv
    rw [← hg', hr1] at h0
    exact hΦ0 v (by rw [← hg', h0, Limits.comp_zero])
  have hstabI : ∀ h, ∀ v ∈ BI, (σ h).map (residue O) *ᵥ v ∈ BI := by
    rintro h v ⟨g, hg⟩
    refine ⟨g ≫ crisPeriodGal (κ h) hϖ, ?_⟩
    change q ≫ g ≫ crisPeriodGal (κ h) hϖ = Φ' ((σ h).map (residue O) *ᵥ v)
    change q ≫ g = Φ v at hg
    rw [← Category.assoc, hg]
    exact (hΦσ h v).symm
  have hstabN : ∀ h, ∀ v ∈ BN, (σ h).map (residue O) *ᵥ v ∈ BN := by
    intro h v hv
    have h0 : r (Φ v) = 0 := hv
    change r (Φ ((σ h).map (residue O) *ᵥ v)) = 0
    rw [hΦσ, hr2, h0, Limits.zero_comp]
  -- a nonzero vector in `BI`
  have hcard1 := nat_card_hom_rankOne_cris hϖ hu hj
  have : Finite (concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)
      (j : ℤ) ⟶ crisPeriod hϖ) := Nat.finite_of_card_ne_zero (by rw [hcard1]; omega)
  have : Nontrivial (concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)
      (j : ℤ) ⟶ crisPeriod hϖ) := Finite.one_lt_card_iff_nontrivial.1 (by rw [hcard1]; omega)
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : concentrated (0 : ZMod p)
    (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶ crisPeriod hϖ)
  have hwI : Φ.symm (q ≫ g₀) ∈ BI := ⟨g₀, (Φ.apply_symm_apply _).symm⟩
  have hwI0 : Φ.symm (q ≫ g₀) ≠ 0 := fun h ↦ by
    have h' : q ≫ g₀ = 0 := by
      rw [← Φ.apply_symm_apply (q ≫ g₀), h]
      exact map_zero Φ'
    exact hg₀ (by rw [← hr1 g₀]; exact (congrArg r h').trans (map_zero r))
  -- a nonzero vector in `BN`, by counting: `#T*(E) = p² > p`
  obtain ⟨wN, hwN, hwN0⟩ : ∃ w ∈ BN, w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective r := by
      intro f₁ f₂ h12
      have e : ∀ f, f = q ≫ r f := fun f ↦ by
        have hv : Φ.symm (f - q ≫ r f) ∈ BN := by
          change r (Φ (Φ.symm _)) = 0
          rw [Φ.apply_symm_apply]
          exact hr3 f
        have := hcon _ hv
        rw [Equiv.symm_apply_eq] at this
        exact sub_eq_zero.1 (this.trans (map_zero Φ'))
      rw [e f₁, e f₂, h12]
    have hle := Nat.card_le_card_of_injective r hinj
    rw [hcard1, ← Nat.card_congr Φ, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 2),
      Fintype.card_fin, hk] at hle
    nlinarith
  by_cases hBN : ∀ w ∈ BN, w 1 = 0 → w = 0
  · exact resSplit_of_stable_addSubgroup hϖO σ hc hk' BN hstabN hBN hwN hwN0
  · push Not at hBN
    obtain ⟨w₀, hw₀, hw₀1, hw₀0⟩ := hBN
    have hw₀0' : w₀ 0 ≠ 0 := fun h ↦ hw₀0 (by ext i; fin_cases i <;> simp [h, hw₀1])
    refine resSplit_of_stable_addSubgroup hϖO σ hc hk' BI hstabI (fun v hv hv1 ↦ ?_) hwI hwI0
    obtain ⟨n, hn⟩ := hk' (v 0 / w₀ 0)
    have hvw : v = n • w₀ := by
      ext i
      fin_cases i
      · simp [zsmul_eq_mul, hn, div_mul_cancel₀ _ hw₀0']
      · simp [hv1, hw₀1]
    exact hIN v hv (hvw ▸ zsmul_mem hw₀ n)

/-- **The non-split side, from the comparison alone.** If the reduction of `σ` is `T*(M)` for the
extension `M` of `M_j(u)` by `M_0(u₀)` with `c ≠ 0` (`1 ≤ j ≤ p − 2`), through an additive
equivariant bijection along `κ : H → G_{ℚ_p}` whose image contains inertia, then the reduction of
`σ` does not split. `ResSplit` gives two stable lines `k e₀`, `k (x, 1)`; they span `k²`, and
`#T*(M) = p² > p = #T*(M_j(u))`, so one of them restricts nontrivially to `M_0(u₀)`. That line
is inertia-stable, against `not_exists_inertia_splitting`. -/
theorem not_resSplit_of_flComparison (hϖO : Irreducible ϖO) {H : Type*} [Monoid H]
    (σ : H →* Matrix (Fin 2) (Fin 2) O) (hc' : ∀ h, ϖO ∣ σ h 1 0)
    (hk : Nat.card (ResidueField O) = p) (κ : H →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (hκ : ∀ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, τ ∈ inertiaSubgroup ℚ_[p] → ∃ h, κ h = τ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u c : ZMod p} (hu₀ : u₀ ≠ 0) (hu : u ≠ 0)
    (hc : c ≠ 0) (Φ : (Fin 2 → ResidueField O) ≃ (extModule j hj1 u₀ u c ⟶ crisPeriod hϖ))
    (hΦ : ∀ v w, Φ (v + w) = Φ v + Φ w)
    (hΦσ : ∀ h v, Φ ((σ h).map (residue O) *ᵥ v) = Φ v ≫ crisPeriodGal (κ h) hϖ) :
    ¬ ResSplit σ := by
  intro hs
  have hp2 := hp.out.two_le
  have hk' : ∀ s : ResidueField O, ∃ n : ℤ, (n : ResidueField O) = s := fun s ↦ by
    have htop := zmultiples_eq_top_of_prime_card hk (g := (1 : ResidueField O)) one_ne_zero
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (htop ▸ AddSubgroup.mem_top s)
    exact ⟨n, by rw [← hn, zsmul_one]⟩
  let Φ' : (Fin 2 → ResidueField O) →+ (extModule j hj1 u₀ u c ⟶ crisPeriod hϖ) :=
    AddMonoidHom.mk' Φ hΦ
  rw [resSplit_iff hϖO σ hc'] at hs
  obtain ⟨x, hx⟩ := hs
  have he₀ : ∀ h, ∃ t : ResidueField O,
      (σ h).map (residue O) *ᵥ ![1, 0] = t • ![(1 : ResidueField O), 0] :=
    fun h ↦ ⟨residue O (σ h 0 0), by
      ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two, residue_eq_zero_of_dvd hϖO (hc' h)]⟩
  -- a stable vector spans an inertia-stable line of `T*(M)`
  have hline : ∀ v : Fin 2 → ResidueField O,
      (∀ h, ∃ t : ResidueField O, (σ h).map (residue O) *ᵥ v = t • v) →
      ∀ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, τ ∈ inertiaSubgroup ℚ_[p] →
        ∃ l : ZMod p, ∀ m : ZMod p × ZMod p,
          (Φ v ≫ crisPeriodGal τ hϖ).hom m = l • (Φ v).hom m := by
    intro v hv τ hτ
    obtain ⟨h, rfl⟩ := hκ τ hτ
    obtain ⟨t, ht⟩ := hv h
    obtain ⟨n, hn⟩ := hk' t
    have e1 : Φ v ≫ crisPeriodGal (κ h) hϖ = n • Φ v := by
      rw [← hΦσ, ht, ← hn, Int.cast_smul_eq_zsmul]
      exact map_zsmul Φ' n v
    refine ⟨(n : ZMod p), fun m ↦ ?_⟩
    rw [e1]
    exact (Int.cast_smul_eq_zsmul (ZMod p) n ((Φ v).hom m)).symm
  -- one of the two lines restricts nontrivially to `M_0(u₀)`
  have hcard2 := nat_card_hom_ext_cris hϖ hj1 hj hu₀ hu c
  have hcard1 := nat_card_hom_rankOne_cris hϖ hu hj
  have hfin : Finite (concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)
      (j : ℤ) ⟶ crisPeriod hϖ) := Nat.finite_of_card_ne_zero (by rw [hcard1]; omega)
  have hsome : extIncl j hj1 u₀ u c ≫ Φ ![1, 0] ≠ 0 ∨
      extIncl j hj1 u₀ u c ≫ Φ ![x, 1] ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hall : ∀ f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ, extIncl j hj1 u₀ u c ≫ f = 0 := by
      intro f
      obtain ⟨a, ha⟩ := hk' ((Φ.symm f) 0 - (Φ.symm f) 1 * x)
      obtain ⟨b, hb⟩ := hk' ((Φ.symm f) 1)
      have hv : Φ.symm f = a • ![(1 : ResidueField O), 0] + b • ![x, 1] := by
        ext i
        fin_cases i
        · simp [zsmul_eq_mul, ha, hb]
        · simp [zsmul_eq_mul, hb]
      have hf : f = a • Φ ![1, 0] + b • Φ ![x, 1] := by
        rw [← Φ.apply_symm_apply f, hv]
        exact (map_add Φ' _ _).trans (by rw [map_zsmul, map_zsmul]; rfl)
      rw [hf, Preadditive.comp_add, Preadditive.comp_zsmul, Preadditive.comp_zsmul, h1, h2,
        smul_zero, smul_zero, add_zero]
    choose g hg using fun f ↦ (extIncl_comp_eq_zero_iff hj1 f).1 (hall f)
    have hsurj : Function.Surjective (fun g' : concentrated (0 : ZMod p)
        (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶ crisPeriod hϖ ↦
          extProj j hj1 u₀ u c ≫ g') := fun f ↦ ⟨g f, (hg f).symm⟩
    have hle := Nat.card_le_card_of_surjective _ hsurj
    rw [hcard1, hcard2] at hle
    nlinarith
  rcases hsome with h0 | h0
  · exact not_exists_inertia_splitting hϖ hj1 hj hu₀ hu hc ⟨Φ ![1, 0], h0, hline _ he₀⟩
  · exact not_exists_inertia_splitting hϖ hj1 hj hu₀ hu hc ⟨Φ ![x, 1], h0, hline _ hx⟩

end TauTrack.FontaineLaffaille
