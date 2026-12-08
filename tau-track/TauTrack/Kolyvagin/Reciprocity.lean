import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Reciprocity

/-!
# Reciprocity on a finite set of places

**Theorem** (`sum_localTateWeilPairing_eq_zero`). Let `K` be a number field with no real places
and `a, b ∈ H¹(K, E[m])`. If the local Tate pairing of `a` and `b` vanishes at every finite
place outside a finite set `S`, then

`Σ_{v ∈ S} ⟨a_v, b_v⟩_v = 0`.

This is the step A-rec of the sheet `CS-KOLYVAGIN-K1`. With `S = {λ}` it gives
`⟨κ_λ, s_λ⟩ = 0`, and with `S = {λ₁, λ₂}` the two-term relation, for a Selmer class `s` and a
Kolyvagin class `κ` that are local Kummer classes away from `S`, since the Kummer image is
isotropic.

## The argument

TauCeti's global reciprocity for the Weil cup product
(`finsum_localTateWeilPairing_add_sum_infiniteTateWeilPairing_eq_zero`) sums the finite and the
archimedean terms to zero. At a complex place the archimedean pairing is zero
(`infiniteTateWeilPairing_of_isComplex`), and the finite sum is supported in `S`.
-/

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
  (m : ℕ) (hm : IsUnit (m : K))

/-- **Reciprocity on a finite set of finite places**, for a number field with no real place. -/
theorem sum_localTateWeilPairing_eq_zero (hK : ∀ w : InfinitePlace K, w.IsComplex)
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (a b : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, (W⁄(v.adicCompletion K)).localTateWeilPairing m
      (by simpa using hm.map (algebraMap K (v.adicCompletion K)))
      (W.torsionRes (τ v) m a) (W.torsionRes (τ v) m b) = 0) :
    ∑ v ∈ S, (W⁄(v.adicCompletion K)).localTateWeilPairing m
      (by simpa using hm.map (algebraMap K (v.adicCompletion K)))
      (W.torsionRes (τ v) m a) (W.torsionRes (τ v) m b) = 0 := by
  have := hm.neZero_natCast
  have h := W.finsum_localTateWeilPairing_add_sum_infiniteTateWeilPairing_eq_zero m hm a b τ
    (fun _ => IsSepClosed.lift)
  dsimp only at h
  rw [Finset.sum_eq_zero (fun w _ => by
    rw [infiniteTateWeilPairing_of_isComplex _ m (hK w)]; rfl), add_zero,
    finsum_eq_sum_of_support_subset _ (s := S) (fun v hv => by
      by_contra hvS
      exact hv (hS v hvS))] at h
  exact h

end TauTrack.Kolyvagin
