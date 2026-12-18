/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteSystem
import TauTrack.Corners.InertTwists.OddImage
import TauTrack.Kolyvagin.Surjective

/-!
# No character quotient over a quadratic field, including at three

For the elliptic residual representation this rules out the coordinate
projection that induction from a quadratic character field would give
after restriction. Use both shears already available over every quadratic
extension. The target field can be an algebraic closure.
-/

open WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.NeumannSetzer
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
open scoped NumberField Classical

namespace TauTrack.Corners.InertTwists.Definite

theorem full_base_ns {k : ℤ} {N : ℕ} (hp : N.Prime) (he : (N : ℤ) = (4*k+1)^2 + 64) :
    FullOddImage (nsE1 k) := by
  intro ℓ hℓ h2
  let : Fact N.Prime := ⟨hp⟩
  exact TauTrack.LocalTamagawa.rhoBarSurjective_of_natAbs_disc (nsCurve1 k)
    (N := N) (k := 2) (ns_ne_two he) (by rw [Δ_nsCurve1 he]; simp)
    (isCoprime_c₄_Δ_nsCurve1 he) h2
    (fun h ↦ h2 ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).mp h))
    (frobeniusTrace_nsCurve1_two_ne_three k hℓ.out h2)

variable {E : WeierstrassCurve ℚ} {q N p : ℕ} [Fact q.Prime] {h4 : q % 4 = 3} {A P : ℤ}

theorem Root.full (r : Root q h4 N E A P) : FullOddImage E := by
  cases r with
  | at17 => exact fun _ _ h => TauTrack.GenusOneBSD.rhoBarSurjective_17a1 h
  | at73 => exact full_base_ns (k := -1) (N := 73) (by decide) (by decide)
  | at89 => exact full_base_ns (k := 1) (N := 89) (by decide) (by decide)
  | at113 => exact full_base_ns (k := -2) (N := 113) (by decide) (by decide)

private theorem fixed_shear {F : Type*} [Field F] {a b c : F}
    (h : a = c*a) (h' : b+a = c*b) : a = 0 := by
  by_contra hn
  have hc : c = 1 := mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)
  rw [hc,one_mul] at h'
  exact hn (add_left_cancel (h'.trans (add_zero _).symm))

/-- Even allowing arbitrary eigenvalues, no nonzero covector can span
a stable line after restricting the residual action to a quadratic field. -/
theorem Root.no_character [E.IsElliptic] [hp : Fact p.Prime] (r : Root q h4 N E A P)
    (h2 : p ≠ 2) {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {F : Type*} [Field F] [Algebra (ZMod p) F]
    (f : (E⁄K).TorsionCoeff p →ₗ[ZMod p] F)
    (eigen : ∀ g : AbsoluteGaloisGroup K, ∃ c : F, ∀ x, f (g • x) = c * f x) : f = 0 := by
  let b := torsionCoeffBasis (E⁄K) p (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  have sq := exists_smul_eq_sq_of_rhoBarSurjective p hK (r.full p h2)
  obtain ⟨u,hu⟩ := exists_smul_eq_shearUp sq h2 b
  obtain ⟨v,hv⟩ := exists_smul_eq_shearDown sq h2 b
  obtain ⟨c,hc⟩ := eigen u
  obtain ⟨d,hd⟩ := eigen v
  have h0 : f (b 0) = 0 := fixed_shear (c := c) (b := f (b 1))
    (by simpa [hu] using hc (b 0)) (by simpa [hu] using hc (b 1))
  have h1 : f (b 1) = 0 := fixed_shear (c := d) (b := f (b 0))
    (by simpa [hv] using hd (b 1)) (by simpa [hv] using hd (b 0))
  apply b.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

end TauTrack.Corners.InertTwists.Definite
