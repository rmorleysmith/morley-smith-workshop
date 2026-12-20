module

public import TauTrack.MassFormula.Uniform
public import TauTrack.MassFormula.LocalCountUniform

/-!
# Eichler's mass formula and the class number for every prime, with no local hypothesis

`Uniform.lean` reduces the completeness of a class list of `B_{p,∞}` to the local counts at the
even prime powers `ℓ^(2a) ≤ 8p/π²`, given a commutator of reduced norm `p`. `LocalCountUniform.lean`
proves those counts for every prime `ℓ ≠ p` and every `a`, and the vanishing at odd powers, for any
maximal order given by a gluing, from the matrix units of `O/ℓO ≅ M₂(𝔽_ℓ)`
(`ResidueAlgebra.lean`). Here the two are joined.

* `encard_overModules_le_of_primePows`: the reduction of `encard_overModules_le_of_primePow` with
  the local counts at all prime powers `ℓ^v ≤ M < p` as hypothesis, in place of the commutator.
* `encard_overModules_le_localBound_of_glue`: **for a maximal order of `B_{p,∞}` given by a gluing,
  `#{K ⊇ O stable : [K : O] = T} ≤ σ₁⁽ᵖ⁾(√T)` (`0` at non-squares) for every `0 < T < p`.**
* `ClassList.complete_unconditional`: **every class list `C` of `B_{p,∞}` is complete, at every
  prime `p`: `#Cls_L O_0 = h` and `∑ 1/#O_R(I)^× = (p − 1)/24`**, with no hypothesis beyond the
  class-list data.

The thirteen theorems `complete{p}_unconditional` (`Complete{p}.lean`, `p = 11, …, 197`) rest on
per-level residue data and witnesses; `UniformLevels.lean` re-derives the same statements from
`ClassList.complete_unconditional` alone.

Classical (recalled): M. Eichler (1955); M. Deuring (1950); A. Pizer (1980); B. Gross (1987, §1);
J.-P. Serre, *Trees* (1980), ch. II.1; J. Voight, *Quaternion Algebras*, ch. 17, 25 and 42. No
novelty is claimed.
-/

@[expose] public section

open Quaternion
open scoped ArithmeticFunction.sigma

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem
open TauTrack.TernarySplit.ThetaBrandt

variable {c₁ c₃ : ℚ} {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- **The local count at every `T ≤ M < p` from the counts at the prime powers `ℓ^v ≤ M`.** -/
theorem encard_overModules_le_of_primePows {p : ℕ} (hp : p.Prime) {M : ℕ} (hM : M < p)
    (hpp : ∀ ℓ v : ℕ, ℓ.Prime → 0 < v → ℓ ^ v ≤ M →
      (overModules O (ℓ ^ v)).encard ≤ localBound p (ℓ ^ v)) :
    ∀ T, 0 < T → T ≤ M → (overModules O T).encard ≤ localBound p T := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  intro hT hTM
  have hp2 := hp.two_le
  rcases Nat.lt_or_ge T 2 with hT1 | hT2
  · obtain rfl : T = 1 := by omega
    rw [localBound_one hp2]
    refine (Set.encard_le_encard overModules_one).trans ?_
    simp
  set ℓ := T.minFac with hℓdef
  have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
  set v := T.factorization ℓ with hvdef
  set B := T / ℓ ^ v with hBdef
  have hAB : ℓ ^ v * B = T := Nat.ordProj_mul_ordCompl_eq_self T ℓ
  have hv : 0 < v := hℓ.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd T)
  have hBpos : 0 < B := Nat.pos_of_ne_zero (by rintro h; rw [h, mul_zero] at hAB; omega)
  have hApos : 0 < ℓ ^ v := pow_pos hℓ.pos v
  have hA1 : 1 < ℓ ^ v := Nat.one_lt_pow hv.ne' hℓ.one_lt
  rcases Nat.lt_or_ge B 2 with hB1 | hB2
  · -- `T = ℓ^v`
    have hB : B = 1 := by omega
    rw [hB, mul_one] at hAB
    rw [← hAB]
    exact hpp ℓ v hℓ hv (by rw [hAB]; exact hTM)
  · -- `T = ℓ^v · B` with `ℓ^v, B > 1` coprime
    have hcopAB : (ℓ ^ v).Coprime B := (Nat.coprime_ordCompl hℓ (by omega)).pow_left v
    have hAlt : ℓ ^ v < T := by rw [← hAB]; exact lt_mul_of_one_lt_right hApos hB2
    have hBlt : B < T := by rw [← hAB]; exact lt_mul_of_one_lt_left hBpos hA1
    have h := encard_overModules_mul (O := O) hcopAB hApos hBpos
    rw [hAB] at h
    refine h.trans ((mul_le_mul' (ih _ hAlt hApos (by omega))
      (ih _ hBlt hBpos (by omega))).trans ?_)
    rw [← Nat.cast_mul, ← hAB]
    exact_mod_cast localBound_mul_le hcopAB hApos hBpos (by
      rw [hAB]
      calc T ≤ M := hTM
        _ < p := hM
        _ ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p)

/-- **The local count below `p`, with no per-level data**: for a maximal order `O` of `B_{p,∞}`
given by a gluing, `#{K ⊇ O stable : [K : O] = T} ≤ σ₁⁽ᵖ⁾(√T)` (`0` at non-squares) for every
`0 < T < p`. -/
theorem encard_overModules_le_localBound_of_glue (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {p : ℕ}
    (Q : QuatGlue p c₁ c₃) (hn : Q.n = 1) (hQ : latt Q.b = O.toAddSubgroup)
    (hstar : ∀ x ∈ O, star x ∈ O) :
    ∀ T, 0 < T → T < p → (overModules O T).encard ≤ localBound p T := by
  have hp : p.Prime := Q.hq
  intro T hT hTp
  refine encard_overModules_le_of_primePows hp hTp (fun ℓ v hℓ hv hle ↦ ?_) T hT le_rfl
  have hℓp : ℓ < p := lt_of_le_of_lt ((Nat.le_self_pow hv.ne' ℓ).trans hle) hTp
  rcases Nat.even_or_odd' v with ⟨a, rfl | rfl⟩
  · rw [localBound_primePow hp hℓ hℓp]
    exact encard_overModules_sq_le_of_glue hc₁ hc₃ Q hn hQ hstar hℓ hℓp.ne a
  · rw [overModules_odd_of_glue hc₁ hc₃ Q hn hQ hstar hℓ hℓp.ne a, Set.encard_empty]
    exact zero_le

namespace ClassList

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- **Every class list of `B_{p,∞}` is complete**, at every prime `p`. -/
theorem classOf_surjective_unconditional : Function.Surjective C.classOf := by
  have hp : p.Prime := (C.glue 0 0).hq
  refine C.classOf_surjective_minkowski fun T hT hTM ↦ ?_
  exact encard_overModules_le_localBound_of_glue C.hc₁ C.hc₃ (C.glue 0 0) (C.n_glue_diag 0)
    (C.latt_glue_diag 0) (C.star_mem 0) T hT
    (lt_of_le_of_lt (Nat.le_floor hTM) (floor_lt hp.pos))

/-- **Eichler's mass formula and the class number for every prime `p`, with no hypothesis**: for
every class list `C` of `B_{p,∞}`, `#Cls_L O_0 = h` and `∑ 1/#O_R(I)^× = (p − 1)/24`. -/
theorem complete_unconditional :
    Nat.card (LeftClass (C.O 0)) = h ∧
      ∑ᶠ c : LeftClass (C.O 0), (1 : ℚ) / c.unitCount = ((p : ℚ) - 1) / 24 :=
  haveI : NeZero p := ⟨(C.glue 0 0).hq.ne_zero⟩
  ⟨C.natCard_leftClass C.classOf_surjective_unconditional,
    C.mass_all C.classOf_surjective_unconditional⟩

end ClassList

end TauTrack.MassFormula
