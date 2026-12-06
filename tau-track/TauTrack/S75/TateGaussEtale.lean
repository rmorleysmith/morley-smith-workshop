import TauTrack.S75.EtaleRealisation
import TauTrack.S52.HodgeSmall

/-!
# Hodge = Tate for `E_i × E_i` over `ℚ(i)`, in étale form (S75, link C2)

Three results meet on `NS(E_i × E_i)`, the Hodge classes `hodgeClasses hodgeI 1` of S62:
- S52 (`HodgeSmall.lean`): the rational Hodge classes of `H²(E_i × E_i)` have dimension `4`
  (`finrank_rationalHodge_Ei_two_one`), the four curves of S43;
- S62 (`GaloisTate.lean`): over `ℚ(i)` the `L`-function of `H²` has a pole of order `4` at `s = 2`
  (`tate_EiEi_gauss`), stated with the modelled Frobenius action at the split primes;
- S75 (`EtaleRealisation.lean`): the `ℓ`-adic realisation `cl : NS → ℤ_ℓ² × End(T_ℓ E)`, with
  `cl(g_σ x) = σ · cl(x)` for the genuine Galois action on the Tate module (`cycleClass_galClass`).

`Gal(ℚ̄/ℚ(i))` is the stabiliser of `ι = √−1` in `Gal(ℚ̄/ℚ)`. On it `g_σ` is the identity, so the
realisation of every Hodge class is fixed.

* `cycleClass_fixed_of_apply_eq`: **every class of `NS` has a `Gal(ℚ̄/ℚ(i))`-fixed `ℓ`-adic
  realisation.**
* `conjClass_classGraphI`, `fourCurves_galoisAct`, `fourCurves_rat_etale`: **the four curves of S43
  under Galois, `ℓ`-adically.** `Gal(ℚ̄/ℚ)` fixes the realisations of `E × 0`, `0 × E` and `Δ`. An
  element moving `ι` sends that of `Γ_i` to that of `Γ_{−i} = 2[E × 0] + 2[0 × E] − Γ_i`, a
  different class.
* `galoisInv_oddPrimes_eq_etaleInv`, `mem_galoisInv_oddPrimes_iff_etale`,
  `mem_galoisInv_splitPrimes_iff_etale`: **S62's modelled Frobenius action has the same invariants
  as the genuine `ℓ`-adic action**, over `ℚ` (odd primes) and over `ℚ(i)` (split primes). So S62's
  `tate_EiEi_rat` and `tate_EiEi_gauss`, stated with the modelled action, hold for the genuine one.
* `tate_EiEi_gauss_etale`: **Hodge = Tate for `E_i × E_i` over `ℚ(i)`.** The Tate classes over
  `ℚ(i)` are all of `NS`. Their rank is the order of the pole of `L(H²/ℚ(i), s)` at `s = 2`, and it
  equals the dimension of S52's rational Hodge classes: `4 = 4 = 4`. Over `ℚ` the same realisation
  cuts this to `3` (`tate_EiEi_rat_etale`): the graph `Γ_i` of `[i]` is moved to `Γ_{−i}`.

Classical: Tate's conjecture for products of elliptic curves (Tate 1966 over finite fields;
over number fields for CM products, Deuring's CM theory); `End(E) ⊗ ℤ_ℓ ↪ End(T_ℓ E)` (Silverman,
*AEC* III.7).
-/

noncomputable section

open TauCeti TauCeti.Isogeny WeierstrassCurve
open TauTrack.S41 TauTrack.S42 TauTrack.S51 TauTrack.S62 TauCeti.Hodge

namespace TauTrack.S75

section Realisation

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L]
  (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (ha₆ : W.a₆ = 0)
  (ℓ : ℕ) [Fact ℓ.Prime] {ι : L} (hι : ι ^ 2 = -1)

/-- **A Galois element that fixes `ι` fixes the `ℓ`-adic realisation of every class.** -/
theorem cycleClass_fixed_of_apply_eq (σ : L ≃ₐ[F] L) (hσ : σ ι = ι)
    (x : StandardWeightOne.Lattice (Fin 3)) :
    galoisAct W ℓ σ (cycleClass W ha₆ ℓ hι x) = cycleClass W ha₆ ℓ hι x := by
  rw [← cycleClass_galClass]
  simp [galClass, hσ]

end Realisation

/-! ### The four curves (S43) under the realisation -/

/-- `E × 0` is defined over `ℚ`: conjugation fixes its class. -/
theorem conjClass_classEx0 : conjClass S43.classEx0 = S43.classEx0 := by
  funext i
  rcases i with j | j <;> fin_cases j <;> rfl

/-- `0 × E` is defined over `ℚ`. -/
theorem conjClass_class0xE : conjClass S43.class0xE = S43.class0xE := by
  funext i
  rcases i with j | j <;> fin_cases j <;> rfl

/-- The diagonal is defined over `ℚ`. -/
theorem conjClass_classDiag : conjClass S43.classDiag = S43.classDiag := by
  funext i
  rcases i with j | j <;> fin_cases j <;> rfl

/-- **Conjugation sends `Γ_i` to `Γ_{−i} = 2[E × 0] + 2[0 × E] − Γ_i`**, the unique solution of
the intersection numbers `Γ_{−i} · (E × 0, 0 × E, Δ, Γ_i) = (1, 1, deg(1 + i), deg 2i)`, that is
`(1, 1, 2, 4)`, against S51's Gram matrix of the four curves. -/
theorem conjClass_classGraphI :
    conjClass S43.classGraphI = 2 • S43.classEx0 + 2 • S43.class0xE - S43.classGraphI := by
  funext i
  rcases i with j | j <;> fin_cases j <;> rfl

theorem graphNegI_ne_classGraphI :
    2 • S43.classEx0 + 2 • S43.class0xE - S43.classGraphI ≠ S43.classGraphI := by
  intro h
  have := congrFun h (Sum.inl 0)
  revert this
  decide

section FourCurves

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L]
  (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (ha₆ : W.a₆ = 0)
  (ℓ : ℕ) [Fact ℓ.Prime] {ι : L} (hι : ι ^ 2 = -1)

/-- **The four curves under Galois, `ℓ`-adically** (S43's base case). For `σ` moving `ι`, the
realisations of `E × 0`, `0 × E` and `Δ` are fixed, and that of `Γ_i` goes to that of
`Γ_{−i} = 2[E × 0] + 2[0 × E] − Γ_i`, which is different. -/
theorem fourCurves_galoisAct [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0) (σ : L ≃ₐ[F] L)
    (hσ : σ ι ≠ ι) :
    galoisAct W ℓ σ (cycleClass W ha₆ ℓ hι S43.classEx0) = cycleClass W ha₆ ℓ hι S43.classEx0 ∧
      galoisAct W ℓ σ (cycleClass W ha₆ ℓ hι S43.class0xE) =
        cycleClass W ha₆ ℓ hι S43.class0xE ∧
      galoisAct W ℓ σ (cycleClass W ha₆ ℓ hι S43.classDiag) =
        cycleClass W ha₆ ℓ hι S43.classDiag ∧
      galoisAct W ℓ σ (cycleClass W ha₆ ℓ hι S43.classGraphI) =
        cycleClass W ha₆ ℓ hι (2 • S43.classEx0 + 2 • S43.class0xE - S43.classGraphI) ∧
      galoisAct W ℓ σ (cycleClass W ha₆ ℓ hι S43.classGraphI) ≠
        cycleClass W ha₆ ℓ hι S43.classGraphI := by
  have hg (x : StandardWeightOne.Lattice (Fin 3)) :
      galoisAct W ℓ σ (cycleClass W ha₆ ℓ hι x) = cycleClass W ha₆ ℓ hι (conjClass x) := by
    rw [← cycleClass_galClass]
    simp [galClass, hσ]
  refine ⟨by rw [hg, conjClass_classEx0], by rw [hg, conjClass_class0xE],
    by rw [hg, conjClass_classDiag], by rw [hg, conjClass_classGraphI], ?_⟩
  have hmem : 2 • S43.classEx0 + 2 • S43.class0xE - S43.classGraphI ∈ NS :=
    conjClass_classGraphI ▸ conjClass_mem_NS S43.classGraphI_mem
  rw [hg, conjClass_classGraphI]
  exact fun h ↦ graphNegI_ne_classGraphI
    (cycleClass_injOn W ha₆ ℓ hι hℓ hmem S43.classGraphI_mem h)

end FourCurves

/-- **The four curves over `ℚ`, `ℓ`-adically.** Over `ℚ̄`, every `σ ∈ Gal(ℚ̄/ℚ)` fixes the
`ℓ`-adic realisations of `E × 0`, `0 × E` and `Δ`, and some `σ` moves that of `Γ_i`. Three curves
are defined over `ℚ` and give the pole of order `3` (`tate_EiEi_rat_etale`); the fourth is defined
over `ℚ(i)` and completes the pole of order `4` there (`tate_EiEi_gauss_etale`). -/
theorem fourCurves_rat_etale [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ) [Fact ℓ.Prime]
    {ι : AlgebraicClosure ℚ} (hι : ι ^ 2 = -1) :
    (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ x ∈ ({S43.classEx0, S43.class0xE,
        S43.classDiag} : Set (StandardWeightOne.Lattice (Fin 3))),
        galoisAct (CurveX3SubX.curve ℚ) ℓ σ
            (cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι x) =
          cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι x) ∧
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        galoisAct (CurveX3SubX.curve ℚ) ℓ σ
            (cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι S43.classGraphI) ≠
          cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι S43.classGraphI := by
  have hℓ : (ℓ : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  refine ⟨fun σ x hx ↦ ?_, ?_⟩
  · by_cases hσ : σ ι = ι
    · exact cycleClass_fixed_of_apply_eq _ _ ℓ hι σ hσ x
    · have h := fourCurves_galoisAct (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι hℓ σ hσ
      rcases hx with rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
  · obtain ⟨σ₀, h₀⟩ := exists_algEquiv_apply_eq_neg hι
    exact ⟨σ₀, (fourCurves_galoisAct (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι hℓ σ₀
      (h₀ ▸ ne_neg_of_sq_eq_neg_one hι)).2.2.2.2⟩

/-- **Hodge = Tate for `E_i × E_i` over `ℚ(i)`, étale form.** For `E : y² = x³ − x`, a square root
`ι ∈ ℚ̄` of `−1` and any prime `ℓ`:
- every class of `NS(E_i × E_i)` (S62's `hodgeClasses hodgeI 1`) has an `ℓ`-adic realisation fixed
  by every `σ ∈ Gal(ℚ̄/ℚ)` with `σ ι = ι`, that is by `Gal(ℚ̄/ℚ(i))`;
- the order of the pole of `L(H²/ℚ(i), s) = L(H², s) L(H² ⊗ χ₋₄, s)` at `s = 2` is the rank of
  `NS`;
- that rank is the dimension of S52's rational Hodge classes of `H²(E_i × E_i)`. -/
theorem tate_EiEi_gauss_etale [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ) [Fact ℓ.Prime]
    {ι : AlgebraicClosure ℚ} (hι : ι ^ 2 = -1) :
    (∀ x ∈ NS, ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ ι = ι →
        galoisAct (CurveX3SubX.curve ℚ) ℓ σ
            (cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι x) =
          cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι x) ∧
      HasPoleOfOrder (fun s ↦ LH2 s * LH2tw s) 2 (Module.finrank ℤ NS) ∧
      Module.finrank ℤ NS = Module.finrank ℚ (S52.rationalHodge (S52.complexJ 2) 1) := by
  refine ⟨fun x _ σ hσ ↦ cycleClass_fixed_of_apply_eq _ _ ℓ hι σ hσ x, ?_, ?_⟩
  · rw [finrank_NS, ← finrank_galoisInv_splitPrimes]
    exact tate_EiEi_gauss
  · rw [finrank_NS, S52.finrank_rationalHodge_Ei_two_one]

/-! ### S62's modelled action is the genuine one -/

/-- **Over `ℚ`, S62's modelled invariants are the genuine `ℓ`-adic ones**: the classes fixed by
`frobClass p` at every odd prime are those fixed by every `g_σ`, `σ ∈ Gal(ℚ̄/ℚ)`. -/
theorem galoisInv_oddPrimes_eq_etaleInv {ι : AlgebraicClosure ℚ} (hι : ι ^ 2 = -1) :
    galoisInv oddPrimes = etaleInv ℚ ι := by
  obtain ⟨σ₀, h₀⟩ := exists_algEquiv_apply_eq_neg hι
  rw [galoisInv_oddPrimes, etaleInv_eq_fixedHodge σ₀ (h₀ ▸ ne_neg_of_sq_eq_neg_one hι)]

/-- **S62's `tate_EiEi_rat` with the genuine action**: a class is fixed by S62's modelled Frobenius
at every odd prime exactly when its `ℓ`-adic realisation is fixed by `Gal(ℚ̄/ℚ)`. -/
theorem mem_galoisInv_oddPrimes_iff_etale [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ)
    [Fact ℓ.Prime] {ι : AlgebraicClosure ℚ} (hι : ι ^ 2 = -1)
    (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ galoisInv oddPrimes ↔ x ∈ NS ∧ ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      galoisAct (CurveX3SubX.curve ℚ) ℓ σ
          (cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι x) =
        cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι x := by
  have hℓ : (ℓ : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  rw [galoisInv_oddPrimes_eq_etaleInv hι]
  constructor
  · intro h
    have hx := ((mem_etaleInv ι x).mp h).1
    exact ⟨hx, (mem_etaleInv_iff _ _ ℓ hι hℓ hx).mp h⟩
  · rintro ⟨hx, h⟩
    exact (mem_etaleInv_iff _ _ ℓ hι hℓ hx).mpr h

/-- **S62's `tate_EiEi_gauss` with the genuine action**: a class is fixed by S62's modelled
Frobenius at every prime that splits in `ℚ(i)` exactly when it lies in `NS` and its `ℓ`-adic
realisation is fixed by `Gal(ℚ̄/ℚ(i))`, the stabiliser of `ι` in `Gal(ℚ̄/ℚ)`. -/
theorem mem_galoisInv_splitPrimes_iff_etale [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ)
    [Fact ℓ.Prime] {ι : AlgebraicClosure ℚ} (hι : ι ^ 2 = -1)
    (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ galoisInv splitPrimes ↔ x ∈ NS ∧ ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      σ ι = ι → galoisAct (CurveX3SubX.curve ℚ) ℓ σ
          (cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι x) =
        cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι x := by
  rw [galoisInv_splitPrimes]
  exact ⟨fun hx ↦ ⟨hx, fun σ hσ ↦ cycleClass_fixed_of_apply_eq _ _ ℓ hι σ hσ x⟩, fun h ↦ h.1⟩

end TauTrack.S75
