/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PrimeLevel.BrandtPlaneEigen
import TauTrack.BSDLadder.PrimeLevelCurve
import TauTrack.HeegnerDenom.HondaUnit
import TauTrack.TernarySplit.BrandtCurveTrace

/-!
# Prime-level modularity from a Hecke cut / Brandt eigenline and Honda parametrisation

Replaces per-level `Modularity{N}.lean` boilerplate with a single generic structure
`PrimeLevelModularityInput N W` and theorem bundle:

* `PrimeLevelModularityInput.isElliptic_baseChange`: `(W.baseChange ℚ).IsElliptic`;
* `PrimeLevelModularityInput.traces`: `a_p(W) = a_p(f)` for **every** prime `p`;
* `PrimeLevelModularityInput.modularity`:
  `((W.baseChange ℚ).LFunction n : ℂ) = (qExpansion 1 M.cut.f).coeff n` for **every** `n : ℕ`;
* `PrimeLevelModularityInput.heckeT_prime`: `T_ℓ f = a_ℓ(f) · f` for every prime `ℓ`;
* `PrimeLevelModularityInput.frickeSign_eq_neg_one`, `slash_fricke_neg`, `frickeEigen_neg`;
* `PrimeLevelModularityInput.brandt_mulVec_eq_LFunction`: when `M.cut.f` equals a
  `ThetaBrandtData.eigenForm`, proves `B(m) · φ_E = LFunction(E, m) • φ_E` for every `m : ℕ`.

Also provides lightweight decidable helpers `trace_level_of_split_node` and
`frobeniusTrace_eq_of_card` to discharge the bad-prime and split-node fields in a few lines.
-/

open UpperHalfPlane hiding I
open Matrix PowerSeries WeierstrassCurve ModularForm TauCeti TauCeti.ModularForm
  CongruenceSubgroup Matrix.SpecialLinearGroup FixedDetMatrices HeckeRing.GL2
open TauTrack.BSDLadder.PrimeLevel TauTrack.BSDLadder.HondaParam TauTrack.HeegnerDenom
  TauTrack.Manin.LevelN TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.CurveTrace
  TauTrack.EichlerFricke
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.PrimeLevel

/-- Generic input for prime-level modularity: a `HeckeEigenCut N`, a curve `W : WeierstrassCurve ℤ`
with `|W.Δ| = N ^ disc_exp` (`1 ≤ disc_exp < 12`), an integral Honda parametrisation `(φ, F, G)`
with leading coefficient `lead_c`, split multiplicative reduction at `N`, and Frobenius-trace
agreement at primes dividing `2 · lead_c`. -/
structure PrimeLevelModularityInput (N : ℕ) [Fact N.Prime] [NeZero N] (W : WeierstrassCurve ℤ) where
  cut : HeckeEigenCut N
  disc_exp : ℕ
  disc_exp_pos : 1 ≤ disc_exp
  disc_exp_lt : disc_exp < 12
  Δ_natAbs : W.Δ.natAbs = N ^ disc_exp
  φ : ℤ⟦X⟧
  F : ℤ⟦X⟧
  G : ℤ⟦X⟧
  lead_c : ℤ
  coeff_φ_eq : ∀ m : ℕ, ((PowerSeries.coeff m φ : ℤ) : ℂ) = 2 * (qExpansion 1 cut.f).coeff m
  coeff_F_0 : PowerSeries.coeff 0 F = 0
  coeff_F_1 : PowerSeries.coeff 1 F = 0
  coeff_F_2 : PowerSeries.coeff 2 F = lead_c
  coeff_G_0 : PowerSeries.constantCoeff G = lead_c
  rel : 4 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
    φ ^ 2 * (F * (4 * G ^ 3 + PowerSeries.C W.b₂ * G ^ 2 * F +
      PowerSeries.C (2 * W.b₄) * G * F ^ 2 + PowerSeries.C W.b₆ * F ^ 3))
  trace_level : (W.map (Int.castRingHom (ZMod N))).frobeniusTrace = 1
  coeff_level : (qExpansion 1 cut.f).coeff N = 1
  trace_bad : ∀ {p : ℕ} [Fact p.Prime], (p = 2 ∨ (p : ℤ) ∣ lead_c) → p ≠ N →
    ((W.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = (qExpansion 1 cut.f).coeff p

namespace PrimeLevelModularityInput

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℤ} (M : PrimeLevelModularityInput N W)
include M

theorem Δ_ne_zero : W.Δ ≠ 0 := by
  intro h0
  have h := M.Δ_natAbs
  rw [h0, Int.natAbs_zero] at h
  exact pow_ne_zero M.disc_exp M.cut.prime.ne_zero h.symm

theorem isElliptic_baseChange : (W.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, isUnit_iff_ne_zero, eq_intCast]
  exact_mod_cast M.Δ_ne_zero

theorem not_dvd_Δ {p : ℕ} (hp : p.Prime) (hN : p ≠ N) : ¬ (p : ℤ) ∣ W.Δ := by
  intro hdvd
  have hnat : p ∣ W.Δ.natAbs := Int.natCast_dvd.mp hdvd
  rw [M.Δ_natAbs] at hnat
  exact hN ((Nat.prime_dvd_prime_iff_eq hp M.cut.prime).mp (hp.dvd_of_dvd_pow hnat))

theorem isElliptic_map {p : ℕ} [hp : Fact p.Prime] (hN : p ≠ N) :
    (W.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact M.not_dvd_Δ hp.out hN

theorem coeff_φ_eq_newform (m : ℕ) :
    ((PowerSeries.coeff m M.φ : ℤ) : ℂ) = 2 * ac M.cut.newform m := by
  rw [ac, M.cut.coe_newform]
  exact M.coeff_φ_eq m

/-- **Eichler–Shimura at every odd prime `p ≠ N` not dividing `lead_c`.** -/
theorem frobeniusTrace_of_unit {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : p ≠ N)
    (hpc : ¬ (p : ℤ) ∣ M.lead_c) :
    ((W.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = (qExpansion 1 M.cut.f).coeff p := by
  have : (W.map (Int.castRingHom (ZMod p))).IsElliptic := M.isElliptic_map hN
  obtain ⟨a, ha⟩ := even_R M.cut.newform M.cut.newform_χ M.cut.prime hp.out
    (R := fun n ↦ PowerSeries.coeff n M.φ) M.coeff_φ_eq_newform hN
  have ha' : PowerSeries.coeff p M.φ = 2 * a := by rw [ha]; ring
  have hφ_0 : PowerSeries.coeff 0 M.φ = 0 := by
    have := M.coeff_φ_eq_newform 0
    rw [ac_zero, mul_zero] at this
    exact_mod_cast this
  have hφ_1 : PowerSeries.coeff 1 M.φ = 2 := by
    have := M.coeff_φ_eq_newform 1
    rw [ac_one, mul_one] at this
    exact_mod_cast this
  have key := frobeniusTrace_eq_of_rel_unit hp2 W hpc
    M.coeff_F_0 M.coeff_F_1 M.coeff_F_2 M.coeff_G_0 hφ_0 hφ_1 M.rel ha'
    (R_prime_mul_prime_mul M.cut.newform M.cut.newform_χ M.cut.prime hp.out
      (R := fun n ↦ PowerSeries.coeff n M.φ) M.coeff_φ_eq_newform hN)
    (fun m hm ↦ R_prime_mul M.cut.newform hp.out
      (R := fun n ↦ PowerSeries.coeff n M.φ) M.coeff_φ_eq_newform hm)
  rw [key]
  have hc := M.coeff_φ_eq p
  rw [ha'] at hc
  push_cast at hc
  linear_combination hc / 2

/-- **Eichler–Shimura at every prime `p`**: `a_p(W) = a_p(f)`. -/
theorem traces (p : ℕ) [hp : Fact p.Prime] :
    ((W.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = (qExpansion 1 M.cut.f).coeff p := by
  by_cases hN : p = N
  · subst hN
    rw [M.trace_level, M.coeff_level]
    norm_cast
  by_cases hp2 : p = 2
  · exact M.trace_bad (Or.inl hp2) hN
  by_cases hpc : (p : ℤ) ∣ M.lead_c
  · exact M.trace_bad (Or.inr hpc) hN
  exact M.frobeniusTrace_of_unit hp2 hN hpc

theorem Δ_dvd : (N : ℤ) ∣ W.Δ := by
  have h1 : N ∣ W.Δ.natAbs := by
    rw [M.Δ_natAbs]
    exact dvd_pow_self N (by have := M.disc_exp_pos; omega)
  exact Int.natCast_dvd.mpr h1

theorem Δ_not_dvd_pow12 : ¬ ((N : ℕ) : ℤ) ^ 12 ∣ W.Δ := by
  intro hd
  have h1 : N ^ 12 ∣ W.Δ.natAbs := by
    have : ((N ^ 12 : ℕ) : ℤ) ∣ W.Δ := by simpa using hd
    exact Int.natCast_dvd.mp this
  rw [M.Δ_natAbs] at h1
  have hle := Nat.le_of_dvd (pow_pos M.cut.prime.pos _) h1
  have hpow : N ^ M.disc_exp < N ^ 12 := Nat.pow_lt_pow_right M.cut.prime.one_lt M.disc_exp_lt
  omega

theorem LFunction_level_pow (e : ℕ) : (W.baseChange ℚ).LFunction (N ^ e) = 1 := by
  have : Fact N.Prime := ⟨M.cut.prime⟩
  rw [LFunction_baseChange_prime_pow_of_dvd W N M.Δ_dvd M.Δ_not_dvd_pow12 e,
    M.trace_level, one_pow]

/-- **Modularity of `W.baseChange ℚ`**: `a_n(E) = a_n(f)` for every `n : ℕ`. -/
theorem modularity (n : ℕ) :
    ((W.baseChange ℚ).LFunction n : ℂ) = (qExpansion 1 M.cut.f).coeff n := by
  have : (W.baseChange ℚ).IsElliptic := M.isElliptic_baseChange
  rw [← M.cut.coe_newform]
  change ((W.baseChange ℚ).LFunction n : ℂ) = ac M.cut.newform n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases hN : p = N
    · subst hN
      rw [M.LFunction_level_pow, coeff_level_pow M.cut.newform M.cut.newform_χ M.cut.prime e,
        ac, M.cut.coe_newform, M.coeff_level, one_pow]
      norm_cast
    · have hap : ((W.baseChange ℚ).LFunction p : ℂ) = ac M.cut.newform p := by
        rw [LFunction_baseChange_prime W p (M.not_dvd_Δ hp hN), ac, M.cut.coe_newform]
        exact M.traces p
      induction e using Nat.twoStepInduction with
      | zero => simp [(W.baseChange ℚ).isMultiplicative_LFunction.map_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two W p (M.not_dvd_Δ hp hN) e,
          coeff_prime_pow_add_two M.cut.newform M.cut.newform_χ M.cut.prime hp hN e,
          ← hap, ← ih0, ← ih1, LFunction_baseChange_prime W p (M.not_dvd_Δ hp hN)]
        push_cast; ring
  | zero => simp [ac_zero]
  | one => simp [(W.baseChange ℚ).isMultiplicative_LFunction.map_one]
  | coprime a b _ _ hab iha ihb =>
    rw [(W.baseChange ℚ).isMultiplicative_LFunction.map_mul_of_coprime hab,
      ac_mul_coprime M.cut.newform hab, ← iha, ← ihb]
    push_cast; ring

theorem heckeT_prime {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    heckeTCuspNat (N := N) 2 ℓ (res M.cut.f) = ((qExpansion 1 M.cut.f).coeff ℓ) • res M.cut.f :=
  M.cut.heckeT_prime hℓ

theorem frickeSign_eq_neg_one : M.cut.newform.frickeSign M.cut.newform_χ = -1 :=
  M.cut.frickeSign_eq_neg_one M.coeff_level

theorem slash_fricke_neg : (⇑M.cut.f ∣[(2 : ℤ)] frickeGL ℝ N) = -⇑M.cut.f :=
  M.cut.slash_fricke_neg M.coeff_level

theorem frickeEigen_neg : FrickeEigen M.cut.f (-1) :=
  M.cut.frickeEigen_neg M.coeff_level

/-- **Brandt eigenline modularity**: if `M.cut.f` coincides with the cusp form of a Brandt
eigenline `φ_E = D.phiOf ψ` (such as `Q{N}Eigen.form{N}_c`), then the Brandt eigenvalues match
`E.LFunction m` for **every** `m : ℕ`: `B(m) · φ_E = LFunction(E, m) • φ_E`. -/
theorem brandt_mulVec_eq_LFunction {h : ℕ} (D : ThetaBrandtData N (Fin h))
    (ψ : Fin h → ℤ) (hψ : ∑ j, ψ j = 0) (a₀ : Fin h) (ha₀ : ψ a₀ ≠ 0)
    (hmul : ∀ m : ℕ, D.bQ m *ᵥ D.phiOf ψ = D.lam ψ a₀ m • D.phiOf ψ)
    (hf : D.eigenForm M.cut.prime ψ hψ a₀ = M.cut.f) (m : ℕ) :
    D.bQ m *ᵥ D.phiOf ψ = ((W.baseChange ℚ).LFunction m : ℚ) • D.phiOf ψ := by
  have hcoeff : (qExpansion 1 (D.eigenForm M.cut.prime ψ hψ a₀)).coeff m =
      ((D.lam ψ a₀ m : ℚ) : ℂ) := by
    have hne := D.phiOf_ne ha₀
    rw [ThetaBrandtData.eigenForm, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0_map N),
      PowerSeries.coeff_smul, D.coeff_rowForm, hmul m, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    have : ((D.phiOf ψ a₀ : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hne
    field_simp
  have h1 := M.modularity m
  rw [← hf, hcoeff] at h1
  have hq : D.lam ψ a₀ m = ((W.baseChange ℚ).LFunction m : ℚ) := by
    have : ((D.lam ψ a₀ m : ℚ) : ℂ) = (((W.baseChange ℚ).LFunction m : ℚ) : ℂ) := by
      simpa using h1.symm
    exact_mod_cast this
  rw [hmul m, hq]

/-- **Brandt eigenline modularity (via Sturm identification)**: if a `ThetaBrandtData` eigenline
agrees with `M.cut.f` on coefficients `< 2 * (N + 1) / 12 + 1`, then `D.eigenForm = M.cut.f`,
`E.LFunction m = (qExpansion 1 (D.eigenForm ...)).coeff m`, and
`B(m) · φ_E = E.LFunction m • φ_E` for every `m : ℕ`. -/
theorem brandt_modularity_of_sturm {h : ℕ} (D : ThetaBrandtData N (Fin h))
    (ψ : Fin h → ℤ) (hψ : ∑ j, ψ j = 0) (a₀ : Fin h) (ha₀ : ψ a₀ ≠ 0)
    (hmul : ∀ m : ℕ, D.bQ m *ᵥ D.phiOf ψ = D.lam ψ a₀ m • D.phiOf ψ)
    (hsturm : ∀ m < 2 * (N + 1) / 12 + 1, (qExpansion 1 M.cut.f).coeff m = (D.lam ψ a₀ m : ℂ)) :
    D.eigenForm M.cut.prime ψ hψ a₀ = M.cut.f ∧
      (∀ n : ℕ, ((W.baseChange ℚ).LFunction n : ℂ) =
        (qExpansion 1 (D.eigenForm M.cut.prime ψ hψ a₀)).coeff n) ∧
      (∀ m : ℕ, D.bQ m *ᵥ D.phiOf ψ = ((W.baseChange ℚ).LFunction m : ℚ) • D.phiOf ψ) := by
  have hcoeff : ∀ m : ℕ, (qExpansion 1 (D.eigenForm M.cut.prime ψ hψ a₀)).coeff m =
      ((D.lam ψ a₀ m : ℚ) : ℂ) := by
    intro m
    have hne := D.phiOf_ne ha₀
    rw [ThetaBrandtData.eigenForm, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0_map N),
      PowerSeries.coeff_smul, D.coeff_rowForm, hmul m, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    have : ((D.phiOf ψ a₀ : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hne
    field_simp
  have hf : D.eigenForm M.cut.prime ψ hψ a₀ = M.cut.f := by
    rw [← sub_eq_zero]
    refine TauTrack.TernarySplit.PrimeLevel.cuspFormN_eq_zero_of_coeff M.cut.prime _ fun m hm ↦ ?_
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_Gamma0_map N),
      map_sub, hcoeff m, hsturm m hm, sub_self]
  refine ⟨hf, fun n ↦ by rw [hf]; exact M.modularity n,
    fun m ↦ M.brandt_mulVec_eq_LFunction D ψ hψ a₀ ha₀ hmul hf m⟩

end PrimeLevelModularityInput

/-! ## Lightweight helpers for split-node and bad-prime fields -/

/-- Decidable split-node check for `(W.map (Int.castRingHom (ZMod N))).frobeniusTrace = 1`,
given coordinates `(x₀, y₀)` and distinct slopes `(m₁, m₂)` in `ZMod N` (all 6 side conditions
are discharged by `decide`). -/
theorem trace_level_of_split_node {N : ℕ} [Fact N.Prime] (W : WeierstrassCurve ℤ)
    (x₀ y₀ m₁ m₂ : ZMod N) (hne : m₁ ≠ m₂)
    (hxy : -m₁ - m₂ = (W.a₁ : ZMod N))
    (hx2 : m₁ * m₂ + 3 * x₀ = -(W.a₂ : ZMod N))
    (hy : -2 * y₀ + (m₁ + m₂) * x₀ = (W.a₃ : ZMod N))
    (hx : (m₁ + m₂) * y₀ - 2 * m₁ * m₂ * x₀ - 3 * x₀ ^ 2 = -(W.a₄ : ZMod N))
    (h1 : y₀ ^ 2 - (m₁ + m₂) * x₀ * y₀ + m₁ * m₂ * x₀ ^ 2 + x₀ ^ 3 = -(W.a₆ : ZMod N)) :
    (W.map (Int.castRingHom (ZMod N))).frobeniusTrace = 1 := by
  refine frobeniusTrace_eq_one_of_split_node W x₀ y₀ m₁ m₂ hne fun x y ↦ ?_
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, eq_intCast]
  have hid : ((y - y₀) - m₁ * (x - x₀)) * ((y - y₀) - m₂ * (x - x₀)) - (x - x₀) ^ 3 =
      (y ^ 2 + (W.a₁ : ZMod N) * x * y + (W.a₃ : ZMod N) * y) -
        (x ^ 3 + (W.a₂ : ZMod N) * x ^ 2 + (W.a₄ : ZMod N) * x + (W.a₆ : ZMod N)) := by
    linear_combination x * y * hxy + x ^ 2 * hx2 + y * hy + x * hx + h1
  constructor
  · intro h; linear_combination h + hid
  · intro h; linear_combination h - hid

/-- Compute `(W.map (Int.castRingHom (ZMod p))).frobeniusTrace = a` from a single decidable
cardinality check on `ZMod p × ZMod p`. -/
theorem frobeniusTrace_eq_of_card (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] (a : ℤ)
    (hcard : (p : ℤ) - (Fintype.card {q : ZMod p × ZMod p //
      q.2 ^ 2 + (W.a₁ : ZMod p) * q.1 * q.2 + (W.a₃ : ZMod p) * q.2 =
        q.1 ^ 3 + (W.a₂ : ZMod p) * q.1 ^ 2 + (W.a₄ : ZMod p) * q.1 + (W.a₆ : ZMod p)} : ℤ) = a) :
    (W.map (Int.castRingHom (ZMod p))).frobeniusTrace = a := by
  rw [frobeniusTrace_map_int, Nat.card_eq_fintype_card]
  exact hcard

/-! ## Integral `2 f` power series for `BrandtPlaneEigen` with arbitrary `d ≥ 1` -/

section ScaledNewform

/-- Elementary integrality lemma: if `R : ℕ → ℤ` satisfies `R 0 = 1 · c` (wait: `R 1 = c`) and
the Hecke prime-power recurrence `c · R(p^{n+2}) = R(p) · R(p^{n+1}) − c · p · R(p^n)` with
`c ≠ 0`, then `c ∣ R p`. -/
private theorem dvd_prime_of_hecke_rec {c : ℤ} (hc : c ≠ 0) (p : ℕ) (R : ℕ → ℤ)
    (hR0 : R 1 = c)
    (hrec : ∀ n : ℕ, c * R (p ^ (n + 2)) = R p * R (p ^ (n + 1)) - c * (p : ℤ) * R (p ^ n)) :
    c ∣ R p := by
  set a : ℚ := (R p : ℚ) / c
  set u : ℤ := a.num
  set v : ℕ := a.den
  have hvpos : 0 < v := a.pos
  have hcop : Nat.Coprime u.natAbs v := a.reduced
  have hcu : c * u = (v : ℤ) * R p := by
    have hq : (u : ℚ) / (v : ℚ) = (R p : ℚ) / (c : ℚ) := by
      simpa [u, v] using Rat.num_div_den a
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    have hvQ : (v : ℚ) ≠ 0 := by exact_mod_cast hvpos.ne'
    have hmul : (c : ℚ) * (u : ℚ) = (v : ℚ) * (R p : ℚ) := by
      field_simp [hcQ, hvQ] at hq
      linarith
    exact_mod_cast hmul
  -- Define `z : ℕ → ℤ` by `z 0 = 1`, `z 1 = u`, `z (n+2) = u * z (n+1) - p * v^2 * z n`.
  let z : ℕ → ℤ := fun n ↦ Nat.twoStepInduction (motive := fun _ ↦ ℤ) 1 u
    (fun _ z0 z1 ↦ u * z1 - (p : ℤ) * (v : ℤ) ^ 2 * z0) n
  have hz0 : z 0 = 1 := rfl
  have hz1 : z 1 = u := rfl
  have hz_step : ∀ n, z (n + 2) = u * z (n + 1) - (p : ℤ) * (v : ℤ) ^ 2 * z n := fun _ ↦ rfl
  have hcz : ∀ n, c * z n = (v : ℤ) ^ n * R (p ^ n) := fun n ↦ by
    induction n using Nat.twoStepInduction with
    | zero => simpa [hz0] using hR0.symm
    | one => simpa [hz1, pow_one] using hcu
    | more n ih0 ih1 =>
      have hstep := hrec n
      have hmul : c * (c * z (n + 2)) = c * ((v : ℤ) ^ (n + 2) * R (p ^ (n + 2))) := by
        rw [hz_step]
        calc c * (c * (u * z (n + 1) - (p : ℤ) * (v : ℤ) ^ 2 * z n))
            = (c * u) * (c * z (n + 1)) - c * (p : ℤ) * (v : ℤ) ^ 2 * (c * z n) := by ring
          _ = ((v : ℤ) * R p) * ((v : ℤ) ^ (n + 1) * R (p ^ (n + 1))) -
                c * (p : ℤ) * (v : ℤ) ^ 2 * ((v : ℤ) ^ n * R (p ^ n)) := by rw [hcu, ih1, ih0]
          _ = (v : ℤ) ^ (n + 2) * (R p * R (p ^ (n + 1)) - c * (p : ℤ) * R (p ^ n)) := by ring
          _ = (v : ℤ) ^ (n + 2) * (c * R (p ^ (n + 2))) := by rw [hstep]
          _ = c * ((v : ℤ) ^ (n + 2) * R (p ^ (n + 2))) := by ring
      exact mul_left_cancel₀ hc hmul
  have hv1 : v = 1 := by
    by_contra hvne
    have hq : v.minFac.Prime := Nat.minFac_prime hvne
    set q := v.minFac
    have hqv : (q : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd v)
    have hqu : ¬ (q : ℤ) ∣ u := by
      intro hd
      have h1 : q ∣ u.natAbs := Int.natCast_dvd.mp hd
      have h2 : q ∣ Nat.gcd u.natAbs v := Nat.dvd_gcd h1 (Nat.minFac_dvd v)
      rw [hcop] at h2
      exact hq.not_dvd_one h2
    have hz_mod : ∀ n, (q : ℤ) ∣ (z n - u ^ n) := fun n ↦ by
      induction n using Nat.twoStepInduction with
      | zero => simp [hz0]
      | one => simp [hz1]
      | more n ih0 ih1 =>
        rw [hz_step]
        have h1 : (q : ℤ) ∣ u * (z (n + 1) - u ^ (n + 1)) := dvd_mul_of_dvd_right ih1 u
        have h2 : (q : ℤ) ∣ (p : ℤ) * (v : ℤ) ^ 2 * z n := by
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hqv (by norm_num)) _) _
        have hdiff := dvd_sub h1 h2
        have heq : u * (z (n + 1) - u ^ (n + 1)) - (p : ℤ) * (v : ℤ) ^ 2 * z n =
            (u * z (n + 1) - (p : ℤ) * (v : ℤ) ^ 2 * z n) - u ^ (n + 2) := by ring
        rwa [heq] at hdiff
    have hq_not_z : ∀ n, ¬ (q : ℤ) ∣ z n := fun n hd ↦ by
      have hsub := dvd_sub hd (hz_mod n)
      have heq : z n - (z n - u ^ n) = u ^ n := by ring
      rw [heq] at hsub
      exact hqu ((Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).dvd_of_dvd_pow hsub)
    have hq_pow_c : ∀ n : ℕ, (q : ℤ) ^ n ∣ c := fun n ↦ by
      have h1 : (q : ℤ) ^ n ∣ c * z n := by
        rw [hcz n]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hqv n) _
      have hcop_q : IsCoprime ((q : ℤ) ^ n) (z n) :=
        ((Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).coprime_iff_not_dvd.mpr
          (hq_not_z n)).pow_left
      exact hcop_q.dvd_of_dvd_mul_right h1
    have hbig := hq_pow_c c.natAbs
    have hnat : q ^ c.natAbs ∣ c.natAbs := by
      have : ((q ^ c.natAbs : ℕ) : ℤ) ∣ c := by simpa using hbig
      exact Int.natCast_dvd.mp this
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hnat
    have hlt : c.natAbs < q ^ c.natAbs :=
      lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hq.two_le c.natAbs)
    omega
  refine ⟨u, ?_⟩
  rw [hv1, Nat.cast_one, one_mul] at hcu
  exact hcu.symm

namespace BrandtPlaneEigen

variable {N : ℕ} [Fact N.Prime] [NeZero N] (B : BrandtPlaneEigen N)

/-- Every Fourier coefficient `R(m) = ∑ v_k r_k(2m)` of a `BrandtPlaneEigen` with `2 * B.d ∣ B.R N`
is divisible by `2 * B.d` (so `a_m(f) ∈ ℤ` for every `m : ℕ`). -/
theorem two_mul_d_dvd_R (hRN : 2 * B.d ∣ B.R N) (m : ℕ) :
    2 * B.d ∣ B.R m := by
  set cut := B.toHeckeEigenCut
  have h2d : 2 * B.d ≠ 0 := mul_ne_zero (by norm_num) B.hd
  have hR_ac : ∀ n, (B.R n : ℂ) = (2 * B.d : ℤ) * ac cut.newform n := fun n ↦ by
    have hq := B.qExpansion_cusp_coeff n
    rw [ac, cut.coe_newform]
    change (B.R n : ℂ) = (2 * B.d : ℤ) * (qExpansion 1 B.cusp).coeff n
    rw [hq]
    have hdC : (B.d : ℂ) ≠ 0 := by exact_mod_cast B.hd
    push_cast
    field_simp [hdC]
  obtain ⟨sN, hsN⟩ := hRN
  have hcoeffN : ac cut.newform N = (sN : ℂ) := by
    have h := hR_ac N
    rw [hsN] at h
    have h2dC : ((2 * B.d : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2d
    exact mul_left_cancel₀ h2dC (by push_cast at h ⊢; linear_combination -h)
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero =>
    have h0 : (B.R 0 : ℂ) = 0 := by rw [hR_ac 0, ac_zero, mul_zero]
    have h0Z : B.R 0 = 0 := by exact_mod_cast h0
    rw [h0Z]; exact dvd_zero _
  | one =>
    rw [B.R_one]
  | prime_pow p e hp he =>
    clear he
    by_cases hN : p = N
    · rcases hN with rfl
      have heC : (B.R (p ^ e) : ℂ) = ((2 * B.d * sN ^ e : ℤ) : ℂ) := by
        rw [hR_ac, coeff_level_pow cut.newform cut.newform_χ B.prime e, hcoeffN]
        push_cast; ring
      have heZ : B.R (p ^ e) = 2 * B.d * sN ^ e := by exact_mod_cast heC
      exact ⟨sN ^ e, heZ⟩
    · have hrec : ∀ n, (2 * B.d) * B.R (p ^ (n + 2)) =
          B.R p * B.R (p ^ (n + 1)) - (2 * B.d) * (p : ℤ) * B.R (p ^ n) := fun n ↦ by
        have hC : (((2 * B.d) * B.R (p ^ (n + 2)) : ℤ) : ℂ) =
            ((B.R p * B.R (p ^ (n + 1)) - (2 * B.d) * (p : ℤ) * B.R (p ^ n) : ℤ) : ℂ) := by
          push_cast
          rw [hR_ac (p ^ (n + 2)), hR_ac p, hR_ac (p ^ (n + 1)), hR_ac (p ^ n),
            coeff_prime_pow_add_two cut.newform cut.newform_χ B.prime hp hN n]
          push_cast; ring
        exact_mod_cast hC
      have hp_dvd : 2 * B.d ∣ B.R p := dvd_prime_of_hecke_rec h2d p B.R B.R_one hrec
      obtain ⟨ap, hap⟩ := hp_dvd
      induction e using Nat.twoStepInduction with
      | zero => rw [pow_zero, B.R_one]
      | one => rw [pow_one]; exact ⟨ap, hap⟩
      | more n ih0 ih1 =>
        obtain ⟨k0, hk0⟩ := ih0
        obtain ⟨k1, hk1⟩ := ih1
        refine ⟨ap * k1 - (p : ℤ) * k0, ?_⟩
        have hstep := hrec n
        rw [hap, hk1, hk0] at hstep
        exact mul_left_cancel₀ h2d (by linear_combination hstep)
  | coprime a b _ _ hab iha ihb =>
    obtain ⟨ka, hka⟩ := iha
    obtain ⟨kb, hkb⟩ := ihb
    refine ⟨ka * kb, ?_⟩
    have hC : (B.R (a * b) : ℂ) = ((2 * B.d * (ka * kb) : ℤ) : ℂ) := by
      rw [hR_ac (a * b), ac_mul_coprime cut.newform hab]
      have haC : ac cut.newform a = (ka : ℂ) := by
        have h := hR_ac a; rw [hka] at h; push_cast at h
        have h2dC : (2 * (B.d : ℂ)) ≠ 0 := by exact_mod_cast h2d
        exact mul_left_cancel₀ h2dC (by linear_combination -h)
      have hbC : ac cut.newform b = (kb : ℂ) := by
        have h := hR_ac b; rw [hkb] at h; push_cast at h
        have h2dC : (2 * (B.d : ℂ)) ≠ 0 := by exact_mod_cast h2d
        exact mul_left_cancel₀ h2dC (by linear_combination -h)
      rw [haC, hbC]; push_cast; ring
    exact_mod_cast hC

/-- Integral power series `φ = 2 · f ∈ ℤ⟦X⟧` attached to `B : BrandtPlaneEigen N`
(even when `B.d > 1`). -/
def phiInt : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ B.R m / B.d

theorem coeff_phiInt_eq (hRN : 2 * B.d ∣ B.R N) (m : ℕ) :
    ((PowerSeries.coeff m B.phiInt : ℤ) : ℂ) = 2 * (qExpansion 1 B.cusp).coeff m := by
  rw [phiInt, PowerSeries.coeff_mk, B.qExpansion_cusp_coeff m]
  obtain ⟨k, hk⟩ := B.two_mul_d_dvd_R hRN m
  have hdiv : B.R m / B.d = 2 * k := by
    rw [hk, show 2 * B.d * k = (2 * k) * B.d by ring, Int.mul_ediv_cancel _ B.hd]
  rw [hdiv, hk]
  have hdC : (B.d : ℂ) ≠ 0 := by exact_mod_cast B.hd
  push_cast
  field_simp [hdC]

theorem C_d_mul_phiInt (hRN : 2 * B.d ∣ B.R N) :
    PowerSeries.C B.d * B.phiInt = PowerSeries.mk B.R := by
  ext m
  rw [PowerSeries.coeff_C_mul, phiInt, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  obtain ⟨k, hk⟩ := B.two_mul_d_dvd_R hRN m
  have hdvd : B.d ∣ B.R m := ⟨2 * k, by linear_combination hk⟩
  exact Int.mul_ediv_cancel' hdvd

/-- Cancel `(C B.d) ^ 2` from the scaled Weierstrass identity `4 d² h² = phiScaled² F inner`
to obtain the unscaled identity `4 h² = phiInt² F inner` required by `PrimeLevelModularityInput`. -/
theorem rel_of_scaled_rel (hRN : 2 * B.d ∣ B.R N)
    {phiScaled F G : ℤ⟦X⟧} {W : WeierstrassCurve ℤ}
    (hphi : phiScaled = PowerSeries.mk B.R)
    (hrel : 4 * (PowerSeries.C B.d) ^ 2 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
      phiScaled ^ 2 * (F * (4 * G ^ 3 + PowerSeries.C W.b₂ * G ^ 2 * F +
        PowerSeries.C (2 * W.b₄) * G * F ^ 2 + PowerSeries.C W.b₆ * F ^ 3))) :
    4 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
      B.phiInt ^ 2 * (F * (4 * G ^ 3 + PowerSeries.C W.b₂ * G ^ 2 * F +
        PowerSeries.C (2 * W.b₄) * G * F ^ 2 + PowerSeries.C W.b₆ * F ^ 3)) := by
  have hd2 : (PowerSeries.C B.d : ℤ⟦X⟧) ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    simp [B.hd] at this
  apply mul_left_cancel₀ hd2
  rw [hphi, ← B.C_d_mul_phiInt hRN, mul_pow] at hrel
  linear_combination hrel

end BrandtPlaneEigen

end ScaledNewform

end TauTrack.PrimeLevel
