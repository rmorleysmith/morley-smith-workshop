module

public import TauTrack.Szpiro.CartierHasse
public import TauTrack.Szpiro.X0ElevenCurve
public import TauTrack.Szpiro.ManinLattice11
public import TauTrack.BSDLadder.Velu11
public import TauTrack.ElevenFive.Torsion
public import TauTrack.ElevenFive.Congruence
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

/-!
# Eichler–Shimura at level 11

**Theorem** (Eichler 1954; Shimura 1958). For every prime `p ≠ 11`, `a_p(E) = a(p)`, where
`E : y² + y = x³ − x² − 10x − 20` is 11a1 and `f = η(z)²η(11z)² = ∑ a(n)qⁿ`
(`frobeniusTrace_curve11a2_eq_newform11`). Hence `L(E, s) = L(f, s)` (`modularity_E11Q`), the rank
clause of the Birch–Swinnerton-Dyer conjecture holds for 11a1 (`analyticOrderAt_eq_finrank_E11Q`),
and the full statement follows from `Ш[p] = 0` at the odd primes (`birchSwinnertonDyer_E11Q_of_sha`)
or from `#Ш = 1` (`birchSwinnertonDyer_E11Q_of_card_sha`, `bsdInputs11_of_card_sha`).

## The argument

1. **Fricke's functions over `ℤ`.** With `u = 12000`, `F = uF₄ = −100E₄ − 28704g² + 5808gE₂* +
   121E₂*²` and `G = g·θF − 2F·θg = uG₈`, Sturm's identity (`X0Eleven.sturm16`) becomes
   `uG² = g²(4F³ − 4uF²g² − 40u²Fg⁴ − 79u³g⁶)` in `ℤ⟦q⟧` (`relZ`).
2. **Cartier modulo `p ≥ 7`.** Over `𝔽_p`, `x = F/(ug²) = A/q²` and `2y + 1 = G/(ug⁴) = B/q³` give
   a point of `E` over `𝔽_p((q))` with invariant differential `g dq/q`, so
   `a_p(E) ≡ a(p) (mod p)` (`Cartier.frobeniusTrace_eq_coeff_pred`,
   `frobeniusTrace_curve11a2_eq_newform11_zmod`).
3. **Hecke's bound.** `|a(p)| ≤ p + 1` (`abs_newform11_le`): otherwise the recursion
   `a(p^{j+2}) = a(p)a(p^{j+1}) − p·a(p^j)` gives `|a(pʲ)| ≥ (p + 1)ʲ`, against `a(n) = O(n)`
   (Mathlib's `CuspFormClass.qExpansion_isBigO`).
4. **Hasse's bound** `a_p(E)² ≤ 4p` (TauCeti).
5. **Modulo `5`.** `a_p(E) ≡ 1 + p ≡ a(p)`: the rational `5`-torsion of `E` and the congruence
   `f ≡ E₂* (mod 5)` (`ElevenFive`). So `a(p) − a_p(E) = 5pm` with `|5pm| < 5p`, and `m = 0`.
6. `p = 2, 3, 5` by counting points (`frobeniusTrace_two`, `frobeniusTrace_three`,
   `frobeniusTrace_five`).

## Classical links

* The Eichler–Shimura congruence `T_p = F + V` (Frobenius plus Verschiebung) on `J₀(11) = X₀(11)`;
  11a1 is the first modular elliptic curve, with Fricke's parametrization of `X₀(11)`.
* Step 2 is the Cartier operator on the invariant differential, the first Atkin–Swinnerton-Dyer
  congruence.
* Step 5 is Mazur's Eisenstein ideal at `11`: `5` divides the numerator of `(11 − 1)/12`.

## References

* M. Eichler, *Quaternäre quadratische Formen und die Riemannsche Vermutung für die
  Kongruenzzetafunktion*, Arch. Math. 5 (1954).
* G. Shimura, *Correspondances modulaires et les fonctions ζ de courbes algébriques*, J. Math. Soc.
  Japan 10 (1958).
* A. O. L. Atkin, H. P. F. Swinnerton-Dyer, *Modular forms on noncongruence subgroups*, Proc.
  Sympos. Pure Math. 19 (1971).
* B. Mazur, *Modular curves and the Eisenstein ideal*, Publ. Math. IHÉS 47 (1977).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Filter Topology
open WeierstrassCurve TauCeti.WorkedExamples PowerSeries
open scoped MatrixGroups

namespace TauTrack.Szpiro.EichlerShimura

open TauTrack.ElevenFive TauTrack.S73.ElevenFour
open TauTrack.Szpiro.X0Eleven (F4 G8 e4T sturm16 qExpansion_G8 qExpansion_mul11 m0 m1 m2 m3 m4)

/-! ## Two ring identities -/

theorem sq_B_eq {S : Type*} [CommRing S] {h hi u ui F G X : S} (hhi : h * hi = 1)
    (huu : u * ui = 1) (hrel : u * G ^ 2 = h ^ 2 * (4 * F ^ 3 - 4 * u * F ^ 2 * X ^ 2 * h ^ 2 -
      40 * u ^ 2 * F * X ^ 4 * h ^ 4 - 79 * u ^ 3 * X ^ 6 * h ^ 6)) :
    (ui * G * hi ^ 4) ^ 2 = 4 * (ui * F * hi ^ 2) ^ 3 - 4 * (ui * F * hi ^ 2) ^ 2 * X ^ 2 -
      40 * (ui * F * hi ^ 2) * X ^ 4 - 79 * X ^ 6 := by
  linear_combination (ui ^ 3 * hi ^ 8) * hrel +
    (-ui ^ 3 * (h * hi + 1) * (-4 * F ^ 3 * hi ^ 6 + 4 * F ^ 2 * X ^ 2 * h ^ 2 * hi ^ 6 * u +
      4 * F ^ 2 * X ^ 2 * hi ^ 4 * u + 40 * F * X ^ 4 * h ^ 4 * hi ^ 6 * u ^ 2 +
      40 * F * X ^ 4 * h ^ 2 * hi ^ 4 * u ^ 2 + 40 * F * X ^ 4 * hi ^ 2 * u ^ 2 +
      79 * X ^ 6 * h ^ 6 * hi ^ 6 * u ^ 3 + 79 * X ^ 6 * h ^ 4 * hi ^ 4 * u ^ 3 +
      79 * X ^ 6 * h ^ 2 * hi ^ 2 * u ^ 3 + 79 * X ^ 6 * u ^ 3)) * hhi +
    (-4 * F ^ 2 * X ^ 2 * hi ^ 4 * ui ^ 2 - 40 * F * X ^ 4 * hi ^ 2 * u * ui ^ 2 -
      40 * F * X ^ 4 * hi ^ 2 * ui - G ^ 2 * hi ^ 8 * ui ^ 2 - 79 * X ^ 6 * u ^ 2 * ui ^ 2 -
      79 * X ^ 6 * u * ui - 79 * X ^ 6) * huu

theorem theta_A_eq {S : Type*} [CommRing S] {h hi ui F tF th thi : S} (hhi : h * hi = 1)
    (hthi : th * hi + h * thi = 0) :
    ui * (tF * hi ^ 2 + F * (2 * hi * thi)) - 2 * (ui * F * hi ^ 2) =
      h * (ui * (h * tF - 2 * (F * (h + th))) * hi ^ 4) := by
  linear_combination (2 * ui * F * hi ^ 2) * hthi + (hi * ui * (2 * F * h * hi ^ 2 +
    2 * F * hi ^ 2 * th + 2 * F * hi - 2 * F * thi - h * hi ^ 2 * tF - hi * tF)) * hhi

/-! ## Integral `q`-expansions -/

/-- `g = η(z)²η(11z)² = ∑ a(n) qⁿ` over `ℤ`. -/
noncomputable def gZ : ℤ⟦X⟧ := mk fun n ↦ newform11 n

/-- `g/q`. -/
noncomputable def hZ : ℤ⟦X⟧ := mk fun n ↦ newform11 (n + 1)

/-- `E₄` over `ℤ`. -/
noncomputable def e4Z : ℤ⟦X⟧ := mk e4T

/-- `E₂* = E₂(z) − 11E₂(11z)` over `ℤ`. -/
noncomputable def eZ : ℤ⟦X⟧ := mk S73.ElevenFour.eI

/-- `12000·F₄ = −100E₄ − 28704g² + 5808gE₂* + 121E₂*²`. -/
noncomputable def FZ : ℤ⟦X⟧ := -100 * e4Z - 28704 * gZ ^ 2 + 5808 * (gZ * eZ) + 121 * eZ ^ 2

/-- `12000·G₈ = g·θ(12000F₄) − 2·12000F₄·θg`. -/
noncomputable def GZ : ℤ⟦X⟧ := gZ * Cartier.theta FZ - 2 * (FZ * Cartier.theta gZ)

theorem constantCoeff_FZ : constantCoeff FZ = 12000 := by
  have a : constantCoeff e4Z = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, e4Z, coeff_mk]
    rfl
  have b : constantCoeff gZ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, gZ, coeff_mk, newform11_zero]
  have c : constantCoeff eZ = -10 := by
    rw [← coeff_zero_eq_constantCoeff_apply, eZ, coeff_mk]
    rfl
  simp only [FZ, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, a, b, c]
  norm_num

theorem gZ_eq : gZ = X * hZ := by
  ext n
  rcases n with _ | n
  · simp [gZ, newform11_zero]
  · rw [coeff_succ_X_mul]
    simp [gZ, hZ]

theorem map_gZ : map (Int.castRingHom ℂ) gZ = qExpansion 1 gF := by
  ext n
  simp [gZ, coeff_gF]

theorem map_e4Z : map (Int.castRingHom ℂ) e4Z = qExpansion 1 e4 := by
  ext n
  rw [coeff_map, e4Z, coeff_mk, coeff_e4, e4T, eq_intCast]
  split_ifs <;> push_cast <;> rfl

theorem map_eZ : map (Int.castRingHom ℂ) eZ = qExpansion 1 eF := by
  ext n
  rw [coeff_map, eZ, coeff_mk, coeff_eF, eq_intCast]

theorem qExpansion_eq_qExpansionAt {k : ℤ} (f : ModularForm Γ₁₁ k) :
    qExpansion 1 f = qExpansionAt 1 f := by
  rw [qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

theorem qExpansion_gg : qExpansion 1 gg = qExpansion 1 gF * qExpansion 1 gF :=
  qExpansion_mul11 gF gF

theorem qExpansion_ge : qExpansion 1 ge = qExpansion 1 gF * qExpansion 1 eF :=
  qExpansion_mul11 gF eF

theorem qExpansion_ee : qExpansion 1 ee = qExpansion 1 eF * qExpansion 1 eF :=
  qExpansion_mul11 eF eF

theorem qExpansion_m0 : qExpansion 1 m0 = qExpansion 1 G8 * qExpansion 1 G8 :=
  qExpansion_mul11 G8 G8

theorem qExpansion_F4 : qExpansion 1 F4 = C (-1 / 120) * qExpansion 1 e4 +
    C (-299 / 125) * qExpansion 1 gg + C (121 / 250) * qExpansion 1 ge +
    C (121 / 12000) * qExpansion 1 ee := by
  rw [qExpansion_eq_qExpansionAt, F4]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]

theorem map_FZ : map (Int.castRingHom ℂ) FZ = 12000 * qExpansion 1 F4 := by
  have e : ∀ a b : ℂ, 12000 * a = b → (12000 : ℂ⟦X⟧) * C a = C b := fun a b hab ↦ by
    rw [← map_ofNat C 12000, ← map_mul, hab]
  have k1 := e (-1 / 120) (-100) (by norm_num)
  have k2 := e (-299 / 125) (-28704) (by norm_num)
  have k3 := e (121 / 250) 5808 (by norm_num)
  have k4 := e (121 / 12000) 121 (by norm_num)
  rw [qExpansion_F4, FZ, qExpansion_gg, qExpansion_ge, qExpansion_ee]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_gZ, map_e4Z, map_eZ]
  simp only [map_neg, map_ofNat] at k1 k2 k3 k4
  linear_combination (-qExpansion 1 e4) * k1 - qExpansion 1 gF ^ 2 * k2 -
    qExpansion 1 gF * qExpansion 1 eF * k3 - qExpansion 1 eF ^ 2 * k4

theorem cartier_theta_eq (f : ℂ⟦X⟧) : Cartier.theta f = TauTrack.theta f := by
  ext n
  rw [Cartier.coeff_theta, TauTrack.coeff_theta]

/-- The weight-16 identity on `q`-expansions. -/
theorem qExpansion_sturm16 : qExpansion 1 G8 ^ 2 = qExpansion 1 gF ^ 2 *
    (4 * qExpansion 1 F4 ^ 3 - 4 * qExpansion 1 F4 ^ 2 * qExpansion 1 gF ^ 2 -
      40 * qExpansion 1 F4 * qExpansion 1 gF ^ 4 - 79 * qExpansion 1 gF ^ 6) := by
  have h := congrArg (qExpansionAt (Γ := Γ₁₁) (k := 16) 1) sturm16
  simp only [map_sub, map_smul, ← qExpansion_eq_qExpansionAt] at h
  simp only [qExpansion_m0, m1, m2, m3, m4, ModularForm.qExpansion_mcast, qExpansion_mul11,
    qExpansion_gg,
    smul_eq_C_mul, map_ofNat] at h
  linear_combination h

/-- **The weight-16 identity over `ℤ`**: `12000·G² = g²(4F³ − 4uF²g² − 40u²Fg⁴ − 79u³g⁶)` with
`u = 12000`, `F = uF₄`, `G = uG₈`. -/
theorem relZ : 12000 * GZ ^ 2 = gZ ^ 2 * (4 * FZ ^ 3 - 4 * 12000 * FZ ^ 2 * gZ ^ 2 -
    40 * 12000 ^ 2 * FZ * gZ ^ 4 - 79 * 12000 ^ 3 * gZ ^ 6) := by
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  have hG : map (Int.castRingHom ℂ) GZ = 12000 * qExpansion 1 G8 := by
    rw [GZ, map_sub, map_mul, map_mul, map_mul, Cartier.map_theta, Cartier.map_theta, map_FZ,
      map_gZ, qExpansion_G8, map_ofNat, show (12000 : ℂ⟦X⟧) = C 12000 from (map_ofNat C 12000).symm,
      Cartier.theta_C_mul, cartier_theta_eq, cartier_theta_eq, smul_eq_C_mul, map_ofNat C 2]
    ring
  simp only [map_mul, map_sub, map_pow, map_ofNat, hG, map_FZ, map_gZ]
  linear_combination (12000 : ℂ⟦X⟧) ^ 3 * qExpansion_sturm16

/-! ## Reduction modulo `p` -/

section ModP

variable {p : ℕ} [Fact p.Prime]

theorem twelveThousand_ne_zero (hp7 : 7 ≤ p) : (12000 : ZMod p) ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  intro h0
  have h1 : ((12000 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff, show 12000 = 2 ^ 5 * (3 * 5 ^ 3) by norm_num] at h1
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
    omega
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
      omega

theorem b_curve11a2_map :
    C (curve11a2.map (Int.castRingHom (ZMod p))).b₂ = (-4 : (ZMod p)⟦X⟧) ∧
      C (2 * (curve11a2.map (Int.castRingHom (ZMod p))).b₄) = (-40 : (ZMod p)⟦X⟧) ∧
      C (curve11a2.map (Int.castRingHom (ZMod p))).b₆ = (-79 : (ZMod p)⟦X⟧) := by
  simp only [b₂, b₄, b₆]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [map_neg, map_ofNat]

/-- **Cartier at `11`**: `a_p(E) ≡ a_p(f) (mod p)` for every prime `p ≥ 7`, with
`E : y² + y = x³ − x² − 10x − 20` and `f = η(z)²η(11z)²`. -/
theorem frobeniusTrace_curve11a2_eq_newform11_zmod (hp7 : 7 ≤ p) :
    (((curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℤ) : ZMod p) =
      (newform11 p : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  have hp2 : p ≠ 2 := by omega
  set h := map (Int.castRingHom (ZMod p)) hZ with hh
  set F := map (Int.castRingHom (ZMod p)) FZ with hF
  set G' := h * Cartier.theta F - 2 * (F * (h + Cartier.theta h)) with hG'
  have hX : map (Int.castRingHom (ZMod p)) gZ = X * h := by rw [gZ_eq, map_mul, map_X]
  have hθX : Cartier.theta (X : (ZMod p)⟦X⟧) = X := by
    simpa using Cartier.theta_X_pow (R := ZMod p) 1
  have hGX : map (Int.castRingHom (ZMod p)) GZ = X * G' := by
    rw [GZ, map_sub, map_mul, map_mul, map_mul, Cartier.map_theta, Cartier.map_theta, hX,
      Cartier.theta_mul, hθX, map_ofNat, hG']
    ring
  have hrel := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) relZ
  simp only [map_mul, map_pow, map_sub, map_ofNat, hGX, hX, ← hF] at hrel
  have hrel' : 12000 * G' ^ 2 = h ^ 2 * (4 * F ^ 3 - 4 * 12000 * F ^ 2 * X ^ 2 * h ^ 2 -
      40 * 12000 ^ 2 * F * X ^ 4 * h ^ 4 - 79 * 12000 ^ 3 * X ^ 6 * h ^ 6) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ZMod p)))
    linear_combination hrel
  have h0 : constantCoeff h = 1 := by
    rw [hh, ← coeff_zero_eq_constantCoeff_apply, coeff_map, hZ, coeff_mk, zero_add,
      newform11_one, map_one]
  have F0 : constantCoeff F = 12000 := by
    rw [hF, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_FZ, map_ofNat]
  have hu := twelveThousand_ne_zero hp7
  set c : ZMod p := (12000 : ZMod p)⁻¹ with hc
  have hhi : h * h⁻¹ = 1 := PowerSeries.mul_inv_cancel h (by rw [h0]; exact one_ne_zero)
  have huu : (12000 : (ZMod p)⟦X⟧) * C c = 1 := by
    rw [← map_ofNat C 12000, ← map_mul, mul_inv_cancel₀ hu, map_one]
  have hthi : Cartier.theta h * h⁻¹ + h * Cartier.theta h⁻¹ = 0 := by
    rw [← Cartier.theta_mul, mul_comm, ← mul_comm h, hhi, Cartier.theta_one]
  have hB := sq_B_eq hhi huu hrel'
  have hθA : Cartier.theta (C c * F * h⁻¹ ^ 2) =
      C c * (Cartier.theta F * h⁻¹ ^ 2 + F * (2 * h⁻¹ * Cartier.theta h⁻¹)) := by
    rw [Cartier.theta_mul, Cartier.theta_C_mul, Cartier.theta_pow]
    norm_num
    ring
  have hθ : Cartier.theta (C c * F * h⁻¹ ^ 2) - 2 * (C c * F * h⁻¹ ^ 2) =
      h * (C c * G' * h⁻¹ ^ 4) := by
    rw [hθA, hG']
    exact theta_A_eq hhi hthi
  have hi0 : constantCoeff h⁻¹ = 1 := by
    have := congrArg constantCoeff hhi
    rwa [map_mul, h0, one_mul, map_one] at this
  have hA0 : constantCoeff (C c * F * h⁻¹ ^ 2) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_C, F0, map_pow, hi0, one_pow, mul_one, hc,
      inv_mul_cancel₀ hu]
    exact one_ne_zero
  obtain ⟨hb₂, hb₄, hb₆⟩ := b_curve11a2_map (p := p)
  have hBW : (C c * G' * h⁻¹ ^ 4) ^ 2 = 4 * (C c * F * h⁻¹ ^ 2) ^ 3 +
      C (curve11a2.map (Int.castRingHom (ZMod p))).b₂ * (C c * F * h⁻¹ ^ 2) ^ 2 * X ^ 2 +
      C (2 * (curve11a2.map (Int.castRingHom (ZMod p))).b₄) * (C c * F * h⁻¹ ^ 2) * X ^ 4 +
      C (curve11a2.map (Int.castRingHom (ZMod p))).b₆ * X ^ 6 := by
    rw [hb₂, hb₄, hb₆, hB]
    ring
  rw [Cartier.frobeniusTrace_eq_coeff_pred hp2 _ hBW hθ hA0 h0, hh, coeff_map, hZ, coeff_mk,
    Nat.sub_add_cancel hp.one_le, eq_intCast]

end ModP

/-! ## Hecke's bound at a prime -/

/-- A sequence with `b₀ = 1`, `b₁ = a` and `b_{j+2} = a·b_{j+1} − P·b_j`, `a ≥ P + 2`, grows at
least like `(P + 1)^j`. -/
theorem pow_le_of_rec {a P : ℤ} (hP : 0 ≤ P) (ha : P + 2 ≤ a) {b : ℕ → ℤ} (h0 : b 0 = 1)
    (h1 : b 1 = a) (hrec : ∀ j, b (j + 2) = a * b (j + 1) - P * b j) (j : ℕ) :
    (P + 1) ^ j ≤ b j ∧ (P + 1) * b j ≤ b (j + 1) := by
  induction j with
  | zero =>
    rw [pow_zero, h0, h1]
    constructor <;> linarith
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hb : 0 ≤ b j := le_trans (pow_nonneg (by linarith) j) ih1
    have hb1 : 0 ≤ b (j + 1) := le_trans (by nlinarith) ih2
    refine ⟨by rw [pow_succ]; nlinarith, ?_⟩
    show (P + 1) * b (j + 1) ≤ b (j + 2)
    rw [hrec j]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb1]

/-- **`|a(p)| ≤ p + 1`** for `f = η(z)²η(11z)²` and every prime `p ≠ 11`: otherwise the Hecke
recursion makes `|a(pʲ)| ≥ (p + 1)ʲ`, against Hecke's bound `a(n) = O(n)`. -/
theorem abs_newform11_le {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) : |newform11 p| ≤ p + 1 := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hgrow : ∀ j, ((p : ℤ) + 1) ^ j ≤ |newform11 (p ^ j)| := by
    rcases le_or_gt 0 (newform11 p) with hpos | hneg
    · have ha : (p : ℤ) + 2 ≤ newform11 p := by
        rw [abs_of_nonneg hpos] at hlt
        linarith
      intro j
      exact (pow_le_of_rec (Nat.cast_nonneg p) ha (b := fun j ↦ newform11 (p ^ j))
        (by simp [newform11_one]) (by simp) (fun j ↦ newform11_prime_pow hp h11 j) j).1.trans
        (le_abs_self _)
    · have ha : (p : ℤ) + 2 ≤ -newform11 p := by
        rw [abs_of_neg hneg] at hlt
        linarith
      intro j
      have := (pow_le_of_rec (Nat.cast_nonneg p) ha (b := fun j ↦ (-1) ^ j * newform11 (p ^ j))
        (by simp [newform11_one]) (by simp) (fun j ↦ by
          rw [newform11_prime_pow hp h11 j]
          ring) j).1
      refine this.trans ((le_abs_self _).trans (le_of_eq ?_))
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hH := CuspFormClass.qExpansion_isBigO eta11Form
  rw [show Γ₁₁.strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma0 11] at hH
  obtain ⟨c, hc⟩ := hH.bound
  have h1 := (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually hc
  have hr : Tendsto (fun j : ℕ ↦ (((p : ℝ) + 1) / p) ^ j) atTop atTop := by
    refine tendsto_pow_atTop_atTop_of_one_lt ?_
    rw [one_lt_div (by exact_mod_cast hp.pos)]
    linarith
  obtain ⟨j, hj1, hj2⟩ := (h1.and (hr.eventually_gt_atTop c)).exists
  have hpj : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (by exact_mod_cast hp.pos) j
  simp only [newform11_spec, Complex.norm_intCast, Real.norm_eq_abs, Int.cast_ofNat,
    div_self (two_ne_zero (α := ℝ)), Real.rpow_one, Nat.cast_pow] at hj1
  rw [abs_of_nonneg (a := (p : ℝ) ^ j) hpj.le] at hj1
  have hg : ((p : ℝ) + 1) ^ j ≤ |(newform11 (p ^ j) : ℝ)| := by exact_mod_cast hgrow j
  rw [div_pow, lt_div_iff₀ hpj] at hj2
  linarith

/-! ## The traces of Frobenius -/

theorem map_eq_baseChange (R : Type*) [CommRing R] :
    curve11a2.map (Int.castRingHom R) = curve11a2.baseChange R := by
  rw [WeierstrassCurve.baseChange, algebraMap_int_eq]

theorem equation_map_iff (p : ℕ) (x y : ZMod p) :
    (curve11a2.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
  rw [map_eq_baseChange]
  exact equation_curve11a2_iff x y

/-- `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + y = x³ − x² − 10x − 20}`. -/
theorem frobeniusTrace_curve11a2 (p : ℕ) [Fact p.Prime] :
    (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1 ^ 2 - 10 * q.1 - 20} := by
  rw [frobeniusTrace_def, pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
    fun q : ZMod p × ZMod p ↦ equation_map_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

theorem frobeniusTrace_two : (curve11a2.map (Int.castRingHom (ZMod 2))).frobeniusTrace = -2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [frobeniusTrace_curve11a2, Nat.card_eq_fintype_card]
  decide

theorem frobeniusTrace_three :
    (curve11a2.map (Int.castRingHom (ZMod 3))).frobeniusTrace = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [frobeniusTrace_curve11a2, Nat.card_eq_fintype_card]
  decide

theorem frobeniusTrace_five : (curve11a2.map (Int.castRingHom (ZMod 5))).frobeniusTrace = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve11a2, Nat.card_eq_fintype_card]
  decide

/-- **Eichler–Shimura at `11`**: `a_p(E) = a_p(f)` for every prime `p ≠ 11`, where
`E : y² + y = x³ − x² − 10x − 20` (11a1) and `f = η(z)²η(11z)²`. -/
theorem frobeniusTrace_curve11a2_eq_newform11 (p : ℕ) [Fact p.Prime] (h11 : p ≠ 11) :
    (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = newform11 p := by
  have hp := (Fact.out : p.Prime)
  by_cases hp7 : 7 ≤ p
  · have hmodp := frobeniusTrace_curve11a2_eq_newform11_zmod hp7
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmodp
    have h5E := frobeniusTrace_zmod_modEq (p := p) h11
    rw [E11, ← map_eq_baseChange] at h5E
    have h5 := (h5E.trans (newform11_prime_modEq hp h11).symm).dvd
    have h11' : (11 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp (by exact_mod_cast h)
      exact h11 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd)
    have : (curve11a2.map (Int.castRingHom (ZMod p))).IsElliptic := by
      rw [map_eq_baseChange]
      exact isElliptic_E11 h11'
    have hH := (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace_sq_le_four_mul_card
    rw [Nat.card_zmod] at hH
    have hf := abs_newform11_le hp h11
    obtain ⟨k, hk⟩ := hmodp
    rw [hk] at h5
    have h5k : (5 : ℤ) ∣ k := by
      rcases Int.Prime.dvd_mul' (p := 5) (by norm_num) h5 with h | h
      · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Int.natCast_dvd_natCast.mp h)
        omega
      · exact h
    obtain ⟨m, rfl⟩ := h5k
    have hp7' : (7 : ℤ) ≤ p := by exact_mod_cast hp7
    rw [abs_le] at hf
    set aE := (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have e1 : (p : ℤ) * (5 * m) ≤ -(5 * p) := by nlinarith
      have e2 : 4 * (p : ℤ) - 1 ≤ aE := by linarith [hf.1]
      nlinarith [mul_le_mul e2 e2 (by linarith) (by linarith)]
    · linarith
    · have e1 : 5 * (p : ℤ) ≤ p * (5 * m) := by nlinarith
      have e2 : 4 * (p : ℤ) - 1 ≤ -aE := by linarith [hf.2]
      nlinarith [mul_le_mul e2 e2 (by linarith) (by linarith)]
  · obtain rfl | rfl | rfl : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;> first | omega | exact absurd hp (by norm_num)
    · rw [frobeniusTrace_two, newform11_two]
    · rw [frobeniusTrace_three, X0Eleven.newform11_eq_gT (by norm_num)]
      rfl
    · rw [frobeniusTrace_five, X0Eleven.newform11_eq_gT (by norm_num)]
      rfl

/-! ## Modularity and BSD for 11a1 -/

open TauTrack.S48 TauTrack.S51 in
/-- **Modularity of 11a1**: the Dirichlet coefficients of `L(E, s)` are those of
`η(z)²η(11z)²`. -/
theorem modularity_E11Q (n : ℕ) : E11Q.LFunction n = newform11 n :=
  BSDLadder.modularity_11a1_of_traces (fun p _ h11 ↦ frobeniusTrace_curve11a2_eq_newform11 p h11) n

open TauTrack.S48 in
/-- **The rank clause of BSD for 11a1**: every continuation of `L(E, s)` to a domain containing
`1` has order `0 = rank E(ℚ)` there. -/
theorem analyticOrderAt_eq_finrank_E11Q ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E11Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ E11Q.toAffine.Point :=
  BSDLadder.analyticOrderAt_eq_finrank_11a1_of_traces
    (fun p _ h11 ↦ frobeniusTrace_curve11a2_eq_newform11 p h11) hF h₁

open TauTrack.S48 in
/-- **BSD for 11a1 from `Ш[p] = 0` at the odd primes** (`Ш[2] = 0` is lane D's
`sha_torsionBy_two_E11Q`). -/
theorem birchSwinnertonDyer_E11Q_of_sha
    (hsha : ∀ p : ℕ, p.Prime → p ≠ 2 → AddSubgroup.torsionBy E11Q.sha p = ⊥) :
    E11Q.BirchSwinnertonDyer :=
  BSDLadder.Velu11.birchSwinnertonDyer_11a1_of_traces_odd
    (fun p _ h11 ↦ frobeniusTrace_curve11a2_eq_newform11 p h11) maninLattice_E11Q hsha

open TauTrack.S48 in
/-- **BSD for 11a1 from `#Ш = 1`.** -/
theorem birchSwinnertonDyer_E11Q_of_card_sha (hsha : Nat.card E11Q.sha = 1) :
    E11Q.BirchSwinnertonDyer :=
  birchSwinnertonDyer_11a1_of_two ⟨modularity_E11Q, hsha⟩

open TauTrack.S48 in
/-- **S48's four inputs for 11a1 from `#Ш = 1`**: modularity (`modularity_E11Q`), Manin's
constant (`minimalRealPeriod_E11Q_eq_five_mul_Lf_one`) and rank `0` (S52) are theorems. -/
theorem bsdInputs11_of_card_sha (hsha : Nat.card E11Q.sha = 1) : BSDInputs11 :=
  (BSDInputs11Two.toBSDInputs11Three ⟨modularity_E11Q, hsha⟩).toBSDInputs11

open TauTrack.S48 in
/-- **`L(E, s)` for 11a1 has a continuation to all of `ℂ`**: by `modularity_E11Q` its
coefficients are those of `η(z)²η(11z)²`, whose series has an entire extension (TauCeti
`CuspForm.hasEntireExtension_qExpansion_coeff`). So the rank clause
`analyticOrderAt_eq_finrank_E11Q` applies to at least one continuation. -/
theorem exists_isContinuationOn_univ_E11Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E11Q.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff eta11Form
  rw [show Γ₁₁.strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma0 11] at h
  have ha : (fun n ↦ (UpperHalfPlane.qExpansion 1 eta11Form).coeff n) =
      ((↑) ∘ E11Q.LFunction : ℕ → ℂ) := by
    funext n
    simp only [Function.comp_apply, modularity_E11Q n]
    exact newform11_spec n
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

end TauTrack.Szpiro.EichlerShimura
