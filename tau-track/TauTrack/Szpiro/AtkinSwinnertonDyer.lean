import TauTrack.Szpiro.CartierHasse

/-!
# The Atkin–Swinnerton-Dyer congruences from the Cartier operator

**Theorem** (Atkin–Swinnerton-Dyer 1971; Cartier 1957, Manin 1961, Honda 1968). Let `W` be a
Weierstrass curve over `𝔽_p`, `p` odd, and let `x = A/q²`, `2y + a₁x + a₃ = B/q³` be a point of
`W` over `𝔽_p((q))` with `A(0) ≠ 0` and invariant differential `dx/(2y + a₁x + a₃) = h(q) dq`.
Write `h = ∑ a(n) q^{n−1}`. Then for every `n ≥ 1`

`a(pn) = a_p(W) · a(n)` in `𝔽_p` (`coeff_mul_sub_one_eq`),

the congruences `a(mp) ≡ a_p a(m) (mod p)` of Atkin and Swinnerton-Dyer, which
`frobeniusTrace_eq_coeff_pred` (`CartierHasse`) is the case `n = 1` of.

## The argument

`cartier p r F = ∑_m [q^{pm+r}]F · q^m`. With `θ = q d/dq`, the Cartier operator on differentials
`F dq/q` is `F ↦ cartier p 0 F`, and on `F dq` it is `F ↦ cartier p (p−1) F`.

* `cartier_mul_expand`: `cartier p r (F · G(q^p)) = cartier p r F · G` (`r < p`); over `𝔽_p`,
  `G^p = G(q^p)` (`cartier_mul_pow`): `C(G^p ω) = G C(ω)`.
* `cartier_pred_theta_add`, `cartier_zero_theta`: exact differentials are killed.
* `cartier_zero_pow_pred_mul_theta`: **`cartier p 0 (A^{p−1}θA) = θA`**, i.e. `C(A^{p−1} dA) = dA`.
  Proof by lifting `A` to `ℤ⟦q⟧`: there `Ã^p = Ã(q^p) + pR`, and `θ(Ã^p) = pÃ^{p−1}θÃ`,
  `θ(Ã(q^p)) = p(θÃ)(q^p)`; cancelling `p` and reducing gives `A^{p−1}θA = (θA)(q^p) + θR`.
* `cartier_pred_term`: in `hB^p = B^{p−1}(θA − 2A) = ∑ c_k A^k q^{2l}(θA − 2A)` only `k = p − 1`
  survives, and it gives `θA − 2A`.
* `cartier_pred_eq`: **`cartier p (p−1) h = H·h`** with `H = [x^{p−1}]Ψ₂Sq^{(p−1)/2}` the Hasse
  invariant; that is, `C(ω) = Hω` on the invariant differential (Cartier, Manin).
* `coeff_mul_sub_one_eq`: comparing coefficients and `H = a_p` (`Hasse.frobeniusTrace_eq_coeff`).

## Classical links

The Atkin–Swinnerton-Dyer congruences (Atkin and Swinnerton-Dyer, *Modular forms on noncongruence
subgroups*, 1971) and Honda's theorem that the formal group of `W` is determined by `L(W, s)`
(Honda 1968) reach the Cartier operator through our power-series model of the formal point
(`CartierHasse`) and the lift of `A` to `ℤ⟦q⟧`.
-/

open PowerSeries Finset

namespace TauTrack.Szpiro.Cartier

section Extraction

variable {R : Type*} [CommRing R]

/-- **The Cartier extraction** `cartier p r F = ∑_m [q^{pm+r}]F · q^m`. -/
noncomputable def cartier (p r : ℕ) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun F := mk fun m ↦ coeff (p * m + r) F
  map_add' F G := by ext m; simp
  map_smul' c F := by ext m; simp

theorem coeff_cartier (p r m : ℕ) (F : R⟦X⟧) : coeff m (cartier p r F) = coeff (p * m + r) F := by
  simp [cartier]

/-- The embedding `(a, s) ↦ (pa + r, ps)` of index pairs. -/
def cartierEmb (p r : ℕ) (hp : 0 < p) : ℕ × ℕ ↪ ℕ × ℕ where
  toFun x := (p * x.1 + r, p * x.2)
  inj' x y h := by
    have h1 : p * x.1 = p * y.1 := by have := congrArg Prod.fst h; simp only at this; omega
    have h2 : p * x.2 = p * y.2 := congrArg Prod.snd h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp h1) (Nat.eq_of_mul_eq_mul_left hp h2)

theorem cartierEmb_apply (p r : ℕ) (hp : 0 < p) (x : ℕ × ℕ) :
    cartierEmb p r hp x = (p * x.1 + r, p * x.2) := rfl

/-- `C(G(q^p) ω) = G C(ω)`: `cartier p r (F · G(q^p)) = cartier p r F · G` for `r < p`. -/
theorem cartier_mul_expand {p r : ℕ} (hp : p ≠ 0) (hr : r < p) (F G : R⟦X⟧) :
    cartier p r (F * expand p hp G) = cartier p r F * G := by
  ext m
  rw [coeff_cartier, coeff_mul, coeff_mul]
  simp_rw [coeff_cartier]
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  set e := cartierEmb p r hp0
  symm
  calc ∑ x ∈ antidiagonal m, coeff (p * x.1 + r) F * coeff x.2 G
      = ∑ x ∈ (antidiagonal m).map e, coeff x.1 F * coeff x.2 (expand p hp G) := by
        rw [sum_map]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [cartierEmb_apply, coeff_expand_mul]
    _ = ∑ x ∈ antidiagonal (p * m + r), coeff x.1 F * coeff x.2 (expand p hp G) := by
        refine sum_subset ?_ ?_
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
          rw [mem_antidiagonal] at hx ⊢
          rw [cartierEmb_apply, ← hx, mul_add]
          omega
        · intro y hy hny
          rw [coeff_expand]
          split_ifs with hd
          · exfalso
            obtain ⟨s, hs⟩ := hd
            rw [mem_antidiagonal] at hy
            have hlt : p * s < p * (m + 1) := by rw [mul_add, mul_one]; omega
            have hsm : s ≤ m := by
              have := Nat.lt_of_mul_lt_mul_left hlt
              omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hsm
            apply hny
            refine mem_map.mpr ⟨(t, s), mem_antidiagonal.mpr (by ring), ?_⟩
            rw [cartierEmb_apply]
            refine Prod.ext ?_ hs.symm
            rw [mul_add] at hy
            show p * t + r = y.1
            omega
          · rw [mul_zero]

theorem cartier_one_zero {p : ℕ} (hp : p ≠ 0) : cartier p 0 (1 : R⟦X⟧) = 1 := by
  ext m
  rw [coeff_cartier, add_zero, coeff_one, coeff_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : p * m ≠ 0 := by positivity
    simp [h1, hm.ne']

/-- `cartier p (p−1) (q^{p−1}F) = cartier p 0 F`: `C(F dq/q) = C(q^{p−1}F dq)`. -/
theorem cartier_pred_X_pow_mul {p : ℕ} (F : R⟦X⟧) :
    cartier p (p - 1) (X ^ (p - 1) * F) = cartier p 0 F := by
  ext m
  rw [coeff_cartier, coeff_cartier, coeff_X_pow_mul']
  simp

theorem cartier_zero_C {p : ℕ} (hp : p ≠ 0) (c : R) : cartier p 0 (C c) = C c := by
  rw [← mul_one (C c), ← smul_eq_C_mul, map_smul, cartier_one_zero hp]

end Extraction

section CharP

variable {p : ℕ} [Fact p.Prime]

theorem cartier_mul_pow {r : ℕ} (hr : r < p) (F G : (ZMod p)⟦X⟧) :
    cartier p r (F * G ^ p) = cartier p r F * G := by
  have e := FiniteField.PowerSeries.expand_card G
  simp only [ZMod.card] at e
  rw [← e, cartier_mul_expand]
  exact hr

/-- Exact differentials are killed: `cartier p (p−1) (θV + V) = 0`. -/
theorem cartier_pred_theta_add (V : (ZMod p)⟦X⟧) : cartier p (p - 1) (theta V + V) = 0 := by
  have hp := (Fact.out : p.Prime)
  ext m
  rw [coeff_cartier, map_add, coeff_theta, map_zero]
  have h : ((p * m + (p - 1) : ℕ) : ZMod p) + 1 = 0 := by
    rw [show ((p * m + (p - 1) : ℕ) : ZMod p) + 1 = ((p * (m + 1) : ℕ) : ZMod p) by
      rw [← Nat.cast_add_one]; congr 1; have := hp.one_le; rw [mul_add]; omega]
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  linear_combination (coeff (p * m + (p - 1)) V) * h

/-- `cartier p 0 (θV) = 0`. -/
theorem cartier_zero_theta (V : (ZMod p)⟦X⟧) : cartier p 0 (theta V) = 0 := by
  ext m
  rw [coeff_cartier, add_zero, coeff_theta, map_zero, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    zero_mul]

omit [Fact p.Prime] in
/-- `θ(G(q^p)) = p·(θG)(q^p)` over any ring. -/
theorem theta_expand {R : Type*} [CommRing R] (hp : p ≠ 0) (G : R⟦X⟧) :
    theta (expand p hp G) = (p : R⟦X⟧) * expand p hp (theta G) := by
  ext n
  rw [coeff_theta, ← map_natCast (C (R := R)), coeff_C_mul, coeff_expand, coeff_expand]
  split_ifs with hd
  · obtain ⟨s, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), coeff_theta]
    push_cast
    ring
  · simp

/-- **`C(A^{p−1} dA) = dA`**: `cartier p 0 (A^{p−1}·θA) = θA` over `𝔽_p`. -/
theorem cartier_zero_pow_pred_mul_theta (A : (ZMod p)⟦X⟧) :
    cartier p 0 (A ^ (p - 1) * theta A) = theta A := by
  have hp := (Fact.out : p.Prime)
  have hp0 : p ≠ 0 := hp.ne_zero
  set π := Int.castRingHom (ZMod p)
  -- a lift of `A` to `ℤ⟦q⟧`
  set Ã : ℤ⟦X⟧ := mk fun n ↦ ((coeff n A).val : ℤ)
  have hÃ : PowerSeries.map π Ã = A := by
    ext n
    simp [Ã, π]
  -- `Ã^p − Ã(q^p)` is divisible by `p`
  set D := Ã ^ p - expand p hp0 Ã
  have hD : ∀ n, (p : ℤ) ∣ coeff n D := fun n ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e := FiniteField.PowerSeries.expand_card A
    simp only [ZMod.card] at e
    have : PowerSeries.map π D = 0 := by
      rw [map_sub, map_pow, map_expand, hÃ, e, sub_self]
    have := congrArg (coeff n) this
    rwa [coeff_map, map_zero] at this
  set Rt : ℤ⟦X⟧ := mk fun n ↦ coeff n D / p
  have hDR : D = (p : ℤ⟦X⟧) * Rt := by
    ext n
    rw [← map_natCast (C (R := ℤ)), coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hD n)]
  -- differentiate `Ã^p = Ã(q^p) + pR` and cancel `p`
  have hθ : (p : ℤ⟦X⟧) * (Ã ^ (p - 1) * theta Ã) =
      (p : ℤ⟦X⟧) * (expand p hp0 (theta Ã) + theta Rt) := by
    have h1 : Ã ^ p = expand p hp0 Ã + (p : ℤ⟦X⟧) * Rt := by
      rw [← hDR]
      ring
    have h2 := congrArg theta h1
    rw [theta_pow, theta_add, theta_expand hp0, ← map_natCast (C (R := ℤ)) p, theta_C_mul,
      map_natCast] at h2
    linear_combination h2
  have hp' : (p : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [hp0] at this
  have hZ := mul_left_cancel₀ hp' hθ
  -- reduce modulo `p`
  have hF := congrArg (PowerSeries.map π) hZ
  rw [map_mul, map_pow, map_theta, hÃ, map_add, map_expand, map_theta, hÃ, map_theta] at hF
  rw [hF, map_add, ← one_mul (expand p hp0 (theta A)), cartier_mul_expand hp0 hp.pos,
    cartier_one_zero hp0, one_mul, cartier_zero_theta, add_zero]

/-- **One term of `B^{p−1}·dx` under `C`.** For `k + l = 3(p − 1)/2`,
`cartier p (p−1) (A^k q^{2l}(θA − 2A))` is `θA − 2A` when `l = (p − 1)/2` and `0` otherwise. -/
theorem cartier_pred_term (hp2 : p ≠ 2) (A : (ZMod p)⟦X⟧) {k l : ℕ} (hkl : k + l = 3 * (p / 2)) :
    cartier p (p - 1) (A ^ k * (X ^ 2) ^ l * (theta A - 2 * A)) =
      if l = p / 2 then theta A - 2 * A else 0 := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp1 := hp.one_le
  split_ifs with hl
  · have hk : k = p - 1 := by omega
    subst hk hl
    have hAp : A ^ p = A ^ (p - 1) * A := by rw [← pow_succ, Nat.sub_add_cancel hp1]
    have e1 : A ^ (p - 1) * (X ^ 2) ^ (p / 2) * (theta A - 2 * A) =
        X ^ (p - 1) * (A ^ (p - 1) * theta A) - X ^ (p - 1) * (2 * A ^ p) := by
      rw [← pow_mul, show 2 * (p / 2) = p - 1 by omega, hAp]
      ring
    have h2 : cartier p 0 (2 : (ZMod p)⟦X⟧) = 2 := by
      rw [← map_ofNat (C (R := ZMod p)) 2, cartier_zero_C hp.ne_zero]
    rw [e1, map_sub, cartier_pred_X_pow_mul, cartier_pred_X_pow_mul,
      cartier_zero_pow_pred_mul_theta, cartier_mul_pow hp.pos, h2]
  · set V := A ^ (k + 1) * X ^ (2 * l)
    have h3 : ((2 * k + 2 * l + 3 : ℕ) : (ZMod p)⟦X⟧) = 0 := by
      rw [show 2 * k + 2 * l + 3 = 3 * p by omega, Nat.cast_mul, natCast_self_powerSeries,
        mul_zero]
    have key : C ((k + 1 : ℕ) : ZMod p) * (A ^ k * (X ^ 2) ^ l * (theta A - 2 * A)) =
        theta V + V := by
      rw [map_natCast, theta_mul, theta_pow, theta_X_pow, ← pow_mul]
      push_cast at h3 ⊢
      linear_combination (-(A ^ (k + 1) * X ^ (2 * l))) * h3
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      rintro ⟨c, hc⟩
      have hlt : k + 1 < 2 * p := by omega
      rcases c with _ | _ | c
      · omega
      · omega
      · nlinarith [Nat.zero_le (p * c)]
    have h0 := congrArg (cartier p (p - 1)) key
    rw [cartier_pred_theta_add, ← smul_eq_C_mul, map_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_left hne

/-- **Cartier's identity `C(ω) = Hω`.** Let `P` have degree `≤ 3` and `A, B, h ∈ 𝔽_p⟦q⟧` satisfy
`B² = q⁶P(A/q²)`, `θA − 2A = hB` and `B ≠ 0`. Then
`cartier p (p−1) h = [x^{p−1}]P^{(p−1)/2} · h`. -/
theorem cartier_pred_eq (hp2 : p ≠ 2) {P : Polynomial (ZMod p)} (hP : P.natDegree ≤ 3)
    {A B h : (ZMod p)⟦X⟧} (hB : B ^ 2 = MvPolynomial.aeval ![A, X ^ 2] (P.homogenize 3))
    (hθ : theta A - 2 * A = h * B) (hB0 : B ≠ 0) :
    cartier p (p - 1) h = C ((P ^ (p / 2)).coeff (p - 1)) * h := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h1 : B ^ (2 * (p / 2)) = MvPolynomial.aeval ![A, X ^ 2] ((P ^ (p / 2)).homogenize
      (3 * (p / 2))) := by
    rw [pow_mul, hB, homogenize_pow hP, map_pow]
  have h2 : B ^ (2 * (p / 2)) * (theta A - 2 * A) = h * B ^ p := by
    have e : 2 * (p / 2) + 1 = p := by omega
    calc B ^ (2 * (p / 2)) * (theta A - 2 * A) = h * B ^ (2 * (p / 2) + 1) := by rw [hθ]; ring
      _ = h * B ^ p := by rw [e]
  have key : cartier p (p - 1) (h * B ^ p) =
      C ((P ^ (p / 2)).coeff (p - 1)) * (theta A - 2 * A) := by
    rw [← h2, h1, aeval_homogenize, sum_mul, map_sum, sum_eq_single (p - 1, p / 2)]
    · rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc,
        mul_assoc, ← smul_eq_C_mul, map_smul, ← mul_assoc, cartier_pred_term hp2 A (by omega),
        ite_eq_left rfl, smul_eq_C_mul]
    · rintro ⟨k, l⟩ hkl hne
      rw [mem_antidiagonal] at hkl
      rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc,
        mul_assoc, ← smul_eq_C_mul, map_smul, ← mul_assoc, cartier_pred_term hp2 A hkl,
        ite_eq_right, smul_zero]
      rintro rfl
      exact hne (by simp only [Prod.mk.injEq, and_true]; omega)
    · intro hmem
      exact absurd (mem_antidiagonal.mpr (by simp only; omega)) hmem
  rw [cartier_mul_pow (by omega), hθ, ← mul_assoc] at key
  exact mul_right_cancel₀ hB0 key

/-- **`C(ω) = a_p ω`.** For the formal point of `CartierHasse` (`p` odd, `A(0) ≠ 0`),
`cartier p (p−1) h = a_p(W)·h`. -/
theorem cartier_pred_eq_frobeniusTrace (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p))
    {A B h : (ZMod p)⟦X⟧}
    (hB : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 + C W.b₆ * X ^ 6)
    (hθ : theta A - 2 * A = h * B) (hA : constantCoeff A ≠ 0) :
    cartier p (p - 1) h = C ((W.frobeniusTrace : ℤ) : ZMod p) * h := by
  have hB' : B ^ 2 = MvPolynomial.aeval ![A, X ^ 2] (W.Ψ₂Sq.homogenize 3) := by
    rw [aeval_homogenize_Ψ₂Sq, hB]
    ring
  have h2 : (2 : ZMod p) ≠ 0 := by
    refine Ring.two_ne_zero ?_
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hB0 : B ≠ 0 := by
    rintro rfl
    have := congrArg constantCoeff hθ
    rw [map_sub, constantCoeff_theta, mul_zero, map_zero, map_mul, map_ofNat, zero_sub,
      neg_eq_zero] at this
    exact hA ((mul_eq_zero.mp this).resolve_left h2)
  rw [cartier_pred_eq hp2 W.natDegree_Ψ₂Sq_le hB' hθ hB0, Hasse.frobeniusTrace_eq_coeff p hp2 W]

/-- **The Atkin–Swinnerton-Dyer congruences.** With `h = ∑ a(n) q^{n−1}` the invariant
differential of the formal point (`p` odd, `A(0) ≠ 0`), `a(p(n + 1)) = a_p(W)·a(n + 1)` in `𝔽_p`. -/
theorem coeff_mul_sub_one_eq (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p))
    {A B h : (ZMod p)⟦X⟧}
    (hB : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 + C W.b₆ * X ^ 6)
    (hθ : theta A - 2 * A = h * B) (hA : constantCoeff A ≠ 0) (n : ℕ) :
    coeff (p * (n + 1) - 1) h = ((W.frobeniusTrace : ℤ) : ZMod p) * coeff n h := by
  have hp := (Fact.out : p.Prime)
  have e : p * (n + 1) - 1 = p * n + (p - 1) := by
    have := hp.one_le
    rw [mul_add, mul_one]
    omega
  rw [e, ← coeff_cartier, cartier_pred_eq_frobeniusTrace hp2 W hB hθ hA, coeff_C_mul]

end CharP

end TauTrack.Szpiro.Cartier
