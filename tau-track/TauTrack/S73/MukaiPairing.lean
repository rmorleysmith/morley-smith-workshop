import TauTrack.S41.SymplecticOrthogonal

/-!
# The Mukai pairing on `Λ^{even} R⁴` and the even half-spin representation

S73 (`docs/S73-PLAN.md` §8.17), the open point of §8.16. `HalfSpin.lean` finds `Λ^{even} V` of
rank `8`. Here `Λ^{even} R⁴ = Λ⁰ ⊕ Λ² ⊕ Λ⁴` (`EvenForms`, written `(r, a, s)` with `a` in S41's
Plücker coordinates) gets its quadratic form, and the generators of its `Spin(4, 4)`-symmetry are
checked to preserve it.

* `mukai`: **`⟨(r, a, s), (r′, a′, s′)⟩ = a ∧ a′ − r s′ − s r′`**, with `a ∧ a′` S41's `pfPair`.
  It is symmetric and even: `⟨x, x⟩ = 2(Pf a − r s)` (`mukai_self`).
* **`GL₄` acts by similitudes** (`actEven`, `mukai_actEven`): `g` acts on `Λ⁰, Λ², Λ⁴` by
  `1, Λ²g, det g`, and scales the pairing by `det g`. The key step is
  `pfPair_act : (Λ²g a) ∧ (Λ²g b) = det g · (a ∧ b)`. So `SL₄` acts by isometries.
* **The B-field transform** (`bField`, `mukai_bField`): `x ↦ e^B ∧ x` for `B ∈ Λ²`, with
  `e^B = (1, B, Pf B)` since `B ∧ B = 2 Pf B` (`bField_eq_mulEven`). It is an isometry, and
  `e^{B + C} = e^B e^C` (`bField_add`); `e^B` itself is null (`mukai_expB_self`). The
  **β-transform** (`betaField`) is the same with the roles of `Λ⁰` and `Λ⁴` exchanged.
* **The hyperbolic basis** (`hypE`, `hypF`, `mukai_hypE_hypF`, `eq_sum_hyp`): eight vectors with
  `⟨eᵢ, fⱼ⟩ = δᵢⱼ` and `⟨eᵢ, eⱼ⟩ = ⟨fᵢ, fⱼ⟩ = 0` that span. So over `ℤ` the lattice is `U⁴`: even,
  unimodular, of signature `(4, 4)`.

The B-field transform is multiplication by the Chern character `ch(L) = e^{c₁(L)}` of a line
bundle: tensoring by `L` on the Mukai vector `v(E) = ch(E)√td`. It is the twisting by a line of
§8.11 seen in cohomology (`IsLineGenerating.totalSeries_mul`).

Classical: Mukai, *On the moduli space of bundles on K3 surfaces* (1987), for the pairing and
`H^{even}(A, ℤ) ≅ U⁴` for an abelian surface; Chevalley's spinor pairing, for `Λ^{even}` as a
half-spin module of `Spin(V ⊕ V^∨)`, with `V ⊕ V^∨` of signature `(4, 4)`; Hitchin (2003) and
Gualtieri (2004) for B-fields in generalized geometry `[memory]`. `gl₄ ⊕ Λ² ⊕ Λ²^∨` has dimension
`16 + 6 + 6 = 28 = dim so(4, 4)`: `actEven`, `bField` and `betaField` integrate the three pieces.
That they generate `Spin(4, 4)` and that `Λ^{even}` is its half-spin module is classical and not
formalised here.
-/

open Matrix TauTrack.S41.Wedge

namespace TauTrack.S73.MukaiPairing

variable {R : Type*} [CommRing R]

/-- `Λ^{even} R⁴ = Λ⁰ ⊕ Λ² ⊕ Λ⁴`, as `(r, a, s)` with `a` in Plücker coordinates. -/
abbrev EvenForms (R : Type*) := R × (Fin 6 → R) × R

/-! ## The pairing -/

/-- **The Mukai pairing** `⟨(r, a, s), (r′, a′, s′)⟩ = a ∧ a′ − r s′ − s r′`. -/
def mukai (x y : EvenForms R) : R := pfPair x.2.1 y.2.1 - x.1 * y.2.2 - x.2.2 * y.1

theorem mukai_comm (x y : EvenForms R) : mukai x y = mukai y x := by
  simp only [mukai, pfPair]
  ring

/-- **The pairing is even**: `⟨x, x⟩ = 2(Pf a − r s)`. -/
theorem mukai_self (x : EvenForms R) : mukai x x = 2 * (pf x.2.1 - x.1 * x.2.2) := by
  simp only [mukai, pf, pfPair]
  ring

theorem mukai_add_left (x y z : EvenForms R) : mukai (x + y) z = mukai x z + mukai y z := by
  simp only [mukai, pfPair, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

theorem mukai_smul_left (c : R) (x y : EvenForms R) : mukai (c • x) y = c * mukai x y := by
  simp only [mukai, pfPair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## `GL₄` acts by similitudes -/

/-- **`(Λ²g a) ∧ (Λ²g b) = det g · (a ∧ b)`**, the polar form of S41's `pf_act`. -/
theorem pfPair_act (g : Matrix (Fin 4) (Fin 4) R) (a b : Fin 6 → R) :
    pfPair (act g a) (act g b) = g.det * pfPair a b := by
  have h := pf_act g (a + b)
  rw [act_add, pf_add, pf_add, pf_act, pf_act] at h
  linear_combination h

/-- `g ∈ GL₄` on `Λ^{even}`: `1` on `Λ⁰`, `Λ²g` on `Λ²`, `det g` on `Λ⁴`. -/
def actEven (g : Matrix (Fin 4) (Fin 4) R) (x : EvenForms R) : EvenForms R :=
  (x.1, act g x.2.1, g.det * x.2.2)

theorem actEven_one (x : EvenForms R) : actEven 1 x = x := by
  simp [actEven, act_one]

theorem actEven_mul (g h : Matrix (Fin 4) (Fin 4) R) (x : EvenForms R) :
    actEven (g * h) x = actEven g (actEven h x) := by
  simp only [actEven, act_mul, det_mul, mul_assoc]

/-- **`GL₄` scales the pairing by `det g`.** -/
theorem mukai_actEven (g : Matrix (Fin 4) (Fin 4) R) (x y : EvenForms R) :
    mukai (actEven g x) (actEven g y) = g.det * mukai x y := by
  simp only [mukai, actEven, pfPair_act]
  ring

/-- `SL₄` acts by isometries. -/
theorem mukai_actEven_of_det_eq_one {g : Matrix (Fin 4) (Fin 4) R} (hg : g.det = 1)
    (x y : EvenForms R) : mukai (actEven g x) (actEven g y) = mukai x y := by
  rw [mukai_actEven, hg, one_mul]

/-! ## The B-field and β-transforms -/

/-- **The B-field transform** `x ↦ e^B ∧ x`, `e^B = (1, B, Pf B)`. -/
def bField (B : Fin 6 → R) (x : EvenForms R) : EvenForms R :=
  (x.1, x.2.1 + x.1 • B, x.2.2 + pfPair B x.2.1 + x.1 * pf B)

/-- **The B-field transform is an isometry.** -/
theorem mukai_bField (B : Fin 6 → R) (x y : EvenForms R) :
    mukai (bField B x) (bField B y) = mukai x y := by
  simp only [mukai, bField, pfPair, pf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem bField_zero (x : EvenForms R) : bField 0 x = x := by
  simp [bField, pfPair, pf]

/-- `e^{B + C} = e^B ∧ e^C`. -/
theorem bField_add (B C : Fin 6 → R) (x : EvenForms R) :
    bField (B + C) x = bField B (bField C x) := by
  simp only [bField, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [pfPair, pf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **The β-transform**: the B-field with `Λ⁰` and `Λ⁴` exchanged. -/
def betaField (β : Fin 6 → R) (x : EvenForms R) : EvenForms R :=
  (x.1 + pfPair β x.2.1 + x.2.2 * pf β, x.2.1 + x.2.2 • β, x.2.2)

theorem mukai_betaField (β : Fin 6 → R) (x y : EvenForms R) :
    mukai (betaField β x) (betaField β y) = mukai x y := by
  simp only [mukai, betaField, pfPair, pf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem betaField_add (β γ : Fin 6 → R) (x : EvenForms R) :
    betaField (β + γ) x = betaField β (betaField γ x) := by
  simp only [betaField, Prod.mk.injEq, and_true]
  refine ⟨?_, ?_⟩
  · simp only [pfPair, pf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-! ## `Λ^{even}` as a ring, and `e^B` -/

/-- The wedge product on `Λ^{even} R⁴`. -/
def mulEven (x y : EvenForms R) : EvenForms R :=
  (x.1 * y.1, x.1 • y.2.1 + y.1 • x.2.1, x.1 * y.2.2 + x.2.2 * y.1 + pfPair x.2.1 y.2.1)

/-- `e^B = 1 + B + B ∧ B/2 = (1, B, Pf B)`. -/
def expB (B : Fin 6 → R) : EvenForms R := (1, B, pf B)

/-- **The B-field transform is the wedge product with `e^B`.** -/
theorem bField_eq_mulEven (B : Fin 6 → R) (x : EvenForms R) : bField B x = mulEven (expB B) x := by
  simp only [bField, mulEven, expB, one_mul, one_smul, Prod.mk.injEq, true_and]
  ring

/-- `e^{B + C} = e^B ∧ e^C`: `Pf(B + C) = Pf B + Pf C + B ∧ C`. -/
theorem expB_add (B C : Fin 6 → R) : expB (B + C) = mulEven (expB B) (expB C) := by
  simp only [expB, mulEven, one_mul, one_smul, Prod.mk.injEq, true_and, pf_add]
  exact ⟨add_comm _ _, by ring⟩

/-- **`e^B` is null**: `⟨e^B, e^B⟩ = 2(Pf B − Pf B) = 0`, the orbit of `1` under B-fields. -/
theorem mukai_expB_self (B : Fin 6 → R) : mukai (expB B) (expB B) = 0 := by
  simp only [mukai, expB, pfPair, pf]
  ring

/-! ## The hyperbolic basis: `U⁴` -/

/-- `e₀ = 1`, and `e₁, e₂, e₃ = e₁₂, e₁₃, e₁₄`. -/
def hypE : Fin 4 → EvenForms R :=
  ![(1, 0, 0), (0, ![1, 0, 0, 0, 0, 0], 0), (0, ![0, 1, 0, 0, 0, 0], 0),
    (0, ![0, 0, 1, 0, 0, 0], 0)]

/-- `f₀ = −vol`, and `f₁, f₂, f₃ = e₃₄, −e₂₄, e₂₃`. -/
def hypF : Fin 4 → EvenForms R :=
  ![(0, 0, -1), (0, ![0, 0, 0, 0, 0, 1], 0), (0, ![0, 0, 0, 0, -1, 0], 0),
    (0, ![0, 0, 0, 1, 0, 0], 0)]

theorem mukai_hypE_hypF (i j : Fin 4) :
    mukai (hypE i) (hypF j : EvenForms R) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [mukai, pfPair, hypE, hypF]

theorem mukai_hypE_hypE (i j : Fin 4) : mukai (hypE i) (hypE j : EvenForms R) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [mukai, pfPair, hypE]

theorem mukai_hypF_hypF (i j : Fin 4) : mukai (hypF i) (hypF j : EvenForms R) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [mukai, pfPair, hypF]

/-- **The hyperbolic basis spans**: `x = Σ ⟨x, fᵢ⟩ eᵢ + Σ ⟨x, eᵢ⟩ fᵢ`. With the Gram matrix
above, the lattice is `U⁴`. -/
theorem eq_sum_hyp (x : EvenForms R) :
    x = ∑ i, mukai x (hypF i) • hypE i + ∑ i, mukai x (hypE i) • hypF i := by
  obtain ⟨r, a, s⟩ := x
  simp only [Fin.sum_univ_four, mukai, pfPair, hypE, hypF]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · funext i
    fin_cases i <;> simp
  · simp

end TauTrack.S73.MukaiPairing
