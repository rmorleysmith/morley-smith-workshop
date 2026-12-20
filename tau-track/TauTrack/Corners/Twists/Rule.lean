module

public import TauTrack.GrossPrime.SmallD

/-!
# The corner rule, inert side: `ψ_E(corner) ≠ 0 ↔ L(E, 1) · L(E ⊗ χ_D, 1) ≠ 0` for `D = −3, −4`

The modular triangle has two corners with extra symmetry: `ρ` (the hexagonal lattice `ℤ[ρ]`,
`D = −3`) and `i` (the square lattice `ℤ[i]`, `D = −4`). Let `N` be a prime inert in `ℚ(√D)`.
In the definite quaternion algebra ramified at `N` and `∞`, the corner is the ideal class `c`
whose right order has the extra units: `w_c = #O_c^×/2 = 3` at `ρ` and `2` at `i`. This file
proves, uniformly in `N` and the corner, that the Brandt eigenvector `ψ` of a newform `f` of level
`N` decides the twist of `f` by `χ_D` at its value at the corner class.

* `Corner`: the two corners, with `Corner.D = −3, −4`, `Corner.u = 3, 2` (the weight `w_c`, which is
  `#O_K^×/2` for `K = ℚ(√D)`), `Corner.chi` (the character `χ_D` on `ℕ`), and `Corner.Inert N`
  (`N ≡ 2 (mod 3)`, resp. `N ≡ 3 (mod 4)`).
* `cornerVec c`: the vector `2·e_c`. At the corner discriminants it is the vector of embedding
  numbers `e_i(D)` of Gross's point (the class `c` receives the two embeddings `±√D`, the other
  classes none); the instances check this on Gross's ternary lattices.
* `CornerTable`: below Sturm's bound the corner's own theta series counts the elements of `O_K`:
  `r_cc(2m) = 2u · Σ_{d | m} χ_D(d) = #{x ∈ O_K : N(x) = m}`. A finite check.
* `smallDCheck_cornerVec`: the table check gives `GrossPrime.SmallDCheck` for the Gross point
  `c_D = grossPoint w (cornerVec c) = e_c / w_c`, with `T = 1/(2u) = h(D)/w_K`.
* `grossProp64_corner`: **Gross's Proposition 6.4 for the corner point**, from
  `GrossPrime.grossProp64_neg_three` / `grossProp64_neg_four` (`SmallD`).
* `corner_formula`: **`√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 8π² ⟨f, f⟩ · ψ_c² / ⟨ψ, ψ⟩`**, from
  `GrossPrime.gross_formula` with `Σ_i ψ_i e_i(D) = 2ψ_c`.
* `corner_rule`: **`ψ_c ≠ 0 ↔ L(f, 1) · L(f ⊗ χ_D, 1) ≠ 0`**, and `corner_rule_eq_zero`:
  `ψ_c = 0 ↔ L(f, 1) · L(f ⊗ χ_D, 1) = 0`.
* `twist_ne_zero_of_corner`: `ψ_c ≠ 0 → L(f ⊗ χ_D, 1) ≠ 0`.

The inputs are those of `GrossPrime.gross_formula` (the eigenform, Eichler's identity, the theta
relation at the primes of the line certificate, the certificate), a theta table of the classes to
Sturm's bound, the corner class `c` with `w_c = u`, and the corner table.

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),
Prop. 6.4, Prop. 11.2 and §1 (the embedding numbers); M. Deuring (the supersingular class with
extra automorphisms); M. Eichler's mass formula; J. Sturm (1987); J.-L. Waldspurger (1981). No
novelty is claimed.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.Corners.Twists

open TauTrack.Siegel TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossPrime
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)

/-! ## The two corners -/

/-- **The two corners of the modular triangle** with extra symmetry: `ρ` (hexagonal) and `i`
(square). -/
inductive Corner
  | rho
  | i
  deriving DecidableEq

namespace Corner

/-- The discriminant of the corner: `−3` at `ρ`, `−4` at `i`. -/
def D : Corner → ℤ
  | rho => -3
  | i => -4

/-- The weight of the corner class, `#O_c^×/2`: `3` at `ρ`, `2` at `i` (also `#O_K^×/2`). -/
def u : Corner → ℕ
  | rho => 3
  | i => 2

/-- The character `χ_D` on `ℕ`, with integer values. -/
def chi : Corner → ℕ → ℤ
  | rho => chi3Int
  | i => TauTrack.CentralValue32.chi4Int

/-- `N` is inert in `ℚ(√D)`: `N ≡ 2 (mod 3)` at `ρ`, `N ≡ 3 (mod 4)` at `i`. -/
def Inert (C : Corner) (N : ℕ) : Prop :=
  match C with
  | rho => N % 3 = 2
  | i => N % 4 = 3

instance (C : Corner) (N : ℕ) : Decidable (C.Inert N) := by
  cases C <;> unfold Inert <;> infer_instance

instance (C : Corner) : NeZero C.D.natAbs := ⟨by cases C <;> decide⟩

/-- The corner discriminants are fundamental. -/
theorem fund : ∀ C : Corner, Int.IsFundamentalDiscr C.D
  | rho => isFundamentalDiscr_neg_three
  | i => TauTrack.CentralValue32.isFundamentalDiscr_neg_four

theorem u_pos (C : Corner) : 0 < C.u := by cases C <;> decide

theorem D_neg (C : Corner) : C.D < 0 := by cases C <;> decide

/-- `χ_D(N) = −1` for `N` inert. -/
theorem chiD_of_inert (C : Corner) {N : ℕ} (h : C.Inert N) :
    chiD C.fund (N : ZMod C.D.natAbs) = -1 := by
  cases C
  · exact chiD_neg_three_of_mod h
  · exact chiD_neg_four_of_mod h

end Corner

/-! ## The corner point and the corner table -/

/-- **The corner vector** `2·e_c`: the embedding numbers `e_i(D)` of Gross's point at a corner
discriminant, two embeddings `±√D` into the corner class and none elsewhere. -/
def cornerVec {n : ℕ} (c : Fin n) : Fin n → ℕ := fun i ↦ if i = c then 2 else 0

/-- **The corner table**: the theta series `l = [r_cc(0), r_cc(2), …]` of the corner class agrees
below `S` with the theta series of `O_K`, `r(2m) = 2u Σ_{d | m} χ(d)` and `r(0) = 1`. -/
def CornerTable (u : ℕ) (χ : ℕ → ℤ) (l : List ℕ) (S : ℕ) : Prop :=
  ∀ m < S, (l.getD m 0 : ℤ) = if m = 0 then 1 else 2 * u * rKInt χ m

instance (u : ℕ) (χ : ℕ → ℤ) (l : List ℕ) (S : ℕ) : Decidable (CornerTable u χ l S) := by
  unfold CornerTable; infer_instance

/-- `Σ_i ψ_i e_i = 2 ψ_c` for the corner vector. -/
theorem sum_mul_cornerVec {n : ℕ} (ψ : Fin n → ℚ) (c : Fin n) :
    ∑ i, ψ i * (cornerVec c i : ℚ) = 2 * ψ c := by
  rw [Finset.sum_eq_single c (fun i _ hi ↦ by simp [cornerVec, hi]) (by simp)]
  simp [cornerVec, mul_comm]

/-- The corner point `grossPoint w (cornerVec c)` is `e_c / w_c`. -/
theorem grossPoint_cornerVec {n : ℕ} (w : Fin n → ℕ) (c : Fin n) (i : Fin n) :
    grossPoint w (cornerVec c) i = if i = c then 1 / (w c : ℚ) else 0 := by
  by_cases h : i = c
  · subst h
    simp only [grossPoint, cornerVec]
    push_cast
    rcases eq_or_ne (w i : ℚ) 0 with h0 | h0
    · simp [h0]
    · field_simp
  · simp [grossPoint, cornerVec, h]

/-- **The corner table gives Gross's small-`D` check** for the corner point, with
`T = 1/(2u)`. -/
theorem smallDCheck_cornerVec {n : ℕ} (sh : Fin n → Fin n → List ℕ) (w : Fin n → ℕ) (c : Fin n)
    {u : ℕ} (hu : 0 < u) (hw : w c = u) (χ : ℕ → ℤ) (S : ℕ) (h : CornerTable u χ (sh c c) S) :
    SmallDCheck sh (grossPoint w (cornerVec c)) (1 / (2 * u)) χ S := by
  intro m hm
  have hgp := grossPoint_cornerVec w c
  have hsum : (∑ i, ∑ j, grossPoint w (cornerVec c) i * grossPoint w (cornerVec c) j *
      ((sh i j).getD m 0 : ℚ) / 2) = (1 / (u : ℚ)) * (1 / (u : ℚ)) * ((sh c c).getD m 0 : ℚ) / 2 := by
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single c]
      · simp [hgp, hw]
      · intro j _ hj
        simp [hgp, hj]
      · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hgp, hi]
    · simp
  rw [hsum]
  have hm' := h m hm
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  by_cases h0 : m = 0
  · subst h0
    simp only [↓reduceIte] at hm' ⊢
    have : ((sh c c).getD 0 0 : ℚ) = 1 := by exact_mod_cast hm'
    rw [this]
    field_simp
  · simp only [h0, ↓reduceIte] at hm' ⊢
    have : ((sh c c).getD m 0 : ℚ) = 2 * u * rKInt χ m := by exact_mod_cast hm'
    rw [this]
    field_simp

/-! ## Gross's Proposition 6.4 at the corner -/

variable {N : ℕ} [NeZero N]

/-- **Gross's Proposition 6.4 for the corner point**, at a prime `N` inert in `ℚ(√D)` with
`|D| (sturmN N − 1) ≤ N`, from the corner table (`GrossPrime.SmallD`). -/
theorem grossProp64_corner (C : Corner) (hN : N.Prime) (hin : C.Inert N)
    (hS : (sturmN N - 1) * C.D.natAbs ≤ N) {n : ℕ} (L : Fin n → Fin n → EvenQuatGram N)
    (w : Fin n → ℕ) (sh : Fin n → Fin n → List ℕ) {M : ℕ}
    (hrep : ∀ i j m, m ≤ M → r2 (L i j) m = (sh i j).getD m 0) (hM : sturmN N - 1 ≤ M)
    (c : Fin n) (hc : w c = C.u) (htab : CornerTable C.u C.chi (sh c c) (sturmN N)) :
    GrossProp64 N L C.fund (grossPoint w (cornerVec c)) := by
  cases C
  · have hcheck := smallDCheck_cornerVec sh w c (u := 3) (by norm_num) hc chi3Int (sturmN N) htab
    norm_num at hcheck
    exact grossProp64_neg_three hN hin hS L sh hrep hM _ hcheck
  · have hcheck := smallDCheck_cornerVec sh w c (u := 2) (by norm_num) hc
      TauTrack.CentralValue32.chi4Int (sturmN N) htab
    norm_num at hcheck
    exact grossProp64_neg_four hN hin hS L sh hrep hM _ hcheck

/-! ## The corner formula and the corner rule -/

/-- **Gross's formula at the corner**: for a newform `f` of prime level `N` with Brandt eigenvector
`ψ` and a corner inert at `N`,
`√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 8π² ⟨f, f⟩ · ψ_c² / ⟨ψ, ψ⟩`, where `c` is the class with
`w_c = u` (the extra units). -/
theorem corner_formula (C : Corner) (hN : N.Prime) (hin : C.Inert N)
    (hS : (sturmN N - 1) * C.D.natAbs ≤ N)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq N (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    {n r : ℕ} (Θ : ThetaBrandtData N (Fin n)) (ψ : Fin n → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓN : ∀ k, (ℓ k).Coprime N)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin n) (Fin n) ℤ} {d : ℤ} {a₀ : Fin n} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀)
    (sh : Fin n → Fin n → List ℕ) {M : ℕ}
    (hrep : ∀ i j m, m ≤ M → r2 (Θ.L i j) m = (sh i j).getD m 0) (hM : sturmN N - 1 ≤ M)
    (c : Fin n) (hc : Θ.w c = C.u) (htab : CornerTable C.u C.chi (sh c c) (sturmN N)) :
    (Real.sqrt (C.D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
        ModularForm.L two_pos (twistChiD N C.fund f) 1 =
      8 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((ψ c : ℚ) ^ 2 / wpair Θ.w (fun j ↦ (ψ j : ℚ)) (fun j ↦ (ψ j : ℚ)) : ℚ) : ℂ) := by
  have hP := grossProp64_corner C hN hin hS Θ.L Θ.w sh hrep hM c hc htab
  have h := gross_formula hN C.D_neg C.fund (C.chiD_of_inert hin) f hhecke hreal Θ ψ hE hℓ hℓN hT
    ha hd hψ₀ hcert (cornerVec c) hP
  rw [sum_mul_cornerVec (fun i ↦ (ψ i : ℚ)) c] at h
  rw [h]
  push_cast
  ring

/-- **The corner rule, inert side**: `ψ_c ≠ 0 ↔ L(f, 1) · L(f ⊗ χ_D, 1) ≠ 0`, where `c` is the
class with the extra units. -/
theorem corner_rule (C : Corner) (hN : N.Prime) (hin : C.Inert N)
    (hS : (sturmN N - 1) * C.D.natAbs ≤ N)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq N (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    {n r : ℕ} (Θ : ThetaBrandtData N (Fin n)) (ψ : Fin n → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓN : ∀ k, (ℓ k).Coprime N)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin n) (Fin n) ℤ} {d : ℤ} {a₀ : Fin n} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀)
    (sh : Fin n → Fin n → List ℕ) {M : ℕ}
    (hrep : ∀ i j m, m ≤ M → r2 (Θ.L i j) m = (sh i j).getD m 0) (hM : sturmN N - 1 ≤ M)
    (c : Fin n) (hc : Θ.w c = C.u) (htab : CornerTable C.u C.chi (sh c c) (sturmN N)) :
    ψ c ≠ 0 ↔
      ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N C.fund f) 1 ≠ 0 := by
  have h := corner_formula C hN hin hS f hhecke hreal Θ ψ hE hℓ hℓN hT ha hd hψ₀ hcert sh hrep
    hM c hc htab
  have hP : peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) ≠ 0 :=
    (GrossProjections.peterssonInnerCosetsMF_self_pos (ne_zero_of_heckeSeq hhecke)).1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt (C.D.natAbs : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (C.D.natAbs : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
    exact_mod_cast this.ne'
  have hψψ : wpair Θ.w (fun j ↦ (ψ j : ℚ)) (fun j ↦ (ψ j : ℚ)) ≠ 0 :=
    wpair_self_ne_zero Θ.w_pos (i₀ := a₀) (by exact_mod_cast hψ₀)
  have key : ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N C.fund f) 1 =
      (Real.sqrt (C.D.natAbs : ℝ) : ℂ)⁻¹ * (8 * (Real.pi : ℂ) ^ 2 *
        peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((ψ c : ℚ) ^ 2 / wpair Θ.w (fun j ↦ (ψ j : ℚ)) (fun j ↦ (ψ j : ℚ)) : ℚ) : ℂ)) := by
    rw [← h]
    field_simp
  rw [key]
  constructor
  · intro hψc
    have hq : ((ψ c : ℚ) ^ 2 / wpair Θ.w (fun j ↦ (ψ j : ℚ)) (fun j ↦ (ψ j : ℚ)) : ℚ) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 (by exact_mod_cast hψc)) hψψ
    have hq' : (((ψ c : ℚ) ^ 2 / wpair Θ.w (fun j ↦ (ψ j : ℚ)) (fun j ↦ (ψ j : ℚ)) : ℚ) : ℂ) ≠ 0 := by
      exact_mod_cast hq
    exact mul_ne_zero (inv_ne_zero hsq)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)) hP) hq')
  · intro hne hψc
    apply hne
    simp [hψc]

/-- **The corner rule, vanishing form**: `ψ_c = 0 ↔ L(f, 1) · L(f ⊗ χ_D, 1) = 0`. -/
theorem corner_rule_eq_zero (C : Corner) (hN : N.Prime) (hin : C.Inert N)
    (hS : (sturmN N - 1) * C.D.natAbs ≤ N)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq N (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    {n r : ℕ} (Θ : ThetaBrandtData N (Fin n)) (ψ : Fin n → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓN : ∀ k, (ℓ k).Coprime N)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin n) (Fin n) ℤ} {d : ℤ} {a₀ : Fin n} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀)
    (sh : Fin n → Fin n → List ℕ) {M : ℕ}
    (hrep : ∀ i j m, m ≤ M → r2 (Θ.L i j) m = (sh i j).getD m 0) (hM : sturmN N - 1 ≤ M)
    (c : Fin n) (hc : Θ.w c = C.u) (htab : CornerTable C.u C.chi (sh c c) (sturmN N)) :
    ψ c = 0 ↔
      ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N C.fund f) 1 = 0 := by
  have h := corner_rule C hN hin hS f hhecke hreal Θ ψ hE hℓ hℓN hT ha hd hψ₀ hcert sh hrep hM c
    hc htab
  tauto

/-- From a nonzero central product, both factors are nonzero; in particular the twist. -/
theorem central_values_ne_zero_of_mul {a b : ℂ} (h : a * b ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
  ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

end TauTrack.Corners.Twists
