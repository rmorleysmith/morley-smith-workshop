import TauTrack.Corners.Embeddings.EichlerTheorem
import TauTrack.MassFormula.Level11
import TauTrack.MassFormula.Level17
import TauTrack.MassFormula.Level19
import TauTrack.MassFormula.Level43
import TauTrack.MassFormula.Level53
import TauTrack.MassFormula.Level61
import TauTrack.MassFormula.Level67
import TauTrack.MassFormula.Level73
import TauTrack.MassFormula.Level89
import TauTrack.MassFormula.Level109
import TauTrack.MassFormula.Level113
import TauTrack.MassFormula.Level163
import TauTrack.MassFormula.Level197

/-!
# Eichler's optimal-embedding theorem at the thirteen `TernarySplit` levels

Instantiates `eichler_E1_kronecker` and `eichler_E2_kronecker` (`EichlerTheorem.lean`) on all
thirteen prime-level class lists `MassFormula.Level{p}.classList{p}` for
`p ∈ {11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197}`, for every negative discriminant
`d < 0` with `¬ p² ∣ d`.

Classical (recalled): M. Eichler (1955); M.-F. Vignéras, LNM 800 (1980), ch. III §5;
J. Voight, *Quaternion Algebras*, GTM 288 (2021), ch. 30. No novelty is claimed.
-/

namespace TauTrack.Corners.Embeddings

open TauTrack.MassFormula
open TauCeti TauCeti.QuadraticOrder TauCeti.GlobalNumberFields

section LevelInstantiations

variable {d : ℤ}

/-- **Eichler's theorem `(E1)` at level 11**, for every negative discriminant `d` with `¬ 11² ∣ d`. -/
theorem eichler_E1_level11 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (11 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 2, (Nat.card (OptEmb (Level11.classList11.O i) d hd) : ℚ) /
        (2 * (Level11.classList11.w i : ℚ)) =
      (1 - (kroneckerSym d 11 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level11.classList11 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 11**, for every negative discriminant `d` with `¬ 11² ∣ d`. -/
theorem eichler_E2_level11 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (11 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 2, orbitCount Level11.classList11 hd i =
      (1 - kroneckerSym d 11).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level11.classList11 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 17**, for every negative discriminant `d` with `¬ 17² ∣ d`. -/
theorem eichler_E1_level17 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (17 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 2, (Nat.card (OptEmb (Level17.classList17.O i) d hd) : ℚ) /
        (2 * (Level17.classList17.w i : ℚ)) =
      (1 - (kroneckerSym d 17 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level17.classList17 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 17**, for every negative discriminant `d` with `¬ 17² ∣ d`. -/
theorem eichler_E2_level17 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (17 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 2, orbitCount Level17.classList17 hd i =
      (1 - kroneckerSym d 17).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level17.classList17 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 19**, for every negative discriminant `d` with `¬ 19² ∣ d`. -/
theorem eichler_E1_level19 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (19 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 2, (Nat.card (OptEmb (Level19.classList19.O i) d hd) : ℚ) /
        (2 * (Level19.classList19.w i : ℚ)) =
      (1 - (kroneckerSym d 19 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level19.classList19 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 19**, for every negative discriminant `d` with `¬ 19² ∣ d`. -/
theorem eichler_E2_level19 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (19 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 2, orbitCount Level19.classList19 hd i =
      (1 - kroneckerSym d 19).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level19.classList19 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 43**, for every negative discriminant `d` with `¬ 43² ∣ d`. -/
theorem eichler_E1_level43 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (43 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 4, (Nat.card (OptEmb (Level43.classList43.O i) d hd) : ℚ) /
        (2 * (Level43.classList43.w i : ℚ)) =
      (1 - (kroneckerSym d 43 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level43.classList43 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 43**, for every negative discriminant `d` with `¬ 43² ∣ d`. -/
theorem eichler_E2_level43 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (43 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 4, orbitCount Level43.classList43 hd i =
      (1 - kroneckerSym d 43).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level43.classList43 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 53**, for every negative discriminant `d` with `¬ 53² ∣ d`. -/
theorem eichler_E1_level53 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (53 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 5, (Nat.card (OptEmb (Level53.classList53.O i) d hd) : ℚ) /
        (2 * (Level53.classList53.w i : ℚ)) =
      (1 - (kroneckerSym d 53 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level53.classList53 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 53**, for every negative discriminant `d` with `¬ 53² ∣ d`. -/
theorem eichler_E2_level53 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (53 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 5, orbitCount Level53.classList53 hd i =
      (1 - kroneckerSym d 53).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level53.classList53 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 61**, for every negative discriminant `d` with `¬ 61² ∣ d`. -/
theorem eichler_E1_level61 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (61 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 5, (Nat.card (OptEmb (Level61.classList61.O i) d hd) : ℚ) /
        (2 * (Level61.classList61.w i : ℚ)) =
      (1 - (kroneckerSym d 61 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level61.classList61 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 61**, for every negative discriminant `d` with `¬ 61² ∣ d`. -/
theorem eichler_E2_level61 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (61 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 5, orbitCount Level61.classList61 hd i =
      (1 - kroneckerSym d 61).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level61.classList61 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 67**, for every negative discriminant `d` with `¬ 67² ∣ d`. -/
theorem eichler_E1_level67 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (67 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 6, (Nat.card (OptEmb (Level67.classList67.O i) d hd) : ℚ) /
        (2 * (Level67.classList67.w i : ℚ)) =
      (1 - (kroneckerSym d 67 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level67.classList67 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 67**, for every negative discriminant `d` with `¬ 67² ∣ d`. -/
theorem eichler_E2_level67 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (67 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 6, orbitCount Level67.classList67 hd i =
      (1 - kroneckerSym d 67).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level67.classList67 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 73**, for every negative discriminant `d` with `¬ 73² ∣ d`. -/
theorem eichler_E1_level73 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (73 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 6, (Nat.card (OptEmb (Level73.classList73.O i) d hd) : ℚ) /
        (2 * (Level73.classList73.w i : ℚ)) =
      (1 - (kroneckerSym d 73 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level73.classList73 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 73**, for every negative discriminant `d` with `¬ 73² ∣ d`. -/
theorem eichler_E2_level73 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (73 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 6, orbitCount Level73.classList73 hd i =
      (1 - kroneckerSym d 73).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level73.classList73 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 89**, for every negative discriminant `d` with `¬ 89² ∣ d`. -/
theorem eichler_E1_level89 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (89 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 8, (Nat.card (OptEmb (Level89.classList89.O i) d hd) : ℚ) /
        (2 * (Level89.classList89.w i : ℚ)) =
      (1 - (kroneckerSym d 89 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level89.classList89 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 89**, for every negative discriminant `d` with `¬ 89² ∣ d`. -/
theorem eichler_E2_level89 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (89 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 8, orbitCount Level89.classList89 hd i =
      (1 - kroneckerSym d 89).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level89.classList89 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 109**, for every negative discriminant `d` with `¬ 109² ∣ d`. -/
theorem eichler_E1_level109 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (109 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 9, (Nat.card (OptEmb (Level109.classList109.O i) d hd) : ℚ) /
        (2 * (Level109.classList109.w i : ℚ)) =
      (1 - (kroneckerSym d 109 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level109.classList109 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 109**, for every negative discriminant `d` with `¬ 109² ∣ d`. -/
theorem eichler_E2_level109 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (109 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 9, orbitCount Level109.classList109 hd i =
      (1 - kroneckerSym d 109).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level109.classList109 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 113**, for every negative discriminant `d` with `¬ 113² ∣ d`. -/
theorem eichler_E1_level113 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (113 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 10, (Nat.card (OptEmb (Level113.classList113.O i) d hd) : ℚ) /
        (2 * (Level113.classList113.w i : ℚ)) =
      (1 - (kroneckerSym d 113 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level113.classList113 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 113**, for every negative discriminant `d` with `¬ 113² ∣ d`. -/
theorem eichler_E2_level113 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (113 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 10, orbitCount Level113.classList113 hd i =
      (1 - kroneckerSym d 113).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level113.classList113 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 163**, for every negative discriminant `d` with `¬ 163² ∣ d`. -/
theorem eichler_E1_level163 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (163 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 14, (Nat.card (OptEmb (Level163.classList163.O i) d hd) : ℚ) /
        (2 * (Level163.classList163.w i : ℚ)) =
      (1 - (kroneckerSym d 163 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level163.classList163 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 163**, for every negative discriminant `d` with `¬ 163² ∣ d`. -/
theorem eichler_E2_level163 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (163 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 14, orbitCount Level163.classList163 hd i =
      (1 - kroneckerSym d 163).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level163.classList163 hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` at level 197**, for every negative discriminant `d` with `¬ 197² ∣ d`. -/
theorem eichler_E1_level197 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (197 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 17, (Nat.card (OptEmb (Level197.classList197.O i) d hd) : ℚ) /
        (2 * (Level197.classList197.w i : ℚ)) =
      (1 - (kroneckerSym d 197 : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker Level197.classList197 hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` at level 197**, for every negative discriminant `d` with `¬ 197² ∣ d`. -/
theorem eichler_E2_level197 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (197 : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin 17, orbitCount Level197.classList197 hd i =
      (1 - kroneckerSym d 197).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) :=
  eichler_E2_kronecker Level197.classList197 hd_neg hd hnsq

end LevelInstantiations

end TauTrack.Corners.Embeddings
