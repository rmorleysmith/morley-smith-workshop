import TauTrack.S52.ManinSystem

/-!
# Level 37: the integral from `0` to `i∞` vanishes for the eigenvalue `−2`

For every weight-2 cusp form `f` on `Γ₀(37)` with `T₂ f = −2f`, `∫₀^{i∞} f(z) dz = 0`. The form of
37a1 has `a₂ = −2`; for it this says `L(f, 1) = 0`. S51 stage 11 has that vanishing from the sign of
the functional equation. Here it comes from the linear relations among the 38 Manin symbols alone:
28 of the relations (2-term, 3-term and `T₂`), with integer multipliers, add up to 60 times the
symbol of `(0 : 1)`.

The certificate was found by `scripts/numerics/manin_certificate.py 37 -2 cert37` and is checked here
by the kernel (`decide +kernel`, no `native_decide`).

S52 step 2(c) (`docs/S52-PROGRESS.md`).
-/

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularSymbols
open TauTrack.Manin TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Real

namespace TauTrack.S52

open Line in
/-- The certificate at level 37 for the eigenvalue -2: 28 lines, `D = 60`. -/
def cert37 : List Line := [
  .S 0 84 37 0,
  .T 0 (-24) 0 37 36,
  .H 0 (-12) 0 0 19 0 0,
  .S 1 24 36 1,
  .T 1 (-18) 1 35 18,
  .S 2 18 18 2,
  .T 2 (-6) 2 17 12,
  .H 2 (-6) 4 1 20 26 2,
  .S 3 6 12 3,
  .T 3 (-6) 3 11 9,
  .S 4 6 9 4,
  .S 10 6 11 10,
  .T 10 (-2) 10 10 10,
  .S 13 6 17 13,
  .T 13 (-6) 13 16 29,
  .S 14 6 29 14,
  .T 14 (-6) 14 28 32,
  .S 15 6 32 15,
  .T 15 (-6) 15 31 30,
  .S 16 6 30 16,
  .S 19 18 35 19,
  .T 19 (-6) 19 34 24,
  .S 20 6 24 20,
  .S 25 6 34 25,
  .T 25 (-6) 25 33 27,
  .S 26 6 27 26,
  .S 28 6 33 28,
  .S 31 3 31 31
]

instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩

theorem cert37_ok : ∀ l ∈ cert37, l.ok 37 = true := by decide +kernel

theorem cert37_idx : ∀ q ∈ cert37.flatMap (Line.form (-2)), q.1 < 37 + 1 := by decide +kernel

theorem cert37_sum : ∀ i < 37 + 1,
    coeffAt (cert37.flatMap (Line.form (-2))) i = if i = 37 then 60 else 0 := by decide +kernel

/-- **At level 37, `∫₀^{i∞} f = 0` for every eigenform with `T₂ f = −2f`.** -/
theorem cuspIntegral_eq_zero_level37 (f : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2)
    (hT : heckeTCuspNat (N := 37) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res f) =
      ((-2 : ℤ) : ℂ) • res f) :
    cuspIntegral f ((0 : ℚ) : OnePoint ℚ) ∞ = 0 :=
  cuspIntegral_eq_zero_of_certificate f (by norm_num) hT cert37 60 (by norm_num) cert37_ok
    cert37_idx cert37_sum

end TauTrack.S52
