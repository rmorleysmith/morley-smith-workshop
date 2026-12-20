module

public import TauTrack.Corners.InertTwists.ClassObstruction
public import TauTrack.Corners.Embeddings.LevelsGrossMed
public import TauTrack.Corners.Embeddings.LevelsGrossLarge
public import TauTrack.Corners.ShaAmplitude.TwistEven1719
public import TauTrack.Corners.ShaAmplitude.Package67
public import TauTrack.Corners.ShaAmplitude.Package73
public import TauTrack.Corners.ShaAmplitude.Package89
public import TauTrack.Corners.ShaAmplitude.Package109
public import TauTrack.Corners.ShaAmplitude.Package113

/-!
# Tate's rank-zero equivalence with Gross's Proposition 6.4 discharged

Use Gross (1987), Proposition 6.4 through the optimal embedding counts at each level.
The denominator 4 here uses the minimal models in ShaAmplitude. The even cases below
require D = 4m with m odd. This does not cover 8 ∣ D.
The right side still requires an independent determination of rank and Ш.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Corners.Embeddings TauTrack.Corners.ShaAmplitude

namespace TauTrack.Corners.InertTwists

/-- The rank-zero comparison for a twist with amplitude A. -/
def TateSquare (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ) : Prop :=
  (W.BirchSwinnertonDyer ∧ Finite W.sha) ↔
    Module.finrank ℤ W.toAffine.Point = 0 ∧
      ∃ _ : Finite W.sha, shaQuotient W = (A : ℝ) ^ 2 / 4

variable {D : ℤ} [NeZero D.natAbs]

section At17

open TauTrack.BSDLadder.Level17 TauTrack.Corners.ShaAmplitude.Level17

theorem tateSquare17 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (17 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (ha : amp17 D ≠ 0) :
    TateSquare (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 D) :=
  birchSwinnertonDyer_twist17_iff hn hf ho hχ (grossProp64_17_all hn hf hχ) ht ha

theorem tateSquare17_four (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (17 : ZMod D.natAbs) = -1) {m : ℤ} (hm : D = 4 * m) (ho : m % 2 = 1)
    [(E17Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic] (ha : amp17 D ≠ 0) :
    TateSquare (E17Q.quadraticTwistOf 0 (-(m : ℚ))) (amp17 D) :=
  birchSwinnertonDyer_twist17_four_iff hn hf hχ (grossProp64_17_all hn hf hχ) hm ho ha

/-- Genus theory removes the nonzero-amplitude premise as well for prime discriminants. -/
theorem tateSquare17_prime (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (17 : ZMod D.natAbs) = -1)
    {t n : ℤ} (ht : t ^ 2 - 4 * n = D) [(E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] :
    TateSquare (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 D) := by
  apply tateSquare17 hn hf ho hχ ht
  have ha := (twist_L_ne_zero_iff_17 hn hf hχ).mp
    (twist17_ne_zero_of_primeDiscriminant hn hf hp hχ)
  unfold amp17
  exact_mod_cast ha

end At17

section At19

open TauTrack.BSDLadder.Level19 TauTrack.Corners.ShaAmplitude.Level19

theorem tateSquare19 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (19 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (ha : amp19 D ≠ 0) :
    TateSquare (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp19 D) :=
  birchSwinnertonDyer_twist19_iff hn hf ho hχ (grossProp64_19_all hn hf hχ) ht ha

theorem tateSquare19_four (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (19 : ZMod D.natAbs) = -1) {m : ℤ} (hm : D = 4 * m) (ho : m % 2 = 1)
    [(E19Q.quadraticTwistOf 0 (-(m : ℚ))).IsElliptic] (ha : amp19 D ≠ 0) :
    TateSquare (E19Q.quadraticTwistOf 0 (-(m : ℚ))) (amp19 D) :=
  birchSwinnertonDyer_twist19_four_iff hn hf hχ (grossProp64_19_all hn hf hχ) hm ho ha

end At19

section At67

open TauTrack.Level67 TauTrack.Corners.ShaAmplitude.Level67

theorem tateSquare67 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (67 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (ha : amp67 D ≠ 0) :
    TateSquare (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp67 D) :=
  birchSwinnertonDyer_twist67_iff hn hf ho hχ (grossProp64_67_all hn hf hχ) ht ha

end At67

section At73

open TauTrack.Level73 TauTrack.Corners.ShaAmplitude.Level73

theorem tateSquare73 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (73 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (ha : amp73 D ≠ 0) :
    TateSquare (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 D) :=
  birchSwinnertonDyer_twist73_iff hn hf ho hχ (grossProp64_73_all hn hf hχ) ht ha

/-- Genus theory removes the nonzero-amplitude premise as well for prime discriminants. -/
theorem tateSquare73_prime (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (73 : ZMod D.natAbs) = -1)
    {t n : ℤ} (ht : t ^ 2 - 4 * n = D) [(E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] :
    TateSquare (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 D) := by
  apply tateSquare73 hn hf ho hχ ht
  have ha := (twist_L_ne_zero_iff_73 hn hf hχ).mp
    (twist73_ne_zero_of_primeDiscriminant hn hf hp hχ)
  unfold amp73
  exact_mod_cast ha

end At73

section At89

open TauTrack.Level89 TauTrack.Corners.ShaAmplitude.Level89

theorem tateSquare89 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (89 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (ha : amp89 D ≠ 0) :
    TateSquare (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 D) :=
  birchSwinnertonDyer_twist89_iff hn hf ho hχ (grossProp64_89_all hn hf hχ) ht ha

/-- Genus theory removes the nonzero-amplitude premise as well for prime discriminants. -/
theorem tateSquare89_prime (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (89 : ZMod D.natAbs) = -1)
    {t n : ℤ} (ht : t ^ 2 - 4 * n = D) [(E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] :
    TateSquare (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 D) := by
  apply tateSquare89 hn hf ho hχ ht
  have ha := (twist_L_ne_zero_iff_89 hn hf hχ).mp
    (twist89_ne_zero_of_primeDiscriminant hn hf hp hχ)
  unfold amp89
  exact_mod_cast ha

end At89

section At109

open TauTrack.Level109 TauTrack.Corners.ShaAmplitude.Level109

theorem tateSquare109 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (109 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (ha : amp109 D ≠ 0) :
    TateSquare (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp109 D) :=
  birchSwinnertonDyer_twist109_iff hn hf ho hχ (grossProp64_109_all hn hf hχ) ht ha

end At109

section At113

open TauTrack.Level113 TauTrack.Corners.ShaAmplitude.Level113

theorem tateSquare113 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (113 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] (ha : amp113 D ≠ 0) :
    TateSquare (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 D) :=
  birchSwinnertonDyer_twist113_iff hn hf ho hχ (grossProp64_113_all hn hf hχ) ht ha

/-- Genus theory removes the nonzero-amplitude premise as well for prime discriminants. -/
theorem tateSquare113_prime (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (113 : ZMod D.natAbs) = -1)
    {t n : ℤ} (ht : t ^ 2 - 4 * n = D) [(E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] :
    TateSquare (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 D) := by
  apply tateSquare113 hn hf ho hχ ht
  have ha := (twist_L_ne_zero_iff_113 hn hf hχ).mp
    (twist113_ne_zero_of_primeDiscriminant hn hf hp hχ)
  unfold amp113
  exact_mod_cast ha

end At113

end TauTrack.Corners.InertTwists
