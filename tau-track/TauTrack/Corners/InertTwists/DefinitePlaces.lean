/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.BipartiteThree
import TauTrack.Corners.InertTwists.BipartiteLocal

/-!
# Arithmetic sites and the modified Selmer group

Use one sign per rational prime. At a selected place impose the kernel of
the local cohomology projection onto the ε-line. Away from the support
keep every original Kummer condition, including the infinite places.
-/

open WeierstrassCurve TauCeti TauCeti.ContCohomology ValuativeRel IsLocalRing
open IsDedekindDomain NumberField TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField Classical AdicCompletionExtension

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

/-- Signed admissibility, cf. Sweeting, author version, Def. 4.6.2.
Zero in the sign function omits a prime. No two copies of a prime. -/
def Eligible (E : WeierstrassCurve ℚ) (N q p k : ℕ) (ε : ℕ → ℤ) (l : ℕ) : Prop :=
  l.Prime ∧ ¬ l ∣ 2*p*N*q ∧ jacobiSym (-(q : ℤ)) l = -1 ∧
  (l : ZMod p) ≠ 1 ∧ (ε l)^2 = 1 ∧
  (p : ℤ)^k ∣ E.LFunction l - ε l * (l + 1)

abbrev Site (E : WeierstrassCurve ℚ) (N q p k : ℕ) (ε : ℕ → ℤ) :=
  {l : ℕ // Eligible E N q p k ε l}

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {N q p k : ℕ} {ε : ℕ → ℤ}

def level (s : Finset (Site E N q p k ε)) := N * ∏ l ∈ s, l.val

omit [E.IsElliptic] in
theorem level_pair {l r : Site E N q p k ε} (h : l ≠ r) :
    level {l,r} = N * (l.val * r.val) := by simp [level,h]

omit [E.IsElliptic] in
theorem site_three (l : Site E N q 3 k ε) :
    (l.val : ZMod 3) = -1 := by
  have h : ¬ 3 ∣ l.val := by
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three l.property.1).mp hd
    apply l.property.2.1
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  exact (sq_eq_one_iff.mp (no_standard_residue_three _ h)).resolve_left l.property.2.2.2.1

/-- A pair of places above the specified rational prime. -/
structure Above (K : Type) [Field K] [NumberField K] (l : ℕ) where
  v : HeightOneSpectrum (𝓞 ℚ)
  w : HeightOneSpectrum (𝓞 K)
  [lies : w.asIdeal.LiesOver v.asIdeal]
  prime : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = l
  unramified : ramificationIndex (v.adicCompletion ℚ) (w.adicCompletion K) = 1
  inert : inertiaDegree (v.adicCompletion ℚ) (w.adicCompletion K) = 2

attribute [instance] Above.lies

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

abbrev Coeff (E : WeierstrassCurve ℚ) (w : HeightOneSpectrum (𝓞 K)) (m : ℕ) :=
  ((E⁄K)⁄(w.adicCompletion K)).TorsionCoeff m

def compareTorsion {l : ℕ} (a : Above K l) (E : WeierstrassCurve ℚ) (m : ℕ) :
    (E⁄(a.v.adicCompletion ℚ)).TorsionCoeff m ≃+ Coeff E a.w m := by
  unfold Coeff
  rw [← baseChange_square (k := a.v.adicCompletion ℚ) (F₀ := K) (F := a.w.adicCompletion K) E]
  exact torsionEquiv _ _ (localEmb a.v a.w) _ _

/-- The projector kills the εℓ eigenspace and is the identity on the ε
eigenspace. Its equivariance over K_w makes it act on cohomology. -/
structure Lines (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (l : Site E N q p k ε) extends Above K l.val where
  π : Coeff E w (p^k) →+[AbsoluteGaloisGroup (w.adicCompletion K)] Coeff E w (p^k)
  basis : (ZMod (p^k) × ZMod (p^k)) ≃+ (E⁄(v.adicCompletion ℚ)).TorsionCoeff (p^k)
  frobenius : ∀ a b, frobLift (v.adicCompletion ℚ) • basis (a,b) =
    basis ((ε l.val : ZMod (p^k))*a,(l.val : ZMod (p^k))*ε l.val*b)
  projects : ∀ a b, π (compareTorsion toAbove E _ (basis (a,b))) =
    compareTorsion toAbove E _ (basis (a,0))

abbrev Global (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve ℚ) (m : ℕ) :=
  H1 (AbsoluteGaloisGroup K) ((E⁄K).TorsionCoeff m)

variable (L : ∀ l : Site E N q p k ε, Lines K l)

def ordinary (l : Site E N q p k ε) : AddSubgroup (Global K E (p^k)) :=
  ((explicitCoeff1 _ _ (L l).π continuous_of_discreteTopology).comp
    ((E⁄K).torsionRes (localization (L l).w) (p^k))).ker

def kummer (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve ℚ) (m : ℕ)
    (v : TauCeti.GlobalNumberFields.Place K) : AddSubgroup (Global K E m) :=
  (((E⁄K).pointRes (placeEmb v)).comp
    (explicitCoeff1 _ _ ((E⁄K).torsionCoeffIncl m) continuous_of_discreteTopology)).ker

def modified (s : Finset (Site E N q p k ε)) : AddSubgroup (Global K E (p^k)) :=
  (⨅ v : TauCeti.GlobalNumberFields.Place K, ⨅ _ : ∀ l ∈ s, v ≠ Sum.inl (L l).w, kummer K E (p^k) v) ⊓
    (⨅ l ∈ s, ordinary L l)

omit [E.IsElliptic] in
theorem modified_empty :
    modified L ∅ = (E⁄K).selmerGroup (placeEmb (K := K)) (p^k) := by
  ext x
  simp [modified, AddSubgroup.mem_iInf, kummer, mem_selmerGroup_iff,
    mem_shafarevichTateGroup_iff]

def columns (s : Finset (Site E N q p k ε)) (j : Fin k) : ℕ :=
  (lenExp p (AddSubgroup.torsionBy (modified L s) (p^(j.val+1))) -
    lenExp p (AddSubgroup.torsionBy (modified L s) (p^j.val))) / 2

end TauTrack.Corners.InertTwists.Definite
