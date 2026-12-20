module

public import TauTrack.GrossPrime.SmallD

/-!
# Gross's Proposition 6.4 for prime discriminants by Sturm's bound

For a prime discriminant `D` (one prime divides `D`), Gross's trace
`tr_{N|D|→N}(Θ_K · V_N Θ_K)` has computable coefficients: genus theory has one prime, the class
pairs reduce to `S = ∅` and `S = {D}`, and

`grossTraceInterior N D m = Σ_{n₁ + N n₂ = m|D|, n₁, n₂ ≥ 1} (1 + [q ∣ n₁] χ_D(−N)) r_K(n₁) r_K(n₂)`

(`grossTraceInterior_of_primeDiscr`, `q` the prime of `D`), with `χ_D(−N) = 1` when
`χ_D(N) = −1` and `D < 0` (`chiD_neg_natCast`). So Prop. 6.4 for `c_D` at a level `N` is one
kernel check below Sturm's bound (`PrimeDCheck`, `grossProp64_of_primeDCheck`).

For `D = −q`, `q ≡ 3 (mod 4)` prime: `χ_D(n) = (n/q)`, computed by Euler's criterion
(`eulerChi`, `chiD_natCast_of_neg_prime`, from TauCeti's
`fundamentalDiscriminantChar_oddPrimeDiscriminant` and Mathlib's `legendreSym.eq_pow`), and
`B_{1,χ} = Σ_{a<q} χ(a) a / q` (`generalizedBernoulli_one_eq_sum`), so `T = −B_{1,χ}/2` is a
rational number computed in the kernel.

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),
Prop. 6.4 and Prop. 8.3; Gauss's genus theory; Euler's criterion; Dirichlet's class number formula
`h = −w B_{1,χ}/2`. No novelty is claimed.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2 TauCeti.Multiquadratic
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.GrossPrime

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.GrossZagier.GrossTraceAllD TauTrack.GrossZagier TauTrack.GrossZagier.GrossGenus
open TauTrack.S75.TwistFricke (chiD)

/-! ## Genus theory with one prime -/

/-- A prime discriminant is its own list of prime discriminants. -/
theorem primeDiscrsOf_eq_singleton {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hP : IsPrimeDiscriminant D) : primeDiscrsOf hD = {D} :=
  hD.existsUnique_finset_primeDiscriminant.unique (primeDiscrsOf_spec hD)
    ⟨fun P hP' ↦ by
      rw [Finset.mem_singleton] at hP'
      subst hP'
      exact hP, Finset.prod_singleton _ _⟩

/-- The trivial character (`D₁ = 1`) is `1`. -/
theorem chiD_of_eq_one {D₁ : ℤ} (h₁ : Int.IsFundamentalDiscr D₁) (e : D₁ = 1)
    (x : ZMod D₁.natAbs) : chiD h₁ x = 1 := by
  subst e
  have : Subsingleton (ZMod (1 : ℤ).natAbs) := ZMod.subsingleton_iff.mpr rfl
  rw [Subsingleton.elim x 1, map_one]

/-- The `S = ∅` term of the genus sum. -/
theorem genus_term_empty {D₁ D₂ D : ℤ} {i₁ : NeZero D₁.natAbs} {i₂ : NeZero D₂.natAbs}
    [NeZero D.natAbs] (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂)
    (hD : Int.IsFundamentalDiscr D) (e₁ : D₁ = 1) (e₂ : D₂ = D) (x : ℤ) (a b : ℕ) :
    chiD h₁ (x : ZMod D₁.natAbs) * rGenus D₁ D₂ h₁ h₂ a * rGenus D₁ D₂ h₁ h₂ b =
      rK hD a * rK hD b := by
  have hone := chiD_of_eq_one h₁ e₁
  subst e₂
  have hr : ∀ n : ℕ, rGenus D₁ D₂ h₁ h₂ n = rK hD n := by
    intro n
    rw [rGenus, rK]
    simp only [hone, one_mul]
    exact Nat.sum_div_divisors n (fun d ↦ chiD hD (d : ZMod D₂.natAbs))
  rw [hone, one_mul, hr, hr]

/-- The `S = {D}` term of the genus sum. -/
theorem genus_term_single {D₁ D₂ D : ℤ} {i₁ : NeZero D₁.natAbs} {i₂ : NeZero D₂.natAbs}
    [NeZero D.natAbs] (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂)
    (hD : Int.IsFundamentalDiscr D) (e₁ : D₁ = D) (e₂ : D₂ = 1) (x : ℤ) (a b : ℕ) :
    chiD h₁ (x : ZMod D₁.natAbs) * rGenus D₁ D₂ h₁ h₂ a * rGenus D₁ D₂ h₁ h₂ b =
      chiD hD (x : ZMod D.natAbs) * rK hD a * rK hD b := by
  have hone := chiD_of_eq_one h₂ e₂
  subst e₁
  have hr : ∀ n : ℕ, rGenus D₁ D₂ h₁ h₂ n = rK hD n := by
    intro n
    rw [rGenus, rK]
    simp only [hone, mul_one]
  rw [hr, hr]

/-- **The interior sum of Gross's trace for a prime discriminant.** -/
theorem grossTraceInterior_of_primeDiscr (N : ℕ) {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (hP : IsPrimeDiscriminant D) (m : ℕ) :
    grossTraceInterior N hD_fund m =
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ N ∣ m * D.natAbs - n₁),
        (1 + if primeOfPrimeDiscr D ∣ n₁ then chiD hD_fund ((-N : ℤ) : ZMod D.natAbs) else 0) *
          rK hD_fund n₁ * rK hD_fund ((m * D.natAbs - n₁) / N) := by
  have hS := primeDiscrsOf_eq_singleton hD_fund hP
  unfold grossTraceInterior
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun S : Finset ℤ ↦ if S = ∅ then
      rK hD_fund n₁ * rK hD_fund ((m * D.natAbs - n₁) / N) else
      chiD hD_fund ((-N : ℤ) : ZMod D.natAbs) * rK hD_fund n₁ *
        rK hD_fund ((m * D.natAbs - n₁) / N)) ?_]
  · have hset : (primeDiscrsOf hD_fund).powerset.filter
        (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁) =
        if primeOfPrimeDiscr D ∣ n₁ then {∅, {D}} else {∅} := by
      rw [hS]
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff]
      split_ifs with h
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h' ↦ h'.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp⟩
          · exact ⟨Or.inr rfl, by simp [h]⟩
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h'⟩
          · rfl
          · exact absurd (h' D (Finset.mem_singleton_self D)) h
        · rintro rfl
          exact ⟨Or.inl rfl, by simp⟩
    rw [hset]
    split_ifs with h
    · rw [Finset.sum_pair ((Finset.singleton_nonempty D).ne_empty).symm, ite_eq_left rfl,
        ite_eq_right ((Finset.singleton_nonempty D).ne_empty)]
      ring
    · rw [Finset.sum_singleton, ite_eq_left rfl]
      ring
  · intro S hS'
    rw [Finset.mem_filter, Finset.mem_powerset] at hS'
    have hsub := hS'.1
    rw [dite_eq_left hsub]
    have hsub' : S ⊆ {D} := hS ▸ hsub
    rcases Finset.subset_singleton_iff.mp hsub' with rfl | rfl
    · rw [ite_eq_left rfl]
      exact genus_term_empty _ _ hD_fund Finset.prod_empty
        (by rw [Finset.sdiff_empty, primeDiscrsOf_prod]) _ _ _
    · rw [ite_eq_right ((Finset.singleton_nonempty D).ne_empty)]
      exact genus_term_single _ _ hD_fund (Finset.prod_singleton _ _)
        (by rw [hS, Finset.sdiff_self, Finset.prod_empty]) _ _ _

/-- `χ_D(−N) = 1` when `D < 0` and `χ_D(N) = −1`. -/
theorem chiD_neg_natCast {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) {N : ℕ}
    (hχ : chiD hD_fund (N : ZMod D.natAbs) = -1) :
    chiD hD_fund ((-N : ℤ) : ZMod D.natAbs) = 1 := by
  have hm1 : chiD hD_fund (-1) = -1 := by
    rw [chiD, fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_neg_one,
      Int.sign_eq_neg_one_of_neg hD_neg]
    push_cast
    ring
  have e : ((-N : ℤ) : ZMod D.natAbs) = -1 * (N : ZMod D.natAbs) := by
    push_cast
    ring
  rw [e, map_mul, hm1, hχ]
  ring

/-! ## The check -/

variable {N : ℕ} [NeZero N]

/-- The interior sum with integer-valued `r_K`, for `χ_D(−N) = 1`. -/
def interiorInt (χ : ℕ → ℤ) (N d q m : ℕ) : ℤ :=
  ∑ n₁ ∈ (Finset.Icc 1 (m * d - 1)).filter (fun n₁ ↦ N ∣ m * d - n₁),
    (1 + if q ∣ n₁ then 1 else 0) * rKInt χ n₁ * rKInt χ ((m * d - n₁) / N)

/-- **The check of Prop. 6.4 for a prime discriminant** `D`, `|D| = d` with prime `q`, on a
table `sh i j = [r_ij(0), r_ij(2), …]`: the height form of `c` has the coefficients of Gross's
trace below `S`. -/
def PrimeDCheck {n : ℕ} (sh : Fin n → Fin n → List ℕ) (c : Fin n → ℚ) (T : ℚ) (χ : ℕ → ℤ)
    (N d q S : ℕ) : Prop :=
  ∀ m < S, (∑ i, ∑ j, c i * c j * ((sh i j).getD m 0 : ℚ) / 2) =
    if m = 0 then 2 * T ^ 2 else
      2 * T * rKInt χ m + (if N ∣ m then 2 * T * rKInt χ (m / N) else 0) + interiorInt χ N d q m

instance {n : ℕ} (sh : Fin n → Fin n → List ℕ) (c : Fin n → ℚ) (T : ℚ) (χ : ℕ → ℤ)
    (N d q S : ℕ) : Decidable (PrimeDCheck sh c T χ N d q S) := by
  unfold PrimeDCheck; infer_instance

/-- **Prop. 6.4 for a prime discriminant from the table check.** -/
theorem grossProp64_of_primeDCheck (hN : N.Prime) {n : ℕ} {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) (hP : IsPrimeDiscriminant D)
    (hχ : chiD hD_fund (N : ZMod D.natAbs) = -1) {T : ℚ} (hT : thetaKConstTerm hD_fund = T)
    {χ : ℕ → ℤ} (hrK : ∀ m, rK hD_fund m = (rKInt χ m : ℂ))
    (L : Fin n → Fin n → EvenQuatGram N) (sh : Fin n → Fin n → List ℕ) {M : ℕ}
    (hrep : ∀ i j m, m ≤ M → r2 (L i j) m = (sh i j).getD m 0) (hM : sturmN N - 1 ≤ M)
    (c : Fin n → ℚ)
    (hc : PrimeDCheck sh c T χ N D.natAbs (primeOfPrimeDiscr D) (sturmN N)) :
    GrossProp64 N L hD_fund c := by
  refine grossProp64_of_sturm hN hD_neg hD_fund hχ L c fun m hm ↦ ?_
  rw [coeff_heightForm_of_table L sh hrep c c (by omega), hc m hm]
  by_cases hm0 : m = 0
  · subst hm0
    rw [ite_eq_left rfl, grossTraceRHS, ite_eq_left rfl, hT]
    push_cast
    ring
  · have hI : ((interiorInt χ N D.natAbs (primeOfPrimeDiscr D) m : ℤ) : ℂ) =
        ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ N ∣ m * D.natAbs - n₁),
          (1 + if primeOfPrimeDiscr D ∣ n₁ then (1 : ℂ) else 0) * (rKInt χ n₁ : ℂ) *
            (rKInt χ ((m * D.natAbs - n₁) / N) : ℂ) := by
      rw [interiorInt]
      push_cast
      refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
      split_ifs <;> simp
    rw [ite_eq_right hm0, grossTraceRHS, ite_eq_right hm0, grossTraceInterior_of_primeDiscr N hD_fund hP,
      chiD_neg_natCast hD_neg hD_fund hχ, hT]
    simp only [hrK]
    push_cast
    rw [hI]
    split_ifs <;> push_cast <;> ring

/-! ## `D = −q`, `q ≡ 3 (mod 4)` -/

/-- `(n/q)` by Euler's criterion: `0`, `1` or `−1` according to `n ≡ 0` or `n^{(q−1)/2} ≡ ±1`. -/
def eulerChi (q n : ℕ) : ℤ :=
  if n % q = 0 then 0 else if (n % q) ^ (q / 2) % q = 1 then 1 else -1

/-- **Euler's criterion**: `legendreSym q n = eulerChi q n`. -/
theorem legendreSym_eq_eulerChi {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (n : ℕ) :
    legendreSym q n = eulerChi q n := by
  have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.out.two_le (Ne.symm hq2)⟩
  have : Fact (1 < q) := ⟨hq.out.one_lt⟩
  have hpow := legendreSym.eq_pow q (n : ℤ)
  have e : ((n : ℤ) : ZMod q) ^ (q / 2) = (((n % q) ^ (q / 2) % q : ℕ) : ZMod q) := by
    simp only [Int.cast_natCast, ZMod.natCast_mod, Nat.cast_pow]
  rw [e] at hpow
  have hval : ∀ k : ℕ, ((k % q : ℕ) : ZMod q).val = k % q := fun k ↦ by
    rw [ZMod.val_natCast, Nat.mod_mod]
  unfold eulerChi
  split_ifs with h0 h1
  · rw [legendreSym.eq_zero_iff, Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff n q).mpr (Nat.dvd_of_mod_eq_zero h0)
  · have hne : ((n : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd ↦ h0 (Nat.mod_eq_zero_of_dvd hd)
    rcases legendreSym.eq_one_or_neg_one q hne with h | h
    · exact h
    · exfalso
      rw [h, h1] at hpow
      push_cast at hpow
      exact ZMod.neg_one_ne_one hpow
  · have hne : ((n : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd ↦ h0 (Nat.mod_eq_zero_of_dvd hd)
    rcases legendreSym.eq_one_or_neg_one q hne with h | h
    · exfalso
      rw [h] at hpow
      have := congrArg ZMod.val hpow
      rw [hval, Int.cast_one, ZMod.val_one] at this
      exact h1 this.symm
    · exact h

/-- `−q` is a prime discriminant for a prime `q ≡ 3 (mod 4)`. -/
theorem isPrimeDiscriminant_neg_prime {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {D : ℤ}
    (hDq : D = -(q : ℤ)) : IsPrimeDiscriminant D := by
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have e : D = oddPrimeDiscriminant q := by
    rw [hDq, oddPrimeDiscriminant_def, ite_eq_right (by omega)]
  rw [e]
  exact isPrimeDiscriminant_oddPrimeDiscriminant hq hodd

/-- **`χ_{−q}(n) = (n/q)`, computed by Euler's criterion.** -/
theorem chiD_natCast_of_neg_prime {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {D : ℤ}
    (hDq : D = -(q : ℤ)) (hD : Int.IsFundamentalDiscr D) (n : ℕ) :
    chiD hD ((n : ℕ) : ZMod D.natAbs) = (eulerChi q n : ℂ) := by
  have := Fact.mk hq
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have e : D = oddPrimeDiscriminant q := by
    rw [hDq, oddPrimeDiscriminant_def, ite_eq_right (by omega)]
  subst e
  rw [chiD, fundamentalDiscriminantCharCast_apply,
    show ((n : ℕ) : ZMod (oddPrimeDiscriminant q).natAbs) = ((n : ℤ) : ZMod _) by push_cast; rfl,
    fundamentalDiscriminantChar_oddPrimeDiscriminant hodd, legendreSym_eq_eulerChi (by omega)]

/-- `r_K(m) = Σ_{d | m} (d/q)` for `D = −q`. -/
theorem rK_of_neg_prime {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {D : ℤ} [NeZero D.natAbs]
    (hDq : D = -(q : ℤ)) (hD : Int.IsFundamentalDiscr D) (m : ℕ) :
    rK hD m = (rKInt (eulerChi q) m : ℂ) := by
  rw [rK, rKInt]
  push_cast
  exact Finset.sum_congr rfl fun d _ ↦ chiD_natCast_of_neg_prime hq hq4 hDq hD d

/-- **`B_{1,χ} = Σ_{a < |D|} χ(a) a / |D|`** for a negative fundamental discriminant, given the
values of `χ_D` on `ℕ`. -/
theorem generalizedBernoulli_one_eq_sum {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD : Int.IsFundamentalDiscr D) {χ : ℕ → ℤ}
    (hχ : ∀ n : ℕ, chiD hD ((n : ℕ) : ZMod D.natAbs) = (χ n : ℂ)) :
    (chiD hD).generalizedBernoulli 1 =
      (((∑ a ∈ Finset.range D.natAbs, (χ a : ℚ) * a) / D.natAbs : ℚ) : ℂ) := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one
    (TauTrack.CentralValue32.chiD_ne_one hD_neg hD)]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_nbij' (fun a ↦ a.val) (fun k ↦ (k : ZMod D.natAbs)) ?_ ?_ ?_ ?_ ?_
  · intro a _
    simpa using ZMod.val_lt a
  · intro k _
    simp
  · intro a _
    simp
  · intro k hk
    exact ZMod.val_natCast_of_lt (by simpa using hk)
  · intro a _
    have ha : chiD hD a = (χ a.val : ℂ) := by
      rw [← hχ a.val, ZMod.natCast_zmod_val]
    rw [ha]
    ring

end TauTrack.GrossPrime
