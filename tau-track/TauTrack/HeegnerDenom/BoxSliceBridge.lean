/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.BoxSlicePure
public import TauTrack.BSDLadder.KroneckerTheta

/-!
# Bridge from zero-import `BoxSlicePure` certificates to `KroneckerTheta`

Identifies the zero-import arithmetic functions in `TauTrack.HeegnerDenom.BoxSlicePure` with
`TauTrack.BSDLadder.Kronecker.{sumZK, gpow, boxPow, pack, packI, packD}`, and exposes
`agree_thetaZ_of_boxPowP` so theta histograms computed in zero-import `*_Raw.lean` files lift
directly to `AgreeTo M (thetaZ c) (zN sh)` without any heavy kernel computation under Mathlib.
-/

@[expose] public section

namespace TauTrack.HeegnerDenom.BoxSliceBridge

open PowerSeries
open TauTrack.BSDLadder.Kronecker TauTrack.Siegel TauTrack.Siegel.LatticeCholesky
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerDenom.BoxSlicePure

theorem sumZK_go_eq_goP (b : ℕ) (p : ℤ → ℕ) (n : ℕ) :
    sumZK.go b p n = sumZKP.go b p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumZK.go, sumZKP.go, ih]

theorem sumZK_eq_sumZKP (b : ℕ) (p : ℤ → ℕ) : sumZK b p = sumZKP b p :=
  sumZK_go_eq_goP b p (2 * b + 1)

theorem gpow_eq_gpowP (B N : ℕ) (q : ℤ) : gpow B N q = gpowP B N q := rfl

theorem boxPow_eq_boxPowP (B N : ℕ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) (b0 b1 b2 b3 : ℕ) :
    boxPow B N f b0 b1 b2 b3 = boxPowP B N f b0 b1 b2 b3 := by
  unfold boxPow boxPowP
  rw [sumZK_eq_sumZKP]
  congr 1; funext a
  rw [sumZK_eq_sumZKP]
  congr 1; funext b
  rw [sumZK_eq_sumZKP]
  congr 1; funext c
  rw [sumZK_eq_sumZKP]
  rfl

theorem pack_eq_packP (B : ℕ) (l : List ℕ) : pack B l = packP B l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [pack, packP, ih]

theorem packI_eq_packIP (B : ℤ) (l : List ℕ) : packI B l = packIP B l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [packI, packIP, ih]

theorem packD_eq_packDP (B : ℤ) (i : ℕ) (l : List ℕ) : packD B i l = packDP B i l := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => rw [packD, packDP, ih]

/-- Lift a zero-import `boxPowP` certificate directly to `AgreeTo M (thetaZ c) (zN sh)`. -/
theorem agree_thetaZ_of_boxPowP {N : ℕ} [NeZero N] {B M : ℕ} (hB : 1 < B) (c : EvenQuatGram N)
    (f : ℤ → ℤ → ℤ → ℤ → ℤ) (hf : ∀ a b c' d, qf c.G a b c' d = f a b c' d) (b0 b1 b2 b3 : ℕ)
    (sh : List ℕ) (hlen : sh.length = M + 1) (hsh : ∀ x ∈ sh, x < B)
    (hbox : (2 * b0 + 1) * ((2 * b1 + 1) * ((2 * b2 + 1) * (2 * b3 + 1))) < B)
    (hA : ∀ i, 0 ≤ c.A i i) (h0 : 2 * (M : ℤ) * c.A 0 0 < N * ((b0 : ℤ) + 1) ^ 2)
    (h1 : 2 * (M : ℤ) * c.A 1 1 < N * ((b1 : ℤ) + 1) ^ 2)
    (h2 : 2 * (M : ℤ) * c.A 2 2 < N * ((b2 : ℤ) + 1) ^ 2)
    (h3 : 2 * (M : ℤ) * c.A 3 3 < N * ((b3 : ℤ) + 1) ^ 2)
    (h : boxPowP B M f b0 b1 b2 b3 = packP B sh) :
    AgreeTo M (thetaZ c) (zN sh) :=
  agree_thetaZ_of_boxPow hB c f hf b0 b1 b2 b3 sh hlen hsh hbox hA h0 h1 h2 h3
    (by rw [boxPow_eq_boxPowP, pack_eq_packP]; exact h)

theorem sum_getD_zT_eq_packZP (B : ℤ) (l : List ℤ) :
    ∑ n ∈ Finset.range l.length, l.getD n 0 * B ^ n = packZP B l := by
  induction l with
  | nil => simp [packZP]
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', packZP, ← ih, Finset.mul_sum, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [List.getD_cons_succ, pow_succ]
      ring

theorem sum_abs_getD_zT_eq_packZAbsP (l : List ℤ) :
    ∑ n ∈ Finset.range l.length, |l.getD n 0| = packZAbsP l := by
  induction l with
  | nil => simp [packZAbsP]
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', packZAbsP, ← ih, add_comm]
    congr 1
    · simp

/-- Certificate for a signed integer table `zT l` using pure `packZP` / `packZAbsP`. -/
theorem cert_of_agree_zT_pure (B : ℤ) {N : ℕ} {A : ℤ⟦X⟧} {l : List ℤ} (h : AgreeTo N A (zT l))
    (hlen : l.length = N + 1) : Cert B N A (packZP B l) (packZAbsP l) := by
  constructor
  · have hE : ev B N A = packZP B l := by
      rw [ev, ← sum_getD_zT_eq_packZP, hlen]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), zT]
    rw [hE]
  · rw [nu, ← sum_abs_getD_zT_eq_packZAbsP, hlen]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).le
    rw [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), zT]

/-- Certificate for an unsigned table `zN sh` using pure `packIP`. -/
theorem cert_of_agree_pure (B : ℤ) {N : ℕ} {A : ℤ⟦X⟧} {sh : List ℕ} (h : AgreeTo N A (zN sh))
    (hlen : sh.length = N + 1) : Cert B N A (packIP B sh) (packIP 1 sh) := by
  rw [← packI_eq_packIP, ← packI_eq_packIP]
  exact cert_of_agree B h hlen

/-- Certificate for `θ A` from an unsigned table `zN sh` using pure `packDP`. -/
theorem cert_theta_of_agree_pure (B : ℤ) {N : ℕ} {A : ℤ⟦X⟧} {sh : List ℕ}
    (h : AgreeTo N A (zN sh)) (hlen : sh.length = N + 1) :
    Cert B N (Szpiro.Cartier.theta A) (packDP B 0 sh) (packDP 1 0 sh) := by
  rw [← packD_eq_packDP, ← packD_eq_packDP]
  exact cert_theta_of_agree B h hlen

theorem cert_mod_eq {B : ℤ} {N : ℕ} {A : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B N A e m) : Cert B N A (e % B ^ (N + 1)) m :=
  ⟨h.1.trans (Int.mod_modEq e (B ^ (N + 1))).symm, h.2⟩

theorem cert_mul_modP {B : ℤ} {N : ℕ} {A A' : ℤ⟦X⟧} {e e' m m' : ℤ}
    (h : Cert B N A e m) (h' : Cert B N A' e' m') :
    Cert B N (A * A') (mulModP (B ^ (N + 1)) e e') (m * m') :=
  cert_mod_eq (h.mul h')

theorem cert_pow_modP {B : ℤ} {N : ℕ} {A : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B N A e m) (k : ℕ) :
    Cert B N (A ^ k) (powModP (B ^ (N + 1)) e k) (m ^ k) := by
  induction k with
  | zero =>
    constructor
    · simp only [pow_zero, powModP, ev, coeff_one]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    · simp only [pow_zero, nu, coeff_one]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
  | succ k ih =>
    rw [pow_succ A k, pow_succ m k, powModP]
    exact cert_mul_modP ih h

end TauTrack.HeegnerDenom.BoxSliceBridge
