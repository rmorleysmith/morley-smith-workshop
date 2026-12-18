/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.PencilTwists

/-!
# Finite samples of the point-count matrix

The sign at a gap factors into signs at its two endpoints. Even an irregular
sample therefore has a diagonal change of basis, and the same characteristic
polynomial after twisting. Reversal of a sample in [0,k] multiplies the
change of basis itself by the sign at k.
-/

open WeierstrassCurve TauTrack.S75 TauTrack.Corners.ShaAmplitude

namespace TauTrack.Corners.InertTwists

theorem sign_gap {e : ℂ} (he : e^2 = 1) (i j : ℕ) :
    e ^ Nat.dist i j = e^i * e^j := by
  rw [← pow_add, show i+j = Nat.dist i j + 2*min i j by unfold Nat.dist; omega,
    pow_add, pow_mul, he, one_pow, mul_one]

theorem sign_reverse {e : ℂ} (he : e^2 = 1) {i k : ℕ} (hi : i ≤ k) :
    e ^ (k-i) = e^k * e^i := by
  simpa [Nat.dist, Nat.sub_eq_zero_of_le hi] using sign_gap he k i

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℕ)
    (V : WeierstrassCurve ℤ) {D t n : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h : t^2 - 4*n = D) (ho : D % 4 = 1) {p : ℕ} [hp : Fact p.Prime]
    (hd : ¬ (p : ℤ) ∣ D) (hg : ¬ (p : ℤ) ∣ V.Δ)

noncomputable def countBlock (p : ℕ) [Fact p.Prime] : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ countToeplitz V p (v i) (v j)

local notation "W" => V.quadraticTwistOf t n

include hD h ho hd hg in
theorem countBlock_twist :
    let J := Matrix.diagonal (fun i ↦ (chiZ hD p : ℂ)^(v i))
    J * J = 1 ∧ countBlock v W p = J * countBlock v V p * J := by
  have he : (chiZ hD p : ℂ)^2 = 1 := by exact_mod_cast chiZ_sq hD hp.out hd
  dsimp only
  constructor
  · rw [Matrix.diagonal_mul_diagonal]
    have he' : (chiZ hD p : ℂ) * chiZ hD p = 1 := by rwa [← sq]
    simp only [← mul_pow, he', one_pow, Matrix.diagonal_one]
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [countBlock, Matrix.of_apply, countToeplitz_twist V hD h ho hd hg,
      sign_gap he]
    ring

include hD h ho hd hg in
theorem countBlock_twist_charpoly :
    (countBlock v W p).charpoly = (countBlock v V p).charpoly := by
  obtain ⟨hJ,hT⟩ := countBlock_twist v V hD h ho hd hg
  rw [hT, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hJ, Matrix.one_mul]

end TauTrack.Corners.InertTwists
