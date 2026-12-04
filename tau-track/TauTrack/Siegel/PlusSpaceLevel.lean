import TauTrack.Siegel.PlusSpaceConverse

/-!
# Index `N` to level `4N`: the weight `k − ½` law on `Γ₀(4N)`

Stage 4 of `docs/GENUS-TWO-GOALS.md` P2: stage 1 (`PlusSpace.lean`) for a Jacobi form of any index
`N ≥ 1`.

For `φ ∈ J_{k,N}` the value at the `2N`-torsion point `jτ′/2N` of `τ′ = 4Nτ`, corrected by `q^{j²}`,
is `T_j(τ) = q^{j²} φ(4Nτ, 2jτ)` (`torsionTerm`). It depends only on `j mod 2N`
(`torsionTerm_add`), and `γ = (a b; c d) ∈ Γ₀(4N)` sends it to `(cτ + d)^k T_{ja}(τ)`
(`torsionTerm_modular`). Since `a` is a unit mod `2N`, the sum
`P_N(τ) = Σ_{j mod 2N} T_j(τ)` has weight `k` on `Γ₀(4N)` with trivial character (`plusPN_modular`).
For `N = 1` it is stage 1's `φ(4τ, 0) + q·φ(4τ, 2τ)`.
-/

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel TauCeti CongruenceSubgroup

variable {k : ℤ}

/-- **The elliptic law on coefficients, index `m`**: `c(n + rl + ml², r + 2ml) = c(n, r)`. -/
theorem coef_shift_index {m : ℤ} (φ : JacobiForm k m) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (n r l : ℤ) : c (n + r * l + m * l ^ 2) (r + 2 * m * l) = c n r := by
  let c' : ℤ → ℤ → ℂ := fun n' r' ↦ c (n' - r' * l + m * l ^ 2) (r' - 2 * m * l)
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun nr ↦ (nr.1 + nr.2 * l + m * l ^ 2, nr.2 + 2 * m * l)
      invFun := fun nr ↦ (nr.1 - nr.2 * l + m * l ^ 2, nr.2 - 2 * m * l)
      left_inv := fun nr ↦ by ext <;> simp; ring
      right_inv := fun nr ↦ by ext <;> simp; ring }
  have hc' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z) := by
    intro τ hτ z
    have h1 := (hc τ hτ (z + l * τ)).mul_left
      (cexp (2 * π * I * (m : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z)))
    have hel := φ.elliptic l 0 τ z
    simp only [Int.cast_zero, add_zero] at hel
    have hval : cexp (2 * π * I * (m : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z)) * φ.toFun τ (z + l * τ) =
        φ.toFun τ z := by
      rw [hel, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [hval] at h1
    rw [← σ.hasSum_iff]
    convert h1 using 1
    funext nr
    simp only [Function.comp_apply, c', σ, Equiv.coe_fn_mk]
    have e1 : nr.1 + nr.2 * l + m * l ^ 2 - (nr.2 + 2 * m * l) * l + m * l ^ 2 = nr.1 := by ring
    have e2 : nr.2 + 2 * m * l - 2 * m * l = nr.2 := by ring
    rw [e1, e2, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h := coef_eq_of_hasSum_two hc' hc (n + r * l + m * l ^ 2) (r + 2 * m * l)
  rw [← h]
  simp only [c']
  congr 1 <;> ring

variable (N : ℕ)

/-- `T_j(τ) = q^{j²} φ(4Nτ, 2jτ)`: `φ` at the `2N`-torsion point `jτ′/2N` of `τ′ = 4Nτ`. -/
noncomputable def torsionTerm (φ : JacobiForm k N) (j : ℤ) (τ : ℂ) : ℂ :=
  cexp (2 * π * I * ((j : ℂ) ^ 2 * τ)) * φ.toFun (4 * N * τ) (2 * j * τ)

/-- `T_j` depends only on `j mod 2N`. -/
theorem torsionTerm_add (φ : JacobiForm k N) (j t : ℤ) (τ : ℂ) :
    torsionTerm N φ (j + 2 * N * t) τ = torsionTerm N φ j τ := by
  unfold torsionTerm
  have hz : 2 * ((j + 2 * N * t : ℤ) : ℂ) * τ = 2 * j * τ + t * (4 * N * τ) + ((0 : ℤ) : ℂ) := by
    push_cast; ring
  rw [hz, φ.elliptic, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem torsionTerm_congr (φ : JacobiForm k N) {j j' : ℤ} (h : j ≡ j' [ZMOD (2 * N)]) (τ : ℂ) :
    torsionTerm N φ j τ = torsionTerm N φ j' τ := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.mp h.symm)
  rw [show j' = j + 2 * N * (-t) by linarith, torsionTerm_add]

/-- **`γ ∈ Γ₀(4N)` moves `T_j` to `T_{ja}`**: `T_j(γτ) = (cτ + d)^k T_{ja}(τ)`. -/
theorem torsionTerm_modular [NeZero N] (φ : JacobiForm k N) {a b c d : ℤ} (h : a * d - b * c = 1)
    (hc : 4 * (N : ℤ) ∣ c) (j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    torsionTerm N φ j ((a * τ + b) / (c * τ + d)) =
      ((c : ℂ) * τ + d) ^ k * torsionTerm N φ (j * a) τ := by
  obtain ⟨c', rfl⟩ := hc
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hD := den_ne_zero' h hτ
  have h' : a * d - 4 * N * b * c' = 1 := by linear_combination h
  have hτ' : 0 < (4 * (N : ℂ) * τ).im := by
    have : (4 * (N : ℂ) * τ).im = 4 * N * τ.im := by simp
    rw [this]; positivity
  have hh : (a : ℂ) * d - 4 * N * b * c' = 1 := by exact_mod_cast h'
  set D : ℂ := ((4 * N * c' : ℤ) : ℂ) * τ + d with hDdef
  have hden : (c' : ℂ) * (4 * N * τ) + d = D := by rw [hDdef]; push_cast; ring
  have e4 : 4 * (N : ℂ) * ((a * τ + b) / D) =
      ((a : ℂ) * (4 * N * τ) + ((4 * N * b : ℤ) : ℂ)) / ((c' : ℂ) * (4 * N * τ) + d) := by
    rw [hden, mul_div_assoc']
    congr 1
    push_cast
    ring
  have e2 : 2 * (j : ℂ) * ((a * τ + b) / D) =
      (2 * j * (a * τ + b)) / ((c' : ℂ) * (4 * N * τ) + d) := by
    rw [hden, mul_div_assoc]
  have t3 : φ.toFun (4 * N * τ) (2 * j * (a * τ + b)) =
      φ.toFun (4 * N * τ) (2 * ((j * a : ℤ) : ℂ) * τ) := by
    have hz : 2 * (j : ℂ) * (a * τ + b) =
        2 * ((j * a : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ) * (4 * N * τ) + ((2 * j * b : ℤ) : ℂ) := by
      push_cast; ring
    rw [hz, φ.elliptic]
    simp
  have t2 := φ.modular a (4 * N * b) c' d h' (4 * N * τ) hτ' (2 * j * (a * τ + b))
  rw [← e4, ← e2, t3, hden] at t2
  have hsum : (j : ℂ) ^ 2 * ((a * τ + b) / D) + (N : ℂ) * ((c' : ℂ) * (2 * j * (a * τ + b)) ^ 2 / D) =
      ((j * a : ℤ) : ℂ) ^ 2 * τ + ((j ^ 2 * a * b : ℤ) : ℂ) := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD, hDdef]
    push_cast
    linear_combination (-(j : ℂ) ^ 2 * (a * τ + b)) * hh
  have key : cexp (2 * π * I * ((j : ℂ) ^ 2 * ((a * τ + b) / D))) *
      cexp (2 * π * I * ((N : ℤ) : ℂ) * ((c' : ℂ) * (2 * j * (a * τ + b)) ^ 2 / D)) =
      cexp (2 * π * I * (((j * a : ℤ) : ℂ) ^ 2 * τ)) := by
    rw [← Complex.exp_add, show 2 * π * I * ((j : ℂ) ^ 2 * ((a * τ + b) / D)) +
        2 * π * I * ((N : ℤ) : ℂ) * ((c' : ℂ) * (2 * j * (a * τ + b)) ^ 2 / D) =
        2 * π * I * (((j * a : ℤ) : ℂ) ^ 2 * τ) + ((j ^ 2 * a * b : ℤ) : ℂ) * (2 * π * I) by
      push_cast at hsum ⊢; linear_combination (2 * π * I) * hsum,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold torsionTerm
  rw [t2, ← key]
  ring

/-- `P_N(τ) = Σ_{j mod 2N} q^{j²} φ(4Nτ, 2jτ)`. -/
noncomputable def plusPN [NeZero N] (φ : JacobiForm k N) (τ : ℂ) : ℂ :=
  ∑ x : ZMod (2 * N), torsionTerm N φ (x.val : ℤ) τ

theorem two_mul_natCast_zmod : (2 * (N : ZMod (2 * N))) = 0 := by
  exact_mod_cast ZMod.natCast_self (2 * N)

/-- **`P_N` has weight `k` on `Γ₀(4N)`**, with trivial character, from the modular and elliptic laws
of `φ` alone. -/
theorem plusPN_modular [NeZero N] (φ : JacobiForm k N) {a b c d : ℤ} (h : a * d - b * c = 1)
    (hc : 4 * (N : ℤ) ∣ c) {τ : ℂ} (hτ : 0 < τ.im) :
    plusPN N φ ((a * τ + b) / (c * τ + d)) = ((c : ℂ) * τ + d) ^ k * plusPN N φ τ := by
  have hs : ∑ x : ZMod (2 * N), torsionTerm N φ ((x.val : ℤ) * a) τ =
      ∑ x : ZMod (2 * N), torsionTerm N φ (x.val : ℤ) τ := by
    obtain ⟨c', rfl⟩ := hc
    have hu : (a : ZMod (2 * N)) * d = 1 := by
      have e : a * d = 1 + 2 * N * (2 * b * c') := by linear_combination h
      rw [← Int.cast_mul, e]
      push_cast
      rw [two_mul_natCast_zmod]
      ring
    let u : (ZMod (2 * N))ˣ := ⟨a, d, hu, (mul_comm _ _).trans hu⟩
    have hcongr : ∀ x : ZMod (2 * N), torsionTerm N φ ((x.val : ℤ) * a) τ =
        torsionTerm N φ (((x * u).val : ℕ) : ℤ) τ := by
      intro x
      apply torsionTerm_congr
      rw [show (2 * (N : ℤ)) = ((2 * N : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_eq_intCast_iff]
      push_cast
      simp [u]
    simp_rw [hcongr]
    exact Equiv.sum_comp (u.mulRight) (fun y ↦ torsionTerm N φ (y.val : ℤ) τ)
  unfold plusPN
  simp_rw [torsionTerm_modular N φ h hc _ hτ]
  rw [← Finset.mul_sum, hs]

end TauTrack.Siegel.PlusSpace
