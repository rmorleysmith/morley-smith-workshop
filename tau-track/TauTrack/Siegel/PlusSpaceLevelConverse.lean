import TauTrack.Siegel.PlusSpaceLevel
import TauTrack.Siegel.JacobiUnique

/-!
# `h` determines `φ` at level `4N`, for `N` prime

For a Jacobi form `φ` of even weight `k` and index `N` with coefficients `c(n, r)`, stage 4
(`PlusSpaceLevel.lean`) built `h = Σ c*(D) q^D` of weight `k − ½` on `Γ₀(4N)`, with
`c*(D) = Σ_{μ mod 2N, μ² ≡ −D (4N)} c((D + μ²)/4N, μ)`. Here, for `N = 1` or `N` prime:

* `dvd_sub_or_dvd_add_of_sq`: **the square roots of a residue mod `4N` are `±μ` mod `2N`.** If
  `4N ∣ μ² − ν²`, squares mod 4 force `μ − ν = 2a`, `μ + ν = 2b`, and then `N ∣ ab`.
* `coef_neg_of_even`: `c(n, −r) = c(n, r)`, from the modular law at `−I` (`φ(τ, −z) = φ(τ, z)`) and
  uniqueness of coefficients (`JacobiUnique.lean`).
* **`cStar_eq_rootCount_mul`**: `c*(4Nn − r²) = m(r)·c(n, r)`, with `m(r) = 1` if `N ∣ r` and `2`
  otherwise. Each `μ ≡ ±r` contributes `c(n, r)` by the elliptic law on coefficients (`coef_shift_index`)
  and the evenness; no other `μ` occurs.
* **`hasSum_cStar_div`**: the reconstruction `φ(τ, z) = Σ_{n, r} c*(4Nn − r²)/m(r)·qⁿζʳ`, and
  **`toFun_eq_of_cStar_eq`**: `φ ↦ h` is injective.
* `coeff_fjMatrix_eq_cStar_div`: for a Siegel form `F` of degree two and even weight, and `N` prime, the
  coefficient at `(n, r/2; r/2, N)` is `c*(4Nn − r²)/m(r)`: it depends only on `4Nn − r²` and on whether
  `N ∣ r`.

For composite `N` the first step fails (`μ = 0, 4` are both square roots of `0` mod 16 for `N = 4`), and
`c*` mixes coefficients from different classes. The classical source is Eichler–Zagier (1985) §5, where
`N = 1` or prime is the case treated `[memory]`. Not here: which `h` arise (the image), i.e. that every
form of weight `k − ½` on `Γ₀(4N)` with the plus condition comes from a Jacobi form; at `N = 1` that is
stage 3 (`PlusSpaceConverse.lean`).

P2 stage 4, open item (i) of `docs/GENUS-TWO-GOALS.md`.
-/

open Complex
open scoped Real

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel

variable {k : ℤ}

/-- The expansion of `φ(τ, −z)`: reindex `r ↦ −r`. -/
theorem hasSum_neg_index {c : ℤ → ℤ → ℂ} {f : ℂ → ℂ → ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ c nr.1 (-nr.2) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (f τ (-z)) := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  have h' := (σ.hasSum_iff).mpr (h τ hτ (-z))
  convert h' using 1
  funext nr
  simp only [Function.comp_apply, σ, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst,
    Prod.map_snd, id_eq, Equiv.neg_apply]
  push_cast
  ring_nf

/-- **`c(n, −r) = c(n, r)` for even weight**, from the modular law at `−I`: `φ(τ, −z) = φ(τ, z)`. -/
theorem coef_neg_of_even {N : ℤ} (φ : JacobiForm k N) (hk : Even k) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (n r : ℤ) : c n (-r) = c n r := by
  have hsym : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, φ.toFun τ (-z) = φ.toFun τ z := by
    intro τ hτ z
    have h := φ.modular (-1) 0 0 (-1) (by norm_num) τ hτ z
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, zero_add, add_zero, neg_one_mul,
      div_neg, div_one, mul_zero, Complex.exp_zero, mul_one, hk.neg_one_zpow, one_mul, neg_neg,
      neg_zero] at h
    exact h
  refine coef_eq_of_hasSum_two (c := fun n r ↦ c n (-r)) (f := φ.toFun) (fun τ hτ z ↦ ?_) hc n r
  rw [← hsym τ hτ z]
  exact hasSum_neg_index hc τ hτ z

/-! ### Square roots modulo `4N` -/

/-- **For `N = 1` or `N` prime, the square roots of a residue mod `4N` are `±μ` mod `2N`.** If
`4N ∣ μ² − ν²`, then `μ − ν = 2a` (squares mod 4 fix the parity) and `μ + ν = 2b`, so `N ∣ ab`. -/
theorem dvd_sub_or_dvd_add_of_sq {N : ℕ} (hN : N = 1 ∨ N.Prime) {μ ν : ℤ}
    (h : (4 * N : ℤ) ∣ μ ^ 2 - ν ^ 2) : (2 * N : ℤ) ∣ μ - ν ∨ (2 * N : ℤ) ∣ μ + ν := by
  have h2 : (2 : ℤ) ∣ μ ^ 2 - ν ^ 2 := dvd_trans ⟨2 * N, by ring⟩ h
  have hpar : (2 : ℤ) ∣ μ - ν := by
    by_contra hne
    have ho : Odd (μ - ν) := Int.not_even_iff_odd.mp fun he ↦ hne (even_iff_two_dvd.mp he)
    have ho' : Odd (μ + ν) := by
      rw [show μ + ν = (μ - ν) + 2 * ν by ring]
      exact ho.add_even (even_two_mul ν)
    have hodd : Odd (μ ^ 2 - ν ^ 2) := by
      rw [show μ ^ 2 - ν ^ 2 = (μ - ν) * (μ + ν) by ring]
      exact ho.mul ho'
    exact Int.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)
  obtain ⟨a, ha⟩ := hpar
  have hsq : μ ^ 2 - ν ^ 2 = 4 * (a * (a + ν)) := by
    have : μ = 2 * a + ν := by linarith
    rw [this]; ring
  rw [hsq] at h
  have hN' : (N : ℤ) ∣ a * (a + ν) := Int.dvd_of_mul_dvd_mul_left (by norm_num) h
  rcases hN with rfl | hp
  · left
    rw [ha]
    exact ⟨a, by push_cast; ring⟩
  · rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hN' with ⟨b, hb⟩ | ⟨b, hb⟩
    · left
      rw [ha, hb]
      exact ⟨b, by ring⟩
    · right
      rw [show μ + ν = 2 * (a + ν) by linarith, hb]
      exact ⟨b, by ring⟩

/-! ### `c*(D)` is a multiple of one coefficient -/

/-- The number of `μ mod 2N` with `μ ≡ ±r`: `1` if `N ∣ r`, else `2`. -/
noncomputable def rootCount (N : ℕ) (r : ℤ) : ℂ := if (N : ℤ) ∣ r then 1 else 2

theorem rootCount_ne_zero (N : ℕ) (r : ℤ) : rootCount N r ≠ 0 := by
  unfold rootCount; split_ifs <;> norm_num

/-- **`c*(4Nn − r²) = m(r)·c(n, r)` for `N = 1` or `N` prime and even weight**, with `m(r) = 1` if
`N ∣ r` and `2` otherwise: the `μ mod 2N` in `c*` are `±r`, and each contributes `c(n, r)` by the
elliptic law (`coef_shift_index`) and `c(n, −r) = c(n, r)` (`coef_neg_of_even`). -/
theorem cStar_eq_rootCount_mul (N : ℕ) [NeZero N] (hN : N = 1 ∨ N.Prime) (φ : JacobiForm k N)
    (hk : Even k) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (n r : ℤ) : cStar N c (4 * N * n - r ^ 2) = rootCount N r * c n r := by
  classical
  have h4N : (4 * (N : ℤ)) ≠ 0 := by
    have := NeZero.ne N
    omega
  have key : ∀ μ : ZMod (2 * N),
      (if (4 * N * n - r ^ 2 + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then
        c ((4 * N * n - r ^ 2 + (μ.val : ℤ) ^ 2) / (4 * N)) μ.val else 0) =
      if μ = (r : ZMod (2 * N)) ∨ μ = ((-r : ℤ) : ZMod (2 * N)) then c n r else 0 := by
    intro μ
    have hv : (((μ.val : ℤ)) : ZMod (2 * N)) = μ := by simp
    by_cases hμ : μ = (r : ZMod (2 * N)) ∨ μ = ((-r : ℤ) : ZMod (2 * N))
    · rw [ite_eq_left hμ]
      obtain ⟨ε, hε, l, hl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          ∃ l : ℤ, (μ.val : ℤ) = ε * r + 2 * N * l := by
        rcases hμ with h | h
        · rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
          obtain ⟨l, hl⟩ := h
          push_cast at hl
          exact ⟨1, Or.inl rfl, -l, by linarith⟩
        · rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
          obtain ⟨l, hl⟩ := h
          push_cast at hl
          exact ⟨-1, Or.inr rfl, -l, by linarith⟩
      have hD : 4 * N * n - r ^ 2 + (μ.val : ℤ) ^ 2 = 4 * N * (n + ε * l * r + N * l ^ 2) := by
        rw [hl]
        rcases hε with rfl | rfl <;> ring
      rw [hD, ite_eq_left (Int.mul_emod_right _ _), Int.mul_ediv_cancel_left _ h4N, hl]
      rcases hε with rfl | rfl
      · have h := coef_shift_index φ hc n r l
        convert h using 2 <;> ring
      · have h := coef_shift_index φ hc n (-r) l
        rw [coef_neg_of_even φ hk hc] at h
        convert h using 2 <;> ring
    · rw [ite_eq_right hμ, ite_eq_right]
      intro hcond
      apply hμ
      have hdvd : (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - r ^ 2 := by
        have h1 := Int.dvd_of_emod_eq_zero hcond
        have h2 : (4 * N : ℤ) ∣ 4 * N * n := dvd_mul_right _ _
        have h3 := dvd_sub h1 h2
        convert h3 using 1
        ring
      rcases dvd_sub_or_dvd_add_of_sq hN hdvd with ⟨l, hl⟩ | ⟨l, hl⟩
      · left
        rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨-l, by push_cast; linarith⟩
      · right
        rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨-l, by push_cast; linarith⟩
  rw [cStar, Finset.sum_congr rfl fun μ _ ↦ key μ]
  by_cases hr : (N : ℤ) ∣ r
  · have hab : ((r : ℤ) : ZMod (2 * N)) = ((-r : ℤ) : ZMod (2 * N)) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      obtain ⟨l, hl⟩ := hr
      exact ⟨-l, by push_cast; linarith⟩
    simp only [hab, or_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rootCount, hr,
      one_mul]
  · have hab : ((r : ℤ) : ZMod (2 * N)) ≠ ((-r : ℤ) : ZMod (2 * N)) := by
      intro h
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
      obtain ⟨l, hl⟩ := h
      push_cast at hl
      exact hr ⟨-l, by linarith⟩
    have hsplit : ∀ μ : ZMod (2 * N),
        (if μ = (r : ZMod (2 * N)) ∨ μ = ((-r : ℤ) : ZMod (2 * N)) then c n r else 0) =
          (if μ = (r : ZMod (2 * N)) then c n r else 0) +
            (if μ = ((-r : ℤ) : ZMod (2 * N)) then c n r else 0) := by
      intro μ
      by_cases h1 : μ = (r : ZMod (2 * N))
      · subst h1
        simp only [hab, or_false, ↓reduceIte, add_zero]
      · by_cases h2 : μ = ((-r : ℤ) : ZMod (2 * N))
        · subst h2
          simp only [hab.symm, false_or, ↓reduceIte, zero_add]
        · simp only [h1, h2, or_self, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun μ _ ↦ hsplit μ, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, rootCount, hr]
    ring

/-! ### `h` determines `φ` -/

/-- **The reconstruction**: `φ(τ, z) = Σ_{n, r} c*(4Nn − r²)/m(r) qⁿζʳ`. -/
theorem hasSum_cStar_div (N : ℕ) [NeZero N] (hN : N = 1 ∨ N.Prime) (φ : JacobiForm k N)
    (hk : Even k) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ cStar N c (4 * N * nr.1 - nr.2 ^ 2) / rootCount N nr.2 *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (φ.toFun τ z) := by
  convert hc τ hτ z using 1
  funext nr
  rw [cStar_eq_rootCount_mul N hN φ hk hc, mul_div_cancel_left₀ _ (rootCount_ne_zero N _)]

/-- **`φ ↦ h` is injective at prime index** (and index one), for even weight: two Jacobi forms of
index `N` with the same `c*` are equal. -/
theorem toFun_eq_of_cStar_eq (N : ℕ) [NeZero N] (hN : N = 1 ∨ N.Prime) (φ φ' : JacobiForm k N)
    (hk : Even k) {c c' : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hc' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ'.toFun τ z))
    (h : ∀ D : ℤ, cStar N c D = cStar N c' D) (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    φ.toFun τ z = φ'.toFun τ z := by
  have h1 := hasSum_cStar_div N hN φ hk hc τ hτ z
  simp only [h] at h1
  exact h1.unique (hasSum_cStar_div N hN φ' hk hc' τ hτ z)

/-- **Siegel forms of degree two**: for `N` prime and even `k`, the coefficient of `F` at
`T = (n, r/2; r/2, N)` is `c*(4Nn − r²)/m(r)`, computed from the `h` of the `N`-th Fourier–Jacobi
coefficient. So it depends only on `4Nn − r²` and on whether `N ∣ r`. -/
theorem coeff_fjMatrix_eq_cStar_div (N : ℕ) [NeZero N] (hN : N = 1 ∨ N.Prime)
    (F : SiegelModularForm (Fin 2) k) (hk : Even k) (n r : ℤ) :
    F.coeff (fjMatrix N n r) =
      cStar N (fun n r ↦ F.coeff (fjMatrix N n r)) (4 * N * n - r ^ 2) / rootCount N r := by
  rw [cStar_eq_rootCount_mul N hN (F.fourierJacobi N) hk
    (fun _ hτ z ↦ by exact hasSum_fjCoeff F N hτ z), mul_div_cancel_left₀ _ (rootCount_ne_zero N _)]

end TauTrack.Siegel.PlusSpace
