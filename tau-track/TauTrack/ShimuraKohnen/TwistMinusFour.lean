import TauTrack.ShimuraKohnen.TwistKernelD

/-!
# Round 15, phase B: `D = −4` recovered from the general twist datum

The weights `wM4` of round 4 (`TwistPoisson`) form a `TwistDatum` with `t = 4` (`twistM4`):
`|W| ≤ 1`, `4`-periodic in `c`, `8`-periodic in `b`, supported on `Δ = −4(μ + 4m)`. Its twisted
theta is `TwistPoisson.twTheta` (`twThetaD_twistM4`), its finite identity holds (`sIdentity`, a
`decide` table in `ℤ[i]`), and the general `S`-law `TwistDatum.twThetaD_S` gives back the
round-4 law `twTheta_S` (`twTheta_S_of_datum`): the general machinery at `t = 4` recovers the
kernel behind `kohnenZagierMinusFour` (STRUCTURES 1.208).

**The finite identity in `ℤ[i]`.** `Ŵ_μ(a, b, d) = 0` for odd `b`, so only even `ν = 2ν'` enter
the `ν`-sum, with `e(ρν/8) = e(ρν'/4) ∈ ℤ[i]` (`ph8`, `phase_term`). The identity
`4 Ŵ_μ(−d, ρ, a) = i Σ_{ν mod 8} e(ρν/8) (Ŵ_0 + (1 − 2μ)Ŵ_1)(a, ν, d)` becomes
`4i Ŵ_μ(−d, ρ, a) + Σ_ν ph8(ρ, ν) (Ŵ_0 + (1 − 2μ)Ŵ_1)(a, ν, d) = 0` in `ℤ[i]` (`tableF`), decided
over `μ ∈ {0, 1}`, `a, d mod 4`, `ρ mod 8`.

No named inputs. No novelty is claimed.

**Links reached.** Round 4's `finite_identity` (the Gauss sum `Σ χ₋₄(c) e(cd/4) = 2iχ₋₄(d)`) is the
`ρ ∈ {0, 2}` part of the table; the general route needs no special treatment of `√4 ∈ ℚ`.

Sources: Gross–Kohnen–Zagier, *Math. Ann.* 278 (1987), §I.2; Bruinier–Ono, *Adv. Math.* 246
(2013), Prop. 3.2 `[memory]`.
-/

open Complex
open scoped Real UpperHalfPlane

namespace TauTrack.ShimuraKohnen.MinusFour

open TauTrack.ShimuraKohnen
open TauTrack.Siegel.PlusSpace (phase4N)

/-! ## The datum -/

theorem wM4_add_eight_mul (μ a b c m : ℤ) : wM4 μ a (b + 2 * 4 * m) c = wM4 μ a b c := by
  unfold wM4
  rw [show (b + 2 * 4 * m) % 2 = b % 2 by omega, show (b + 2 * 4 * m) / 2 = b / 2 + 4 * m by omega,
    show a * c - (b / 2 + 4 * m) ^ 2 = a * c - (b / 2) ^ 2 + 4 * (-(2 * (b / 2) * m) - 4 * m ^ 2) by
      ring]
  generalize a * c - (b / 2) ^ 2 = X
  generalize -(2 * (b / 2) * m) - 4 * m ^ 2 = Y
  rw [show (X + 4 * Y) % 4 = X % 4 by omega]

theorem wM4_supp (μ a b c : ℤ) (h : wM4 μ a b c ≠ 0) :
    ∃ m : ℤ, b ^ 2 - 4 * a * c = -((4 : ℕ) : ℤ) * (μ + 4 * m) := by
  by_cases hc : b % 2 = 0 ∧ (a * c - (b / 2) ^ 2) % 4 = μ
  · obtain ⟨h1, h2⟩ := hc
    obtain ⟨β, rfl⟩ : ∃ β, b = 2 * β := ⟨b / 2, by omega⟩
    rw [show 2 * β / 2 = β by omega] at h2
    rw [show (2 * β) ^ 2 - 4 * a * c = -4 * (a * c - β ^ 2) by ring]
    generalize a * c - β ^ 2 = X at h2 ⊢
    exact ⟨(X - μ) / 4, by push_cast; omega⟩
  · exact (h (by unfold wM4; simp only [hc, ↓reduceIte])).elim

/-- **The twist datum at `D = −4`**: the weights of round 4. -/
def twistM4 : TwistDatum where
  t := 4
  t_pos := by norm_num
  W := wM4
  abs_le := abs_wM4_le
  add_c μ a b c m := by
    rw [show ((4 : ℕ) : ℤ) = 4 by norm_num]
    exact wM4_add_four_mul μ a b c m
  add_b μ a b c m := by
    rw [show ((4 : ℕ) : ℤ) = 4 by norm_num]
    exact wM4_add_eight_mul μ a b c m
  supp := wM4_supp

theorem twistM4_t : twistM4.t = 4 := rfl

theorem twistM4_W : twistM4.W = wM4 := rfl

/-- **The datum's theta is round 4's `twTheta`.** -/
theorem twThetaD_twistM4 (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) :
    twistM4.twThetaD μ τ z s = twTheta μ τ z s := by
  have h4 : ((twistM4.t : ℕ) : ℂ) = 4 := by rw [twistM4_t]; norm_num
  unfold TwistDatum.twThetaD twTheta
  rw [h4, twistM4_W]

/-! ## `ℤ[i]` as pairs -/

/-- Multiplication in `ℤ[i]` on pairs `p + qi`. -/
def gmul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The embedding `ℤ[i] → ℂ`. -/
noncomputable def evI (x : ℤ × ℤ) : ℂ := x.1 + x.2 * I

theorem evI_add (x y : ℤ × ℤ) : evI (x + y) = evI x + evI y := by
  simp only [evI, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem evI_zero : evI 0 = 0 := by simp [evI]

theorem evI_smul (k : ℤ) (x : ℤ × ℤ) : evI (k • x) = k * evI x := by
  simp only [evI, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

theorem evI_gmul (x y : ℤ × ℤ) : evI (gmul x y) = evI x * evI y := by
  simp only [evI, gmul]
  push_cast
  linear_combination (-(x.2 : ℂ) * y.2) * I_sq

/-- `evI` as an additive map. -/
noncomputable def evIHom : ℤ × ℤ →+ ℂ := AddMonoidHom.mk' evI evI_add

theorem evI_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) :
    evI (∑ i ∈ s, f i) = ∑ i ∈ s, evI (f i) :=
  map_sum evIHom f s

/-- `e(k/4)` in `ℤ[i]`. -/
def e4 (k : ℤ) : ℤ × ℤ := (phRe k, chiM4 k)

theorem cexp_quarter_evI (k : ℤ) : cexp (2 * π * I * k / 4) = evI (e4 k) := by
  rw [cexp_quarter]
  rfl

/-- `e(ρν/8)` for even `ν`, `0` for odd `ν` (where `Ŵ` vanishes). -/
def ph8 (ρ ν : ℤ) : ℤ × ℤ := if ν % 2 = 0 then e4 (ρ * (ν / 2)) else 0

/-! ## The finite identity -/

/-- `Ŵ_μ(a, b, d)` in `ℤ[i]`. -/
def whatV (μ a b d : ℤ) : ℤ × ℤ := ∑ r : Fin 4, wM4 μ a b ((r : ℕ) : ℤ) • e4 (((r : ℕ) : ℤ) * d)

theorem whatV_odd (μ a b d : ℤ) (hb : b % 2 = 1) : whatV μ a b d = 0 := by
  unfold whatV wM4
  simp [hb]

theorem e4_mul_emod (r d : ℤ) : e4 (r * d) = e4 (r * (d % 4)) := by
  unfold e4
  rw [phRe_mul_emod, chiM4_mul_emod]

theorem whatV_congr {μ a a' b d d' : ℤ} (ha : a % 4 = a' % 4) (hd : d % 4 = d' % 4) :
    whatV μ a b d = whatV μ a' b d' := by
  unfold whatV
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [wM4_emod μ a, wM4_emod μ a', ha, e4_mul_emod _ d, e4_mul_emod _ d', hd]

/-- **The table**: `4i Ŵ_μ(−d, ρ, a) + Σ_{ν mod 8} ph8(ρ, ν) (Ŵ_0 + (1 − 2μ)Ŵ_1)(a, ν, d)`. -/
def tableF (μ a d : ℤ) (ρ : ZMod (2 * twistM4.t)) : ℤ × ℤ :=
  gmul (0, 4) (whatV μ (-d) ρ.val a) +
    ∑ ν : ZMod (2 * twistM4.t),
      gmul (ph8 ρ.val ν.val) (whatV 0 a ν.val d + (1 - 2 * μ) • whatV 1 a ν.val d)

theorem tableF_congr (μ a d : ℤ) (ρ : ZMod (2 * twistM4.t)) :
    tableF μ a d ρ = tableF μ (a % 4) (d % 4) ρ := by
  unfold tableF
  have h1 : ∀ μ' b, whatV μ' (-d) b a = whatV μ' (-(d % 4)) b (a % 4) :=
    fun _ _ ↦ whatV_congr (by omega) (by omega)
  have h2 : ∀ μ' b, whatV μ' a b d = whatV μ' (a % 4) b (d % 4) :=
    fun _ _ ↦ whatV_congr (by omega) (by omega)
  simp only [h1, h2]

/-- **The finite identity at `D = −4`, in `ℤ[i]`**: a `decide` table over `a, d mod 4`,
`μ ∈ {0, 1}`, `ρ mod 8`. -/
theorem tableF_eq_zero (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (a d : ℤ) (ρ : ZMod (2 * twistM4.t)) :
    tableF μ a d ρ = 0 := by
  rw [tableF_congr]
  obtain ⟨A, hA, hA0, hA4⟩ : ∃ A, a % 4 = A ∧ 0 ≤ A ∧ A < 4 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨D, hD, hD0, hD4⟩ : ∃ D, d % 4 = D ∧ 0 ≤ D ∧ D < 4 := ⟨_, rfl, by omega, by omega⟩
  rw [hA, hD]
  revert ρ
  rcases hμ with rfl | rfl <;> interval_cases A <;> interval_cases D <;> decide

theorem what_eq (μ a b d : ℤ) : twistM4.what μ a b d = evI (whatV μ a b d) := by
  unfold TwistDatum.what whatV
  rw [evI_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [evI_smul, twistM4_W, ← cexp_quarter_evI]
  have h4 : (twistM4.t : ℂ) = 4 := by rw [twistM4_t]; norm_num
  congr 2
  rw [h4]
  push_cast
  ring

/-- The datum's `Ŵ` is round 4's `whatC`. -/
theorem what_eq_whatC (μ a b d : ℤ) : twistM4.what μ a b d = whatC μ a b d := by
  unfold TwistDatum.what whatC
  have h4 : (twistM4.t : ℂ) = 4 := by rw [twistM4_t]; norm_num
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [h4, twistM4_W]

/-- The `ν`-term: `e(ρν/8)` meets `Ŵ_0 + (1 − 2μ)Ŵ_1` only at even `ν`. -/
theorem phase_term (μ a d ρ ν : ℤ) :
    phase4N twistM4.t (2 * ρ * ν) *
        (evI (whatV 0 a ν d) + (1 - 2 * (μ : ℂ)) * evI (whatV 1 a ν d)) =
      evI (ph8 ρ ν) * (evI (whatV 0 a ν d) + (1 - 2 * (μ : ℂ)) * evI (whatV 1 a ν d)) := by
  rcases Int.emod_two_eq_zero_or_one ν with h | h
  · congr 1
    unfold ph8
    simp only [h, ↓reduceIte]
    rw [← cexp_quarter_evI]
    unfold phase4N
    have h4 : (twistM4.t : ℂ) = 4 := by rw [twistM4_t]; norm_num
    obtain ⟨ν', rfl⟩ : ∃ ν', ν = 2 * ν' := ⟨ν / 2, by omega⟩
    rw [h4, show 2 * ν' / 2 = ν' by omega]
    push_cast
    ring_nf
  · rw [whatV_odd 0 a ν d h, whatV_odd 1 a ν d h, evI_zero]
    ring

/-- **The finite identity of the `D = −4` datum.** -/
theorem sIdentity : twistM4.SIdentity := by
  intro μ hμ a d ρ
  have h := congrArg evI (tableF_eq_zero μ hμ a d ρ)
  simp only [tableF, evI_add, evI_gmul, evI_sum, evI_smul, evI_zero] at h
  have hk : twistM4.kap = 2 := by
    unfold TwistDatum.kap
    rw [twistM4_t, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast
    ring
  simp only [what_eq, hk, phase_term]
  have h04 : evI (0, 4) = 4 * I := by simp [evI]
  rw [h04] at h
  push_cast at h
  linear_combination (-I) * h + (4 * evI (whatV μ (-d) ρ.val a)) * I_sq

/-! ## Round 4's `S`-law, recovered -/

/-- **Round 4's `S`-law from the general one**: `TwistDatum.twThetaD_S` at `twistM4` is
`TwistPoisson.twTheta_S`. -/
theorem twTheta_S_of_datum {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) :
    twTheta μ (-1 / τ) z (s / τ) =
      ‖τ‖ * (I * (-I * (τ / 2)) ^ (1 / 2 : ℂ)) *
        (twTheta 0 τ z s + (1 - 2 * (μ : ℂ)) * twTheta 1 τ z s) := by
  simp only [← twThetaD_twistM4]
  exact twistM4.twThetaD_S sIdentity hτ z s μ hμ

/-- Round 4's `T`-law from the general one. -/
theorem twTheta_T_of_datum (τ : ℂ) (z : ℍ) (s : ℂ) (μ : ℤ) :
    twTheta μ (τ + 1) z s = cexp (-(π * I * μ / 2)) * twTheta μ τ z s := by
  simp only [← twThetaD_twistM4]
  exact twistM4.twThetaD_T τ z s μ

/-! ## The Kohnen–Zagier datum at `D = −4` -/

/-- `Σ_{c mod 4} W_μ(0, b, c) = Σ_c χ₋₄(c) = 0`. -/
theorem wM4_zero_sum (μ b : ℤ) : ∑ c : Fin twistM4.t, wM4 μ 0 b ((c : ℕ) : ℤ) = 0 := by
  change ∑ c : Fin 4, wM4 μ 0 b ((c : ℕ) : ℤ) = 0
  simp only [Fin.sum_univ_four, wM4, zero_mul, Int.zero_emod]
  split_ifs <;> simp [chiM4]

/-- **The Kohnen–Zagier datum at `D = −4`**: round 4's weights with their parity
(`wM4_neg`), form invariance (`wM4_formT`, `wM4_formS`) and finite identity. -/
def kdM4 : KDatum where
  toTwistDatum := twistM4
  neg := wM4_neg
  formT μ hμ a b c := wM4_formT μ a b c hμ
  formS μ hμ a b c := wM4_formS μ a b c hμ
  zero_sum := wM4_zero_sum
  sId := sIdentity

/-- The kernel of the `D = −4` datum is round 4's `twKer`. -/
theorem twKerD_kdM4 (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) :
    kdM4.twKerD lam μ τ z = twKer lam μ τ z := by
  unfold KDatum.twKerD twKer
  congr 1

end TauTrack.ShimuraKohnen.MinusFour
