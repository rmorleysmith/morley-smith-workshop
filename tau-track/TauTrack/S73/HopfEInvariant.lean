import TauCeti.AlgebraicTopology.HopfInvariant.AdamsOperation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The attaching map as an extension: ψ-cocycles, the e-invariant, Hopf invariant one

S73 (`docs/S73-PLAN.md` §8.9), round 4, handover item 4. Let `X = S^{2r} ∪_f e^{4r}` be the
mapping cone of `f : S^{4r-1} → S^{2r}`. Its reduced K-group is an extension of Adams-operation
modules (ψ-modules)

  `0 → ℤ(2r) → K̃(X) → ℤ(r) → 0`,  `ψᵏ y = k²ʳ y`,  `ψᵏ x = kʳ x + b_k y`,

where `ℤ(w)` is `ℤ` with `ψᵏ = kʷ` (Adams–Atiyah). The attaching map `f` is recorded by the class
of this extension. TauCeti proves the Adams–Atiyah test
(`TauCeti.eq_one_or_eq_two_or_eq_four_of_adamsOperation`) from `ψ²` and `ψ³`. Here the whole
family `ψᵏ` is used, and the extension class is computed.

* **ψ-cocycles.** `ψᵏψˡ = ψᵏˡ` on `x` says `b(kl) = lʳ b(k) + k²ʳ b(l)` (`IsPsiCocycle`; from
  additive maps, `isPsiCocycle_of_comp`). Changing `x` to `x + c y` adds the coboundary
  `c(k²ʳ − kʳ)` (`cob`).
* **The e-invariant** (`eInv`, `cocycle_eq_eInv`): every cocycle of weight `r ≥ 1` is
  `b(k) = e · (k²ʳ − kʳ)` with one rational `e = b(2)/m(r)`, `m(r) = 2ʳ(2ʳ − 1)`. It is a
  coboundary iff `e ∈ ℤ` (`isCoboundary_iff`). So `e mod ℤ` is the class of the extension:
  Adams' e-invariant, in the unstable two-cell setting.
* **Odd `b(2)` means non-split** (`not_isCoboundary_of_odd`), and `b(2) ≡ h (mod 2)` for the Hopf
  invariant `h` (`ψ² x ≡ x²`). Hopf invariant odd makes the extension non-split.
* **Classification** (`exists_odd_cocycle_iff`): for `r ≥ 1`, a cocycle with `b(2)` odd exists
  iff `r ∈ {1, 2, 4}`. One direction is TauCeti's arithmetic. The other is the generator
  `gen r k = kʳ(kʳ − 1)/m(r)`, integral exactly because `m(r) ∣ kʳ(kʳ − 1)` for all `k` when
  `r ∈ {1, 2, 4}` (`m = 2, 12, 240`).
* **The extension group** (`exists_cocycle_eInv_iff`): for `r ∈ {1, 2, 4}` the e-invariants are
  exactly `(1/m(r))ℤ`, so the ψ-module extensions of `ℤ(r)` by `ℤ(2r)` (split over `ℤ`) form
  `ℤ/m(r)`: `ℤ/2`, `ℤ/12`, `ℤ/240`. For `r = 3` the group is smaller: `1/56` is not attained
  (`not_exists_cocycle_three`).
* **Two-cell ψ-rings** (`TwoCell`, `psi`, `psi_comp`, `psi_mul`): `ℤx ⊕ ℤy` with `x² = hy`,
  `xy = y² = 0`, and `ψᵏ` built from a cocycle: multiplicative, with `ψᵏψˡ = ψᵏˡ`.
  **`adamsAtiyah_hypotheses_iff`**: the hypotheses of TauCeti's Adams–Atiyah test can be met,
  with odd `h`, iff `r ∈ {1, 2, 4}`. The test is sharp. For `r = 1` the witness is `K̃(ℂP²)`:
  `ψᵏ(L) = Lᵏ` gives `b_k = k(k − 1)/2 = C(k, 2)` (`gen_one`).

Classical: Adams (1960, Hopf invariant one by secondary operations), Adams–Atiyah (1966, by
`K`-theory), Adams' e-invariant (*On the groups J(X) IV*, 1966) `[memory]`. The ψ-module
extension group is the unstable analogue of the e-invariant's target. TauCeti supplies the test,
the arithmetic `2ʳ ∣ 3ʳ − 1 ⟺ r ∈ {0, 1, 2, 4}` and the Hopf construction.
-/

namespace TauTrack.S73.HopfEInvariant

/-! ## ψ-cocycles and the e-invariant -/

/-- `b : ℕ → ℤ` is a **ψ-cocycle of weight `r`**: `b(kl) = lʳ b(k) + k²ʳ b(l)` for `k, l ≥ 1`.
This is `ψᵏψˡ = ψᵏˡ` on `x`, read on the `y`-coordinate. -/
def IsPsiCocycle (r : ℕ) (b : ℕ → ℤ) : Prop :=
  ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → b (k * l) = (l : ℤ) ^ r * b k + (k : ℤ) ^ (2 * r) * b l

/-- The coboundary `k ↦ c(k²ʳ − kʳ)`: the change of basis `x ↦ x + c y`. -/
def cob (r : ℕ) (c : ℤ) (k : ℕ) : ℤ := c * ((k : ℤ) ^ (2 * r) - (k : ℤ) ^ r)

theorem isPsiCocycle_cob (r : ℕ) (c : ℤ) : IsPsiCocycle r (cob r c) := by
  intro k l _ _
  simp only [cob]
  push_cast
  ring

variable {r : ℕ} {b b' : ℕ → ℤ}

theorem IsPsiCocycle.add (hb : IsPsiCocycle r b) (hb' : IsPsiCocycle r b') :
    IsPsiCocycle r (b + b') := by
  intro k l hk hl
  simp only [Pi.add_apply, hb k l hk hl, hb' k l hk hl]
  ring

theorem IsPsiCocycle.zsmul (hb : IsPsiCocycle r b) (n : ℤ) : IsPsiCocycle r (n • b) := by
  intro k l hk hl
  simp only [Pi.smul_apply, smul_eq_mul, hb k l hk hl]
  ring

theorem IsPsiCocycle.map_one (hb : IsPsiCocycle r b) : b 1 = 0 := by
  have h := hb 1 1 le_rfl le_rfl
  simp only [mul_one, Nat.cast_one, one_pow, one_mul] at h
  linarith

/-- Both orders of `kl`: `(k²ʳ − kʳ) b(l) = (l²ʳ − lʳ) b(k)`. -/
theorem IsPsiCocycle.symm_rel (hb : IsPsiCocycle r b) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ((k : ℤ) ^ (2 * r) - (k : ℤ) ^ r) * b l = ((l : ℤ) ^ (2 * r) - (l : ℤ) ^ r) * b k := by
  have h1 := hb k l hk hl
  have h2 := hb l k hl hk
  rw [mul_comm l k] at h2
  linear_combination h2 - h1

/-- The relation used by TauCeti's arithmetic: `3ʳ(3ʳ − 1) b(2) = 2ʳ(2ʳ − 1) b(3)`. -/
theorem IsPsiCocycle.key (hb : IsPsiCocycle r b) :
    (3 : ℤ) ^ r * (3 ^ r - 1) * b 2 = 2 ^ r * (2 ^ r - 1) * b 3 := by
  have h := hb.symm_rel (k := 2) (l := 3) (by norm_num) (by norm_num)
  push_cast at h
  linear_combination -h

/-- `m(r) = 2ʳ(2ʳ − 1) = 4ʳ − 2ʳ`, the coboundary coefficient at `k = 2`. -/
def m (r : ℕ) : ℤ := 2 ^ r * (2 ^ r - 1)

theorem m_pos (hr : 0 < r) : 0 < m r := by
  have h2 : (2 : ℤ) ≤ 2 ^ r := le_self_pow₀ (by norm_num) hr.ne'
  exact mul_pos (by positivity) (by linarith)

/-- **The e-invariant** of a cocycle: `e = b(2)/m(r)`. -/
noncomputable def eInv (r : ℕ) (b : ℕ → ℤ) : ℚ := b 2 / (m r : ℚ)

/-- **Every cocycle is `e · (k²ʳ − kʳ)`**, with one rational `e`. -/
theorem cocycle_eq_eInv (hr : 0 < r) (hb : IsPsiCocycle r b) {k : ℕ} (hk : 1 ≤ k) :
    (b k : ℚ) = eInv r b * ((k : ℚ) ^ (2 * r) - (k : ℚ) ^ r) := by
  have h := hb.symm_rel (k := 2) (l := k) (by norm_num) hk
  have hq : ((m r : ℤ) : ℚ) * b k = ((k : ℚ) ^ (2 * r) - (k : ℚ) ^ r) * b 2 := by
    have := congrArg (Int.cast : ℤ → ℚ) h
    push_cast [m] at this ⊢
    linear_combination this
  have hm : ((m r : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (m_pos hr).ne'
  rw [eInv, div_mul_eq_mul_div, eq_div_iff hm]
  linear_combination hq

/-- **A cocycle is a coboundary iff its e-invariant is an integer.** -/
theorem isCoboundary_iff (hr : 0 < r) (hb : IsPsiCocycle r b) :
    (∃ c : ℤ, ∀ k, 1 ≤ k → b k = cob r c k) ↔ ∃ c : ℤ, eInv r b = c := by
  have hm : ((m r : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (m_pos hr).ne'
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [eInv, hc 2 (by norm_num), div_eq_iff hm, cob, m]
    push_cast
    ring
  · rintro ⟨c, hc⟩
    refine ⟨c, fun k hk => ?_⟩
    have := cocycle_eq_eInv hr hb hk
    rw [hc] at this
    rw [cob]
    exact_mod_cast this

/-- Adding a coboundary moves the e-invariant by an integer. -/
theorem eInv_add_cob (hr : 0 < r) (c : ℤ) : eInv r (b + cob r c) = eInv r b + c := by
  have hm : ((m r : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (m_pos hr).ne'
  rw [eInv, eInv, Pi.add_apply, Int.cast_add, add_div, cob]
  congr 1
  rw [div_eq_iff hm, m]
  push_cast
  ring

/-- **Odd `b(2)` means non-split.** -/
theorem not_isCoboundary_of_odd (hr : 0 < r) (hodd : Odd (b 2)) :
    ¬ ∃ c : ℤ, ∀ k, 1 ≤ k → b k = cob r c k := by
  rintro ⟨c, hc⟩
  have h2 := hc 2 (by norm_num)
  rw [cob] at h2
  push_cast at h2
  have he : Even ((2 : ℤ) ^ (2 * r) - 2 ^ r) :=
    (even_two.pow_of_ne_zero (by omega)).sub (even_two.pow_of_ne_zero hr.ne')
  exact (Int.not_even_iff_odd.2 hodd) (h2 ▸ he.mul_left c)

/-! ## Classification: odd cocycles exist exactly in weights 1, 2, 4 -/

/-- The generator `k ↦ kʳ(kʳ − 1)/m(r)`. -/
def gen (r : ℕ) (k : ℕ) : ℤ := (k : ℤ) ^ r * ((k : ℤ) ^ r - 1) / m r

theorem dvd_of_zmod {n : ℕ} [NeZero n] {a : ℤ} (h : (a : ZMod n) = 0) : (n : ℤ) ∣ a :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a n).1 h

/-- **`m(r) ∣ kʳ(kʳ − 1)` for every `k`, when `r ∈ {1, 2, 4}`** (`m = 2, 12, 240`). -/
theorem m_dvd (h : r = 1 ∨ r = 2 ∨ r = 4) (k : ℕ) : m r ∣ (k : ℤ) ^ r * ((k : ℤ) ^ r - 1) := by
  rcases h with rfl | rfl | rfl
  · rw [show m 1 = ((2 : ℕ) : ℤ) by norm_num [m]]
    apply dvd_of_zmod
    push_cast
    generalize (k : ZMod 2) = x
    revert x
    decide +kernel
  · rw [show m 2 = ((12 : ℕ) : ℤ) by norm_num [m]]
    apply dvd_of_zmod
    push_cast
    generalize (k : ZMod 12) = x
    revert x
    decide +kernel
  · rw [show m 4 = ((240 : ℕ) : ℤ) by norm_num [m]]
    apply dvd_of_zmod
    push_cast
    generalize (k : ZMod 240) = x
    revert x
    decide +kernel

theorem mul_gen (h : r = 1 ∨ r = 2 ∨ r = 4) (k : ℕ) :
    m r * gen r k = (k : ℤ) ^ r * ((k : ℤ) ^ r - 1) :=
  Int.mul_ediv_cancel' (m_dvd h k)

theorem pos_of_mem (h : r = 1 ∨ r = 2 ∨ r = 4) : 0 < r := by omega

/-- **The generator is a ψ-cocycle** in weights `1, 2, 4`. -/
theorem isPsiCocycle_gen (h : r = 1 ∨ r = 2 ∨ r = 4) : IsPsiCocycle r (gen r) := by
  intro k l _ _
  apply mul_left_cancel₀ (m_pos (pos_of_mem h)).ne'
  have hk := mul_gen h k
  have hl := mul_gen h l
  have hkl := mul_gen h (k * l)
  push_cast at hkl
  linear_combination hkl - (l : ℤ) ^ r * hk - (k : ℤ) ^ (2 * r) * hl

/-- **Weight 1 is `ℂP²`**: `gen 1 k = C(k, 2)`, the coefficient of `y = x²` in
`ψᵏ x = (1 + x)ᵏ − 1 = k x + C(k, 2) x²` for `x = L − 1` in `K(ℂP²) = ℤ[x]/(x³)`. -/
theorem gen_one (k : ℕ) : gen 1 k = (k.choose 2 : ℤ) := by
  have h := mul_gen (r := 1) (Or.inl rfl) k
  rw [show m 1 = 2 by norm_num [m]] at h
  have hc : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  have hc' : (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have := congrArg (Nat.cast : ℕ → ℤ) hc
      push_cast [Nat.cast_sub hk] at this
      linear_combination this
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
  rw [h, hc']
  ring

theorem gen_two (h : r = 1 ∨ r = 2 ∨ r = 4) : gen r 2 = 1 := by
  rw [gen]
  push_cast
  exact Int.ediv_self (m_pos (pos_of_mem h)).ne'

/-- **Odd cocycles exist exactly in weights `1, 2, 4`.** -/
theorem exists_odd_cocycle_iff (hr : 0 < r) :
    (∃ b, IsPsiCocycle r b ∧ Odd (b 2)) ↔ r = 1 ∨ r = 2 ∨ r = 4 := by
  constructor
  · rintro ⟨b, hb, hodd⟩
    exact TauCeti.eq_one_or_eq_two_or_eq_four_of_odd_mul_eq hr hodd hb.key
  · intro h
    exact ⟨gen r, isPsiCocycle_gen h, by rw [gen_two h]; exact odd_one⟩

/-- The e-invariant of a cocycle always lies in `(1/m(r))ℤ`. -/
theorem eInv_mem (b : ℕ → ℤ) : ∃ n : ℤ, eInv r b = n / m r := ⟨b 2, rfl⟩

/-- **The extension group in weights `1, 2, 4` is `ℤ/m(r)`**: the e-invariants are exactly
`(1/m(r))ℤ`, and the integers are the coboundaries (`isCoboundary_iff`). -/
theorem exists_cocycle_eInv_iff (h : r = 1 ∨ r = 2 ∨ r = 4) (e : ℚ) :
    (∃ b, IsPsiCocycle r b ∧ eInv r b = e) ↔ ∃ n : ℤ, e = n / m r := by
  constructor
  · rintro ⟨b, -, rfl⟩
    exact eInv_mem b
  · rintro ⟨n, rfl⟩
    refine ⟨n • gen r, (isPsiCocycle_gen h).zsmul n, ?_⟩
    rw [eInv, Pi.smul_apply, smul_eq_mul, gen_two h, mul_one]

theorem eInv_gen (h : r = 1 ∨ r = 2 ∨ r = 4) : eInv r (gen r) = 1 / m r := by
  rw [eInv, gen_two h, Int.cast_one]

/-- **In weight 3 the group is smaller**: `1/m(3) = 1/56` is not an e-invariant
(`702/56 ∉ ℤ` at `k = 3`). -/
theorem not_exists_cocycle_three : ¬ ∃ b, IsPsiCocycle 3 b ∧ eInv 3 b = 1 / 56 := by
  rintro ⟨b, hb, he⟩
  have h3 := cocycle_eq_eInv (by norm_num) hb (k := 3) (by norm_num)
  rw [he] at h3
  norm_num at h3
  have h' : ((28 * b 3 : ℤ) : ℚ) = 351 := by push_cast; rw [h3]; norm_num
  have h'' : 28 * b 3 = 351 := by exact_mod_cast h'
  omega

/-! ## Two-cell ψ-rings: `K̃(S^{2r} ∪_f e^{4r})` -/

/-- The ring `ℤx ⊕ ℤy` with `x² = h y`, `xy = y² = 0`: the reduced K-group of a two-cell complex
with Hopf invariant `h` (Adams–Atiyah). -/
def TwoCell (_h : ℤ) : Type := ℤ × ℤ

namespace TwoCell

variable {h : ℤ}

instance : AddCommGroup (TwoCell h) := inferInstanceAs (AddCommGroup (ℤ × ℤ))

/-- `a x + c y`. -/
def mk (a c : ℤ) : TwoCell h := (a, c)

/-- The `x`-coordinate. -/
def xc (u : TwoCell h) : ℤ := Prod.fst (α := ℤ) (β := ℤ) u

/-- The `y`-coordinate. -/
def yc (u : TwoCell h) : ℤ := Prod.snd (α := ℤ) (β := ℤ) u

@[ext]
theorem ext {u v : TwoCell h} (h1 : xc u = xc v) (h2 : yc u = yc v) : u = v := Prod.ext h1 h2

@[simp] theorem xc_mk (a c : ℤ) : xc (mk a c : TwoCell h) = a := rfl
@[simp] theorem yc_mk (a c : ℤ) : yc (mk a c : TwoCell h) = c := rfl
@[simp] theorem xc_zero : xc (0 : TwoCell h) = 0 := rfl
@[simp] theorem yc_zero : yc (0 : TwoCell h) = 0 := rfl
@[simp] theorem xc_add (u v : TwoCell h) : xc (u + v) = xc u + xc v := rfl
@[simp] theorem yc_add (u v : TwoCell h) : yc (u + v) = yc u + yc v := rfl
@[simp] theorem xc_sub (u v : TwoCell h) : xc (u - v) = xc u - xc v := rfl
@[simp] theorem yc_sub (u v : TwoCell h) : yc (u - v) = yc u - yc v := rfl

/-- The `x`-coordinate as an additive map. -/
def xcHom : TwoCell h →+ ℤ where
  toFun := xc
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `y`-coordinate as an additive map. -/
def ycHom : TwoCell h →+ ℤ where
  toFun := yc
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem xc_zsmul (n : ℤ) (u : TwoCell h) : xc (n • u) = n * xc u :=
  (map_zsmul (xcHom (h := h)) n u).trans (smul_eq_mul n (xc u))

@[simp]
theorem yc_zsmul (n : ℤ) (u : TwoCell h) : yc (n • u) = n * yc u :=
  (map_zsmul (ycHom (h := h)) n u).trans (smul_eq_mul n (yc u))

/-- The product: `x² = h y`, `xy = y² = 0`. -/
instance : Mul (TwoCell h) := ⟨fun u v => mk 0 (h * xc u * xc v)⟩

@[simp] theorem xc_mul (u v : TwoCell h) : xc (u * v) = 0 := rfl
@[simp] theorem yc_mul (u v : TwoCell h) : yc (u * v) = h * xc u * xc v := rfl

/-- Coordinates. -/
def equivFun : TwoCell h ≃+ (Fin 2 → ℤ) where
  toFun u := ![xc u, yc u]
  invFun v := mk (v 0) (v 1)
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' u v := by
    ext i
    fin_cases i <;> rfl

/-- The basis `x, y`. -/
noncomputable def basis : Module.Basis (Fin 2) ℤ (TwoCell h) :=
  Module.Basis.ofEquivFun equivFun.toIntLinearEquiv

theorem basis_apply (i : Fin 2) :
    (basis : Module.Basis (Fin 2) ℤ (TwoCell h)) i =
      mk ((Pi.single i 1 : Fin 2 → ℤ) 0) ((Pi.single i 1 : Fin 2 → ℤ) 1) := by
  rw [basis, Module.Basis.coe_ofEquivFun]
  rfl

theorem basis_zero : (basis : Module.Basis (Fin 2) ℤ (TwoCell h)) 0 = mk 1 0 := by
  rw [basis_apply]
  simp

theorem basis_one : (basis : Module.Basis (Fin 2) ℤ (TwoCell h)) 1 = mk 0 1 := by
  rw [basis_apply]
  simp

/-- The Adams operation of weight `r` with off-diagonal entry `β`:
`x ↦ kʳx + βy`, `y ↦ k²ʳy`. -/
def psi (r : ℕ) (k β : ℤ) : TwoCell h →+ TwoCell h where
  toFun u := mk (k ^ r * xc u) (β * xc u + k ^ (2 * r) * yc u)
  map_zero' := by ext <;> simp
  map_add' u v := by ext <;> simp <;> ring

@[simp] theorem xc_psi (r : ℕ) (k β : ℤ) (u : TwoCell h) : xc (psi r k β u) = k ^ r * xc u := rfl
@[simp] theorem yc_psi (r : ℕ) (k β : ℤ) (u : TwoCell h) :
    yc (psi r k β u) = β * xc u + k ^ (2 * r) * yc u := rfl

/-- **`ψᵏ` is multiplicative.** -/
theorem psi_mul (r : ℕ) (k β : ℤ) (u v : TwoCell h) :
    psi r k β (u * v) = psi r k β u * psi r k β v := by
  ext
  · simp
  · simp only [yc_psi, yc_mul, xc_psi, xc_mul]
    ring

/-- **`ψᵏψˡ = ψᵏˡ` for the operations of a cocycle.** -/
theorem psi_comp (hb : IsPsiCocycle r b) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (psi r k (b k)).comp (psi r l (b l)) = (psi r (k * l : ℕ) (b (k * l)) : TwoCell h →+ _) := by
  ext u
  · simp only [AddMonoidHom.comp_apply, xc_psi]
    push_cast
    ring
  · simp only [AddMonoidHom.comp_apply, yc_psi, xc_psi, hb k l hk hl]
    push_cast
    ring

/-- **Conversely**, commuting operations of this shape give a cocycle. -/
theorem isPsiCocycle_of_comp {β : ℕ → ℤ}
    (hcomp : ∀ k l : ℕ, 1 ≤ k → 1 ≤ l →
      (psi r k (β k)).comp (psi r l (β l)) = (psi r (k * l : ℕ) (β (k * l)) : TwoCell h →+ _)) :
    IsPsiCocycle r β := by
  intro k l hk hl
  have := congrArg (fun φ : TwoCell h →+ TwoCell h => yc (φ (mk 1 0))) (hcomp k l hk hl)
  simp only [AddMonoidHom.comp_apply, yc_psi, xc_psi, xc_mk, yc_mk] at this
  push_cast at this
  linear_combination -this

end TwoCell

open TwoCell

/-- **The Adams–Atiyah test is sharp.** For `r ≥ 1`, the hypotheses of TauCeti's
`eq_one_or_eq_two_or_eq_four_of_adamsOperation` can be met on a two-cell ψ-ring with odd Hopf
invariant `h` iff `r ∈ {1, 2, 4}`. The witnesses are `h = 1` and the operations of `gen r`. -/
theorem adamsAtiyah_hypotheses_iff (hr : 0 < r) :
    (∃ (h b₂ b₃ : ℤ) (ψ₂ ψ₃ : TwoCell h →+ TwoCell h), Odd h ∧
      basis (h := h) 0 * basis (h := h) 0 = h • basis (h := h) 1 ∧
      ψ₂ (basis (h := h) 0) = (2 : ℤ) ^ r • basis (h := h) 0 + b₂ • basis (h := h) 1 ∧
      ψ₂ (basis (h := h) 1) = (2 : ℤ) ^ (2 * r) • basis (h := h) 1 ∧
      ψ₃ (basis (h := h) 0) = (3 : ℤ) ^ r • basis (h := h) 0 + b₃ • basis (h := h) 1 ∧
      ψ₃ (basis (h := h) 1) = (3 : ℤ) ^ (2 * r) • basis (h := h) 1 ∧
      ψ₂ (ψ₃ (basis (h := h) 0)) = ψ₃ (ψ₂ (basis (h := h) 0)) ∧
      ∃ a, ψ₂ (basis (h := h) 0) - basis (h := h) 0 * basis (h := h) 0 = (2 : ℤ) • a) ↔
      r = 1 ∨ r = 2 ∨ r = 4 := by
  constructor
  · rintro ⟨h, b₂, b₃, ψ₂, ψ₃, hh, hsq, h₂x, h₂y, h₃x, h₃y, hcomm, hcong⟩
    exact TauCeti.eq_one_or_eq_two_or_eq_four_of_adamsOperation basis hh hsq h₂x h₂y h₃x h₃y
      hcomm hcong
  · intro hm
    have hg := isPsiCocycle_gen hm
    have h23 := psi_comp (h := 1) hg (k := 2) (l := 3) (by norm_num) (by norm_num)
    have h32 := psi_comp (h := 1) hg (k := 3) (l := 2) (by norm_num) (by norm_num)
    refine ⟨1, gen r 2, gen r 3, psi r (2 : ℕ) (gen r 2), psi r (3 : ℕ) (gen r 3), odd_one,
      ?_, ?_, ?_, ?_, ?_, ?_, ⟨mk (2 ^ (r - 1)) 0, ?_⟩⟩
    · rw [basis_zero, basis_one]
      ext <;> simp
    · rw [basis_zero, basis_one]
      ext <;> simp
    · rw [basis_one]
      ext <;> simp
    · rw [basis_zero, basis_one]
      ext <;> simp
    · rw [basis_one]
      ext <;> simp
    · have := congrArg (fun φ : TwoCell 1 →+ TwoCell 1 => φ (basis 0)) (h23.trans h32.symm)
      simpa only [AddMonoidHom.comp_apply, Nat.reduceMul] using this
    · rw [basis_zero]
      ext
      · simp only [xc_sub, xc_psi, xc_mk, xc_mul, xc_zsmul]
        rw [← pow_succ', Nat.sub_add_cancel hr]
        push_cast
        ring
      · simp [gen_two hm]

end TauTrack.S73.HopfEInvariant
