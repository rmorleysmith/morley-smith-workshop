/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankThree.K3Grid
import TauTrack.RankTwoTwist.GridCert

/-!
# A two-sided certificate for `Σ aₘ K₃(m x) > 0`

`RankTwoTwist/GridCert.lean` one power of `log` higher, on the same grid
`gⱼ = 2^{⌊j/D⌋} (D + j mod D)/D`, `0 ≤ j ≤ G = J D`, with `e^{−x gⱼ} = wᵉ`, `w = e^{−x/D}`.

* `checkPoint3`: at the grid point `j`, the fixed-point enclosures of `H_s(z)` (`s = 1, 2, 3, 4`,
  for the positive and the negative parts of the coefficients) contain the boxes `B` of the
  certificate (`box3_sound`).
* `checkFinal3`: the chords through the lower ends of the `log` enclosures, the tangents at the
  right ends of the pieces, the boxes and the tail `m > M` (`K3.tailK3_ge`) give a rational lower
  bound `certLB3 − tail > 0`.
* `seriesK3_pos_of_grid`: **`Σ aₘ K₃(m x) > 0` from a certificate**.

Each `checkPoint3` and `checkFinal3` is a computation on natural numbers and rationals, verified by
the kernel.
-/

open Real Finset
open TauTrack.RankTwoTwist.Grid (gexp gR gQ cast_gQ gR_zero gR_pos log_gR exp_neg_mul_gR lamLo lamHi
  betaLo vq cast_vq val_mul_two_pow H pos neg line_le_log line_nonneg log_le_tangent)

namespace TauTrack.RankThree.Grid3

open TauTrack.RankTwoTwist.Grid

/-! ### Boxes -/

/-- Enclosures of `H₁, H₂, H₃, H₄` of the positive (`p`) and negative (`n`) parts at one grid point,
lower (`l`) and upper (`h`) ends, in fixed point. -/
structure Box3 where
  p1l : ℕ
  p2l : ℕ
  p3l : ℕ
  p4l : ℕ
  p1h : ℕ
  p2h : ℕ
  p3h : ℕ
  p4h : ℕ
  n1l : ℕ
  n2l : ℕ
  n3l : ℕ
  n4l : ℕ
  n1h : ℕ
  n2h : ℕ
  n3h : ℕ
  n4h : ℕ
  deriving Inhabited

/-- The lower end for `(part, s)`. -/
def Box3.lo (B : Box3) : Bool → ℕ → ℕ
  | true, 1 => B.p1l
  | true, 2 => B.p2l
  | true, 3 => B.p3l
  | true, _ => B.p4l
  | false, 1 => B.n1l
  | false, 2 => B.n2l
  | false, 3 => B.n3l
  | false, _ => B.n4l

/-- The upper end for `(part, s)`. -/
def Box3.hi (B : Box3) : Bool → ℕ → ℕ
  | true, 1 => B.p1h
  | true, 2 => B.p2h
  | true, 3 => B.p3h
  | true, _ => B.p4h
  | false, 1 => B.n1h
  | false, 2 => B.n2h
  | false, 3 => B.n3h
  | false, _ => B.n4h

/-- The check of one enclosure. -/
def checkPS3 (P : ℕ) (zl zh R : ℕ) (vs : List ℤ) (n : ℕ) (B : Box3) (b : Bool) (s : ℕ) : Bool :=
  decide (B.lo b s ≤ hornerDn P s b zl vs 1 n) && decide (hornerUp P s b zh vs 1 n + R ≤ B.hi b s)

/-- **The check at the grid point `j`.** `wl, wh` enclose `e^{−x/D}`, `A` bounds the coefficients,
`inv ≥ 1/(1 − z)`, `n` is the number of exact terms, `vs` the coefficients `a₁, a₂, …`; the
geometric remainder is added only when `n < M`. -/
def checkPoint3 (P D M : ℕ) (wl wh A inv : ℕ) (vs : List ℤ) (n : ℕ) (B : Box3) (j : ℕ) : Bool :=
  let zl := powDn P wl 64 (gexp D j)
  let zh := powUp P wh 64 (gexp D j)
  let R := if n = M then 0 else mulUp P (mulUp P (A * 2 ^ P) (powUp P zh 64 (n + 1))) inv
  decide (n ≤ M) && decide (zh < 2 ^ P) && decide (2 ^ (2 * P) ≤ (2 ^ P - zh) * inv) &&
    checkPS3 P zl zh R vs n B true 1 && checkPS3 P zl zh R vs n B true 2 &&
    checkPS3 P zl zh R vs n B true 3 && checkPS3 P zl zh R vs n B true 4 &&
    checkPS3 P zl zh R vs n B false 1 && checkPS3 P zl zh R vs n B false 2 &&
    checkPS3 P zl zh R vs n B false 3 && checkPS3 P zl zh R vs n B false 4

/-- **The boxes of a checked grid point contain `H_s`.** -/
theorem box3_sound {P D M wl wh A inv : ℕ} {vs : List ℤ} {n : ℕ} {B : Box3} {j : ℕ}
    {x : ℝ} (hwl : val P wl ≤ exp (-x / D)) (hwh : exp (-x / D) ≤ val P wh) (hwh1 : wh ≤ 2 ^ P)
    (c : ℕ → ℝ) (hlen : M ≤ vs.length) (hvs : ∀ i < M, ((vs.getD i 0 : ℤ) : ℝ) = c (1 + i))
    (hA : ∀ m ∈ Icc 1 M, |c m| ≤ A) (h : checkPoint3 P D M wl wh A inv vs n B j = true)
    (b : Bool) (s : ℕ) (hs : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) :
    val P (B.lo b s) ≤ H M s (fun m ↦ rpart b (c m)) (exp (-x * gR D j)) ∧
      H M s (fun m ↦ rpart b (c m)) (exp (-x * gR D j)) ≤ val P (B.hi b s) := by
  simp only [checkPoint3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnM, hzh⟩, hinv⟩, h11⟩, h12⟩, h13⟩, h14⟩, h21⟩, h22⟩, h23⟩, h24⟩ := h
  set zl := powDn P wl 64 (gexp D j)
  set zh := powUp P wh 64 (gexp D j)
  set z := exp (-x * gR D j) with hzdef
  have hz0 : 0 ≤ z := (exp_pos _).le
  have hw0 : 0 ≤ exp (-x / D) := (exp_pos _).le
  have hwh1' : val P wh ≤ 1 := by
    rw [← val_two_pow P]
    exact val_le_val hwh1
  have hzl : val P zl ≤ z := by
    rw [hzdef, exp_neg_mul_gR]
    exact (val_powDn_le P wl 64 _).trans (pow_le_pow_left₀ (val_nonneg _ _) hwl _)
  have hzh' : z ≤ val P zh := by
    rw [hzdef, exp_neg_mul_gR]
    exact (pow_le_pow_left₀ hw0 hwh _).trans (le_val_powUp P wh hwh1' 64 _)
  have hzh1 : val P zh < 1 := by
    rw [← val_two_pow P]
    unfold TauTrack.RankTwoTwist.Grid.val
    gcongr
  have hz1 : z < 1 := hzh'.trans_lt hzh1
  have hvs' : ∀ i < n, ((vs.getD i 0 : ℤ) : ℝ) = c (1 + i) := fun i hi ↦ hvs i (by omega)
  have hn : n ≤ vs.length := hnM.trans hlen
  set f : ℕ → ℝ := fun m ↦ rpart b (c m) / (m : ℝ) ^ s with hf
  have hH : H M s (fun m ↦ rpart b (c m)) z = ∑ m ∈ Icc 1 M, f m * z ^ m := rfl
  have hfirst : ∑ m ∈ Icc 1 n, f m * z ^ m =
      ∑ i ∈ range n, rpart b (c (1 + i)) / ((1 + i : ℕ) : ℝ) ^ s * z ^ (i + 1) :=
    sum_Icc_eq_sum_range f z n
  have hfnn : ∀ m, 0 ≤ f m := fun m ↦ by
    have := rpart_nonneg b (c m)
    simp only [hf]
    positivity
  have hpick : checkPS3 P zl zh (if n = M then 0 else
      mulUp P (mulUp P (A * 2 ^ P) (powUp P zh 64 (n + 1))) inv) vs n B b s = true := by
    rcases hs with rfl | rfl | rfl | rfl <;> cases b <;> assumption
  simp only [checkPS3, Bool.and_eq_true, decide_eq_true_eq] at hpick
  obtain ⟨hlo, hhi⟩ := hpick
  constructor
  · -- from below: the first `n` terms
    refine (val_le_val hlo).trans ((val_hornerDn_le P s b hzl c vs 1 n hn hvs').trans ?_)
    rw [← hfirst, hH]
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hnM) fun m _ _ ↦
      mul_nonneg (hfnn m) (pow_nonneg hz0 _)
  · -- from above: the first `n` terms and the geometric rest
    refine le_trans ?_ (val_le_val hhi)
    rw [val_add, hH]
    have hup : ∑ m ∈ Icc 1 n, f m * z ^ m ≤ val P (hornerUp P s b zh vs 1 n) := by
      rw [hfirst]
      exact le_val_hornerUp P s b hz0 hzh' c vs 1 n le_rfl hn hvs'
    by_cases hnm : n = M
    · have hR : (if n = M then 0 else
          mulUp P (mulUp P (A * 2 ^ P) (powUp P zh 64 (n + 1))) inv) = 0 := by simp [hnm]
      rw [hR, ← hnm]
      simp only [TauTrack.RankTwoTwist.Grid.val, Nat.cast_zero, zero_div, add_zero]
      exact hup
    have hR : (if n = M then 0 else mulUp P (mulUp P (A * 2 ^ P) (powUp P zh 64 (n + 1))) inv) =
        mulUp P (mulUp P (A * 2 ^ P) (powUp P zh 64 (n + 1))) inv := by simp [hnm]
    rw [hR]
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    refine (sum_Icc_le_add_geom f hz0 hz1 hA0 hnM fun m hm ↦ ⟨hfnn m, ?_⟩).trans
      (add_le_add hup ?_)
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
      calc f m ≤ rpart b (c m) := div_le_self (rpart_nonneg _ _) (one_le_pow₀ hm1)
        _ ≤ |c m| := rpart_le_abs _ _
        _ ≤ A := hA m hm
    · -- the rest
      have hzp : z ^ (n + 1) ≤ val P (powUp P zh 64 (n + 1)) :=
        (pow_le_pow_left₀ hz0 hzh' _).trans (le_val_powUp P zh hzh1.le 64 _)
      have hinv' : 1 / (1 - z) ≤ val P inv := by
        have hinvR : (1 : ℝ) ≤ (1 - val P zh) * val P inv := by
          have h2 : ((2 ^ (2 * P) : ℕ) : ℝ) ≤ (((2 ^ P - zh) * inv : ℕ) : ℝ) := by
            exact_mod_cast hinv
          have hsub : (((2 ^ P - zh : ℕ)) : ℝ) = 2 ^ P - zh := by
            rw [Nat.cast_sub hzh.le]
            push_cast
            ring
          rw [Nat.cast_mul, hsub] at h2
          unfold TauTrack.RankTwoTwist.Grid.val
          have hP : (0 : ℝ) < 2 ^ P := by positivity
          rw [show (1 - (zh : ℝ) / 2 ^ P) * ((inv : ℝ) / 2 ^ P) =
            (2 ^ P - zh) * inv / (2 ^ P * 2 ^ P) by field_simp, le_div_iff₀ (by positivity)]
          push_cast at h2
          rw [← pow_add, ← two_mul]
          linarith
        rw [div_le_iff₀ (by linarith)]
        calc (1 : ℝ) ≤ (1 - val P zh) * val P inv := hinvR
          _ ≤ (1 - z) * val P inv := mul_le_mul_of_nonneg_right (by linarith) (val_nonneg _ _)
          _ = val P inv * (1 - z) := mul_comm _ _
      calc (A : ℝ) * (z ^ (n + 1) / (1 - z)) = A * z ^ (n + 1) * (1 / (1 - z)) := by ring
        _ ≤ A * val P (powUp P zh 64 (n + 1)) * val P inv :=
            mul_le_mul (mul_le_mul_of_nonneg_left hzp hA0) hinv' (by
              have : 0 < 1 - z := by linarith
              positivity) (mul_nonneg hA0 (val_nonneg _ _))
        _ = val P (A * 2 ^ P) * val P (powUp P zh 64 (n + 1)) * val P inv := by
            rw [val_mul_two_pow]
        _ ≤ val P (mulUp P (A * 2 ^ P) (powUp P zh 64 (n + 1))) * val P inv :=
            mul_le_mul_of_nonneg_right (le_val_mulUp _ _ _) (val_nonneg _ _)
        _ ≤ _ := le_val_mulUp _ _ _

/-! ### The final check -/

/-- `T₃` in `ℚ`. -/
def Tq3 (ℓ β u h₁ h₂ h₃ h₄ : ℚ) : ℚ :=
  ℓ ^ 3 * u * h₁ + 3 * β * ℓ ^ 2 * u ^ 2 * h₂ + 6 * β ^ 2 * ℓ * u ^ 3 * h₃ + 6 * β ^ 3 * u ^ 4 * h₄

theorem cast_Tq3 (ℓ β u h₁ h₂ h₃ h₄ : ℚ) :
    ((Tq3 ℓ β u h₁ h₂ h₃ h₄ : ℚ) : ℝ) = T3 ℓ β u h₁ h₂ h₃ h₄ := by
  simp [Tq3, T3]

/-- **`T₃` is monotone** in `u` and the `Hₛ` when `ℓ, β ≥ 0`. -/
theorem T3_mono {ℓ β u u' h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄' : ℝ} (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hu : 0 ≤ u) (huu : u ≤ u') (h1 : 0 ≤ h₁) (h2 : 0 ≤ h₂) (h3 : 0 ≤ h₃) (h4 : 0 ≤ h₄)
    (h1' : h₁ ≤ h₁') (h2' : h₂ ≤ h₂') (h3' : h₃ ≤ h₃') (h4' : h₄ ≤ h₄') :
    T3 ℓ β u h₁ h₂ h₃ h₄ ≤ T3 ℓ β u' h₁' h₂' h₃' h₄' := by
  have hu' : 0 ≤ u' := hu.trans huu
  unfold T3
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact mul_le_mul (mul_le_mul_of_nonneg_left huu (by positivity)) h1' h1 (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huu 2) (by positivity)) h2'
      h2 (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huu 3) (by positivity)) h3'
      h3 (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huu 4) (by positivity)) h4'
      h4 (by positivity)

/-- `T₃` at the lower ends of the box `B`, part `b`. -/
def TqLo (P : ℕ) (ℓ β u : ℚ) (B : Box3) (b : Bool) : ℚ :=
  Tq3 ℓ β u (vq P (B.lo b 1)) (vq P (B.lo b 2)) (vq P (B.lo b 3)) (vq P (B.lo b 4))

/-- `T₃` at the upper ends of the box `B`, part `b`. -/
def TqHi (P : ℕ) (ℓ β u : ℚ) (B : Box3) (b : Bool) : ℚ :=
  Tq3 ℓ β u (vq P (B.hi b 1)) (vq P (B.hi b 2)) (vq P (B.hi b 3)) (vq P (B.hi b 4))

theorem TqLo_le {P : ℕ} {ℓ β u : ℚ} {B : Box3} {b : Bool} {ℓr βr ur : ℝ} {h : ℕ → ℝ}
    (hℓ : (ℓ : ℝ) = ℓr) (hβ : (β : ℝ) = βr) (hℓ0 : 0 ≤ ℓr) (hβ0 : 0 ≤ βr) (hu0 : 0 ≤ (u : ℝ))
    (hu : (u : ℝ) ≤ ur)
    (hB : ∀ s, (s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) → val P (B.lo b s) ≤ h s ∧ h s ≤ val P (B.hi b s)) :
    ((TqLo P ℓ β u B b : ℚ) : ℝ) ≤ T3 ℓr βr ur (h 1) (h 2) (h 3) (h 4) := by
  rw [TqLo, cast_Tq3, cast_vq, cast_vq, cast_vq, cast_vq, hℓ, hβ]
  exact T3_mono hℓ0 hβ0 hu0 hu (val_nonneg _ _) (val_nonneg _ _) (val_nonneg _ _)
    (val_nonneg _ _) (hB 1 (by simp)).1 (hB 2 (by simp)).1 (hB 3 (by simp)).1 (hB 4 (by simp)).1

theorem le_TqHi {P : ℕ} {ℓ β u : ℚ} {B : Box3} {b : Bool} {ℓr βr ur : ℝ} {h : ℕ → ℝ}
    (hℓ : (ℓ : ℝ) = ℓr) (hβ : (β : ℝ) = βr) (hℓ0 : 0 ≤ ℓr) (hβ0 : 0 ≤ βr) (hu0 : 0 ≤ ur)
    (hu : ur ≤ (u : ℝ))
    (hB : ∀ s, (s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) → val P (B.lo b s) ≤ h s ∧ h s ≤ val P (B.hi b s)) :
    T3 ℓr βr ur (h 1) (h 2) (h 3) (h 4) ≤ ((TqHi P ℓ β u B b : ℚ) : ℝ) := by
  rw [TqHi, cast_Tq3, cast_vq, cast_vq, cast_vq, cast_vq, hℓ, hβ]
  exact T3_mono hℓ0 hβ0 hu0 hu ((val_nonneg _ _).trans (hB 1 (by simp)).1)
    ((val_nonneg _ _).trans (hB 2 (by simp)).1) ((val_nonneg _ _).trans (hB 3 (by simp)).1)
    ((val_nonneg _ _).trans (hB 4 (by simp)).1) (hB 1 (by simp)).2 (hB 2 (by simp)).2
    (hB 3 (by simp)).2 (hB 4 (by simp)).2

/-- The chord terms of the positive part on the piece `i`, from below. -/
def lowTerm3 (P D : ℕ) (l2 : ℚ) (LR : List (ℚ × ℚ)) (ul uh : ℚ) (boxes : List Box3) (i : ℕ) : ℚ :=
  TqLo P (lamLo D l2 LR i) (betaLo D l2 LR i) ul (boxes.getD i default) true -
    TqHi P (lamLo D l2 LR (i + 1)) (betaLo D l2 LR i) uh (boxes.getD (i + 1) default) true

/-- The tangent terms of the negative part on the piece `i` (tangent at `gᵢ₊₁`), from above. -/
def upTerm3 (P D : ℕ) (l2 : ℚ) (LR : List (ℚ × ℚ)) (ul uh : ℚ) (boxes : List Box3) (i : ℕ) : ℚ :=
  TqHi P (lamHi D l2 LR (i + 1) - 1 + gQ D i / gQ D (i + 1)) (1 / gQ D (i + 1)) uh
      (boxes.getD i default) false -
    TqLo P (lamHi D l2 LR (i + 1)) (1 / gQ D (i + 1)) ul (boxes.getD (i + 1) default) false

/-- The tangent term of the negative part on `[g_G, ∞)`, from above. -/
def tailTerm3 (P D G : ℕ) (l2 : ℚ) (LR : List (ℚ × ℚ)) (uh : ℚ) (boxes : List Box3) : ℚ :=
  TqHi P (lamHi D l2 LR G) (1 / gQ D G) uh (boxes.getD G default) false

/-- **The certified lower bound for `Σ_{m ≤ M} aₘ K₃(m x)`.** -/
def certLB3 (P D G : ℕ) (l2l l2h : ℚ) (LR : List (ℚ × ℚ)) (ul uh : ℚ) (boxes : List Box3) : ℚ :=
  ∑ i ∈ range G, lowTerm3 P D l2l LR ul uh boxes i -
    (∑ i ∈ range G, upTerm3 P D l2h LR ul uh boxes i + tailTerm3 P D G l2h LR uh boxes)

/-- The bound for the tail `m > M` (`K3.tailK3_ge`), with `q₁ ≥ e^{−x}`, `q_M ≥ e^{−(M+1)x}`. -/
def tailBound3 (P M : ℕ) (C' uh : ℚ) (q1 qM : ℕ) : ℚ :=
  6 * C' * uh ^ 4 * vq P qM / ((M + 1) ^ 2 * (1 - vq P q1))

/-- **The final check.** -/
def checkFinal3 (P D J M : ℕ) (l2l l2h : ℚ) (LR : List (ℚ × ℚ)) (ul uh C' : ℚ) (wh A : ℕ)
    (v : List ℤ) (boxes : List Box3) : Bool :=
  decide (M + 1 ≤ v.length) && decide (wh ≤ 2 ^ P) && decide (powUp P wh 64 D < 2 ^ P) &&
    decide (0 ≤ ul) && v.all (fun a ↦ decide (|a| ≤ (A : ℤ))) &&
    (List.range (J * D)).all (fun i ↦ decide (gexp D i < gexp D (i + 1))) &&
    (List.range (J * D + 1)).all (fun i ↦ decide (0 ≤ lamLo D l2l LR i)) &&
    (List.range (J * D)).all (fun i ↦ decide (lamLo D l2l LR i ≤ lamLo D l2l LR (i + 1))) &&
    decide (tailBound3 P M C' uh (powUp P wh 64 D) (powUp P wh 64 (D * (M + 1))) <
      certLB3 P D (J * D) l2l l2h LR ul uh boxes)

/-- **The tail `m > M`**, from `K3.tailK3_ge`, in rational terms. -/
theorem tail3_ge {x : ℝ} (hx : 0 < x) {c : ℕ → ℝ} {C : ℝ}
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) {C' : ℚ} (hC : C ≤ C') (M : ℕ) {uh : ℚ}
    (huh : x⁻¹ ≤ uh) {P q1 qM : ℕ} (hq1 : exp (-x) ≤ val P q1)
    (hqM : exp (-x) ^ (M + 1) ≤ val P qM) (hq1' : q1 < 2 ^ P) :
    -((tailBound3 P M C' uh q1 qM : ℚ) : ℝ) ≤
      ∑' i : ℕ, c (i + (M + 1)) * K3 (((i + (M + 1) : ℕ) : ℝ) * x) := by
  refine le_trans (neg_le_neg ?_) (tailK3_ge hx hb M)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans ((hb 1).trans (by simp))
  have hxinv : 0 < x⁻¹ := inv_pos.2 hx
  have hq0 : 0 ≤ exp (-x) := (exp_pos _).le
  have hq1v : val P q1 < 1 := by
    rw [← val_two_pow P]
    unfold TauTrack.RankTwoTwist.Grid.val
    gcongr
  have hM0 : (0 : ℝ) < ((M : ℝ) + 1) ^ 2 := by positivity
  have hC'0 : (0 : ℝ) ≤ C' := hC0.trans hC
  have hu'0 : (0 : ℝ) ≤ uh := hxinv.le.trans huh
  simp only [tailBound3]
  push_cast
  rw [cast_vq, cast_vq]
  have e : 6 * C / x ^ 4 = 6 * C * x⁻¹ ^ 4 := by rw [inv_pow, div_eq_mul_inv]
  rw [e]
  have hxu : x⁻¹ ^ 4 ≤ (uh : ℝ) ^ 4 := pow_le_pow_left₀ hxinv.le huh 4
  have hnum : 6 * C * x⁻¹ ^ 4 * exp (-x) ^ (M + 1) ≤ 6 * (C' : ℝ) * uh ^ 4 * val P qM :=
    mul_le_mul (mul_le_mul (by linarith) hxu (pow_nonneg hxinv.le 4) (by positivity)) hqM
      (pow_nonneg hq0 _) (by positivity)
  exact div_le_div₀ (mul_nonneg (by positivity) (val_nonneg _ _)) hnum
    (mul_pos hM0 (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) hM0.le)

/-! ### The certificate -/

/-- **`Σ aₘ K₃(m x) > 0` from a certificate.** `c` is `|aₘ| ≤ C m²`-bounded with `cₘ = vₘ` for
`1 ≤ m ≤ M`; `wl, wh` enclose `e^{−x/D}`, `ul, uh` enclose `1/x`, `l2l, l2h` enclose `log 2` and
`LR` the `log((D+k)/D)`; every grid point and the final combination pass their checks. -/
theorem seriesK3_pos_of_grid {x : ℝ} (hx : 0 < x) {c : ℕ → ℝ} {C : ℝ}
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (M : ℕ) (v : List ℤ)
    (hv : ∀ m, 1 ≤ m → m ≤ M → c m = v.getD m 0)
    (P D J : ℕ) (hD : 0 < D) (wl wh : ℕ) (hwl : val P wl ≤ exp (-x / D))
    (hwh : exp (-x / D) ≤ val P wh) (ul uh : ℚ) (hul : (ul : ℝ) ≤ x⁻¹) (huh : x⁻¹ ≤ uh)
    (l2l l2h : ℚ) (hl2l : (l2l : ℝ) ≤ log 2) (hl2h : log 2 ≤ l2h) (LR : List (ℚ × ℚ))
    (hLR : ∀ k < D, ((LR.getD k (0, 0)).1 : ℝ) ≤ log (((D + k : ℕ) : ℝ) / D) ∧
      log (((D + k : ℕ) : ℝ) / D) ≤ (LR.getD k (0, 0)).2)
    (C' : ℚ) (hC : C ≤ C') (A inv : ℕ) (ns : List ℕ) (boxes : List Box3)
    (hpts : ∀ j ≤ J * D, checkPoint3 P D M wl wh A inv (v.drop 1) (ns.getD j M)
      (boxes.getD j default) j = true)
    (hfin : checkFinal3 P D J M l2l l2h LR ul uh C' wh A v boxes = true) :
    0 < ∑' m : ℕ, c m * K3 (m * x) := by
  simp only [checkFinal3, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hfin
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlen, hwh1⟩, hq1⟩, hul0⟩, hA⟩, hgmono⟩, hlam0⟩, hlammono⟩, hcert⟩ := hfin
  set G := J * D with hG
  have hc0 : c 0 = 0 := by
    have h := hb 0
    simp at h
    exact h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  -- the coefficients
  have hcA : ∀ m ∈ Icc 1 M, |c m| ≤ A := by
    intro m hm
    obtain ⟨hm1, hmM⟩ := mem_Icc.1 hm
    rw [hv m hm1 hmM]
    have hmv : m < v.length := by omega
    rw [List.getD_eq_getElem _ _ hmv]
    have := hA _ (List.getElem_mem hmv)
    exact_mod_cast this
  have hvs : ∀ i < M, (((v.drop 1).getD i 0 : ℤ) : ℝ) = c (1 + i) := by
    intro i hi
    have e : (v.drop 1).getD i 0 = v.getD (1 + i) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [e]
    exact (hv (1 + i) (by omega) (by omega)).symm
  have hlenv : M ≤ (v.drop 1).length := by
    rw [List.length_drop]
    omega
  -- the boxes
  have hbox : ∀ j ≤ G, ∀ (b : Bool) (s : ℕ), (s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) →
      val P ((boxes.getD j default).lo b s) ≤ H M s (fun m ↦ rpart b (c m)) (exp (-x * gR D j)) ∧
        H M s (fun m ↦ rpart b (c m)) (exp (-x * gR D j)) ≤ val P ((boxes.getD j default).hi b s) :=
    fun j hj b s hs ↦ box3_sound hwl hwh hwh1 c hlenv hvs hcA (hpts j hj) b s hs
  -- the logarithms at the grid points
  have hlog : ∀ j, ((lamLo D l2l LR j : ℚ) : ℝ) ≤ log (gR D j) ∧
      log (gR D j) ≤ ((lamHi D l2h LR j : ℚ) : ℝ) := by
    intro j
    rw [log_gR hD]
    obtain ⟨h1, h2⟩ := hLR (j % D) (Nat.mod_lt _ hD)
    have hq : (0 : ℝ) ≤ (j / D : ℕ) := Nat.cast_nonneg _
    simp only [lamLo, lamHi, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    constructor
    · exact add_le_add (mul_le_mul_of_nonneg_left hl2l hq) h1
    · exact add_le_add (mul_le_mul_of_nonneg_left hl2h hq) h2
  have hgR : ∀ i < G, gR D i < gR D (i + 1) := by
    intro i hi
    unfold gR
    exact div_lt_div_of_pos_right (by exact_mod_cast hgmono i hi) hD'
  have hg1 : ∀ j, 1 ≤ gR D j := by
    intro j
    unfold gR gexp
    rw [le_div_iff₀ hD', one_mul]
    have : D ≤ 2 ^ (j / D) * (D + j % D) :=
      le_trans (Nat.le_add_right D _) (Nat.le_mul_of_pos_left _ (by positivity))
    exact_mod_cast this
  -- the lines
  set lo : ℕ → ℝ := fun j ↦ ((lamLo D l2l LR j : ℚ) : ℝ) with hlo
  set βr : ℕ → ℝ := fun i ↦ ((betaLo D l2l LR i : ℚ) : ℝ) with hβr_def
  set αr : ℕ → ℝ := fun i ↦ lo i - βr i * gR D i with hαr
  set tp : ℕ → ℕ := fun i ↦ min (i + 1) G with htp
  set αt : ℕ → ℝ := fun i ↦ ((lamHi D l2h LR (tp i) : ℚ) : ℝ) - 1 with hαt
  set βt : ℕ → ℝ := fun i ↦ (gR D (tp i))⁻¹ with hβt
  have hβr : ∀ i < G, βr i * (gR D (i + 1) - gR D i) = lo (i + 1) - lo i := by
    intro i hi
    have hne : gR D (i + 1) - gR D i ≠ 0 := (sub_pos.2 (hgR i hi)).ne'
    simp only [hβr_def, hlo, betaLo]
    push_cast
    rw [cast_gQ, cast_gQ]
    field_simp
  have hβr0 : ∀ i < G, 0 ≤ βr i := by
    intro i hi
    simp only [hβr_def, betaLo]
    push_cast
    rw [cast_gQ, cast_gQ]
    refine div_nonneg (sub_nonneg.2 (by exact_mod_cast hlammono i hi)) (sub_pos.2 (hgR i hi)).le
  have hleft : ∀ i, αr i + βr i * gR D i = lo i := fun i ↦ by simp only [hαr]; ring
  have hright : ∀ i < G, αr i + βr i * gR D (i + 1) = lo (i + 1) := fun i hi ↦ by
    have := hβr i hi
    simp only [hαr]
    linarith
  have hlo0 : ∀ j ≤ G, 0 ≤ lo j := fun j hj ↦ by
    simp only [hlo]
    exact_mod_cast hlam0 j (by omega)
  have hlow : ∀ i < G, ∀ t ∈ Set.Icc (gR D i) (gR D (i + 1)),
      0 ≤ αr i + βr i * t ∧ αr i + βr i * t ≤ log t := by
    intro i hi t ht
    constructor
    · exact line_nonneg (hgR i hi).le ht.1 ht.2 (by rw [hleft]; exact hlo0 i hi.le)
        (by rw [hright i hi]; exact hlo0 (i + 1) hi)
    · exact line_le_log (gR_pos hD i) (hgR i hi).le ht.1 ht.2 (by rw [hleft]; exact (hlog i).1)
        (by rw [hright i hi]; exact (hlog (i + 1)).1)
  have hup : ∀ i ≤ G, ∀ t, 1 ≤ t → log t ≤ αt i + βt i * t := by
    intro i _ t ht
    have hc := gR_pos hD (tp i)
    refine (log_le_tangent hc (zero_lt_one.trans_le ht)).trans ?_
    simp only [hαt, hβt]
    linarith [(hlog (tp i)).2]
  -- the finite part
  have hfin := sum_c_mul_K3_ge hx M c G (gR D) αr βr αt βt (gR_zero hD)
    (fun i hi ↦ (hgR i hi).le) hlow hup
  -- the certificate bound for the finite part
  have hlowT : ∀ i ∈ range G, ((lowTerm3 P D l2l LR ul uh boxes i : ℚ) : ℝ) ≤
      T3 (αr i + βr i * gR D i) (βr i) x⁻¹ (H M 1 (pos c) (exp (-x * gR D i)))
          (H M 2 (pos c) (exp (-x * gR D i))) (H M 3 (pos c) (exp (-x * gR D i)))
          (H M 4 (pos c) (exp (-x * gR D i))) -
        T3 (αr i + βr i * gR D (i + 1)) (βr i) x⁻¹ (H M 1 (pos c) (exp (-x * gR D (i + 1))))
          (H M 2 (pos c) (exp (-x * gR D (i + 1)))) (H M 3 (pos c) (exp (-x * gR D (i + 1))))
          (H M 4 (pos c) (exp (-x * gR D (i + 1)))) := by
    intro i hi
    have hi' : i < G := mem_range.1 hi
    rw [hleft, hright i hi', lowTerm3, Rat.cast_sub]
    exact sub_le_sub (TqLo_le (h := fun s ↦ H M s (pos c) (exp (-x * gR D i))) rfl rfl
      (hlo0 i hi'.le) (hβr0 i hi') (by exact_mod_cast hul0) hul (hbox i hi'.le true))
      (le_TqHi (h := fun s ↦ H M s (pos c) (exp (-x * gR D (i + 1)))) rfl rfl
      (hlo0 (i + 1) hi') (hβr0 i hi') (inv_pos.2 hx).le huh (hbox (i + 1) hi' true))
  have hupT : ∀ i ∈ range G,
      T3 (αt i + βt i * gR D i) (βt i) x⁻¹ (H M 1 (neg c) (exp (-x * gR D i)))
          (H M 2 (neg c) (exp (-x * gR D i))) (H M 3 (neg c) (exp (-x * gR D i)))
          (H M 4 (neg c) (exp (-x * gR D i))) -
        T3 (αt i + βt i * gR D (i + 1)) (βt i) x⁻¹ (H M 1 (neg c) (exp (-x * gR D (i + 1))))
          (H M 2 (neg c) (exp (-x * gR D (i + 1)))) (H M 3 (neg c) (exp (-x * gR D (i + 1))))
          (H M 4 (neg c) (exp (-x * gR D (i + 1)))) ≤
        ((upTerm3 P D l2h LR ul uh boxes i : ℚ) : ℝ) := by
    intro i hi
    have hi' : i < G := mem_range.1 hi
    have htpi : tp i = i + 1 := by simp only [htp]; omega
    have hℓa0 : 0 ≤ αt i + βt i * gR D i :=
      (log_nonneg (hg1 i)).trans (hup i hi'.le _ (hg1 i))
    have hℓb0 : 0 ≤ αt i + βt i * gR D (i + 1) :=
      (log_nonneg (hg1 (i + 1))).trans (hup i hi'.le _ (hg1 (i + 1)))
    have hβt0 : 0 ≤ βt i := (inv_pos.2 (gR_pos hD _)).le
    have e1 : (((lamHi D l2h LR (i + 1) - 1 + gQ D i / gQ D (i + 1) : ℚ)) : ℝ) =
        αt i + βt i * gR D i := by
      simp only [hαt, hβt, htpi]
      push_cast
      rw [cast_gQ, cast_gQ]
      ring
    have e2 : (((1 / gQ D (i + 1) : ℚ)) : ℝ) = βt i := by
      simp only [hβt, htpi]
      push_cast
      rw [cast_gQ, one_div]
    have e3 : ((lamHi D l2h LR (i + 1) : ℚ) : ℝ) = αt i + βt i * gR D (i + 1) := by
      simp only [hαt, hβt, htpi]
      field_simp [(gR_pos hD (i + 1)).ne']
      ring
    rw [upTerm3, Rat.cast_sub]
    exact sub_le_sub (le_TqHi (h := fun s ↦ H M s (neg c) (exp (-x * gR D i))) e1 e2 hℓa0 hβt0
      (inv_pos.2 hx).le huh (hbox i hi'.le false))
      (TqLo_le (h := fun s ↦ H M s (neg c) (exp (-x * gR D (i + 1)))) e3 e2 hℓb0 hβt0
        (by exact_mod_cast hul0) hul (hbox (i + 1) hi' false))
  have htailT :
      T3 (αt G + βt G * gR D G) (βt G) x⁻¹ (H M 1 (neg c) (exp (-x * gR D G)))
          (H M 2 (neg c) (exp (-x * gR D G))) (H M 3 (neg c) (exp (-x * gR D G)))
          (H M 4 (neg c) (exp (-x * gR D G))) ≤
        ((tailTerm3 P D G l2h LR uh boxes : ℚ) : ℝ) := by
    have htpG : tp G = G := by simp only [htp]; omega
    have hℓ0 : 0 ≤ αt G + βt G * gR D G :=
      (log_nonneg (hg1 G)).trans (hup G le_rfl _ (hg1 G))
    have hβt0 : 0 ≤ βt G := (inv_pos.2 (gR_pos hD _)).le
    have e1 : ((lamHi D l2h LR G : ℚ) : ℝ) = αt G + βt G * gR D G := by
      simp only [hαt, hβt, htpG]
      field_simp [(gR_pos hD G).ne']
      ring
    have e2 : (((1 / gQ D G : ℚ)) : ℝ) = βt G := by
      simp only [hβt, htpG]
      push_cast
      rw [cast_gQ, one_div]
    exact le_TqHi (h := fun s ↦ H M s (neg c) (exp (-x * gR D G))) e1 e2 hℓ0 hβt0
      (inv_pos.2 hx).le huh (hbox G le_rfl false)
  have hLB : ((certLB3 P D G l2l l2h LR ul uh boxes : ℚ) : ℝ) ≤
      ∑ m ∈ Icc 1 M, c m * K3 (m * x) := by
    refine le_trans ?_ hfin
    simp only [certLB3]
    push_cast
    exact sub_le_sub (sum_le_sum hlowT) (add_le_add (sum_le_sum hupT) htailT)
  -- the tail
  have hwh1' : val P wh ≤ 1 := by rw [← val_two_pow P]; exact val_le_val hwh1
  have hwD : exp (-x / D) ^ D = exp (-x) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  have hq1R : exp (-x) ≤ val P (powUp P wh 64 D) := by
    rw [← hwD]
    exact (pow_le_pow_left₀ (exp_pos _).le hwh D).trans (le_val_powUp P wh hwh1' 64 D)
  have hqMR : exp (-x) ^ (M + 1) ≤ val P (powUp P wh 64 (D * (M + 1))) := by
    rw [← hwD, ← pow_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le hwh _).trans (le_val_powUp P wh hwh1' 64 _)
  have htail := tail3_ge hx hb hC M huh hq1R hqMR hq1
  have hsplit := (summable_c_mul_K3 hx hb).sum_add_tsum_nat_add (M + 1)
  rw [← hsplit]
  have hrange : ∑ m ∈ range (M + 1), c m * K3 (m * x) = ∑ m ∈ Icc 1 M, c m * K3 (m * x) := by
    rw [range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ M + 1)]
    simp [hc0]
  rw [hrange]
  have hcert' : ((tailBound3 P M C' uh (powUp P wh 64 D) (powUp P wh 64 (D * (M + 1))) : ℚ) : ℝ)
      < ((certLB3 P D G l2l l2h LR ul uh boxes : ℚ) : ℝ) := by exact_mod_cast hcert
  linarith

/-! ### Chunks of grid checks -/

/-- The grid checks `checkPoint3` over the points `lo ≤ j < hi`, for chunked kernel checks. -/
def checkPoints3 (P D M wl wh A inv : ℕ) (vs : List ℤ) (ns : List ℕ) (boxes : List Box3)
    (lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all fun j ↦
    checkPoint3 P D M wl wh A inv vs (ns.getD j M) (boxes.getD j default) j

theorem checkPoint3_of_checkPoints3 {P D M wl wh A inv : ℕ} {vs : List ℤ} {ns : List ℕ}
    {boxes : List Box3} {lo hi : ℕ} (h : checkPoints3 P D M wl wh A inv vs ns boxes lo hi = true)
    {j : ℕ} (h1 : lo ≤ j) (h2 : j < hi) :
    checkPoint3 P D M wl wh A inv vs (ns.getD j M) (boxes.getD j default) j = true := by
  simp only [checkPoints3, List.all_eq_true, List.mem_range'_1] at h
  exact h j ⟨h1, by omega⟩

end TauTrack.RankThree.Grid3
