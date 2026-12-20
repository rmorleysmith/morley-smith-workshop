/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.GridFixed

/-!
# A two-sided certificate for `Σ aₘ K(m x) > 0`

The grid of `KGrid.lean` is `gⱼ = 2^{⌊j/D⌋} (D + j mod D)/D`, `0 ≤ j ≤ G = J D`: `D` points per
octave, from `1` to `2^J`. Then `e^{−x gⱼ} = wᵉ` with `w = e^{−x/D}` and `e = 2^{⌊j/D⌋}(D + j mod D)`
(`gexp`), and `log gⱼ = ⌊j/D⌋ log 2 + log((D + j mod D)/D)` comes from `D` constants.

* `checkPoint`: at the grid point `j`, the fixed-point enclosures of `H_s(z)` (`s = 1, 2, 3`, for
  the positive and the negative parts of the coefficients) contain the boxes `B` of the
  certificate: Horner's scheme on the first `n` terms, the rest bounded geometrically
  (`box_sound`).
* `checkFinal`: the chords through the lower ends of the `log` enclosures, the tangents at the
  right ends of the pieces, the boxes and the tail `m > M` (`KCert.tailK_ge`) give a rational lower
  bound `certLB − tail > 0`.
* `seriesK_pos_of_grid`: **`Σ aₘ K(m x) > 0` from a certificate**.

Each `checkPoint` and `checkFinal` is a computation on natural numbers and rationals, verified by
the kernel.
-/

@[expose] public section

open Real Finset
open TauTrack.BSDLadder.Rank389 (K K_nonneg)

namespace TauTrack.RankTwoTwist.Grid

/-! ### The grid -/

/-- `e = 2^{⌊j/D⌋} (D + j mod D)`, so that `gⱼ = e/D`. -/
def gexp (D j : ℕ) : ℕ := 2 ^ (j / D) * (D + j % D)

/-- The grid point `gⱼ`. -/
noncomputable def gR (D j : ℕ) : ℝ := (gexp D j : ℝ) / D

/-- The grid point `gⱼ`, in `ℚ`. -/
def gQ (D j : ℕ) : ℚ := (gexp D j : ℚ) / D

theorem cast_gQ (D j : ℕ) : ((gQ D j : ℚ) : ℝ) = gR D j := by
  simp [gQ, gR]

theorem gR_zero {D : ℕ} (hD : 0 < D) : gR D 0 = 1 := by
  have : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp [gR, gexp, this]

theorem gR_pos {D : ℕ} (hD : 0 < D) (j : ℕ) : 0 < gR D j := by
  unfold gR gexp
  have : (0 : ℝ) < D := by exact_mod_cast hD
  positivity

theorem log_gR {D : ℕ} (hD : 0 < D) (j : ℕ) :
    log (gR D j) = (j / D : ℕ) * log 2 + log (((D + j % D : ℕ) : ℝ) / D) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : (0 : ℝ) < ((D + j % D : ℕ) : ℝ) := by positivity
  rw [gR, gexp, Nat.cast_mul, mul_div_assoc, Real.log_mul (by positivity) (by positivity),
    Nat.cast_pow, Real.log_pow]
  push_cast
  rfl

theorem exp_neg_mul_gR (D : ℕ) (x : ℝ) (j : ℕ) :
    exp (-x * gR D j) = exp (-x / D) ^ gexp D j := by
  rw [← Real.exp_natCast_mul, gR]
  congr 1
  ring

/-- The lower end of the enclosure of `log gⱼ`. -/
def lamLo (D : ℕ) (l2 : ℚ) (LR : List (ℚ × ℚ)) (j : ℕ) : ℚ :=
  (j / D : ℕ) * l2 + (LR.getD (j % D) (0, 0)).1

/-- The upper end of the enclosure of `log gⱼ`. -/
def lamHi (D : ℕ) (l2 : ℚ) (LR : List (ℚ × ℚ)) (j : ℕ) : ℚ :=
  (j / D : ℕ) * l2 + (LR.getD (j % D) (0, 0)).2

/-! ### Boxes -/

/-- Enclosures of `H₁, H₂, H₃` of the positive (`p`) and negative (`n`) parts at one grid point,
lower (`l`) and upper (`h`) ends, in fixed point. -/
structure Box where
  p1l : ℕ
  p2l : ℕ
  p3l : ℕ
  p1h : ℕ
  p2h : ℕ
  p3h : ℕ
  n1l : ℕ
  n2l : ℕ
  n3l : ℕ
  n1h : ℕ
  n2h : ℕ
  n3h : ℕ
  deriving Inhabited

/-- The lower end for `(part, s)`. -/
def Box.lo (B : Box) : Bool → ℕ → ℕ
  | true, 1 => B.p1l
  | true, 2 => B.p2l
  | true, _ => B.p3l
  | false, 1 => B.n1l
  | false, 2 => B.n2l
  | false, _ => B.n3l

/-- The upper end for `(part, s)`. -/
def Box.hi (B : Box) : Bool → ℕ → ℕ
  | true, 1 => B.p1h
  | true, 2 => B.p2h
  | true, _ => B.p3h
  | false, 1 => B.n1h
  | false, 2 => B.n2h
  | false, _ => B.n3h

/-- The check of one enclosure. -/
def checkPS (P : ℕ) (zl zh R : ℕ) (vs : List ℤ) (n : ℕ) (B : Box) (b : Bool) (s : ℕ) : Bool :=
  decide (B.lo b s ≤ hornerDn P s b zl vs 1 n) && decide (hornerUp P s b zh vs 1 n + R ≤ B.hi b s)

/-- **The check at the grid point `j`.** `wl, wh` enclose `e^{−x/D}`, `A` bounds the coefficients,
`inv ≥ 1/(1 − z)`, `n` is the number of exact terms, `vs` the coefficients `a₁, a₂, …`; the
geometric remainder is added only when `n < M`. -/
def checkPoint (P D M : ℕ) (wl wh A inv : ℕ) (vs : List ℤ) (n : ℕ) (B : Box) (j : ℕ) : Bool :=
  let zl := powDn P wl 64 (gexp D j)
  let zh := powUp P wh 64 (gexp D j)
  let R := if n = M then 0 else mulUp P (mulUp P (A * 2 ^ P) (powUp P zh 64 (n + 1))) inv
  decide (n ≤ M) && decide (zh < 2 ^ P) && decide (2 ^ (2 * P) ≤ (2 ^ P - zh) * inv) &&
    checkPS P zl zh R vs n B true 1 && checkPS P zl zh R vs n B true 2 &&
    checkPS P zl zh R vs n B true 3 && checkPS P zl zh R vs n B false 1 &&
    checkPS P zl zh R vs n B false 2 && checkPS P zl zh R vs n B false 3

theorem val_mul_two_pow (P A : ℕ) : val P (A * 2 ^ P) = A := by
  unfold val
  push_cast
  field_simp

/-- **The boxes of a checked grid point contain `H_s`.** -/
theorem box_sound {P D M wl wh A inv : ℕ} {vs : List ℤ} {n : ℕ} {B : Box} {j : ℕ}
    {x : ℝ} (hwl : val P wl ≤ exp (-x / D)) (hwh : exp (-x / D) ≤ val P wh) (hwh1 : wh ≤ 2 ^ P)
    (c : ℕ → ℝ) (hlen : M ≤ vs.length) (hvs : ∀ i < M, ((vs.getD i 0 : ℤ) : ℝ) = c (1 + i))
    (hA : ∀ m ∈ Icc 1 M, |c m| ≤ A) (h : checkPoint P D M wl wh A inv vs n B j = true)
    (b : Bool) (s : ℕ) (hs : s = 1 ∨ s = 2 ∨ s = 3) :
    val P (B.lo b s) ≤ H M s (fun m ↦ rpart b (c m)) (exp (-x * gR D j)) ∧
      H M s (fun m ↦ rpart b (c m)) (exp (-x * gR D j)) ≤ val P (B.hi b s) := by
  simp only [checkPoint, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnM, hzh⟩, hinv⟩, h11⟩, h12⟩, h13⟩, h21⟩, h22⟩, h23⟩ := h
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
    unfold val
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
  have hpick : checkPS P zl zh (if n = M then 0 else
      mulUp P (mulUp P (A * 2 ^ P) (powUp P zh 64 (n + 1))) inv) vs n B b s = true := by
    rcases hs with rfl | rfl | rfl <;> cases b <;> assumption
  simp only [checkPS, Bool.and_eq_true, decide_eq_true_eq] at hpick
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
      simp only [val, Nat.cast_zero, zero_div, add_zero]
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
          unfold val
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

/-- `T` in `ℚ`. -/
def Tq (ℓ β u h₁ h₂ h₃ : ℚ) : ℚ :=
  ℓ ^ 2 * u * h₁ + 2 * β * ℓ * u ^ 2 * h₂ + 2 * β ^ 2 * u ^ 3 * h₃

/-- The value of a fixed-point number, in `ℚ`. -/
def vq (P a : ℕ) : ℚ := (a : ℚ) / 2 ^ P

theorem cast_Tq (ℓ β u h₁ h₂ h₃ : ℚ) :
    ((Tq ℓ β u h₁ h₂ h₃ : ℚ) : ℝ) = T ℓ β u h₁ h₂ h₃ := by
  simp [Tq, T]

theorem cast_vq (P a : ℕ) : ((vq P a : ℚ) : ℝ) = val P a := by
  simp [vq, val]

/-- **`T` is monotone** in `u` and the `Hₛ` when `ℓ, β ≥ 0`. -/
theorem T_mono {ℓ β u u' h₁ h₂ h₃ h₁' h₂' h₃' : ℝ} (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (huu : u ≤ u') (h1 : 0 ≤ h₁) (h2 : 0 ≤ h₂) (h3 : 0 ≤ h₃) (h1' : h₁ ≤ h₁') (h2' : h₂ ≤ h₂')
    (h3' : h₃ ≤ h₃') : T ℓ β u h₁ h₂ h₃ ≤ T ℓ β u' h₁' h₂' h₃' := by
  have hu' : 0 ≤ u' := hu.trans huu
  unfold T
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul (mul_le_mul_of_nonneg_left huu (sq_nonneg ℓ)) h1' h1
      (mul_nonneg (sq_nonneg ℓ) hu')
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huu 2) (by positivity)) h2'
      h2 (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huu 3) (by positivity)) h3'
      h3 (by positivity)

/-- The slope of the lower chord on the piece `i`. -/
def betaLo (D : ℕ) (l2 : ℚ) (LR : List (ℚ × ℚ)) (i : ℕ) : ℚ :=
  (lamLo D l2 LR (i + 1) - lamLo D l2 LR i) / (gQ D (i + 1) - gQ D i)

/-- The chord terms of the positive part on the piece `i`, from below. -/
def lowTerm (P D : ℕ) (l2 : ℚ) (LR : List (ℚ × ℚ)) (ul uh : ℚ) (boxes : List Box) (i : ℕ) : ℚ :=
  Tq (lamLo D l2 LR i) (betaLo D l2 LR i) ul (vq P (boxes.getD i default).p1l)
      (vq P (boxes.getD i default).p2l) (vq P (boxes.getD i default).p3l) -
    Tq (lamLo D l2 LR (i + 1)) (betaLo D l2 LR i) uh (vq P (boxes.getD (i + 1) default).p1h)
      (vq P (boxes.getD (i + 1) default).p2h) (vq P (boxes.getD (i + 1) default).p3h)

/-- The tangent terms of the negative part on the piece `i` (tangent at `gᵢ₊₁`), from above. -/
def upTerm (P D : ℕ) (l2 : ℚ) (LR : List (ℚ × ℚ)) (ul uh : ℚ) (boxes : List Box) (i : ℕ) : ℚ :=
  Tq (lamHi D l2 LR (i + 1) - 1 + gQ D i / gQ D (i + 1)) (1 / gQ D (i + 1)) uh
      (vq P (boxes.getD i default).n1h) (vq P (boxes.getD i default).n2h)
      (vq P (boxes.getD i default).n3h) -
    Tq (lamHi D l2 LR (i + 1)) (1 / gQ D (i + 1)) ul (vq P (boxes.getD (i + 1) default).n1l)
      (vq P (boxes.getD (i + 1) default).n2l) (vq P (boxes.getD (i + 1) default).n3l)

/-- The tangent term of the negative part on `[g_G, ∞)`, from above. -/
def tailTerm (P D G : ℕ) (l2 : ℚ) (LR : List (ℚ × ℚ)) (uh : ℚ) (boxes : List Box) : ℚ :=
  Tq (lamHi D l2 LR G) (1 / gQ D G) uh (vq P (boxes.getD G default).n1h)
    (vq P (boxes.getD G default).n2h) (vq P (boxes.getD G default).n3h)

/-- **The certified lower bound for `Σ_{m ≤ M} aₘ K(m x)`.** -/
def certLB (P D G : ℕ) (l2l l2h : ℚ) (LR : List (ℚ × ℚ)) (ul uh : ℚ) (boxes : List Box) : ℚ :=
  ∑ i ∈ range G, lowTerm P D l2l LR ul uh boxes i -
    (∑ i ∈ range G, upTerm P D l2h LR ul uh boxes i + tailTerm P D G l2h LR uh boxes)

/-- The bound for the tail `m > M` (`KCert.tailK_ge`), with `q₁ ≥ e^{−x}`, `q_M ≥ e^{−(M+1)x}`. -/
def tailBound (P M : ℕ) (C' uh : ℚ) (q1 qM : ℕ) : ℚ :=
  2 * C' * uh ^ 3 * vq P qM / ((M + 1) * (1 - vq P q1))

/-- **The final check.** -/
def checkFinal (P D J M : ℕ) (l2l l2h : ℚ) (LR : List (ℚ × ℚ)) (ul uh C' : ℚ) (wh A : ℕ)
    (v : List ℤ) (boxes : List Box) : Bool :=
  decide (M + 1 ≤ v.length) && decide (wh ≤ 2 ^ P) && decide (powUp P wh 64 D < 2 ^ P) &&
    decide (0 ≤ ul) && v.all (fun a ↦ decide (|a| ≤ (A : ℤ))) &&
    (List.range (J * D)).all (fun i ↦ decide (gexp D i < gexp D (i + 1))) &&
    (List.range (J * D + 1)).all (fun i ↦ decide (0 ≤ lamLo D l2l LR i)) &&
    (List.range (J * D)).all (fun i ↦ decide (lamLo D l2l LR i ≤ lamLo D l2l LR (i + 1))) &&
    decide (tailBound P M C' uh (powUp P wh 64 D) (powUp P wh 64 (D * (M + 1))) <
      certLB P D (J * D) l2l l2h LR ul uh boxes)

/-- **The tail `m > M`**, from `KCert.tailK_ge`, in rational terms. -/
theorem tail_ge {x : ℝ} (hx : 0 < x) {c : ℕ → ℝ} {C : ℝ} (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    {C' : ℚ} (hC : C ≤ C') (M : ℕ) {uh : ℚ} (huh : x⁻¹ ≤ uh) {P q1 qM : ℕ}
    (hq1 : exp (-x) ≤ val P q1) (hqM : exp (-x) ^ (M + 1) ≤ val P qM) (hq1' : q1 < 2 ^ P) :
    -((tailBound P M C' uh q1 qM : ℚ) : ℝ) ≤
      ∑' i : ℕ, c (i + (M + 1)) * K (((i + (M + 1) : ℕ) : ℝ) * x) := by
  refine le_trans (neg_le_neg ?_) (TauTrack.RankTwoTwist.tailK_ge hx hb M)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans ((hb 1).trans (by simp))
  have hxinv : 0 < x⁻¹ := inv_pos.2 hx
  have hq0 : 0 ≤ exp (-x) := (exp_pos _).le
  have hq1x : exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq1v : val P q1 < 1 := by
    rw [← val_two_pow P]
    unfold val
    gcongr
  have hM0 : (0 : ℝ) < M + 1 := by positivity
  have hC'0 : (0 : ℝ) ≤ C' := hC0.trans hC
  have hu'0 : (0 : ℝ) ≤ uh := hxinv.le.trans huh
  simp only [tailBound]
  push_cast
  rw [cast_vq, cast_vq]
  have e : 2 * C / x ^ 3 = 2 * C * x⁻¹ ^ 3 := by rw [inv_pow, div_eq_mul_inv]
  rw [e]
  have hxu : x⁻¹ ^ 3 ≤ (uh : ℝ) ^ 3 := pow_le_pow_left₀ hxinv.le huh 3
  have hnum : 2 * C * x⁻¹ ^ 3 * exp (-x) ^ (M + 1) ≤ 2 * (C' : ℝ) * uh ^ 3 * val P qM :=
    mul_le_mul (mul_le_mul (by linarith) hxu (pow_nonneg hxinv.le 3)
      (mul_nonneg two_pos.le hC'0)) hqM (pow_nonneg hq0 _)
      (mul_nonneg (mul_nonneg two_pos.le hC'0) (pow_nonneg hu'0 3))
  exact div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC'0) (pow_nonneg hu'0 3))
    (val_nonneg _ _)) hnum (mul_pos hM0 (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) hM0.le)

/-! ### The certificate -/

/-- **`Σ aₘ K(m x) > 0` from a certificate.** `c` is `|aₘ| ≤ C m²`-bounded with `cₘ = vₘ` for
`1 ≤ m ≤ M`; `wl, wh` enclose `e^{−x/D}`, `ul, uh` enclose `1/x`, `l2l, l2h` enclose `log 2` and
`LR` the `log((D+k)/D)`; every grid point and the final combination pass their checks. -/
theorem seriesK_pos_of_grid {x : ℝ} (hx : 0 < x) {c : ℕ → ℝ} {C : ℝ}
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (M : ℕ) (v : List ℤ)
    (hv : ∀ m, 1 ≤ m → m ≤ M → c m = v.getD m 0)
    (P D J : ℕ) (hD : 0 < D) (wl wh : ℕ) (hwl : val P wl ≤ exp (-x / D))
    (hwh : exp (-x / D) ≤ val P wh) (ul uh : ℚ) (hul : (ul : ℝ) ≤ x⁻¹) (huh : x⁻¹ ≤ uh)
    (l2l l2h : ℚ) (hl2l : (l2l : ℝ) ≤ log 2) (hl2h : log 2 ≤ l2h) (LR : List (ℚ × ℚ))
    (hLR : ∀ k < D, ((LR.getD k (0, 0)).1 : ℝ) ≤ log (((D + k : ℕ) : ℝ) / D) ∧
      log (((D + k : ℕ) : ℝ) / D) ≤ (LR.getD k (0, 0)).2)
    (C' : ℚ) (hC : C ≤ C') (A inv : ℕ) (ns : List ℕ) (boxes : List Box)
    (hpts : ∀ j ≤ J * D, checkPoint P D M wl wh A inv (v.drop 1) (ns.getD j M)
      (boxes.getD j default) j = true)
    (hfin : checkFinal P D J M l2l l2h LR ul uh C' wh A v boxes = true) :
    0 < ∑' m : ℕ, c m * K (m * x) := by
  simp only [checkFinal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hfin
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlen, hwh1⟩, hq1⟩, hul0⟩, hA⟩, hgmono⟩, hlam0⟩, hlammono⟩, hcert⟩ := hfin
  set G := J * D with hG
  have hC0 : 0 ≤ C := (abs_nonneg _).trans ((hb 1).trans (by simp))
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
  have hbox : ∀ j ≤ G, ∀ (b : Bool) (s : ℕ), (s = 1 ∨ s = 2 ∨ s = 3) →
      val P ((boxes.getD j default).lo b s) ≤ H M s (fun m ↦ rpart b (c m)) (exp (-x * gR D j)) ∧
        H M s (fun m ↦ rpart b (c m)) (exp (-x * gR D j)) ≤ val P ((boxes.getD j default).hi b s) :=
    fun j hj b s hs ↦ box_sound hwl hwh hwh1 c hlenv hvs hcA (hpts j hj) b s hs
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
  have hfin := sum_c_mul_K_ge hx M c G (gR D) αr βr αt βt (gR_zero hD)
    (fun i hi ↦ (hgR i hi).le) hlow hup
  -- the certificate bound for the finite part
  have hlowT : ∀ i ∈ range G, ((lowTerm P D l2l LR ul uh boxes i : ℚ) : ℝ) ≤
      T (αr i + βr i * gR D i) (βr i) x⁻¹ (H M 1 (pos c) (exp (-x * gR D i)))
          (H M 2 (pos c) (exp (-x * gR D i))) (H M 3 (pos c) (exp (-x * gR D i))) -
        T (αr i + βr i * gR D (i + 1)) (βr i) x⁻¹ (H M 1 (pos c) (exp (-x * gR D (i + 1))))
          (H M 2 (pos c) (exp (-x * gR D (i + 1)))) (H M 3 (pos c) (exp (-x * gR D (i + 1)))) := by
    intro i hi
    have hi' : i < G := mem_range.1 hi
    rw [hleft, hright i hi']
    have b0 := hbox i hi'.le true
    have b1 := hbox (i + 1) hi' true
    simp only [lowTerm]
    push_cast
    simp only [cast_Tq, cast_vq]
    refine sub_le_sub (T_mono (hlo0 i hi'.le) (hβr0 i hi') (by exact_mod_cast hul0) hul
      (val_nonneg _ _) (val_nonneg _ _) (val_nonneg _ _) (b0 1 (by simp)).1 (b0 2 (by simp)).1
      (b0 3 (by simp)).1) (T_mono (hlo0 (i + 1) hi') (hβr0 i hi') (inv_pos.2 hx).le huh
      ((val_nonneg _ _).trans (b1 1 (by simp)).1) ((val_nonneg _ _).trans (b1 2 (by simp)).1)
      ((val_nonneg _ _).trans (b1 3 (by simp)).1) (b1 1 (by simp)).2 (b1 2 (by simp)).2
      (b1 3 (by simp)).2)
  have hupT : ∀ i ∈ range G,
      T (αt i + βt i * gR D i) (βt i) x⁻¹ (H M 1 (neg c) (exp (-x * gR D i)))
          (H M 2 (neg c) (exp (-x * gR D i))) (H M 3 (neg c) (exp (-x * gR D i))) -
        T (αt i + βt i * gR D (i + 1)) (βt i) x⁻¹ (H M 1 (neg c) (exp (-x * gR D (i + 1))))
          (H M 2 (neg c) (exp (-x * gR D (i + 1)))) (H M 3 (neg c) (exp (-x * gR D (i + 1)))) ≤
        ((upTerm P D l2h LR ul uh boxes i : ℚ) : ℝ) := by
    intro i hi
    have hi' : i < G := mem_range.1 hi
    have htpi : tp i = i + 1 := by simp only [htp]; omega
    have hℓa0 : 0 ≤ αt i + βt i * gR D i :=
      (log_nonneg (hg1 i)).trans (hup i hi'.le _ (hg1 i))
    have hℓb0 : 0 ≤ αt i + βt i * gR D (i + 1) :=
      (log_nonneg (hg1 (i + 1))).trans (hup i hi'.le _ (hg1 (i + 1)))
    have hβt0 : 0 ≤ βt i := (inv_pos.2 (gR_pos hD _)).le
    have b0 := hbox i hi'.le false
    have b1 := hbox (i + 1) hi' false
    set ℓa : ℚ := lamHi D l2h LR (i + 1) - 1 + gQ D i / gQ D (i + 1) with hℓa
    set βq : ℚ := 1 / gQ D (i + 1) with hβq
    set ℓb : ℚ := lamHi D l2h LR (i + 1) with hℓb
    have hU : upTerm P D l2h LR ul uh boxes i =
        Tq ℓa βq uh (vq P (boxes.getD i default).n1h) (vq P (boxes.getD i default).n2h)
          (vq P (boxes.getD i default).n3h) -
        Tq ℓb βq ul (vq P (boxes.getD (i + 1) default).n1l)
          (vq P (boxes.getD (i + 1) default).n2l) (vq P (boxes.getD (i + 1) default).n3l) := rfl
    have e1 : ((ℓa : ℚ) : ℝ) = αt i + βt i * gR D i := by
      simp only [hℓa, hαt, hβt, htpi, ← hℓb]
      push_cast
      rw [cast_gQ, cast_gQ]
      ring
    have e2 : ((βq : ℚ) : ℝ) = βt i := by
      simp only [hβq, hβt, htpi]
      push_cast
      rw [cast_gQ, one_div]
    have e3 : ((ℓb : ℚ) : ℝ) = αt i + βt i * gR D (i + 1) := by
      simp only [hαt, hβt, htpi, ← hℓb]
      field_simp [(gR_pos hD (i + 1)).ne']
      ring
    rw [hU, Rat.cast_sub, cast_Tq, cast_Tq, cast_vq, cast_vq, cast_vq, cast_vq, cast_vq, cast_vq,
      e1, e2, e3]
    refine sub_le_sub (T_mono hℓa0 hβt0 (inv_pos.2 hx).le huh
      ((val_nonneg _ _).trans (b0 1 (by simp)).1) ((val_nonneg _ _).trans (b0 2 (by simp)).1)
      ((val_nonneg _ _).trans (b0 3 (by simp)).1) (b0 1 (by simp)).2 (b0 2 (by simp)).2
      (b0 3 (by simp)).2) (T_mono hℓb0 hβt0 (by exact_mod_cast hul0) hul (val_nonneg _ _)
      (val_nonneg _ _) (val_nonneg _ _) (b1 1 (by simp)).1 (b1 2 (by simp)).1 (b1 3 (by simp)).1)
  have htailT :
      T (αt G + βt G * gR D G) (βt G) x⁻¹ (H M 1 (neg c) (exp (-x * gR D G)))
          (H M 2 (neg c) (exp (-x * gR D G))) (H M 3 (neg c) (exp (-x * gR D G))) ≤
        ((tailTerm P D G l2h LR uh boxes : ℚ) : ℝ) := by
    have htpG : tp G = G := by simp only [htp]; omega
    have hℓ0 : 0 ≤ αt G + βt G * gR D G :=
      (log_nonneg (hg1 G)).trans (hup G le_rfl _ (hg1 G))
    have hβt0 : 0 ≤ βt G := (inv_pos.2 (gR_pos hD _)).le
    have b0 := hbox G le_rfl false
    set ℓq : ℚ := lamHi D l2h LR G with hℓq
    set βq : ℚ := 1 / gQ D G with hβq
    have hU : tailTerm P D G l2h LR uh boxes =
        Tq ℓq βq uh (vq P (boxes.getD G default).n1h) (vq P (boxes.getD G default).n2h)
          (vq P (boxes.getD G default).n3h) := rfl
    have e1 : ((ℓq : ℚ) : ℝ) = αt G + βt G * gR D G := by
      simp only [hαt, hβt, htpG, ← hℓq]
      field_simp [(gR_pos hD G).ne']
      ring
    have e2 : ((βq : ℚ) : ℝ) = βt G := by
      simp only [hβq, hβt, htpG]
      push_cast
      rw [cast_gQ, one_div]
    rw [hU, cast_Tq, cast_vq, cast_vq, cast_vq, e1, e2]
    exact T_mono hℓ0 hβt0 (inv_pos.2 hx).le huh ((val_nonneg _ _).trans (b0 1 (by simp)).1)
      ((val_nonneg _ _).trans (b0 2 (by simp)).1) ((val_nonneg _ _).trans (b0 3 (by simp)).1)
      (b0 1 (by simp)).2 (b0 2 (by simp)).2 (b0 3 (by simp)).2
  have hLB : ((certLB P D G l2l l2h LR ul uh boxes : ℚ) : ℝ) ≤
      ∑ m ∈ Icc 1 M, c m * K (m * x) := by
    refine le_trans ?_ hfin
    simp only [certLB]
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
  have htail := tail_ge hx hb hC M huh hq1R hqMR hq1
  have hsplit := (TauTrack.RankTwoTwist.summable_c_mul_K hx hb).sum_add_tsum_nat_add (M + 1)
  rw [← hsplit]
  have hrange : ∑ m ∈ range (M + 1), c m * K (m * x) = ∑ m ∈ Icc 1 M, c m * K (m * x) := by
    rw [range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ M + 1)]
    simp [hc0]
  rw [hrange]
  have hcert' : ((tailBound P M C' uh (powUp P wh 64 D) (powUp P wh 64 (D * (M + 1))) : ℚ) : ℝ)
      < ((certLB P D G l2l l2h LR ul uh boxes : ℚ) : ℝ) := by exact_mod_cast hcert
  linarith

end TauTrack.RankTwoTwist.Grid
