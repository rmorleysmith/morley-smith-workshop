/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.HeegnerDenom.PolyTruncPure
import TauTrack.PrimeLevel.PolyTruncExtraPure

/-!
# Zero-import fast Kronecker & modular-CRT polynomial zero checkers (`PolyTruncFast`)

Two pure `Init` zero-checkers extending `PolyTruncExtraPure.checkPolyZeroKron`:

1. `checkPolyZeroKronFast k eBound eEval`: separates the bound-estimation expression
   `eBound` (using `PolyExpr.addScale` trees so `boundPoly` never allocates big-integer
   lists) from the evaluation expression `eEval` (evaluating each linear combination
   at most once), cutting kernel work by 2×–4× with zero extra proof overhead.
2. `checkPolyZeroModKron m k e` + `allZeroT_of_allDvd_of_bound`: reduces scalars and
   leaves modulo `m` *before* evaluating linear combinations, then checks divisibility
   by `m` via Kronecker packing + signed base-`b` unpacking, and combines coprime
   moduli by CRT to certify `allZeroT k (evalPolyT k e) = true` at constant per-file
   memory regardless of scalar bit-width.
-/

namespace TauTrack.PrimeLevel.PolyTruncFast

open TauTrack.HeegnerDenom.PolyTruncPure
open TauTrack.PrimeLevel.PolyTruncExtraPure

/-! ## 1. Split bound/eval Kronecker zero checker -/

/-- Kronecker zero checker computing `boundPoly` on `eBound` and `evalPolyPackMod` on `eEval`. -/
def checkPolyZeroKronFast (k : Nat) (eBound eEval : PolyExpr) : Bool :=
  let halfNat : Nat := boundPoly k eBound + 1
  let base : Nat := 2 * halfNat
  let modulus : Int := ((base ^ k : Nat) : Int)
  (evalPolyPackMod base modulus k eEval % modulus == 0)

theorem checkPolyZeroKronFast_sound_getZ {k : Nat} (eBound eEval : PolyExpr)
    (heq : ∀ n < k, getZ (evalPolyT k eBound) n = getZ (evalPolyT k eEval) n)
    (h : checkPolyZeroKronFast k eBound eEval = true) :
    allZeroT k (evalPolyT k eEval) = true := by
  simp only [checkPolyZeroKronFast, beq_iff_eq] at h
  let halfNat : Nat := boundPoly k eBound + 1
  have hhalf : 0 < halfNat := Nat.succ_pos _
  have hdvd_mod : (((2 * halfNat) ^ k : Nat) : Int) ∣
      evalPolyPackMod (2 * halfNat) (((2 * halfNat) ^ k : Nat) : Int) k eEval :=
    Int.dvd_iff_emod_eq_zero.mpr h
  have hdvd_sub := dvd_evalPolyPackMod_sub_packInt (2 * halfNat) k eEval
  have hdvd_pack : (((2 * halfNat) ^ k : Nat) : Int) ∣
      (packInt ((2 * halfNat : Nat) : Int) k (evalPolyT k eEval) -
        packInt ((2 * halfNat : Nat) : Int) k []) := by
    obtain ⟨q1, hq1⟩ := hdvd_mod
    obtain ⟨q2, hq2⟩ := hdvd_sub
    refine ⟨q1 - q2, ?_⟩
    rw [packInt_nil, Int.sub_zero, Int.mul_sub]
    omega
  have hB : ∀ n < k, -(halfNat : Int) < getZ (evalPolyT k eEval) n ∧
      getZ (evalPolyT k eEval) n < (halfNat : Int) := fun n hn ↦ by
    have hb := boundPoly_sound k eBound n hn
    rw [heq n hn] at hb
    change -((boundPoly k eBound + 1 : Nat) : Int) < _ ∧ _ < ((boundPoly k eBound + 1 : Nat) : Int)
    omega
  have h0 : ∀ n < k, -(halfNat : Int) < getZ [] n ∧ getZ [] n < (halfNat : Int) := fun _ _ ↦ by
    simp only [getZ_nil]; omega
  exact allZeroT_of_forall_getZ k (evalPolyT k eEval)
    (forall_getZ_of_dvd_packInt_sub hhalf k (evalPolyT k eEval) [] hB h0 hdvd_pack)

theorem checkPolyZeroKronFast_sound {k : Nat} (eBound eEval : PolyExpr)
    (heq : evalPolyT k eBound = evalPolyT k eEval)
    (h : checkPolyZeroKronFast k eBound eEval = true) :
    allZeroT k (evalPolyT k eEval) = true :=
  checkPolyZeroKronFast_sound_getZ eBound eEval (fun n _ ↦ congrArg (fun l ↦ getZ l n) heq) h

/-! ## 2. Modular CRT zero checker -/

/-- All coefficients `0 .. k - 1` of `l` are divisible by `m`. -/
def AllDvd (m k : Nat) (l : List Int) : Prop :=
  ∀ n < k, (m : Int) ∣ getZ l n

/-- Pure `Init` Euclidean Bézout identity via `Nat.gcd` induction. -/
private theorem exists_int_bezout (a b : Nat) :
    ∃ x y : Int, x * (a : Int) + y * (b : Int) = (Nat.gcd a b : Int) := by
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    refine ⟨0, 1, ?_⟩
    simp
  | H1 a b ha ih =>
    obtain ⟨x, y, hxy⟩ := ih
    -- b % a = b - a * (b / a)
    refine ⟨y - x * ((b / a : Nat) : Int), x, ?_⟩
    have hdiv : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * ((b / a : Nat) : Int) := by
      have := Nat.div_add_mod b a
      omega
    have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
    rw [hgcd, ← hxy, hdiv]
    rw [Int.mul_sub, Int.sub_mul]
    have hc : x * ((a : Int) * ((b / a : Nat) : Int)) = x * ((b / a : Nat) : Int) * (a : Int) := by
      rw [Int.mul_comm (a : Int) ((b / a : Nat) : Int), ← Int.mul_assoc]
    rw [hc]
    omega

theorem allDvd_mul_of_coprime {m₁ m₂ k : Nat} {l : List Int}
    (hcop : Nat.gcd m₁ m₂ = 1) (h1 : AllDvd m₁ k l) (h2 : AllDvd m₂ k l) :
    AllDvd (m₁ * m₂) k l := fun n hn ↦ by
  obtain ⟨q1, hq1⟩ := h1 n hn
  obtain ⟨q2, hq2⟩ := h2 n hn
  obtain ⟨x, y, hxy⟩ := exists_int_bezout m₁ m₂
  rw [hcop] at hxy
  refine ⟨y * q1 + x * q2, ?_⟩
  rw [Int.natCast_mul]
  have hcomb : getZ l n = (x * (m₁ : Int) + y * (m₂ : Int)) * getZ l n := by
    rw [hxy]; simp
  rw [hcomb, Int.add_mul]
  have t1 : x * (m₁ : Int) * getZ l n = (m₁ : Int) * (m₂ : Int) * (x * q2) := by
    rw [hq2]
    calc x * (m₁ : Int) * ((m₂ : Int) * q2)
        = (m₁ : Int) * x * ((m₂ : Int) * q2) := by rw [Int.mul_comm x (m₁ : Int)]
      _ = (m₁ : Int) * (x * ((m₂ : Int) * q2)) := by rw [Int.mul_assoc]
      _ = (m₁ : Int) * ((m₂ : Int) * (x * q2)) := by
          rw [← Int.mul_assoc x (m₂ : Int) q2, Int.mul_comm x (m₂ : Int), Int.mul_assoc]
      _ = (m₁ : Int) * (m₂ : Int) * (x * q2) := by rw [← Int.mul_assoc]
  have t2 : y * (m₂ : Int) * getZ l n = (m₁ : Int) * (m₂ : Int) * (y * q1) := by
    rw [hq1]
    calc y * (m₂ : Int) * ((m₁ : Int) * q1)
        = (m₂ : Int) * y * ((m₁ : Int) * q1) := by rw [Int.mul_comm y (m₂ : Int)]
      _ = (m₂ : Int) * (y * ((m₁ : Int) * q1)) := by rw [Int.mul_assoc]
      _ = (m₂ : Int) * ((m₁ : Int) * (y * q1)) := by
          rw [← Int.mul_assoc y (m₁ : Int) q1, Int.mul_comm y (m₁ : Int), Int.mul_assoc]
      _ = (m₂ : Int) * (m₁ : Int) * (y * q1) := by rw [← Int.mul_assoc]
      _ = (m₁ : Int) * (m₂ : Int) * (y * q1) := by rw [Int.mul_comm (m₂ : Int) (m₁ : Int)]
  rw [t1, t2, ← Int.mul_add, Int.add_comm]

theorem allZeroT_of_allDvd_of_bound {M k : Nat} {e : PolyExpr}
    (hB : boundPoly k e < M) (hd : AllDvd M k (evalPolyT k e)) :
    allZeroT k (evalPolyT k e) = true :=
  allZeroT_of_forall_getZ k (evalPolyT k e) fun n hn ↦ by
    have hb := boundPoly_sound k e n hn
    obtain ⟨q, hq⟩ := hd n hn
    have hlt : -((M : Nat) : Int) < getZ (evalPolyT k e) n ∧
        getZ (evalPolyT k e) n < ((M : Nat) : Int) := by omega
    rw [hq] at hlt
    have hq0 : q = 0 := by
      by_cases hqp : 0 < q
      · have h1 : (M : Int) * 1 ≤ (M : Int) * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · by_cases hqn : q < 0
        · have h1 : (M : Int) * q ≤ (M : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          rw [Int.mul_neg, Int.mul_one] at h1
          omega
        · omega
    rw [hq, hq0, Int.mul_zero]

/-- Reduce every entry of `l` modulo `m` on `0 .. k - 1`. -/
def modListT (m : Int) : Nat → List Int → List Int
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => (x % m) :: modListT m k xs

theorem getZ_modListT (m : Int) : ∀ (k : Nat) (l : List Int) (n : Nat), n < k →
    getZ (modListT m k l) n = getZ l n % m := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro l n hn
    cases l with
    | nil => simp [modListT]
    | cons x xs =>
      cases n with
      | zero => rfl
      | succ n' => exact ih xs n' (by omega)

/-- Truncated fused multiply-add `(s * a + b) mod m`, reducing scalar `s` first. -/
def addScaleModT (m s : Int) (k : Nat) (a b : List Int) : List Int :=
  let sm := s % m
  go sm k a b
where
  go (sm : Int) : Nat → List Int → List Int → List Int
    | 0, _, _ => []
    | k + 1, [], ys => modListT m (k + 1) ys
    | k + 1, x :: xs, [] => ((sm * (x % m)) % m) :: go sm k xs []
    | k + 1, x :: xs, y :: ys => ((sm * (x % m) + y) % m) :: go sm k xs ys

private theorem getZ_addScaleModT_go (m s : Int) : ∀ (k : Nat) (a b : List Int) (n : Nat), n < k →
    getZ (addScaleModT.go m (s % m) k a b) n % m = (s * getZ a n + getZ b n) % m := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro a b n hn
    cases a with
    | nil =>
      rw [addScaleModT.go, getZ_modListT m (k + 1) b n hn, Int.emod_emod]
      simp
    | cons x xs =>
      cases b with
      | nil =>
        cases n with
        | zero =>
          simp only [addScaleModT.go, getZ_cons_zero, getZ_nil, Int.add_zero, Int.emod_emod,
            Int.mul_emod]
        | succ n' =>
          simp only [addScaleModT.go, getZ_cons_succ, getZ_nil]
          exact ih xs [] n' (by omega)
      | cons y ys =>
        cases n with
        | zero =>
          simp only [addScaleModT.go, getZ_cons_zero, Int.emod_emod]
          rw [Int.add_emod, Int.mul_emod, Int.emod_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
        | succ n' =>
          simp only [addScaleModT.go, getZ_cons_succ]
          exact ih xs ys n' (by omega)

theorem getZ_addScaleModT (m s : Int) (k : Nat) (a b : List Int) (n : Nat) (hn : n < k) :
    getZ (addScaleModT m s k a b) n % m = (s * getZ a n + getZ b n) % m :=
  getZ_addScaleModT_go m s k a b n hn

private theorem addScaleModT_go_nonneg_lt (m sm : Int) (hm : 0 < m) :
    ∀ (k : Nat) (a b : List Int) (n : Nat), n < k →
      0 ≤ getZ (addScaleModT.go m sm k a b) n ∧ getZ (addScaleModT.go m sm k a b) n < m := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro a b n hn
    cases a with
    | nil =>
      rw [addScaleModT.go, getZ_modListT m (k + 1) b n hn]
      exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
    | cons x xs =>
      cases b with
      | nil =>
        cases n with
        | zero =>
          simp only [addScaleModT.go, getZ_cons_zero]
          exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
        | succ n' =>
          simp only [addScaleModT.go, getZ_cons_succ]
          exact ih xs [] n' (by omega)
      | cons y ys =>
        cases n with
        | zero =>
          simp only [addScaleModT.go, getZ_cons_zero]
          exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
        | succ n' =>
          simp only [addScaleModT.go, getZ_cons_succ]
          exact ih xs ys n' (by omega)

/-- Add two lists mod `m`. -/
def addModT (m : Int) : Nat → List Int → List Int → List Int
  | 0, _, _ => []
  | _ + 1, [], [] => []
  | k + 1, x :: xs, [] => (x % m) :: addModT m k xs []
  | k + 1, [], y :: ys => (y % m) :: addModT m k [] ys
  | k + 1, x :: xs, y :: ys => ((x + y) % m) :: addModT m k xs ys

theorem getZ_addModT (m : Int) : ∀ (k : Nat) (a b : List Int) (n : Nat), n < k →
    getZ (addModT m k a b) n % m = (getZ a n + getZ b n) % m := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro a b n hn
    cases a with
    | nil =>
      cases b with
      | nil => simp [addModT]
      | cons y ys =>
        cases n with
        | zero => simp [addModT]
        | succ n' => simpa [addModT] using ih [] ys n' (by omega)
    | cons x xs =>
      cases b with
      | nil =>
        cases n with
        | zero => simp [addModT]
        | succ n' => simpa [addModT] using ih xs [] n' (by omega)
      | cons y ys =>
        cases n with
        | zero => simp [addModT]
        | succ n' => exact ih xs ys n' (by omega)

/-- Evaluate a linear-combination `PolyExpr` (made of `.leaf`, `.addScale`, `.add`) mod `m`
directly as a `List Int` of entries in `[0, m)`. -/
def evalLinModT (m : Int) (k : Nat) : PolyExpr → List Int
  | .leaf l => modListT m k l
  | .addScale s e1 e2 =>
      match e1 with
      | .leaf l => addScaleModT m s k l (evalLinModT m k e2)
      | _ => addScaleModT m s k (evalLinModT m k e1) (evalLinModT m k e2)
  | .add e1 e2 => addModT m k (evalLinModT m k e1) (evalLinModT m k e2)
  | .sub e1 e2 => modListT m k (evalPolyT k (.sub e1 e2))
  | .neg e1 => modListT m k (evalPolyT k (.neg e1))
  | .scale s e1 => modListT m k (evalPolyT k (.scale s e1))
  | .mul e1 e2 => modListT m k (evalPolyT k (.mul e1 e2))
  | .shift d e1 => modListT m k (evalPolyT k (.shift d e1))

theorem getZ_evalLinModT (m : Int) (k : Nat) : ∀ (e : PolyExpr) (n : Nat), n < k →
    getZ (evalLinModT m k e) n % m = getZ (evalPolyT k e) n % m := by
  intro e
  induction e with
  | leaf l =>
    intro n hn
    rw [evalLinModT, evalPolyT, getZ_modListT m k l n hn, Int.emod_emod]
  | add e1 e2 ih1 ih2 =>
    intro n hn
    rw [evalLinModT, evalPolyT, getZ_addModT m k _ _ n hn, getZ_addT k _ _ n hn,
      Int.add_emod, ih1 n hn, ih2 n hn, ← Int.add_emod]
  | addScale s e1 e2 ih1 ih2 =>
    intro n hn
    have h_nonleaf : ∀ (e1' : PolyExpr),
        (∀ n < k, getZ (evalLinModT m k e1') n % m = getZ (evalPolyT k e1') n % m) →
        getZ (addScaleModT m s k (evalLinModT m k e1') (evalLinModT m k e2)) n % m =
          getZ (evalPolyT k (.addScale s e1' e2)) n % m := fun e1' h1 ↦ by
      rw [evalPolyT, getZ_addScaleModT m s k _ _ n hn, getZ_addScaleT s k _ _ n hn,
        Int.add_emod, Int.mul_emod, h1 n hn, ih2 n hn, ← Int.mul_emod, ← Int.add_emod]
    cases e1 with
    | leaf l =>
      rw [evalLinModT, evalPolyT, evalPolyT, getZ_addScaleModT m s k l _ n hn,
        getZ_addScaleT s k l _ n hn, Int.add_emod, ih2 n hn, ← Int.add_emod]
    | add a b => exact h_nonleaf (.add a b) ih1
    | sub a b => exact h_nonleaf (.sub a b) ih1
    | neg a => exact h_nonleaf (.neg a) ih1
    | scale c a => exact h_nonleaf (.scale c a) ih1
    | addScale c a b => exact h_nonleaf (.addScale c a b) ih1
    | mul a b => exact h_nonleaf (.mul a b) ih1
    | shift d a => exact h_nonleaf (.shift d a) ih1
  | sub e1 e2 _ _ =>
    intro n hn
    rw [evalLinModT, getZ_modListT m k _ n hn, Int.emod_emod]
  | neg e1 _ =>
    intro n hn
    rw [evalLinModT, getZ_modListT m k _ n hn, Int.emod_emod]
  | scale s e1 _ =>
    intro n hn
    rw [evalLinModT, getZ_modListT m k _ n hn, Int.emod_emod]
  | mul e1 e2 _ _ =>
    intro n hn
    rw [evalLinModT, getZ_modListT m k _ n hn, Int.emod_emod]
  | shift d e1 _ =>
    intro n hn
    rw [evalLinModT, getZ_modListT m k _ n hn, Int.emod_emod]

/-- Replace every top-level leaf/linear-combination child of an outer polynomial expression
with its mod-`m` reduced version (reducing big scalars before touching lists). -/
def reduceExprMod (m : Nat) (k : Nat) : PolyExpr → PolyExpr
  | .leaf l => .leaf (modListT (m : Int) k l)
  | .addScale s e1 e2 => .leaf (evalLinModT (m : Int) k (.addScale s e1 e2))
  | .add e1 e2 => .add (reduceExprMod m k e1) (reduceExprMod m k e2)
  | .sub e1 e2 => .sub (reduceExprMod m k e1) (reduceExprMod m k e2)
  | .neg e => .neg (reduceExprMod m k e)
  | .scale s e => .scale (s % (m : Int)) (reduceExprMod m k e)
  | .mul e1 e2 => .mul (reduceExprMod m k e1) (reduceExprMod m k e2)
  | .shift d e => .shift d (reduceExprMod m k e)

private theorem sumRangeInt_emod (m : Int) (f g : Nat → Int) :
    ∀ n : Nat, (∀ i < n, f i % m = g i % m) →
      sumRangeInt f n % m = sumRangeInt g n % m := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [sumRangeInt, sumRangeInt, Int.add_emod, ih (fun i hi ↦ h i (by omega)), h n (by omega),
      ← Int.add_emod]

theorem getZ_evalPolyT_reduceExprMod (m k : Nat) : ∀ (e : PolyExpr) (n : Nat), n < k →
    getZ (evalPolyT k (reduceExprMod m k e)) n % (m : Int) = getZ (evalPolyT k e) n % (m : Int) := by
  intro e
  induction e with
  | leaf l =>
    intro n hn
    rw [reduceExprMod, evalPolyT, evalPolyT, getZ_modListT (m : Int) k l n hn, Int.emod_emod]
  | addScale s e1 e2 _ _ =>
    intro n hn
    rw [reduceExprMod, evalPolyT]
    exact getZ_evalLinModT (m : Int) k (.addScale s e1 e2) n hn
  | add e1 e2 ih1 ih2 =>
    intro n hn
    rw [reduceExprMod, evalPolyT, evalPolyT, getZ_addT k _ _ n hn, getZ_addT k _ _ n hn,
      Int.add_emod, ih1 n hn, ih2 n hn, ← Int.add_emod]
  | sub e1 e2 ih1 ih2 =>
    intro n hn
    rw [reduceExprMod, evalPolyT, evalPolyT, getZ_subT k _ _ n hn, getZ_subT k _ _ n hn,
      Int.sub_emod, ih1 n hn, ih2 n hn, ← Int.sub_emod]
  | neg e1 ih =>
    intro n hn
    rw [reduceExprMod, evalPolyT, evalPolyT, getZ_negT k _ n hn, getZ_negT k _ n hn]
    have h1 := ih n hn
    -- (-a) % m = (-b) % m from a % m = b % m
    have hdvd : (m : Int) ∣ (getZ (evalPolyT k (reduceExprMod m k e1)) n - getZ (evalPolyT k e1) n) := by
      refine Int.dvd_iff_emod_eq_zero.mpr ?_
      rw [Int.sub_emod, h1, Int.sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := hdvd
    have hneg : -getZ (evalPolyT k (reduceExprMod m k e1)) n =
        -getZ (evalPolyT k e1) n + (m : Int) * (-q) := by
      rw [Int.mul_neg]; omega
    rw [hneg, Int.add_mul_emod_self_left]
  | scale s e1 ih =>
    intro n hn
    rw [reduceExprMod, evalPolyT, evalPolyT, getZ_scaleT _ k _ n hn, getZ_scaleT _ k _ n hn,
      Int.mul_emod, Int.emod_emod, ih n hn, ← Int.mul_emod]
  | mul e1 e2 ih1 ih2 =>
    intro n hn
    rw [reduceExprMod, evalPolyT, evalPolyT, getZ_mulT k _ _ n hn, getZ_mulT k _ _ n hn]
    refine sumRangeInt_emod (m : Int) _ _ (n + 1) fun i hi ↦ ?_
    rw [Int.mul_emod, ih1 i (by omega), ih2 (n - i) (by omega), ← Int.mul_emod]
  | shift d e1 ih =>
    intro n hn
    rw [reduceExprMod, evalPolyT, evalPolyT, getZ_shiftT k d _ n hn, getZ_shiftT k d _ n hn]
    split
    · rfl
    · exact ih (n - d) (by omega)

/-- Unpack the `k` centered base-`2 * halfNat` digits of `v` and check each is divisible by `m`. -/
def unpackAllDvdMod (m : Int) (halfNat : Nat) : Nat → Int → Bool
  | 0, _ => true
  | k + 1, v =>
      let b : Int := ((2 * halfNat : Nat) : Int)
      let r0 := v % b
      let d := if r0 < (halfNat : Int) then r0 else r0 - b
      let q := (v - d) / b
      (d % m == 0) && unpackAllDvdMod m halfNat k q

theorem unpackAllDvdMod_sound (m : Int) {halfNat : Nat} (hhalf : 0 < halfNat) :
    ∀ (k : Nat) (l : List Int) (v : Int),
      (∀ n < k, -(halfNat : Int) < getZ l n ∧ getZ l n < (halfNat : Int)) →
      (((2 * halfNat) ^ k : Nat) : Int) ∣ (v - packInt ((2 * halfNat : Nat) : Int) k l) →
      unpackAllDvdMod m halfNat k v = true →
      ∀ n < k, m ∣ getZ l n := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ hn; omega
  | succ k ih =>
    intro l v hB hdvd hunp n hn
    unfold unpackAllDvdMod at hunp
    simp only [Bool.and_eq_true, beq_iff_eq] at hunp
    let b : Int := ((2 * halfNat : Nat) : Int)
    let r0 : Int := v % b
    let d : Int := if r0 < (halfNat : Int) then r0 else r0 - b
    let q : Int := (v - d) / b
    have hbpos : (0 : Int) < b := by omega
    have hr0_lo : 0 ≤ r0 := Int.emod_nonneg v (by omega)
    have hr0_hi : r0 < b := Int.emod_lt_of_pos v hbpos
    have hd_rng : -(halfNat : Int) ≤ d ∧ d < (halfNat : Int) := by
      dsimp only [d]
      split <;> omega
    have hvd : b ∣ (v - d) := by
      have hsub : v - r0 = b * (v / b) := by
        have := Int.emod_def v b
        omega
      dsimp only [d]
      split
      · exact ⟨v / b, hsub⟩
      · refine ⟨v / b + 1, ?_⟩
        rw [Int.mul_add, Int.mul_one]; omega
    have hbq : v - d = b * q := by
      obtain ⟨t, ht⟩ := hvd
      have hq_eq : q = t := by
        dsimp only [q]
        rw [ht, Int.mul_ediv_cancel_left t (by omega)]
      rw [hq_eq, ht]
    have hpack : packInt b (k + 1) l = getZ l 0 + b * packInt b k (l.drop 1) := by
      cases l with
      | nil => simp [packInt]
      | cons x xs => rfl
    have hbpow : (((2 * halfNat) ^ (k + 1) : Nat) : Int) = b * (((2 * halfNat) ^ k : Nat) : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm]
    obtain ⟨w, hw⟩ := hdvd
    rw [hbpow, hpack] at hw
    -- b divides (v - getZ l 0) and (v - d), hence b divides (d - getZ l 0)
    have hd_sub : d - getZ l 0 = b * (packInt b k (l.drop 1) + (((2 * halfNat) ^ k : Nat) : Int) * w - q) := by
      rw [Int.mul_sub, Int.mul_add, ← Int.mul_assoc]
      omega
    have h0B := hB 0 (Nat.succ_pos k)
    have hdiff_rng : -b < d - getZ l 0 ∧ d - getZ l 0 < b := by omega
    have hd_eq : d = getZ l 0 := by
      let t := packInt b k (l.drop 1) + (((2 * halfNat) ^ k : Nat) : Int) * w - q
      change d - getZ l 0 = b * t at hd_sub
      have ht0 : t = 0 := by
        by_cases htp : 0 < t
        · have h1 := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ t by omega) (by omega : (0 : Int) ≤ b)
          rw [Int.mul_one] at h1
          omega
        · by_cases htn : t < 0
          · have h1 := Int.mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (by omega : (0 : Int) ≤ b)
            rw [Int.mul_neg, Int.mul_one] at h1
            omega
          · omega
      rw [ht0, Int.mul_zero] at hd_sub
      omega
    cases n with
    | zero =>
      rw [← hd_eq]
      exact Int.dvd_iff_emod_eq_zero.mpr hunp.1
    | succ m' =>
      have hq_dvd : (((2 * halfNat) ^ k : Nat) : Int) ∣ (q - packInt b k (l.drop 1)) := by
        refine ⟨w, ?_⟩
        have hbne : b ≠ 0 := by omega
        have hmul : b * (q - packInt b k (l.drop 1)) = b * ((((2 * halfNat) ^ k : Nat) : Int) * w) := by
          rw [Int.mul_sub, ← Int.mul_assoc]
          omega
        exact Int.eq_of_mul_eq_mul_left hbne hmul
      have hB' : ∀ j < k, -(halfNat : Int) < getZ (l.drop 1) j ∧ getZ (l.drop 1) j < (halfNat : Int) :=
        fun j hj ↦ by
          rw [getZ_drop]
          have : 1 + j = j + 1 := by omega
          rw [this]
          exact hB (j + 1) (by omega)
      have hres := ih (l.drop 1) q hB' hq_dvd hunp.2 m' (by omega)
      rw [getZ_drop] at hres
      have : 1 + m' = m' + 1 := by omega
      rwa [this] at hres

/-- Modular Kronecker checker for `AllDvd m k (evalPolyT k e)`:
reduces `e` modulo `m` first (shrinking all scalars to `< m`), packs at the tiny reduced
Kronecker base, and checks every unpacked digit is divisible by `m`. -/
def checkPolyZeroModKron (m k : Nat) (e : PolyExpr) : Bool :=
  let er := reduceExprMod m k e
  let halfNat : Nat := boundPoly k er + 1
  let base : Nat := 2 * halfNat
  let modulus : Int := ((base ^ k : Nat) : Int)
  let v := evalPolyPackMod base modulus k er
  unpackAllDvdMod (m : Int) halfNat k v

theorem checkPolyZeroModKron_sound {m k : Nat} (e : PolyExpr)
    (h : checkPolyZeroModKron m k e = true) :
    AllDvd m k (evalPolyT k e) := by
  unfold checkPolyZeroModKron at h
  dsimp only at h
  let er := reduceExprMod m k e
  let halfNat : Nat := boundPoly k er + 1
  have hhalf : 0 < halfNat := Nat.succ_pos _
  have hdvd_sub := dvd_evalPolyPackMod_sub_packInt (2 * halfNat) k er
  have hB : ∀ n < k, -(halfNat : Int) < getZ (evalPolyT k er) n ∧
      getZ (evalPolyT k er) n < (halfNat : Int) := fun n hn ↦ by
    have hb := boundPoly_sound k er n hn
    change -((boundPoly k er + 1 : Nat) : Int) < _ ∧ _ < ((boundPoly k er + 1 : Nat) : Int)
    omega
  have hd_er := unpackAllDvdMod_sound (m : Int) hhalf k (evalPolyT k er)
    (evalPolyPackMod (2 * halfNat) (((2 * halfNat) ^ k : Nat) : Int) k er) hB hdvd_sub h
  intro n hn
  have hmod := getZ_evalPolyT_reduceExprMod m k e n hn
  have h0 : getZ (evalPolyT k er) n % (m : Int) = 0 := Int.dvd_iff_emod_eq_zero.mp (hd_er n hn)
  exact Int.dvd_iff_emod_eq_zero.mpr (hmod.symm.trans h0)

end TauTrack.PrimeLevel.PolyTruncFast
