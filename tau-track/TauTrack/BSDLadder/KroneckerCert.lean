module

public import TauTrack.BSDLadder.X0ThreeEightyNineShells

/-!
# Kronecker certificates: coefficient identities of integral power series by one evaluation

Two devices that turn a statement about the first `N + 1` coefficients of power series built from
theta series of quaternary lattices into arithmetic on a few large integers, which the kernel
carries out with its native natural-number arithmetic.

## Shells from a packed histogram

For a quaternary form `f` and a box, `boxPow B N f b₀ b₁ b₂ b₃` is the sum of `B ^ (f x / 2)` over
the points `x` of the box with `0 ≤ f x ≤ 2N`, `f x` even. It is one pass over the box.

* `boxPow_eq_sum`: `boxPow B N (qf G) … = Σ_{m ≤ N} shellCount G … (2m) · Bᵐ`.
* `shellCount_eq_of_boxPow`: if `B` exceeds the number of points of the box, the shells are the
  base-`B` digits of that number: from `boxPow B N (qf G) … = pack B sh` (one kernel computation)
  follows `shellCount G … (2m) = sh[m]` for all `m ≤ N`.
* `agree_of_boxPow`: the consequence for the theta series `thetaZ389 k` of a lattice of level 389.

## Identities from one evaluation

For `A : ℤ⟦X⟧` put `ev B N A = Σ_{n ≤ N} aₙ Bⁿ` and `nu N A = Σ_{n ≤ N} |aₙ|`.

* `ev_mul_modEq`: `ev B N (A · A') ≡ ev B N A · ev B N A'` modulo `B ^ (N + 1)`.
* `nu_mul_le`: `nu N (A · A') ≤ nu N A · nu N A'`.
* `coeff_eq_zero_of_cert`: if `nu N S < B` and `B ^ (N + 1) ∣ ev B N S`, then the coefficients
  `q⁰, …, q^N` of `S` vanish.
* `Cert B N A e m` records `ev B N A ≡ e` and `nu N A ≤ m`; it is closed under sums, differences,
  products and integer multiples (`Cert.add`, `Cert.sub`, `Cert.mul`, `Cert.C_mul`), so a
  polynomial identity among series with known evaluations reduces to two integer facts:
  `B ^ (N + 1) ∣ e` and `m < B`.

This is Kronecker's substitution, with the `ℓ¹` bound in the place of a degree bound.
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BSDLadder.Kronecker

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Newform389
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## Sums over a box, in a form the kernel evaluates by structural recursion -/

/-- The sum of `p` over the integers `−b, …, b`, by structural recursion. -/
def sumZK (b : ℕ) (p : ℤ → ℕ) : ℕ := go (2 * b + 1) where
  /-- The partial sums. -/
  go : ℕ → ℕ
  | 0 => 0
  | k + 1 => go k + p ((k : ℤ) - b)

theorem sumZK_go_eq (b : ℕ) (p : ℤ → ℕ) (n : ℕ) :
    sumZK.go b p n = ∑ k ∈ Finset.range n, p ((k : ℤ) - b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumZK.go, ih, Finset.sum_range_succ]

theorem sumZK_eq (b : ℕ) (p : ℤ → ℕ) : sumZK b p = sumZ b p := by
  rw [sumZK, sumZK_go_eq, sumZ]

theorem sumZ_mul (b : ℕ) (p : ℤ → ℕ) (c : ℕ) : sumZ b p * c = sumZ b fun a ↦ p a * c := by
  rw [sumZ, sumZ, Finset.sum_mul]

theorem sum_sumZ_comm (s : Finset ℕ) (b : ℕ) (f : ℕ → ℤ → ℕ) :
    ∑ m ∈ s, sumZ b (f m) = sumZ b fun a ↦ ∑ m ∈ s, f m a := by
  simp only [sumZ]
  exact Finset.sum_comm

theorem sumZ_le (b : ℕ) (p : ℤ → ℕ) (c : ℕ) (h : ∀ a, p a ≤ c) : sumZ b p ≤ (2 * b + 1) * c := by
  rw [sumZ]
  calc ∑ k ∈ Finset.range (2 * b + 1), p ((k : ℤ) - b)
      ≤ ∑ _k ∈ Finset.range (2 * b + 1), c := Finset.sum_le_sum fun k _ ↦ h _
    _ = (2 * b + 1) * c := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem shellCount_le (G : Matrix (Fin 4) (Fin 4) ℤ) (b0 b1 b2 b3 : ℕ) (n : ℤ) :
    shellCount G b0 b1 b2 b3 n ≤ (2 * b0 + 1) * ((2 * b1 + 1) * ((2 * b2 + 1) * (2 * b3 + 1))) := by
  rw [shellCount]
  refine sumZ_le _ _ _ fun a ↦ sumZ_le _ _ _ fun b ↦ sumZ_le _ _ _ fun c ↦ ?_
  calc sumZ b3 (fun d ↦ if qf G a b c d = n then 1 else 0) ≤ (2 * b3 + 1) * 1 :=
        sumZ_le _ _ _ fun d ↦ by split_ifs <;> simp
    _ = 2 * b3 + 1 := mul_one _

/-! ## The packed histogram -/

/-- `B ^ (q / 2)` if `q` is even with `0 ≤ q ≤ 2N`, and `0` otherwise. -/
def gpow (B N : ℕ) (q : ℤ) : ℕ :=
  if 0 ≤ q ∧ q % 2 = 0 ∧ q ≤ 2 * (N : ℤ) then B ^ (q.toNat / 2) else 0

/-- The sum of `B ^ (f x / 2)` over the points of the box `|xᵢ| ≤ bᵢ` with `f x ≤ 2N`. -/
def boxPow (B N : ℕ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) (b0 b1 b2 b3 : ℕ) : ℕ :=
  sumZK b0 fun a ↦ sumZK b1 fun b ↦ sumZK b2 fun c ↦ sumZK b3 fun d ↦ gpow B N (f a b c d)

theorem sum_ite_mul_pow (B N : ℕ) (q : ℤ) :
    ∑ m ∈ Finset.range (N + 1), (if q = 2 * (m : ℤ) then 1 else 0) * B ^ m = gpow B N q := by
  rw [gpow]
  split_ifs with h
  · obtain ⟨h0, h2, hN⟩ := h
    have hq : q = 2 * ((q.toNat / 2 : ℕ) : ℤ) := by omega
    rw [Finset.sum_eq_single (q.toNat / 2)]
    · rw [ite_eq_left hq, one_mul]
    · intro m _ hne
      have : q ≠ 2 * (m : ℤ) := by omega
      rw [ite_eq_right this, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have : q ≠ 2 * (m : ℤ) := by
      intro e
      exact h ⟨by omega, by omega, by omega⟩
    rw [ite_eq_right this, zero_mul]

/-- **The packed histogram is the generating polynomial of the shells, evaluated at `B`.** -/
theorem boxPow_eq_sum (B N : ℕ) (G : Matrix (Fin 4) (Fin 4) ℤ) (b0 b1 b2 b3 : ℕ) :
    boxPow B N (qf G) b0 b1 b2 b3 =
      ∑ m ∈ Finset.range (N + 1), shellCount G b0 b1 b2 b3 (2 * (m : ℤ)) * B ^ m := by
  simp only [boxPow, sumZK_eq, shellCount, sumZ_mul, sum_sumZ_comm, sum_ite_mul_pow]

/-- Horner's rule: `Σ shᵢ Bⁱ`. -/
def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + B * pack B xs

theorem pack_eq_ofDigits (B : ℕ) (l : List ℕ) : pack B l = Nat.ofDigits B l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [pack, ih, Nat.ofDigits_cons]

theorem ofDigits_map_range (B : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    Nat.ofDigits B ((List.range n).map c) = ∑ m ∈ Finset.range n, c m * B ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ,
      List.length_map, List.length_range, List.map_singleton, Nat.ofDigits_singleton, mul_comm]

/-- **The shells are the digits of the packed histogram.** -/
theorem shellCount_eq_of_boxPow {B N : ℕ} (hB : 1 < B) (G : Matrix (Fin 4) (Fin 4) ℤ)
    (b0 b1 b2 b3 : ℕ) (sh : List ℕ) (hlen : sh.length = N + 1) (hsh : ∀ x ∈ sh, x < B)
    (hbox : (2 * b0 + 1) * ((2 * b1 + 1) * ((2 * b2 + 1) * (2 * b3 + 1))) < B)
    (h : boxPow B N (qf G) b0 b1 b2 b3 = pack B sh) (m : ℕ) (hm : m ≤ N) :
    shellCount G b0 b1 b2 b3 (2 * (m : ℤ)) = sh.getD m 0 := by
  set L : List ℕ := (List.range (N + 1)).map fun m : ℕ ↦ shellCount G b0 b1 b2 b3 (2 * (m : ℤ))
    with hL
  have hLlen : L.length = sh.length := by rw [hL, List.length_map, List.length_range, hlen]
  have hLlt : ∀ x ∈ L, x < B := by
    intro x hx
    rw [hL, List.mem_map] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact (shellCount_le G b0 b1 b2 b3 _).trans_lt hbox
  have hval : Nat.ofDigits B L = Nat.ofDigits B sh := by
    rw [hL, ofDigits_map_range, ← boxPow_eq_sum, h, pack_eq_ofDigits]
  have hEq : L = sh := Nat.ofDigits_inj_of_len_eq hB hLlen hLlt hsh hval
  have hm' : m < (List.range (N + 1)).length := by rw [List.length_range]; omega
  rw [← hEq, hL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm',
    List.getElem_range]
  rfl

/-- **The theta series of a lattice of level 389 up to `q^N`, from one packed histogram.** -/
theorem agree_of_boxPow {B N : ℕ} (hB : 1 < B) (c : Gram389) {k : ℕ} (hk : Gs k = c.G)
    (f : ℤ → ℤ → ℤ → ℤ → ℤ) (hf : ∀ a b c' d, qf c.G a b c' d = f a b c' d) (b0 b1 b2 b3 : ℕ)
    (sh : List ℕ) (hlen : sh.length = N + 1) (hsh : ∀ x ∈ sh, x < B)
    (hbox : (2 * b0 + 1) * ((2 * b1 + 1) * ((2 * b2 + 1) * (2 * b3 + 1))) < B)
    (hA : ∀ i, 0 ≤ c.A i i) (h0 : 2 * (N : ℤ) * c.A 0 0 < 389 * ((b0 : ℤ) + 1) ^ 2)
    (h1 : 2 * (N : ℤ) * c.A 1 1 < 389 * ((b1 : ℤ) + 1) ^ 2)
    (h2 : 2 * (N : ℤ) * c.A 2 2 < 389 * ((b2 : ℤ) + 1) ^ 2)
    (h3 : 2 * (N : ℤ) * c.A 3 3 < 389 * ((b3 : ℤ) + 1) ^ 2)
    (h : boxPow B N f b0 b1 b2 b3 = pack B sh) :
    AgreeTo N (thetaZ389 k) (zN sh) := by
  have hfun : qf c.G = f := by
    funext a b c' d
    exact hf a b c' d
  intro n hn
  have hn' : 2 * (n : ℤ) ≤ 2 * (N : ℤ) := by omega
  have hle (i : Fin 4) : 2 * (n : ℤ) * c.A i i ≤ 2 * (N : ℤ) * c.A i i :=
    mul_le_mul_of_nonneg_right hn' (hA i)
  rw [thetaZ389, coeff_mk, hk, c.rep_eq_shellCount _ b0 b1 b2 b3 ((hle 0).trans_lt h0)
    ((hle 1).trans_lt h1) ((hle 2).trans_lt h2) ((hle 3).trans_lt h3),
    shellCount_eq_of_boxPow hB c.G b0 b1 b2 b3 sh hlen hsh hbox (hfun ▸ h) n hn, zN]

/-! ## Evaluation and `ℓ¹` norm of a truncated series -/

/-- `Σ_{n ≤ N} aₙ Bⁿ`. -/
noncomputable def ev (B : ℤ) (N : ℕ) (A : ℤ⟦X⟧) : ℤ :=
  ∑ n ∈ Finset.range (N + 1), coeff n A * B ^ n

/-- `Σ_{n ≤ N} |aₙ|`. -/
noncomputable def nu (N : ℕ) (A : ℤ⟦X⟧) : ℤ := ∑ n ∈ Finset.range (N + 1), |coeff n A|

variable {B : ℤ} {N : ℕ} {A A' : ℤ⟦X⟧}

theorem ev_add (B : ℤ) (N : ℕ) (A A' : ℤ⟦X⟧) : ev B N (A + A') = ev B N A + ev B N A' := by
  simp only [ev, map_add, add_mul, Finset.sum_add_distrib]

theorem ev_sub (B : ℤ) (N : ℕ) (A A' : ℤ⟦X⟧) : ev B N (A - A') = ev B N A - ev B N A' := by
  simp only [ev, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem ev_C_mul (B : ℤ) (N : ℕ) (c : ℤ) (A : ℤ⟦X⟧) : ev B N (C c * A) = c * ev B N A := by
  simp only [ev, coeff_C_mul, mul_assoc, Finset.mul_sum]

theorem ev_eq_eval_trunc (B : ℤ) (N : ℕ) (A : ℤ⟦X⟧) :
    ev B N A = (trunc (N + 1) A).eval B := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt A N), ev]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [coeff_trunc, ite_eq_left (Finset.mem_range.mp hn)]

theorem eval_trunc_coe_modEq (B : ℤ) (N : ℕ) (p : Polynomial ℤ) :
    (trunc (N + 1) (p : ℤ⟦X⟧)).eval B ≡ p.eval B [ZMOD B ^ (N + 1)] := by
  have hdvd : (Polynomial.X : Polynomial ℤ) ^ (N + 1) ∣ p - trunc (N + 1) (p : ℤ⟦X⟧) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, ite_eq_left hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  have h := congrArg (Polynomial.eval B) hr
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  exact (Int.modEq_iff_dvd.mpr ⟨r.eval B, h⟩)

/-- **Evaluation is multiplicative modulo `B ^ (N + 1)`.** -/
theorem ev_mul_modEq (B : ℤ) (N : ℕ) (A A' : ℤ⟦X⟧) :
    ev B N (A * A') ≡ ev B N A * ev B N A' [ZMOD B ^ (N + 1)] := by
  rw [ev_eq_eval_trunc, ev_eq_eval_trunc, ev_eq_eval_trunc, ← trunc_trunc_mul_trunc,
    ← Polynomial.coe_mul, ← Polynomial.eval_mul]
  exact eval_trunc_coe_modEq B N _

theorem nu_nonneg (N : ℕ) (A : ℤ⟦X⟧) : 0 ≤ nu N A :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem abs_coeff_le_nu {n : ℕ} (hn : n ≤ N) (A : ℤ⟦X⟧) : |coeff n A| ≤ nu N A :=
  Finset.single_le_sum (f := fun n ↦ |coeff n A|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr (by omega))

theorem nu_add_le (N : ℕ) (A A' : ℤ⟦X⟧) : nu N (A + A') ≤ nu N A + nu N A' := by
  rw [nu, nu, nu, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ ↦ by rw [map_add]; exact abs_add_le _ _

theorem nu_sub_le (N : ℕ) (A A' : ℤ⟦X⟧) : nu N (A - A') ≤ nu N A + nu N A' := by
  rw [nu, nu, nu, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ ↦ by rw [map_sub]; exact abs_sub _ _

theorem nu_C_mul (N : ℕ) (c : ℤ) (A : ℤ⟦X⟧) : nu N (C c * A) = |c| * nu N A := by
  simp only [nu, coeff_C_mul, abs_mul, Finset.mul_sum]

/-- **The `ℓ¹` norm of the truncation is submultiplicative.** -/
theorem nu_mul_le (N : ℕ) (A A' : ℤ⟦X⟧) : nu N (A * A') ≤ nu N A * nu N A' := by
  classical
  set g : ℕ × ℕ → ℤ := fun p ↦ |coeff p.1 A| * |coeff p.2 A'| with hg
  set T : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦ p.1 + p.2 < N + 1 with hT
  have h1 : nu N (A * A') ≤ ∑ n ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g p := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [coeff_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ abs_mul _ _)
  have h2 : ∑ n ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g p = ∑ p ∈ T, g p := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.range (N + 1))
      (g := fun p ↦ p.1 + p.2) (fun p hp ↦ by
        rw [hT, Finset.mem_filter] at hp
        exact Finset.mem_range.mpr hp.2)]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    rw [Finset.mem_range] at hn
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, hT, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  have h3 : ∑ p ∈ T, g p ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), g p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h4 : ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), g p = nu N A * nu N A' := by
    rw [Finset.sum_product, nu, nu, Finset.sum_mul_sum]
  exact h1.trans (h2.trans_le (h3.trans_eq h4))

/-- **Coefficients vanish when the evaluation vanishes modulo `B ^ (N + 1)` and `B` exceeds the
`ℓ¹` norm.** -/
theorem coeff_eq_zero_of_ev {B : ℤ} {N : ℕ} {S : ℤ⟦X⟧} (hν : nu N S < B)
    (h : ev B N S ≡ 0 [ZMOD B ^ (N + 1)]) (n : ℕ) (hn : n ≤ N) : coeff n S = 0 := by
  have hB : 0 < B := (nu_nonneg N S).trans_lt hν
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hdvd : B ^ (n + 1) ∣ ev B N S :=
      (pow_dvd_pow B (by omega)).trans (Int.modEq_zero_iff_dvd.mp h)
    have hsplit : ev B N S = (∑ i ∈ Finset.range n, coeff i S * B ^ i) + coeff n S * B ^ n +
        ∑ i ∈ Finset.Ico (n + 1) (N + 1), coeff i S * B ^ i := by
      rw [ev, ← Finset.sum_range_succ, Finset.sum_range_add_sum_Ico _ (by omega)]
    have hlow : ∑ i ∈ Finset.range n, coeff i S * B ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [ih i hi (by omega), zero_mul]
    have hhigh : B ^ (n + 1) ∣ ∑ i ∈ Finset.Ico (n + 1) (N + 1), coeff i S * B ^ i :=
      Finset.dvd_sum fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        exact Dvd.dvd.mul_left (pow_dvd_pow B hi.1) _
    rw [hsplit, hlow, zero_add] at hdvd
    have hmid : B ^ (n + 1) ∣ coeff n S * B ^ n := (dvd_add_left hhigh).mp hdvd
    have hBn : B ^ n ≠ 0 := pow_ne_zero _ hB.ne'
    have hB1 : B ∣ coeff n S := by
      rw [pow_succ, mul_comm (B ^ n) B] at hmid
      exact (mul_dvd_mul_iff_right hBn).mp hmid
    exact Int.eq_zero_of_abs_lt_dvd hB1 ((abs_coeff_le_nu hn S).trans_lt hν)

/-! ## Certificates -/

/-- `ev B N A ≡ e` modulo `B ^ (N + 1)` and `nu N A ≤ m`. -/
def Cert (B : ℤ) (N : ℕ) (A : ℤ⟦X⟧) (e m : ℤ) : Prop :=
  ev B N A ≡ e [ZMOD B ^ (N + 1)] ∧ nu N A ≤ m

namespace Cert

variable {e e' m m' : ℤ}

theorem add (h : Cert B N A e m) (h' : Cert B N A' e' m') : Cert B N (A + A') (e + e') (m + m') :=
  ⟨by rw [ev_add]; exact h.1.add h'.1, (nu_add_le N A A').trans (add_le_add h.2 h'.2)⟩

theorem sub (h : Cert B N A e m) (h' : Cert B N A' e' m') : Cert B N (A - A') (e - e') (m + m') :=
  ⟨by rw [ev_sub]; exact h.1.sub h'.1, (nu_sub_le N A A').trans (add_le_add h.2 h'.2)⟩

theorem mul (h : Cert B N A e m) (h' : Cert B N A' e' m') : Cert B N (A * A') (e * e') (m * m') :=
  ⟨(ev_mul_modEq B N A A').trans (h.1.mul h'.1),
    (nu_mul_le N A A').trans
      (mul_le_mul h.2 h'.2 (nu_nonneg N A') ((nu_nonneg N A).trans h.2))⟩

theorem C_mul (c : ℤ) (h : Cert B N A e m) : Cert B N (C c * A) (c * e) (|c| * m) :=
  ⟨by rw [ev_C_mul]; exact h.1.mul_left c,
    by rw [nu_C_mul]; exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg c)⟩

theorem zero (B : ℤ) (N : ℕ) : Cert B N 0 0 0 :=
  ⟨by simp [ev], by simp [nu]⟩

/-- **The conclusion**: a certified series whose evaluation vanishes modulo `B ^ (N + 1)` and
whose bound is below `B` has vanishing coefficients `q⁰, …, q^N`. -/
theorem coeff_eq_zero (h : Cert B N A e m) (he : e % B ^ (N + 1) = 0) (hm : m < B) (n : ℕ)
    (hn : n ≤ N) : coeff n A = 0 :=
  coeff_eq_zero_of_ev (h.2.trans_lt hm)
    (h.1.trans (Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero he))) n hn

end Cert

/-! ## Certificates of a series given by a table -/

/-- Horner's rule over `ℤ`: `Σ shᵢ Bⁱ`. -/
def packI (B : ℤ) : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ) + B * packI B xs

/-- Horner's rule for the derivative: `Σ (i₀ + i) shᵢ Bⁱ`. -/
def packD (B : ℤ) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | i, x :: xs => (i : ℤ) * (x : ℤ) + B * packD B (i + 1) xs

theorem sum_getD_eq_packI (B : ℤ) (l : List ℕ) :
    ∑ n ∈ Finset.range l.length, ((l.getD n 0 : ℕ) : ℤ) * B ^ n = packI B l := by
  induction l with
  | nil => simp [packI]
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', packI, ← ih, Finset.mul_sum, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [List.getD_cons_succ, pow_succ]
      ring

theorem sum_getD_eq_packD (B : ℤ) (l : List ℕ) (i : ℕ) :
    ∑ n ∈ Finset.range l.length, ((i + n : ℕ) : ℤ) * ((l.getD n 0 : ℕ) : ℤ) * B ^ n =
      packD B i l := by
  induction l generalizing i with
  | nil => simp [packD]
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', packD, ← ih (i + 1), Finset.mul_sum, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [List.getD_cons_succ, pow_succ]
      push_cast
      ring

/-- A series with a table of non-negative coefficients: its certificate. -/
theorem cert_of_agree (B : ℤ) {N : ℕ} {A : ℤ⟦X⟧} {sh : List ℕ} (h : AgreeTo N A (zN sh))
    (hlen : sh.length = N + 1) : Cert B N A (packI B sh) (packI 1 sh) := by
  constructor
  · have hE : ev B N A = packI B sh := by
      rw [ev, ← sum_getD_eq_packI, hlen]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), zN]
    rw [hE]
  · rw [nu, ← sum_getD_eq_packI, hlen]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).le
    rw [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), zN, one_pow, mul_one, abs_of_nonneg
      (Int.natCast_nonneg _)]

/-- The certificate of `θA = q dA/dq` for a series with a table of non-negative coefficients. -/
theorem cert_theta_of_agree (B : ℤ) {N : ℕ} {A : ℤ⟦X⟧} {sh : List ℕ}
    (h : AgreeTo N A (zN sh)) (hlen : sh.length = N + 1) :
    Cert B N (Szpiro.Cartier.theta A) (packD B 0 sh) (packD 1 0 sh) := by
  constructor
  · have hE : ev B N (Szpiro.Cartier.theta A) = packD B 0 sh := by
      rw [ev, ← sum_getD_eq_packD, hlen]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Szpiro.Cartier.coeff_theta, h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), zN,
        zero_add]
    rw [hE]
  · rw [nu, ← sum_getD_eq_packD, hlen]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).le
    rw [Szpiro.Cartier.coeff_theta, h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), zN,
      zero_add, one_pow, mul_one, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    simp

end TauTrack.BSDLadder.Kronecker
