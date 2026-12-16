import TauTrack.TernarySplit.Gross389Cert

/-!
# Gross's ternary relation for 389a1, through weight 2 and Sturm's bound

Let `S_0, …, S_32` be Gross's ternary lattices at 389 (`TernarySplit/Gross389Forms.lean`) and `φ`
the 389a1 vector, the kernel of `B(2) + 2`, with weights `w_i = |O_i^×|/2`.

* `grossRelation389`: **Gross's ternary relation for 389a1**, as an identity in `ℤ⟦q⟧`:
  `θ_{S_4} + θ_{S_8} + θ_{S_13} + θ_{S_15} + θ_{S_18} + θ_{S_24} + θ_{S_31}
    = θ_{S_3} + θ_{S_9} + θ_{S_10} + θ_{S_14} + θ_{S_23} + θ_{S_27} + θ_{S_29}`.
  Seven ternary theta series sum to seven others; the fourteen lattices are the representatives
  of the theta classes on which `Σ_{i ∈ class} φ_i/w_i ≠ 0` (it is `±2`).
* `grossRelation389_R`: the same for the counts `R_S(n)`, every `n`.
* `grossRelation389_classes`: **`Σ_i (φ_i/w_i)·R_{S_i}(n) = 0` for every `n`**, over the 33 classes.

Proof. `S_t ⊕ ⟨1⟩` is an `EvenQuatGram 3112` for each of the fourteen (`quat389_t`). The weight-2
form `Σ θ_{S_t ⊕ 1} − Σ θ_{S_s ⊕ 1} = (Σ θ_{S_t} − Σ θ_{S_s})·θ₁` lies in `M₂(Γ₀(3112))`, and
`[SL₂(ℤ) : Γ₀(3112)] = 12·390 = 4680` (`index_Gamma0_3112`), so Sturm's bound is `780`
(`Weight2.ternary_relation_of_sturm`). The coefficients to `q^780` come from fourteen packed
histograms (`TernarySplit/Gross389Cert.lean`) and one comparison of two integers
(`pack_sum_eq`); then divide by `θ₁`.

Gross (1987) attaches to a newform `f` of prime level `p` the weight-`3/2` form
`g_f = Σ (φ_i/w_i) θ_{S_i}`, and shows that it is non-zero if and only if `L(f, 1) ≠ 0`. For
389a1 the sign is `+1` and the rank is 2, so `L(f, 1) = 0` and `g_f = 0`. Here that vanishing is
proved as a finite identity among lattices; the classical theorem is not used.

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987);
J. Sturm (1987); the weight-2 route `θ_S·θ₁ = θ_{S ⊕ 1}` in place of a half-integral-weight bound.
-/

open PowerSeries
open scoped BigOperators

namespace TauTrack.TernarySplit.Gross389

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit TauTrack.GrossZagier
open TauTrack.TernarySplit.Weight2 TauTrack.BSDLadder.Kronecker

/-! ## The fourteen representatives -/

/-- The seven classes of weight `+2`. -/
def SP : Fin 7 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![S389_4, S389_8, S389_13, S389_15, S389_18, S389_24, S389_31]

/-- The seven classes of weight `−2`. -/
def SQ : Fin 7 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![S389_3, S389_9, S389_10, S389_14, S389_23, S389_27, S389_29]

/-- `S ⊕ ⟨1⟩` for the classes of weight `+2`. -/
def cP : Fin 7 → EvenQuatGram 3112 :=
  ![quat389_4, quat389_8, quat389_13, quat389_15, quat389_18, quat389_24, quat389_31]

/-- `S ⊕ ⟨1⟩` for the classes of weight `−2`. -/
def cQ : Fin 7 → EvenQuatGram 3112 :=
  ![quat389_3, quat389_9, quat389_10, quat389_14, quat389_23, quat389_27, quat389_29]

def bP : Fin 7 → ℕ × ℕ × ℕ :=
  ![box389_4, box389_8, box389_13, box389_15, box389_18, box389_24, box389_31]

def bQ : Fin 7 → ℕ × ℕ × ℕ :=
  ![box389_3, box389_9, box389_10, box389_14, box389_23, box389_27, box389_29]

def tP : Fin 7 → List ℕ :=
  ![table389_4, table389_8, table389_13, table389_15, table389_18, table389_24, table389_31]

def tQ : Fin 7 → List ℕ :=
  ![table389_3, table389_9, table389_10, table389_14, table389_23, table389_27, table389_29]

theorem qf_cP (t : Fin 7) (a b e d : ℤ) :
    qf (cP t).G a b e d = 2 * (tf (SP t) a b e + d ^ 2) := by
  fin_cases t
  exacts [qf_quat389_4 a b e d, qf_quat389_8 a b e d, qf_quat389_13 a b e d,
    qf_quat389_15 a b e d, qf_quat389_18 a b e d, qf_quat389_24 a b e d, qf_quat389_31 a b e d]

theorem qf_cQ (t : Fin 7) (a b e d : ℤ) :
    qf (cQ t).G a b e d = 2 * (tf (SQ t) a b e + d ^ 2) := by
  fin_cases t
  exacts [qf_quat389_3 a b e d, qf_quat389_9 a b e d, qf_quat389_10 a b e d,
    qf_quat389_14 a b e d, qf_quat389_23 a b e d, qf_quat389_27 a b e d, qf_quat389_29 a b e d]

theorem ternPow_P (t : Fin 7) :
    ternPow 4096 780 (tf (SP t)) (bP t).1 (bP t).2.1 (bP t).2.2 = pack 4096 (tP t) := by
  fin_cases t
  exacts [ternPow389_4, ternPow389_8, ternPow389_13, ternPow389_15, ternPow389_18, ternPow389_24,
    ternPow389_31]

theorem ternPow_Q (t : Fin 7) :
    ternPow 4096 780 (tf (SQ t)) (bQ t).1 (bQ t).2.1 (bQ t).2.2 = pack 4096 (tQ t) := by
  fin_cases t
  exacts [ternPow389_3, ternPow389_9, ternPow389_10, ternPow389_14, ternPow389_23, ternPow389_27,
    ternPow389_29]

theorem ternCount_P {n : ℕ} (hn : n ≤ 780) (t : Fin 7) :
    R (SP t) n = ternCount (SP t) (bP t).1 (bP t).2.1 (bP t).2.2 n := by
  fin_cases t
  exacts [ternCount389_4 hn, ternCount389_8 hn, ternCount389_13 hn, ternCount389_15 hn,
    ternCount389_18 hn, ternCount389_24 hn, ternCount389_31 hn]

theorem ternCount_Q {n : ℕ} (hn : n ≤ 780) (t : Fin 7) :
    R (SQ t) n = ternCount (SQ t) (bQ t).1 (bQ t).2.1 (bQ t).2.2 n := by
  fin_cases t
  exacts [ternCount389_3 hn, ternCount389_9 hn, ternCount389_10 hn, ternCount389_14 hn,
    ternCount389_23 hn, ternCount389_27 hn, ternCount389_29 hn]

/-! ## The relation to `q^780` -/

/-- **One comparison of two integers**: the packed histograms of the two sides have equal sums. -/
theorem pack_sum_eq : ∑ t, pack 4096 (tP t) = ∑ t, pack 4096 (tQ t) := by
  decide +kernel

/-- **The relation holds to `q^780`.** -/
theorem relation_le {n : ℕ} (hn : n ≤ 780) : ∑ t, R (SP t) n = ∑ t, R (SQ t) n := by
  rw [Finset.sum_congr rfl fun t _ ↦ ternCount_P hn t, Finset.sum_congr rfl fun t _ ↦ ternCount_Q hn t]
  exact sum_ternCount_eq_of_pack (by norm_num) SP bP tP SQ bQ tQ ternPow_P ternPow_Q
    (by decide +kernel) (by decide +kernel) pack_sum_eq hn

/-! ## Sturm's bound at level 3112 -/

open CongruenceSubgroup in
/-- `[SL₂(ℤ) : Γ₀(3112)] = [SL₂(ℤ) : Γ₀(8)]·[SL₂(ℤ) : Γ₀(389)] = 12·390`. -/
theorem index_Gamma0_3112 : (Gamma0 3112).index = 4680 := by
  have h := Gamma0_index_mul_of_coprime (a := 2 ^ 3) (b := 389) (by norm_num)
  rw [show (2 ^ 3 * 389 : ℕ) = 3112 by norm_num] at h
  rw [h, Gamma0_prime_power_index 2 Nat.prime_two 3 (by norm_num),
    Gamma0_prime_index 389 (by norm_num)]
  norm_num

/-- **Gross's ternary relation for 389a1**, as an identity of `q`-series in `ℤ⟦q⟧`:
`θ_{S_4} + θ_{S_8} + θ_{S_13} + θ_{S_15} + θ_{S_18} + θ_{S_24} + θ_{S_31}
  = θ_{S_3} + θ_{S_9} + θ_{S_10} + θ_{S_14} + θ_{S_23} + θ_{S_27} + θ_{S_29}`. -/
theorem grossRelation389 : ∑ t, ternTheta (SP t) = ∑ t, ternTheta (SQ t) := by
  have h := ternary_relation_of_sturm (ι := Fin 7 ⊕ Fin 7) (Sum.elim cP cQ) (Sum.elim SP SQ)
    (by rintro (t | t) <;> simp [qf_cP, qf_cQ]) (Sum.elim (fun _ ↦ 1) fun _ ↦ -1) ?_
  · rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, one_smul, neg_smul, Finset.sum_neg_distrib] at h
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)
  · intro n hn
    rw [index_Gamma0_3112] at hn
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, Finset.sum_neg_distrib]
    have := relation_le (n := n) (by omega)
    rw [← sub_eq_add_neg, sub_eq_zero]
    exact_mod_cast this

/-- **Gross's ternary relation for 389a1 on the counts**, for every `n`. -/
theorem grossRelation389_R (n : ℕ) : ∑ t, R (SP t) n = ∑ t, R (SQ t) n := by
  have h := congrArg (coeff n) grossRelation389
  simp only [map_sum, coeff_ternTheta] at h
  exact_mod_cast h

/-- **Gross's ternary relation for 389a1 over the 33 classes**:
`Σ_i (φ_i/w_i)·R_{S_i}(n) = 0` for every `n`. -/
theorem grossRelation389_classes (n : ℕ) :
    ∑ i : Fin 33, (phi389 i : ℚ) / w389 i * R (S389 i) n = 0 := by
  have h := grossRelation389_R n
  simp [Fin.sum_univ_seven, SP, SQ] at h
  simp [Fin.sum_univ_succ, phi389, w389, S389]
  rw [R_S389_5, R_S389_6, R_S389_11, R_S389_12, R_S389_19, R_S389_22, R_S389_25, R_S389_30]
  have h' : ((R S389_4 n + R S389_8 n + R S389_13 n + R S389_15 n + R S389_18 n + R S389_24 n +
      R S389_31 n : ℕ) : ℚ) = ((R S389_3 n + R S389_9 n + R S389_10 n + R S389_14 n + R S389_23 n +
      R S389_27 n + R S389_29 n : ℕ) : ℚ) := by
    rw [h]
  push_cast at h'
  linarith

end TauTrack.TernarySplit.Gross389
