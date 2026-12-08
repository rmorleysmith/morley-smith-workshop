import TauTrack.S73.GalerkinLiouville

/-!
# Helical coordinates on the Galerkin phase space (S73 round 15)

S73-PLAN §19, modelling only. On the truncation subspace `V(S)` of a symmetric set of modes
`S ⊆ ℤ³ ∖ {0}`, the energy and the helicity are both diagonal in the **helical basis** of each mode:
for `k ≠ 0` choose a real vector `a ⊥ k` and put `κ = |k|`,

  `h₊(k) = κ a + i (k × a)`,   `h₋(k) = κ a − i (k × a)`,

so that `i k × h± = ±κ h±` (`cross_hp`, `cross_hm`): the curl acts on `h±` by `±|k|`. The two
vectors are orthogonal for the Hermitian product, with the same norm `|h±|² = 2κ²|a|²`, and they
span `k^⊥ ⊂ ℂ³` (`complete`).

Choose one wavevector of each pair `±k` (`Pos`, lexicographic positivity; `half S`) and write
`û_k = z₊ h₊(k) + z₋ h₋(k)` there, `û_{−k} = conj û_k`. With `z± = x + iy` this is a real linear
isomorphism (`equiv`)

  `ℝ^{half S × Fin 4} ≃ V(S)`,

and in these coordinates (`En_equiv`, `Hel_equiv`)

  `E = ∑_{k ∈ half S} 2N_k (|z₊|² + |z₋|²)`,   `H = ∑_{k ∈ half S} 2N_k κ_k (|z₊|² − |z₋|²)`,

with `N_k = 2κ_k²|a_k|²`. So `αE + βH` is diagonal with eigenvalues proportional to `α ± β|k|`.

The helical decomposition is classical: Moses (1971), Lesieur (1972), Kraichnan (1973) for the
absolute equilibria, Constantin–Majda (1988) and Waleffe (1992) for the triad interactions.
-/

open Complex Finset
open scoped Matrix

namespace TauTrack.S73.Helical

open GalerkinEnergy GalerkinExistence GalerkinHelicity

/-! ### Vector algebra of the helical vectors -/

section Algebra

/-- `h₊ = κ a + i (k × a)`. -/
def hpv (K : ℂ) (k a : Fin 3 → ℂ) : Fin 3 → ℂ := K • a + I • (k ⨯₃ a)

/-- `h₋ = κ a − i (k × a)`. -/
def hmv (K : ℂ) (k a : Fin 3 → ℂ) : Fin 3 → ℂ := K • a - I • (k ⨯₃ a)

variable {K : ℂ} {k a u : Fin 3 → ℂ}

lemma cross_cross_self (k a : Fin 3 → ℂ) : k ⨯₃ (k ⨯₃ a) = (k ⬝ᵥ a) • k - (k ⬝ᵥ k) • a := by
  funext j; fin_cases j <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The curl on `h₊`**: `i k × h₊ = κ h₊`. -/
lemma cross_hp (hK : K ^ 2 = k ⬝ᵥ k) (hak : a ⬝ᵥ k = 0) :
    I • (k ⨯₃ hpv K k a) = K • hpv K k a := by
  have e : k ⨯₃ hpv K k a = K • (k ⨯₃ a) + I • ((k ⬝ᵥ a) • k - (k ⬝ᵥ k) • a) := by
    rw [hpv, map_add, map_smul, map_smul, cross_cross_self]
  rw [e]
  have hka : k ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hak
  funext j
  simp only [hpv, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (-(k ⬝ᵥ k) * a j) * I_sq - a j * hK + I ^ 2 * k j * hka

/-- **The curl on `h₋`**: `i k × h₋ = −κ h₋`. -/
lemma cross_hm (hK : K ^ 2 = k ⬝ᵥ k) (hak : a ⬝ᵥ k = 0) :
    I • (k ⨯₃ hmv K k a) = (-K) • hmv K k a := by
  have e : k ⨯₃ hmv K k a = K • (k ⨯₃ a) - I • ((k ⬝ᵥ a) • k - (k ⬝ᵥ k) • a) := by
    rw [hmv, map_sub, map_smul, map_smul, cross_cross_self]
  rw [e]
  have hka : k ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hak
  funext j
  simp only [hmv, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination ((k ⬝ᵥ k) * a j) * I_sq + a j * hK - I ^ 2 * k j * hka

/-- Lagrange's identity `|k × a|² = |k|²|a|² − (k · a)²`. -/
lemma cross_dot_cross_self (k a : Fin 3 → ℂ) :
    (k ⨯₃ a) ⬝ᵥ (k ⨯₃ a) = (k ⬝ᵥ k) * (a ⬝ᵥ a) - (k ⬝ᵥ a) * (k ⬝ᵥ a) := by
  rw [cross_dot_cross, dotProduct_comm a k]

lemma dot_cross_left (k a : Fin 3 → ℂ) : a ⬝ᵥ (k ⨯₃ a) = 0 := dot_cross_self k a

lemma cross_dot_left (k a : Fin 3 → ℂ) : (k ⨯₃ a) ⬝ᵥ a = 0 := by
  rw [dotProduct_comm]; exact dot_cross_self k a

/-- `h₊ · h₋ = 2κ²|a|²` (bilinear product; `h₋ = conj h₊` for real `k, a, κ`). -/
lemma hp_dot_hm (hK : K ^ 2 = k ⬝ᵥ k) (hak : a ⬝ᵥ k = 0) :
    hpv K k a ⬝ᵥ hmv K k a = 2 * K ^ 2 * (a ⬝ᵥ a) := by
  have hka : k ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hak
  simp only [hpv, hmv, add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dot_cross_left, cross_dot_left, cross_dot_cross_self]
  linear_combination (-((k ⬝ᵥ k) * (a ⬝ᵥ a) - (k ⬝ᵥ a) * (k ⬝ᵥ a))) * I_sq - (a ⬝ᵥ a) * hK
    - (k ⬝ᵥ a) * hka

lemma hp_dot_hp (hK : K ^ 2 = k ⬝ᵥ k) (hak : a ⬝ᵥ k = 0) : hpv K k a ⬝ᵥ hpv K k a = 0 := by
  have hka : k ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hak
  simp only [hpv, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dot_cross_left, cross_dot_left, cross_dot_cross_self]
  linear_combination ((k ⬝ᵥ k) * (a ⬝ᵥ a) - (k ⬝ᵥ a) * (k ⬝ᵥ a)) * I_sq + (a ⬝ᵥ a) * hK
    + (k ⬝ᵥ a) * hka

lemma hm_dot_hm (hK : K ^ 2 = k ⬝ᵥ k) (hak : a ⬝ᵥ k = 0) : hmv K k a ⬝ᵥ hmv K k a = 0 := by
  have hka : k ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hak
  simp only [hmv, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dot_cross_left, cross_dot_left, cross_dot_cross_self]
  linear_combination ((k ⬝ᵥ k) * (a ⬝ᵥ a) - (k ⬝ᵥ a) * (k ⬝ᵥ a)) * I_sq + (a ⬝ᵥ a) * hK
    + (k ⬝ᵥ a) * hka

lemma hp_dot_k (hak : a ⬝ᵥ k = 0) : hpv K k a ⬝ᵥ k = 0 := by
  simp only [hpv, add_dotProduct, smul_dotProduct, smul_eq_mul, hak]
  rw [dotProduct_comm, dot_self_cross]; ring

lemma hm_dot_k (hak : a ⬝ᵥ k = 0) : hmv K k a ⬝ᵥ k = 0 := by
  simp only [hmv, sub_dotProduct, smul_dotProduct, smul_eq_mul, hak]
  rw [dotProduct_comm, dot_self_cross]; ring

/-- The resolution of the identity on `ℝ³` in the frame `a, k × a, k` (a polynomial identity;
the error term vanishes when `a ⊥ k`). -/
lemma resolution (k a u : Fin 3 → ℂ) (j : Fin 3) :
    (k ⬝ᵥ k) * (a ⬝ᵥ a) * u j = (k ⬝ᵥ k) * (u ⬝ᵥ a) * a j + (u ⬝ᵥ (k ⨯₃ a)) * (k ⨯₃ a) j
      + (a ⬝ᵥ a) * (u ⬝ᵥ k) * k j
      + (a ⬝ᵥ k) * ((a ⬝ᵥ k) * u j - (u ⬝ᵥ k) * a j - (u ⬝ᵥ a) * k j) := by
  fin_cases j <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **`h₊, h₋` span `k^⊥`**: `(u · h₋) h₊ + (u · h₊) h₋ = 2κ²|a|² u` when `u · k = 0`. -/
lemma complete (hK : K ^ 2 = k ⬝ᵥ k) (hak : a ⬝ᵥ k = 0) (huk : u ⬝ᵥ k = 0) :
    (u ⬝ᵥ hmv K k a) • hpv K k a + (u ⬝ᵥ hpv K k a) • hmv K k a
      = (2 * K ^ 2 * (a ⬝ᵥ a)) • u := by
  funext j
  have hj := resolution k a u j
  rw [hak, huk] at hj
  simp only [hpv, hmv, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
  linear_combination (-2 * (u ⬝ᵥ (k ⨯₃ a)) * (k ⨯₃ a) j) * I_sq
    + 2 * ((u ⬝ᵥ a) * a j - (a ⬝ᵥ a) * u j) * hK - 2 * hj

lemma star_cross (k a : Fin 3 → ℂ) : star (k ⨯₃ a) = star k ⨯₃ star a := by
  funext j; fin_cases j <;> simp [cross_apply]

/-- For real `κ, k, a`, `conj h₊ = h₋`. -/
lemma star_hpv (hK : star K = K) (hk : star k = k) (ha : star a = a) :
    star (hpv K k a) = hmv K k a := by
  rw [hpv, hmv, star_add, star_smul, star_smul, star_cross, hK, hk, ha, Complex.star_def,
    Complex.conj_I, neg_smul, sub_eq_add_neg]

lemma star_hmv (hK : star K = K) (hk : star k = k) (ha : star a = a) :
    star (hmv K k a) = hpv K k a := by
  rw [← star_hpv hK hk ha, star_star]

end Algebra

/-! ### The helical frame of a wavevector -/

section Frame

/-- The auxiliary axis: `e₁` if `k` lies on the `e₃`-axis, `e₃` otherwise. -/
def aux (k : Wave) : Wave := if k 0 = 0 ∧ k 1 = 0 then ![1, 0, 0] else ![0, 0, 1]

/-- `a(k) = aux(k) × k`, an integer vector orthogonal to `k`. -/
def av (k : Wave) : Wave := aux k ⨯₃ k

lemma av_dot (k : Wave) : av k ⬝ᵥ k = 0 := by
  rw [av, dotProduct_comm]; exact dot_cross_self _ _

lemma ne_zero_iff_coord {k : Wave} : k ≠ 0 ↔ ¬ (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0) := by
  constructor
  · rintro hk ⟨h0, h1, h2⟩
    exact hk (funext fun i => by fin_cases i <;> simp [h0, h1, h2])
  · rintro h rfl
    exact h ⟨rfl, rfl, rfl⟩

/-- `|a(k)|² > 0` for `k ≠ 0`. -/
lemma av_sq_pos {k : Wave} (hk : k ≠ 0) : 0 < av k ⬝ᵥ av k := by
  have hk' := ne_zero_iff_coord.mp hk
  unfold av aux
  split_ifs with h
  · have h2 : k 2 ≠ 0 := fun h2 => hk' ⟨h.1, h.2, h2⟩
    simp [cross_apply, dotProduct, Fin.sum_univ_three, h.1, h.2]
    positivity
  · simp only [cross_apply, dotProduct, Fin.sum_univ_three]
    simp
    rcases not_and_or.mp h with h0 | h1
    · have := pow_pos (abs_pos.mpr h0) 2
      nlinarith [sq_nonneg (k 1), sq_abs (k 0)]
    · have := pow_pos (abs_pos.mpr h1) 2
      nlinarith [sq_nonneg (k 0), sq_abs (k 1)]

/-- `a(k)` as a complex vector. -/
def avc (k : Wave) : Vec := kc (av k)

/-- `κ = |k|`. -/
noncomputable def kap (k : Wave) : ℝ := Real.sqrt (ksq k)

/-- The helical vector `h₊(k) = κ a + i (k × a)`. -/
noncomputable def hpk (k : Wave) : Vec := hpv (kap k) (kc k) (avc k)

/-- The helical vector `h₋(k) = κ a − i (k × a)`. -/
noncomputable def hmk (k : Wave) : Vec := hmv (kap k) (kc k) (avc k)

/-- The common norm `N_k = |h±(k)|² = 2|k|²|a(k)|²`. -/
noncomputable def nrm (k : Wave) : ℝ := 2 * ksq k * ((av k ⬝ᵥ av k : ℤ) : ℝ)

lemma dot_eq (v w : Vec) : dot v w = v ⬝ᵥ w := rfl

lemma kc_dot (x y : Wave) : kc x ⬝ᵥ kc y = ((x ⬝ᵥ y : ℤ) : ℂ) := by
  simp [dotProduct, kc]

lemma ksq_eq_dot (k : Wave) : ksq k = ((k ⬝ᵥ k : ℤ) : ℝ) := by
  simp [ksq, dotProduct, sq]

lemma ksq_nonneg (k : Wave) : 0 ≤ ksq k := by
  unfold ksq; positivity

lemma sq_pos_of_coord {x : ℤ} (hx : x ≠ 0) : (0 : ℝ) < ((x : ℤ) : ℝ) ^ 2 := by
  have hc : ((x : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hx
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))

lemma ksq_pos {k : Wave} (hk : k ≠ 0) : 0 < ksq k := by
  have hk' := ne_zero_iff_coord.mp hk
  simp only [ksq, Fin.sum_univ_three]
  have h0 := sq_nonneg ((k 0 : ℤ) : ℝ)
  have h1 := sq_nonneg ((k 1 : ℤ) : ℝ)
  have h2 := sq_nonneg ((k 2 : ℤ) : ℝ)
  rcases not_and_or.mp hk' with h | h
  · linarith [sq_pos_of_coord h]
  · rcases not_and_or.mp h with h | h
    · linarith [sq_pos_of_coord h]
    · linarith [sq_pos_of_coord h]

lemma kap_neg (k : Wave) : kap (-k) = kap k := by rw [kap, kap, GalerkinExistence.ksq_neg]

lemma kap_sq_real (k : Wave) : kap k ^ 2 = ksq k := Real.sq_sqrt (ksq_nonneg k)

lemma kap_pos {k : Wave} (hk : k ≠ 0) : 0 < kap k := Real.sqrt_pos.mpr (ksq_pos hk)

lemma kap_sq (k : Wave) : ((kap k : ℂ)) ^ 2 = kc k ⬝ᵥ kc k := by
  rw [kc_dot, ← ofReal_pow, kap_sq_real, ksq_eq_dot]; push_cast; rfl

lemma avc_dot (k : Wave) : avc k ⬝ᵥ kc k = 0 := by
  rw [avc, kc_dot, av_dot]; simp

lemma star_kcv (x : Wave) : star (kc x) = kc x := funext fun i => star_kc x i

lemma star_kap (k : Wave) : star ((kap k : ℂ)) = kap k := Complex.conj_ofReal _

lemma star_hpk (k : Wave) : star (hpk k) = hmk k :=
  star_hpv (star_kap k) (star_kcv k) (star_kcv (av k))

lemma star_hmk (k : Wave) : star (hmk k) = hpk k :=
  star_hmv (star_kap k) (star_kcv k) (star_kcv (av k))

lemma nrm_pos {k : Wave} (hk : k ≠ 0) : 0 < nrm k := by
  have := av_sq_pos hk
  have h1 : (0 : ℝ) < ((av k ⬝ᵥ av k : ℤ) : ℝ) := by exact_mod_cast this
  unfold nrm; have := ksq_pos hk; positivity

lemma hpk_dot_hmk (k : Wave) : hpk k ⬝ᵥ hmk k = (nrm k : ℂ) := by
  rw [hpk, hmk, hp_dot_hm (kap_sq k) (avc_dot k), kap_sq, nrm, avc, kc_dot, kc_dot, ksq_eq_dot]
  push_cast; ring

lemma hmk_dot_hpk (k : Wave) : hmk k ⬝ᵥ hpk k = (nrm k : ℂ) := by
  rw [dotProduct_comm, hpk_dot_hmk]

lemma hpk_dot_hpk (k : Wave) : hpk k ⬝ᵥ hpk k = 0 := hp_dot_hp (kap_sq k) (avc_dot k)

lemma hmk_dot_hmk (k : Wave) : hmk k ⬝ᵥ hmk k = 0 := hm_dot_hm (kap_sq k) (avc_dot k)

lemma hpk_dot_kc (k : Wave) : hpk k ⬝ᵥ kc k = 0 := hp_dot_k (avc_dot k)

lemma hmk_dot_kc (k : Wave) : hmk k ⬝ᵥ kc k = 0 := hm_dot_k (avc_dot k)

/-- **The vorticity of a helical mode**: `i k × h₊ = |k| h₊`. -/
lemma vort_hpk (k : Wave) : vort k (hpk k) = (kap k : ℂ) • hpk k := by
  have := cross_hp (kap_sq k) (avc_dot k)
  funext i
  simpa [vort, curlv, hpk] using congrFun this i

/-- `i k × h₋ = −|k| h₋`. -/
lemma vort_hmk (k : Wave) : vort k (hmk k) = (-(kap k : ℂ)) • hmk k := by
  have := cross_hm (kap_sq k) (avc_dot k)
  funext i
  simpa [vort, curlv, hmk] using congrFun this i

/-- `h₊, h₋` span the plane `k^⊥`. -/
lemma complete_k {k : Wave} {u : Vec} (hu : u ⬝ᵥ kc k = 0) :
    (u ⬝ᵥ hmk k) • hpk k + (u ⬝ᵥ hpk k) • hmk k = (nrm k : ℂ) • u := by
  rw [hpk, hmk, complete (kap_sq k) (avc_dot k) hu, kap_sq, nrm, avc, kc_dot, kc_dot, ksq_eq_dot]
  push_cast; ring_nf

lemma vort_add (k : Wave) (v w : Vec) : vort k (v + w) = vort k v + vort k w := by
  funext i; simp [vort, curlv, mul_add]

lemma vort_smul (k : Wave) (c : ℂ) (v : Vec) : vort k (c • v) = c • vort k v := by
  funext i; simp [vort, curlv]; ring

end Frame

/-! ### One wavevector from each pair -/

section Half

/-- Lexicographic positivity: exactly one of `k, −k` is positive when `k ≠ 0`. -/
def Pos (k : Wave) : Prop := 0 < k 0 ∨ (k 0 = 0 ∧ (0 < k 1 ∨ (k 1 = 0 ∧ 0 < k 2)))

instance : DecidablePred Pos := fun _ => by unfold Pos; infer_instance

lemma pos_neg_iff {k : Wave} (hk : k ≠ 0) : Pos (-k) ↔ ¬ Pos k := by
  have hk' := ne_zero_iff_coord.mp hk
  unfold Pos
  simp only [Pi.neg_apply, Left.neg_pos_iff, neg_eq_zero]
  omega

variable {S : Finset Wave}

/-- The positive half of `S`. -/
def half (S : Finset Wave) : Finset Wave := S.filter Pos

lemma ne_zero_of_mem (h0 : (0 : Wave) ∉ S) {k : Wave} (hk : k ∈ S) : k ≠ 0 :=
  fun h => h0 (h ▸ hk)

lemma mem_half {k : Wave} : k ∈ half S ↔ k ∈ S ∧ Pos k := mem_filter

/-- A sum over a symmetric `S ∌ 0` is a sum over pairs `{k, −k}`. -/
lemma sum_split (hS : NegStable S) (h0 : (0 : Wave) ∉ S) {M : Type*} [AddCommMonoid M]
    (F : Wave → M) : ∑ k ∈ S, F k = ∑ k ∈ half S, (F k + F (-k)) := by
  rw [sum_add_distrib, half, ← sum_filter_add_sum_filter_not S Pos]
  congr 1
  refine sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ (fun _ _ => neg_neg _)
    (fun _ _ => neg_neg _) (fun k _ => by rw [neg_neg])
  · intro k hk
    simp only [mem_filter] at hk ⊢
    exact ⟨hS k hk.1, (pos_neg_iff (ne_zero_of_mem h0 hk.1)).mpr hk.2⟩
  · intro k hk
    simp only [mem_filter] at hk ⊢
    refine ⟨hS k hk.1, ?_⟩
    rw [← pos_neg_iff (ne_zero_of_mem h0 (hS k hk.1)), neg_neg]
    exact hk.2

/-- The product version of `sum_split`. -/
lemma prod_split (hS : NegStable S) (h0 : (0 : Wave) ∉ S) {M : Type*} [CommMonoid M]
    (F : Wave → M) : ∏ k ∈ S, F k = ∏ k ∈ half S, (F k * F (-k)) := by
  rw [prod_mul_distrib, half, ← prod_filter_mul_prod_filter_not S Pos]
  congr 1
  refine prod_nbij' (fun k => -k) (fun k => -k) ?_ ?_ (fun _ _ => neg_neg _)
    (fun _ _ => neg_neg _) (fun k _ => by rw [neg_neg])
  · intro k hk
    simp only [mem_filter] at hk ⊢
    exact ⟨hS k hk.1, (pos_neg_iff (ne_zero_of_mem h0 hk.1)).mpr hk.2⟩
  · intro k hk
    simp only [mem_filter] at hk ⊢
    refine ⟨hS k hk.1, ?_⟩
    rw [← pos_neg_iff (ne_zero_of_mem h0 (hS k hk.1)), neg_neg]
    exact hk.2

end Half

/-! ### Helical coordinates -/

section Coordinates

variable {S : Finset Wave}

/-- The coordinate index: a positive mode and one of the four real coordinates
`(Re z₊, Im z₊, Re z₋, Im z₋)`. -/
abbrev Idx (S : Finset Wave) := {k // k ∈ half S} × Fin 4

/-- `z₊ = x₀ + i x₁`. -/
def zp (x : Idx S → ℝ) (k : {k // k ∈ half S}) : ℂ := ⟨x (k, 0), x (k, 1)⟩

/-- `z₋ = x₂ + i x₃`. -/
def zm (x : Idx S → ℝ) (k : {k // k ∈ half S}) : ℂ := ⟨x (k, 2), x (k, 3)⟩

/-- The amplitude `û_k = z₊ h₊(k) + z₋ h₋(k)` at a positive mode. -/
noncomputable def amp (x : Idx S → ℝ) (k : Wave) : Vec :=
  if h : k ∈ half S then zp x ⟨k, h⟩ • hpk k + zm x ⟨k, h⟩ • hmk k else 0

/-- The field: `û_k` at positive modes, `conj û_{−k}` at the others. -/
noncomputable def field (x : Idx S → ℝ) (k : Wave) : Vec :=
  if Pos k then amp x k else star (amp x (-k))

/-- The state with helical coordinates `x`. -/
noncomputable def toSt (x : Idx S → ℝ) : St S := fun k => field x k

lemma amp_coe (x : Idx S → ℝ) (k : {k // k ∈ half S}) :
    amp x k = zp x k • hpk k + zm x k • hmk k := by
  simp only [amp, k.2, ↓reduceDIte]

lemma zp_add (x y : Idx S → ℝ) (k) : zp (x + y) k = zp x k + zp y k := by
  apply Complex.ext <;> simp [zp]

lemma zm_add (x y : Idx S → ℝ) (k) : zm (x + y) k = zm x k + zm y k := by
  apply Complex.ext <;> simp [zm]

lemma zp_smul (c : ℝ) (x : Idx S → ℝ) (k) : zp (c • x) k = (c : ℂ) * zp x k := by
  apply Complex.ext <;> simp [zp]

lemma zm_smul (c : ℝ) (x : Idx S → ℝ) (k) : zm (c • x) k = (c : ℂ) * zm x k := by
  apply Complex.ext <;> simp [zm]

lemma amp_add (x y : Idx S → ℝ) (k : Wave) : amp (x + y) k = amp x k + amp y k := by
  unfold amp; split_ifs with h
  · rw [zp_add, zm_add, add_smul, add_smul]; abel
  · simp

lemma amp_smul (c : ℝ) (x : Idx S → ℝ) (k : Wave) : amp (c • x) k = c • amp x k := by
  unfold amp; split_ifs with h
  · rw [zp_smul, zm_smul, smul_add, mul_smul, mul_smul]; simp [Complex.coe_smul]
  · simp

lemma field_add (x y : Idx S → ℝ) (k : Wave) : field (x + y) k = field x k + field y k := by
  unfold field; split_ifs <;> simp [amp_add, star_add]

lemma field_smul (c : ℝ) (x : Idx S → ℝ) (k : Wave) : field (c • x) k = c • field x k := by
  unfold field; split_ifs <;> simp [amp_smul]

/-- `x ↦ toSt x` as a real linear map. -/
noncomputable def toStL (S : Finset Wave) : (Idx S → ℝ) →ₗ[ℝ] St S where
  toFun := toSt
  map_add' x y := funext fun k => field_add x y k
  map_smul' c x := funext fun k => field_smul c x k

lemma extZ_toSt (x : Idx S → ℝ) {k : Wave} (hk : k ∈ S) : extZ (toSt x) k = field x k :=
  extZ_of_mem _ hk

lemma dot_amp_kc (x : Idx S → ℝ) (k : Wave) : dot (amp x k) (kc k) = 0 := by
  unfold amp; split_ifs
  · rw [dot_eq, add_dotProduct, smul_dotProduct, smul_dotProduct, hpk_dot_kc, hmk_dot_kc]
    simp
  · exact dot_zero_left _

lemma toSt_mem (hS : NegStable S) (h0 : (0 : Wave) ∉ S) (x : Idx S → ℝ) : toSt x ∈ V S where
  support k hk := extZ_of_notMem _ hk
  real k := by
    by_cases hk : k ∈ S
    · have hk0 := ne_zero_of_mem h0 hk
      rw [extZ_toSt x (hS k hk), extZ_toSt x hk]
      unfold field
      by_cases hp : Pos k
      · have hn : ¬ Pos (-k) := fun h => (pos_neg_iff hk0).mp h hp
        simp only [hn, hp, ↓reduceIte, neg_neg]
      · have hn : Pos (-k) := (pos_neg_iff hk0).mpr hp
        simp only [hn, hp, ↓reduceIte, star_star]
    · have hk' : -k ∉ S := fun h => hk (by simpa using hS _ h)
      rw [extZ_of_notMem _ hk, extZ_of_notMem _ hk', star_zero]
  divFree k := by
    by_cases hk : k ∈ S
    · rw [extZ_toSt x hk]
      unfold field
      split_ifs
      · exact dot_amp_kc x k
      · rw [← star_dot_kc, ← neg_neg k, dot_kc_neg, neg_neg, dot_amp_kc]; simp
    · rw [extZ_of_notMem _ hk]; exact dot_zero_left _

/-- `toSt` into the truncation subspace. -/
noncomputable def toV (hS : NegStable S) (h0 : (0 : Wave) ∉ S) : (Idx S → ℝ) →ₗ[ℝ] V S :=
  (toStL S).codRestrict (V S) (toSt_mem hS h0)

/-- The coefficient `c₊ = (û_k · h₋)/N_k` (so `c₊ = z₊` on helical states). -/
noncomputable def cp (w : St S) (k : Wave) : ℂ := (extZ w k ⬝ᵥ hmk k) / (nrm k : ℂ)

/-- The coefficient `c₋ = (û_k · h₊)/N_k`. -/
noncomputable def cm (w : St S) (k : Wave) : ℂ := (extZ w k ⬝ᵥ hpk k) / (nrm k : ℂ)

/-- The helical coordinates of a state. -/
noncomputable def ofSt (w : St S) : Idx S → ℝ := fun i =>
  ![(cp w i.1).re, (cp w i.1).im, (cm w i.1).re, (cm w i.1).im] i.2

lemma cp_add (v w : St S) (k : Wave) : cp (v + w) k = cp v k + cp w k := by
  simp [cp, extZ_add, add_dotProduct, add_div]

lemma cm_add (v w : St S) (k : Wave) : cm (v + w) k = cm v k + cm w k := by
  simp [cm, extZ_add, add_dotProduct, add_div]

lemma cp_smul (c : ℝ) (w : St S) (k : Wave) : cp (c • w) k = c • cp w k := by
  simp [cp, extZ_smul, smul_dotProduct, mul_div_assoc]

lemma cm_smul (c : ℝ) (w : St S) (k : Wave) : cm (c • w) k = c • cm w k := by
  simp [cm, extZ_smul, smul_dotProduct, mul_div_assoc]

/-- `ofSt` as a real linear map. -/
noncomputable def ofStL (S : Finset Wave) : St S →ₗ[ℝ] (Idx S → ℝ) where
  toFun := ofSt
  map_add' v w := by
    funext ⟨k, j⟩
    fin_cases j <;> simp [ofSt, cp_add, cm_add]
  map_smul' c w := by
    funext ⟨k, j⟩
    fin_cases j <;> simp [ofSt, cp_smul, cm_smul]

lemma nrm_ne_zero (h0 : (0 : Wave) ∉ S) (k : {k // k ∈ half S}) : (nrm k : ℂ) ≠ 0 := by
  exact_mod_cast (nrm_pos (ne_zero_of_mem h0 (mem_half.mp k.2).1)).ne'

lemma field_coe (x : Idx S → ℝ) (k : {k // k ∈ half S}) : field x k = amp x k := by
  simp only [field, (mem_half.mp k.2).2, ↓reduceIte]

lemma ofSt_toSt (h0 : (0 : Wave) ∉ S) (x : Idx S → ℝ) : ofSt (toSt x) = x := by
  funext ⟨k, j⟩
  have hN := nrm_ne_zero h0 k
  have e : extZ (toSt x) k = zp x k • hpk k + zm x k • hmk k := by
    rw [extZ_toSt x (mem_half.mp k.2).1, field_coe, amp_coe]
  have ep : cp (toSt x) k = zp x k := by
    rw [cp, e, add_dotProduct, smul_dotProduct, smul_dotProduct, hpk_dot_hmk, hmk_dot_hmk]
    simp only [smul_eq_mul, mul_zero, add_zero]
    exact mul_div_cancel_right₀ _ hN
  have em : cm (toSt x) k = zm x k := by
    rw [cm, e, add_dotProduct, smul_dotProduct, smul_dotProduct, hmk_dot_hpk, hpk_dot_hpk]
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact mul_div_cancel_right₀ _ hN
  fin_cases j <;> simp [ofSt, ep, em, zp, zm]

lemma zp_ofSt (w : St S) (k : {k // k ∈ half S}) : zp (ofSt w) k = cp w k := by
  apply Complex.ext <;> simp [zp, ofSt]

lemma zm_ofSt (w : St S) (k : {k // k ∈ half S}) : zm (ofSt w) k = cm w k := by
  apply Complex.ext <;> simp [zm, ofSt]

lemma amp_ofSt (h0 : (0 : Wave) ∉ S) {w : St S} (hw : w ∈ V S) (k : {k // k ∈ half S}) :
    amp (ofSt w) k = extZ w k := by
  have hN := nrm_ne_zero h0 k
  have hc := complete_k (k := k) ((mem_V.mp hw).divFree k)
  rw [amp_coe, zp_ofSt, zm_ofSt]
  calc cp w k • hpk k + cm w k • hmk k
      = (nrm k : ℂ)⁻¹ • ((extZ w k ⬝ᵥ hmk k) • hpk k + (extZ w k ⬝ᵥ hpk k) • hmk k) := by
        simp only [cp, cm, div_eq_inv_mul, smul_add, mul_smul]
    _ = extZ w k := by rw [hc, smul_smul, inv_mul_cancel₀ hN, one_smul]

lemma toSt_ofSt (hS : NegStable S) (h0 : (0 : Wave) ∉ S) {w : St S} (hw : w ∈ V S) :
    toSt (ofSt w) = w := by
  funext ⟨k, hk⟩
  change field (ofSt w) k = w ⟨k, hk⟩
  rw [← extZ_of_mem w hk]
  unfold field
  split_ifs with hp
  · exact amp_ofSt h0 hw ⟨k, mem_half.mpr ⟨hk, hp⟩⟩
  · have hm : -k ∈ half S := mem_half.mpr ⟨hS k hk, (pos_neg_iff (ne_zero_of_mem h0 hk)).mpr hp⟩
    rw [amp_ofSt h0 hw ⟨-k, hm⟩, (mem_V.mp hw).real k, star_star]

/-- **Helical coordinates**: the real linear isomorphism `ℝ^{half S × Fin 4} ≃ V(S)`. -/
noncomputable def equiv (hS : NegStable S) (h0 : (0 : Wave) ∉ S) : (Idx S → ℝ) ≃ₗ[ℝ] V S :=
  LinearEquiv.ofLinearMap (toV hS h0) ((ofStL S).comp (V S).subtype)
    (LinearMap.ext fun w => Subtype.ext (toSt_ofSt hS h0 w.2))
    (LinearMap.ext fun x => ofSt_toSt h0 x)

lemma coe_equiv (hS : NegStable S) (h0 : (0 : Wave) ∉ S) (x : Idx S → ℝ) :
    ((equiv hS h0 x : V S) : St S) = toSt x := rfl

/-! ### Energy and helicity in helical coordinates -/

lemma field_neg_coe (x : Idx S → ℝ) (h0 : (0 : Wave) ∉ S) (k : {k // k ∈ half S}) :
    field x (-(k : Wave)) = star (amp x k) := by
  have hk := mem_half.mp k.2
  have hn : ¬ Pos (-(k : Wave)) := fun h => (pos_neg_iff (ne_zero_of_mem h0 hk.1)).mp h hk.2
  simp only [field, hn, ↓reduceIte, neg_neg]

lemma amp_dot_star (x : Idx S → ℝ) (k : {k // k ∈ half S}) :
    dot (amp x k) (star (amp x k)) =
      (nrm k : ℂ) * ((normSq (zp x k) : ℂ) + (normSq (zm x k) : ℂ)) := by
  rw [amp_coe, star_add, star_smul, star_smul, star_hpk, star_hmk, dot_eq]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hpk_dot_hmk,
    hpk_dot_hpk, hmk_dot_hmk, hmk_dot_hpk, smul_eq_mul]
  rw [← Complex.mul_conj, ← Complex.mul_conj]
  simp only [Complex.star_def]
  ring

lemma vort_amp (x : Idx S → ℝ) (k : {k // k ∈ half S}) :
    vort k (amp x k) = (zp x k * kap k) • hpk k + (zm x k * -(kap k : ℂ)) • hmk k := by
  rw [amp_coe, vort_add, vort_smul, vort_smul, vort_hpk, vort_hmk, smul_smul, smul_smul]

lemma amp_dot_star_vort (x : Idx S → ℝ) (k : {k // k ∈ half S}) :
    dot (amp x k) (star (vort k (amp x k))) =
      (kap k : ℂ) * (nrm k : ℂ) * ((normSq (zp x k) : ℂ) - (normSq (zm x k) : ℂ)) := by
  rw [vort_amp, star_add, star_smul, star_smul, star_hpk, star_hmk, amp_coe, dot_eq]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hpk_dot_hmk,
    hpk_dot_hpk, hmk_dot_hmk, hmk_dot_hpk, smul_eq_mul]
  rw [← Complex.mul_conj, ← Complex.mul_conj]
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
  ring

/-- **The energy in helical coordinates**: `E = ∑_{k ∈ half S} 2N_k (|z₊|² + |z₋|²)`. -/
theorem En_toSt (hS : NegStable S) (h0 : (0 : Wave) ∉ S) (x : Idx S → ℝ) :
    En S (toSt x) = ∑ k : {k // k ∈ half S}, 2 * nrm k * (normSq (zp x k) + normSq (zm x k)) := by
  rw [En, sum_split hS h0, ← sum_coe_sort (half S)]
  refine Fintype.sum_congr _ _ fun k => ?_
  have hk := mem_half.mp k.2
  rw [extZ_toSt x hk.1, extZ_toSt x (hS _ hk.1), field_coe, field_neg_coe x h0]
  simp only [Pi.star_apply, norm_star]
  rw [← re_dot_star, amp_dot_star]
  simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, zero_mul, sub_zero]
  ring

/-- **The helicity in helical coordinates**: `H = ∑_{k ∈ half S} 2N_k|k| (|z₊|² − |z₋|²)`. -/
theorem Hel_toSt (hS : NegStable S) (h0 : (0 : Wave) ∉ S) (x : Idx S → ℝ) :
    GalerkinLiouville.Hel S (toSt x) =
      ∑ k : {k // k ∈ half S}, 2 * nrm k * kap k * (normSq (zp x k) - normSq (zm x k)) := by
  rw [GalerkinLiouville.Hel, sum_split hS h0, ← sum_coe_sort (half S)]
  refine Fintype.sum_congr _ _ fun k => ?_
  have hk := mem_half.mp k.2
  rw [extZ_toSt x hk.1, extZ_toSt x (hS _ hk.1), field_coe, field_neg_coe x h0,
    star_vort (-(k : Wave)) (star (amp x k)), neg_neg, star_star,
    dot_comm (star (amp x k)) (vort k (amp x k)), re_dot_star_comm (vort k (amp x k)) (amp x k),
    amp_dot_star_vort]
  simp only [mul_re, ofReal_re, ofReal_im, sub_re, sub_im, sub_zero, mul_zero]
  ring

/-- The sign of the coordinate: `+1` on `z₊`, `−1` on `z₋`. -/
def sg (j : Fin 4) : ℝ := if (j : ℕ) < 2 then 1 else -1

@[simp] lemma sg_zero : sg 0 = 1 := by simp [sg]
@[simp] lemma sg_one : sg 1 = 1 := by simp [sg]
@[simp] lemma sg_two : sg 2 = -1 := by simp [sg]
@[simp] lemma sg_three : sg 3 = -1 := by simp [sg]

/-- The diagonal coefficient `c_{k,j} = 2N_k (α ± β|k|)` of `αE + βH`. -/
noncomputable def coef (α β : ℝ) (i : Idx S) : ℝ := 2 * nrm i.1 * (α + sg i.2 * β * kap i.1)

/-- **`αE + βH` is diagonal in helical coordinates**: `αE + βH = ∑ c_{k,j} x_{k,j}²`, with
eigenvalues proportional to `α + β|k|` on `z₊` and `α − β|k|` on `z₋`. -/
theorem quad_toSt (hS : NegStable S) (h0 : (0 : Wave) ∉ S) (α β : ℝ) (x : Idx S → ℝ) :
    α * En S (toSt x) + β * GalerkinLiouville.Hel S (toSt x) = ∑ i, coef α β i * x i ^ 2 := by
  rw [En_toSt hS h0, Hel_toSt hS h0, mul_sum, mul_sum, ← sum_add_distrib, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun k => ?_
  simp [Fin.sum_univ_four, coef, sg, zp, zm, Complex.normSq_mk]
  ring

end Coordinates

end TauTrack.S73.Helical
