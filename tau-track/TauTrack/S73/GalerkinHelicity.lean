import TauTrack.S73.GalerkinEnergy

/-!
# Galerkin truncations on `T³` conserve helicity (S73 §9.5)

S73-PLAN §9.5, modelling only. This continues `S73/GalerkinEnergy.lean` (F3, §9.3). For a real
divergence-free finite Fourier sum `u = ∑_{k ∈ S} û_k e^{ik·x}` the vorticity has coefficients
`ω̂_k = i k × û_k` (`vort`), and the helicity is

`H = (2π)⁻³ ∫ u · ω = ∑_{k ∈ S} û_k · conj ω̂_k`   (`helicity`, a real number).

* `transfer_eq_zero`: **`∑_{k ∈ S} B_k · conj ω̂_k = 0`**, i.e. `∫ (u·∇)u · ω = 0`. In triad form
  the sum is `∑ i(û_p · q)(û_q · ω̂_r)` over `p + q + r = 0`. Three steps:
  - swap `p ↔ q` (`(k, p) ↦ (k, k − p)`): the term becomes `i(û_q · p)(û_p · ω̂_r)`;
  - the **Lamb form** term by term (`lamb_term`, the vector triple product):
    `i(û_q · p)(û_p · ω̂_r) = (ω̂_p × û_q) · ω̂_r + i(û_p · û_q)(p · ω̂_r)`;
  - the gradient part is odd under `p ↔ q` because `(p + q) · ω̂_r = −r · ω̂_r = 0`
    (`gradTerm_add_swap`), and the Lamb part is odd under **`p ↔ r`** (`(k, p) ↦ (−p, −k)`),
    because `(a × b) · c = −(c × b) · a` (`lambTerm_add_swap`).
  Each swap is an involution of the index set, used through `sum_comp_involution`, as in F3.
* `transfer_leray_eq_zero`: the Leray projection does not change the pairing, since `k · ω̂_k = 0`.
* `hasDerivAt_helicity`: **`H' = −2ν ∑_{k ∈ S} |k|² Re(û_k · conj ω̂_k)`** along the Galerkin
  system `û_k' = −P_k B_k − ν|k|² û_k`. The curl is self-adjoint (`dot_star_vort`), so `H'` is
  twice the real part of the pairing of `u'` with `ω`.
* `helicity_const`: **for `ν = 0` the helicity is conserved.**
* `beltrami_isGalerkinField`, `helicity_beltrami`: a witness with `H ≠ 0`. The Beltrami mode
  `u = (sin x₃, cos x₃, 0)` has `ω = u` and `H = 1`.

Classical: Moreau (1961) and Moffatt (1969) for the conservation of helicity by the Euler
equations. Kraichnan (1973) for helicity in truncated (Galerkin) Euler and its triad
interactions. Waleffe (1992) for the helical triad decomposition.
-/

open Finset Complex Matrix

namespace TauTrack.S73.GalerkinHelicity

open GalerkinEnergy

/-- The curl in Fourier variables: `curlv P v = i P × v`. -/
noncomputable def curlv (P v : Vec) : Vec := fun i => I * (P ⨯₃ v) i

/-- The vorticity coefficient `ω̂ = i k × v` at the wavevector `k`. -/
noncomputable def vort (k : Wave) (v : Vec) : Vec := curlv (kc k) v

/-! ### Algebra of the curl -/

lemma curlv_zero (P : Vec) : curlv P 0 = 0 := by
  funext i; simp [curlv]

lemma dot_zero_right (v : Vec) : dot v 0 = 0 := by simp [dot]

lemma zero_cross_vec (v : Vec) : (0 : Vec) ⨯₃ v = 0 := by simp

lemma star_vort (k : Wave) (v : Vec) : star (vort k v) = vort (-k) (star v) := by
  funext i
  fin_cases i <;> simp [vort, curlv, kc, cross_apply] <;> ring

/-- `k · ω̂_k = 0`. -/
lemma dot_vort_kc (k : Wave) (v : Vec) : dot (vort k v) (kc k) = 0 := by
  simp [dot, vort, curlv, kc, cross_apply, Fin.sum_univ_three]
  ring

/-- `k · ω̂_{−k} = 0`. -/
lemma dot_kc_vort_neg (k : Wave) (v : Vec) : dot (kc k) (vort (-k) v) = 0 := by
  simp [dot, vort, curlv, kc, cross_apply, Fin.sum_univ_three]
  ring

/-- **The curl is self-adjoint**: `v · conj(i k × w) = (i k × v) · conj w`. -/
lemma dot_star_vort (k : Wave) (v w : Vec) :
    dot v (star (vort k w)) = dot (vort k v) (star w) := by
  simp [dot, vort, curlv, kc, cross_apply, Fin.sum_univ_three]
  ring

lemma re_dot_star_comm (a b : Vec) : (dot a (star b)).re = (dot b (star a)).re := by
  simp [dot, Fin.sum_univ_three, Complex.mul_re]
  ring

/-- **The Lamb form, term by term** (the vector triple product):
`i(b · P)(a · w) = ((i P × a) × b) · w + i(a · b)(P · w)`. -/
lemma lamb_term (P a b w : Vec) :
    I * dot b P * dot a w = dot (curlv P a ⨯₃ b) w + I * dot a b * dot P w := by
  simp [dot, curlv, cross_apply, Fin.sum_univ_three]
  ring

/-- `(a × b) · c + (c × b) · a = 0`. -/
lemma dot_cross_add_swap (a b c : Vec) : dot (a ⨯₃ b) c + dot (c ⨯₃ b) a = 0 := by
  simp [dot, cross_apply, Fin.sum_univ_three]
  ring

/-! ### Involutions on the index set -/

/-- Reindexing a finite sum by an involution `g`, when the terms that `g` would carry out of `s`
vanish. -/
lemma sum_comp_involution {α M : Type*} [AddCommMonoid M] [DecidableEq α] (s : Finset α)
    (g : α → α) (hg : ∀ x, g (g x) = x) (f : α → M)
    (hf : ∀ x ∈ s, g x ∉ s → f x = 0 ∧ f (g x) = 0) :
    ∑ x ∈ s, f (g x) = ∑ x ∈ s, f x := by
  set t := s.filter fun x => g x ∈ s
  have h1 : ∑ x ∈ s, f (g x) = ∑ x ∈ t, f (g x) := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun x hx => ?_
    split_ifs with h
    · rfl
    · exact (hf x hx h).2
  have h2 : ∑ x ∈ s, f x = ∑ x ∈ t, f x := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun x hx => ?_
    split_ifs with h
    · rfl
    · exact (hf x hx h).1
  rw [h1, h2]
  refine Finset.sum_nbij' g g ?_ ?_ (fun x _ => hg x) (fun x _ => hg x) (fun x _ => rfl)
  · intro x hx
    simp only [t, Finset.mem_filter] at hx ⊢
    exact ⟨hx.2, by rw [hg]; exact hx.1⟩
  · intro x hx
    simp only [t, Finset.mem_filter] at hx ⊢
    exact ⟨hx.2, by rw [hg]; exact hx.1⟩

/-- A sum of terms that an involution `g` sends to their negatives vanishes. -/
lemma sum_eq_zero_of_involution {α : Type*} [DecidableEq α] (s : Finset α) (g : α → α)
    (hg : ∀ x, g (g x) = x) (f : α → ℂ) (hf : ∀ x ∈ s, g x ∉ s → f x = 0 ∧ f (g x) = 0)
    (hodd : ∀ x, f (g x) = -f x) : ∑ x ∈ s, f x = 0 := by
  have h := sum_comp_involution s g hg f hf
  simp only [hodd, sum_neg_distrib] at h
  linear_combination -h / 2

/-! ### The helicity transfer vanishes -/

variable {S : Finset Wave} {u : Wave → Vec}

lemma eq_zero_of_neg_notMem (hu : IsGalerkinField S u) {k : Wave} (h : -k ∉ S) : u k = 0 := by
  have := hu.real (-k)
  rw [neg_neg, hu.support _ h, star_zero] at this
  exact this

lemma star_vort_eq (hu : IsGalerkinField S u) (k : Wave) :
    star (vort k (u k)) = vort (-k) (u (-k)) := by
  rw [star_vort, hu.real]

/-- The transfer term at `(k, p)`: `i(û_p · q)(û_q · ω̂_r)`, `q = k − p`, `r = −k`. -/
noncomputable def transTerm (u : Wave → Vec) (x : Wave × Wave) : ℂ :=
  I * dot (u x.2) (kc (x.1 - x.2)) * dot (u (x.1 - x.2)) (vort (-x.1) (u (-x.1)))

/-- The Lamb term at `(k, p)`: `(ω̂_p × û_q) · ω̂_r`. -/
noncomputable def lambTerm (u : Wave → Vec) (x : Wave × Wave) : ℂ :=
  dot (vort x.2 (u x.2) ⨯₃ u (x.1 - x.2)) (vort (-x.1) (u (-x.1)))

/-- The gradient term at `(k, p)`: `i(û_p · û_q)(p · ω̂_r)`. -/
noncomputable def gradTerm (u : Wave → Vec) (x : Wave × Wave) : ℂ :=
  I * dot (u x.2) (u (x.1 - x.2)) * dot (kc x.2) (vort (-x.1) (u (-x.1)))

/-- The swap `p ↔ q`. -/
def swapPQ (x : Wave × Wave) : Wave × Wave := (x.1, x.1 - x.2)

/-- The swap `p ↔ r`. -/
def swapPR (x : Wave × Wave) : Wave × Wave := (-x.2, -x.1)

lemma swapPQ_swapPQ (x : Wave × Wave) : swapPQ (swapPQ x) = x := by
  simp [swapPQ]

lemma swapPR_swapPR (x : Wave × Wave) : swapPR (swapPR x) = x := by
  simp [swapPR]

/-- **Lamb form**: after the swap `p ↔ q`, a transfer term is a Lamb term plus a gradient term. -/
lemma transTerm_swapPQ (u : Wave → Vec) (x : Wave × Wave) :
    transTerm u (swapPQ x) = lambTerm u x + gradTerm u x := by
  simp only [transTerm, swapPQ, lambTerm, gradTerm, sub_sub_cancel, vort]
  exact lamb_term (kc x.2) (u x.2) (u (x.1 - x.2)) (curlv (kc (-x.1)) (u (-x.1)))

/-- The gradient term is odd under `p ↔ q`, because `(p + q) · ω̂_r = k · ω̂_{−k} = 0`. -/
lemma gradTerm_add_swap (u : Wave → Vec) (x : Wave × Wave) :
    gradTerm u (swapPQ x) = -gradTerm u x := by
  obtain ⟨k, p⟩ := x
  simp only [gradTerm, swapPQ, sub_sub_cancel]
  have h0 := dot_kc_vort_neg k (u (-k))
  have hsplit : dot (kc k) (vort (-k) (u (-k))) =
      dot (kc p) (vort (-k) (u (-k))) + dot (kc (k - p)) (vort (-k) (u (-k))) := by
    rw [dot_comm (kc k), dot_comm (kc p), dot_comm (kc (k - p)), ← dot_kc_add, add_sub_cancel]
  rw [dot_comm (u (k - p)) (u p)]
  linear_combination (-(I * dot (u p) (u (k - p)))) * (h0.symm.trans hsplit)

/-- The Lamb term is odd under `p ↔ r`. -/
lemma lambTerm_add_swap (u : Wave → Vec) (x : Wave × Wave) :
    lambTerm u (swapPR x) = -lambTerm u x := by
  obtain ⟨k, p⟩ := x
  simp only [lambTerm, swapPR, neg_neg, show -p - -k = k - p by abel]
  linear_combination dot_cross_add_swap (vort (-k) (u (-k))) (u (k - p)) (vort p (u p))

lemma transfer_eq_sum (hu : IsGalerkinField S u) :
    ∑ k ∈ S, dot (nonlin S u k) (star (vort k (u k))) = ∑ x ∈ S ×ˢ S, transTerm u x := by
  rw [Finset.sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [star_vort_eq hu]
  unfold nonlin
  rw [dot_sum_mul S (fun p => I * dot (u p) (kc (k - p))) (fun p => u (k - p))]
  rfl

/-- **The helicity transfer vanishes**: `∑_{k ∈ S} B_k · conj ω̂_k = 0`, i.e. `∫ (u·∇)u · ω = 0`
for real divergence-free finite Fourier sums. -/
theorem transfer_eq_zero (hu : IsGalerkinField S u) :
    ∑ k ∈ S, dot (nonlin S u k) (star (vort k (u k))) = 0 := by
  classical
  rw [transfer_eq_sum hu]
  -- step 1: swap `p ↔ q`
  have hPQ : ∀ x ∈ S ×ˢ S, swapPQ x ∉ S ×ˢ S →
      transTerm u x = 0 ∧ transTerm u (swapPQ x) = 0 := by
    rintro ⟨k, p⟩ hx hg
    simp only [Finset.mem_product, swapPQ] at hx hg
    have h0 : u (k - p) = 0 := hu.support _ fun h => hg ⟨hx.1, h⟩
    simp [transTerm, swapPQ, h0, dot_zero_left]
  rw [← sum_comp_involution _ swapPQ swapPQ_swapPQ _ hPQ]
  simp only [transTerm_swapPQ, sum_add_distrib]
  -- step 2: the gradient part cancels under `p ↔ q`
  have hgrad : ∑ x ∈ S ×ˢ S, gradTerm u x = 0 := by
    refine sum_eq_zero_of_involution _ swapPQ swapPQ_swapPQ _ ?_ (gradTerm_add_swap u)
    rintro ⟨k, p⟩ hx hg
    simp only [Finset.mem_product, swapPQ] at hx hg
    have h0 : u (k - p) = 0 := hu.support _ fun h => hg ⟨hx.1, h⟩
    simp [gradTerm, swapPQ, h0, dot_zero_left, dot_zero_right]
  -- step 3: the Lamb part cancels under `p ↔ r`
  have hlamb : ∑ x ∈ S ×ˢ S, lambTerm u x = 0 := by
    refine sum_eq_zero_of_involution _ swapPR swapPR_swapPR _ ?_ (lambTerm_add_swap u)
    rintro ⟨k, p⟩ _ hg
    simp only [Finset.mem_product, swapPR, not_and_or] at hg
    rcases hg with hp | hk
    · have h0 : u p = 0 := eq_zero_of_neg_notMem hu hp
      simp [lambTerm, swapPR, h0, vort, curlv_zero, dot_zero_left, dot_zero_right]
    · have h0 : u (-k) = 0 := hu.support _ hk
      simp [lambTerm, swapPR, h0, vort, curlv_zero, dot_zero_left, dot_zero_right]
  rw [hgrad, hlamb, add_zero]

/-- With the Leray projection: `∑_{k ∈ S} P_k B_k · conj ω̂_k = 0`. -/
theorem transfer_leray_eq_zero (hu : IsGalerkinField S u) :
    ∑ k ∈ S, dot (leray k (nonlin S u k)) (star (vort k (u k))) = 0 := by
  rw [sum_congr rfl fun k _ => dot_leray (dot_vort_kc k (u k)) (nonlin S u k)]
  exact transfer_eq_zero hu

/-! ### Conservation of helicity along the Galerkin flow -/

/-- The helicity `H = ∑_{k ∈ S} Re(û_k · conj ω̂_k)`. -/
noncomputable def helicity (S : Finset Wave) (U : Wave → ℝ → Vec) (t : ℝ) : ℝ :=
  ∑ k ∈ S, (dot (U k t) (star (vort k (U k t)))).re

/-- The curl at `k` as a real continuous linear map. -/
noncomputable def crossCLM (k : Wave) : Vec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap ((crossProduct (kc k)).restrictScalars ℝ)

lemma vort_eq_crossCLM (k : Wave) (v : Vec) : vort k v = I • crossCLM k v := by
  funext i
  simp [vort, curlv, crossCLM]

lemma hasDerivAt_dot_star_vort {k : Wave} {V : ℝ → Vec} {V' : Vec} {t : ℝ}
    (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s => (dot (V s) (star (vort k (V s)))).re)
      (2 * (dot V' (star (vort k (V t)))).re) t := by
  have hW : HasDerivAt (fun s => vort k (V s)) (vort k V') t := by
    have h := ((crossCLM k).hasFDerivAt.comp_hasDerivAt t hV).const_smul I
    simp only [Function.comp_def, ← vort_eq_crossCLM] at h
    exact h
  have hsum : HasDerivAt (fun s => dot (V s) (star (vort k (V s))))
      (∑ i, (V' i * star (vort k (V t) i) + V t i * star (vort k V' i))) t := by
    unfold dot
    exact HasDerivAt.fun_sum fun i _ =>
      (hasDerivAt_pi.1 hV i).mul (hasDerivAt_pi.1 hW i).star
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsum
  simp only [Function.comp_def, Complex.reCLM_apply] at hre
  refine hre.congr_deriv ?_
  have e : (∑ i, (V' i * star (vort k (V t) i) + V t i * star (vort k V' i))) =
      dot V' (star (vort k (V t))) + dot (V t) (star (vort k V')) := by
    simp only [dot, sum_add_distrib, Pi.star_apply]
  rw [e, add_re, dot_star_vort, re_dot_star_comm (V t) (vort k V')]
  ring

/-- **The helicity identity** for the Galerkin system:
`H' = −2ν ∑_{k ∈ S} |k|² Re(û_k · conj ω̂_k)`. -/
theorem hasDerivAt_helicity {ν : ℝ} {U : Wave → ℝ → Vec} (hs : GalerkinSolution S ν U) (t : ℝ) :
    HasDerivAt (helicity S U)
      (-2 * ν * ∑ k ∈ S, ksq k * (dot (U k t) (star (vort k (U k t)))).re) t := by
  have hd : HasDerivAt (helicity S U)
      (∑ k ∈ S, 2 * (dot (galerkinField S ν (fun k => U k t) k)
        (star (vort k (U k t)))).re) t := by
    unfold helicity
    exact HasDerivAt.fun_sum fun k hk =>
      hasDerivAt_dot_star_vort (hasDerivAt_pi.2 fun i => hs.hasDerivAt k hk i t)
  convert hd using 1
  have hu := hs.field t
  have h2 : ∀ k, dot (galerkinField S ν (fun k => U k t) k) (star (vort k (U k t))) =
      -dot (leray k (nonlin S (fun k => U k t) k)) (star (vort k (U k t))) -
        ((ν * ksq k : ℝ) : ℂ) * dot (U k t) (star (vort k (U k t))) := by
    intro k
    simp only [galerkinField, dot, Finset.mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hA : ∑ k ∈ S,
      (dot (leray k (nonlin S (fun k => U k t) k)) (star (vort k (U k t)))).re = 0 := by
    rw [← re_sum, transfer_leray_eq_zero hu, zero_re]
  have hk : ∀ k, 2 * (dot (galerkinField S ν (fun k => U k t) k) (star (vort k (U k t)))).re =
      -2 * (dot (leray k (nonlin S (fun k => U k t) k)) (star (vort k (U k t)))).re -
        2 * ν * (ksq k * (dot (U k t) (star (vort k (U k t)))).re) := by
    intro k
    rw [h2 k, sub_re, neg_re, re_ofReal_mul]
    ring
  rw [sum_congr rfl fun k _ => hk k, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA]
  ring

/-- **Inviscid Galerkin truncations conserve helicity.** -/
theorem helicity_const {U : Wave → ℝ → Vec} (hs : GalerkinSolution S 0 U) (t s : ℝ) :
    helicity S U t = helicity S U s := by
  have h : ∀ x, HasDerivAt (helicity S U) 0 x := fun x => by
    simpa using hasDerivAt_helicity hs x
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) t s

/-! ### A witness: the Beltrami mode `u = (sin x₃, cos x₃, 0)`, `ω = u`, `H = 1` -/

/-- The wavevector `e₃`. -/
def e₃ : Wave := ![0, 0, 1]

/-- The Beltrami mode: `û_{e₃} = (−i/2, 1/2, 0)`, `û_{−e₃} = (i/2, 1/2, 0)`. -/
noncomputable def beltrami (k : Wave) : Vec :=
  if k = e₃ then ![-I / 2, 1 / 2, 0] else if k = -e₃ then ![I / 2, 1 / 2, 0] else 0

lemma e₃_ne_neg : e₃ ≠ -e₃ := by
  intro h
  have := congrFun h 2
  simp [e₃] at this

lemma beltrami_e₃ : beltrami e₃ = ![-I / 2, 1 / 2, 0] := by
  simp only [beltrami, ↓reduceIte]

lemma beltrami_neg_e₃ : beltrami (-e₃) = ![I / 2, 1 / 2, 0] := by
  have h : ¬(-e₃ = e₃) := fun h => e₃_ne_neg h.symm
  simp only [beltrami, h, ↓reduceIte]

theorem beltrami_isGalerkinField : IsGalerkinField {e₃, -e₃} beltrami where
  support k hk := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [beltrami, hk.1, hk.2, ↓reduceIte]
  real k := by
    by_cases h1 : k = e₃
    · subst h1
      rw [beltrami_e₃, beltrami_neg_e₃]
      funext i
      fin_cases i <;> simp [Pi.star_apply]
    · by_cases h2 : k = -e₃
      · subst h2
        rw [neg_neg, beltrami_e₃, beltrami_neg_e₃]
        funext i
        fin_cases i <;> simp [Pi.star_apply]
      · have h1' : -k ≠ e₃ := fun h => h2 (by rw [← h, neg_neg])
        have h2' : -k ≠ -e₃ := fun h => h1 (neg_injective h)
        simp only [beltrami, h1, h2, h1', h2', ↓reduceIte, star_zero]
  divFree k := by
    by_cases h1 : k = e₃
    · subst h1; rw [beltrami_e₃]; simp [dot, kc, e₃, Fin.sum_univ_three]
    · by_cases h2 : k = -e₃
      · subst h2; rw [beltrami_neg_e₃]; simp [dot, kc, e₃, Fin.sum_univ_three]
      · simp only [beltrami, h1, h2, ↓reduceIte]
        exact dot_zero_left _

/-- The Beltrami mode has helicity `1`: `ω̂ = û` and `∑ |û_k|² = 1`. -/
theorem helicity_beltrami :
    ∑ k ∈ ({e₃, -e₃} : Finset Wave), (dot (beltrami k) (star (vort k (beltrami k)))).re = 1 := by
  rw [Finset.sum_pair e₃_ne_neg, beltrami_e₃, beltrami_neg_e₃]
  simp [dot, vort, curlv, kc, e₃, cross_apply, Fin.sum_univ_three, map_div₀]
  rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
  simp
  norm_num

end TauTrack.S73.GalerkinHelicity
