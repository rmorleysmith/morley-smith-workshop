import TauTrack.S73.LerayHopf
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Weak–strong uniqueness, part 1: the tools (S73 round 16)

S73-PLAN §20, modelling only. Three tools for the weak–strong uniqueness of Leray–Hopf solutions
in Fourier variables (`WeakStrong.lean`).

* **The product rule for primitives** (`mul_of_integral`, `pair_of_integral`). If
  `F = F(0) + ∫₀ f` and `G = G(0) + ∫₀ g` with `f, g` integrable, then
  `F(t)G(t) = F(0)G(0) + ∫₀ᵗ (fG + Fg)`. Both factors are absolutely continuous, so this is the
  product rule almost everywhere plus the fundamental theorem of calculus for absolutely
  continuous functions (both in Mathlib). The vector form is for the real pairing
  `pair a b = Re ∑ aᵢ conj bᵢ`.
* **Gronwall** (`eq_zero_of_le_integral`). An integrable `φ ≥ 0` with `φ(t) ≤ C ∫₀ᵗ φ` on
  `[0, T]` vanishes there. This is TauCeti's integral Grönwall inequality
  (`TauCeti.le_mul_exp_of_le_add_mul_integral`) with constant `0`; `φ` need not be continuous.
* **The trilinear form** `b(x, y, z) = ∑_{k,p} i (x̂_p · (k − p)) (ŷ_{k−p} · conj ẑ_k)`, the
  Fourier form of `∫ ((x · ∇) y) · z` (`tt`, `tri`).
  - **Antisymmetry** (`tri_swap`): `b(x, z, y) = −b(x, y, z)` for divergence-free `x` and real
    `y, z`. It is the reindexing `(k, p) ↦ (p − k, p)` of `ℤ³ × ℤ³`, termwise, so it needs no
    summability.
  - **Bounds** (`sum_norm_tt_le_mid`, `sum_norm_tt_le_last`). Write `Wiener y M` for
    `∑_k |k| |ŷ_k| ≤ M`, the Wiener-algebra norm of `∇y` (with `|k| = ‖v ↦ v · k‖`). If the
    middle field is in the Wiener class and the outer two have finite energy, or if the last is
    and `x` is divergence free, every finite sum of `|b|`-terms is at most `3M(E + E')/2`. So
    the double series converges absolutely, and `|b(w, v, w)| ≤ 3M ∑|ŵ_k|²`.
  - `hasSum_fiber`: summing first over `p` gives `∑_k B_k(x) · conj ẑ_k`, the pairing of the
    nonlinearity with `z`.

The bounds are the discrete Young inequality `ℓ¹ ∗ ℓ² ⊂ ℓ²` in the form
`∑_p |a_p||c_{q+p}| ≤ (∑|a|² + ∑|c|²)/2`.
-/

open Finset Set Filter Topology MeasureTheory

namespace TauTrack.S73.WeakStrong

open GalerkinEnergy GalerkinExistence GalerkinLiouville LatticeGalerkin LerayHopf

/-! ### The product rule for primitives -/

lemma ac_primitive {h : ℝ → ℝ} {t : ℝ} (hh : IntervalIntegrable h volume 0 t) (c : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => c + ∫ r in (0 : ℝ)..x, h r) 0 t :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (hh.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

lemma ae_deriv_primitive {h : ℝ → ℝ} {t : ℝ} (hh : IntervalIntegrable h volume 0 t) (c : ℝ) :
    ∀ᵐ x, x ∈ uIoc 0 t → deriv (fun x => c + ∫ r in (0 : ℝ)..x, h r) x = h x := by
  filter_upwards [hh.ae_hasDerivAt_integral] with x hx hxI
  exact ((hx (uIoc_subset_uIcc hxI) 0 left_mem_uIcc).const_add c).deriv

/-- **The product rule for primitives**: if `F = F(0) + ∫₀ f` and `G = G(0) + ∫₀ g` on `[0, t]`,
then `F(t)G(t) = F(0)G(0) + ∫₀ᵗ (fG + Fg)`. -/
lemma mul_of_integral {F G f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hF : ∀ s ∈ Icc 0 t, F s = F 0 + ∫ r in (0 : ℝ)..s, f r)
    (hG : ∀ s ∈ Icc 0 t, G s = G 0 + ∫ r in (0 : ℝ)..s, g r) :
    F t * G t = F 0 * G 0 + ∫ s in (0 : ℝ)..t, (f s * G s + F s * g s) := by
  have key := (ac_primitive hf (F 0)).integral_deriv_mul_eq_sub (ac_primitive hg (G 0))
  have hI : ∀ s ∈ uIcc 0 t, s ∈ Icc 0 t := fun s hs => by rwa [uIcc_of_le ht] at hs
  have e1 : (∫ x in (0 : ℝ)..t, deriv (fun x => F 0 + ∫ r in (0 : ℝ)..x, f r) x *
        (G 0 + ∫ r in (0 : ℝ)..x, g r) + (F 0 + ∫ r in (0 : ℝ)..x, f r) *
        deriv (fun x => G 0 + ∫ r in (0 : ℝ)..x, g r) x) =
      ∫ x in (0 : ℝ)..t, (f x * G x + F x * g x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_deriv_primitive hf (F 0), ae_deriv_primitive hg (G 0)] with x h1 h2 hx
    have hx' := hI x (uIoc_subset_uIcc hx)
    rw [h1 hx, h2 hx, ← hF x hx', ← hG x hx']
  rw [e1] at key
  simp only [intervalIntegral.integral_same, add_zero] at key
  rw [key, ← hF t (hI t right_mem_uIcc), ← hG t (hI t right_mem_uIcc)]
  ring

/-! ### The real pairing -/

/-- The real pairing `Re ⟨a, b⟩ = Re ∑ aᵢ conj bᵢ`. -/
noncomputable def pair (a b : Vec) : ℝ := (dot a (star b)).re

lemma pair_eq (a b : Vec) : pair a b = ∑ i, ((a i).re * (b i).re + (a i).im * (b i).im) := by
  simp only [pair, dot, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  exact sum_congr rfl fun i _ => by ring

lemma pair_comm (a b : Vec) : pair a b = pair b a := by
  simp only [pair_eq]; exact sum_congr rfl fun i _ => by ring

lemma pair_self (a : Vec) : pair a a = nsq a := re_dot_star a

lemma pair_add_left (a b c : Vec) : pair (a + b) c = pair a c + pair b c := by
  simp only [pair_eq, Pi.add_apply, Complex.add_re, Complex.add_im, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma pair_sub_left (a b c : Vec) : pair (a - b) c = pair a c - pair b c := by
  simp only [pair_eq, Pi.sub_apply, Complex.sub_re, Complex.sub_im, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma pair_neg_left (a c : Vec) : pair (-a) c = -pair a c := by
  simp only [pair_eq, Pi.neg_apply, Complex.neg_re, Complex.neg_im, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma pair_ofReal_smul (r : ℝ) (a c : Vec) : pair ((r : ℂ) • a) c = r * pair a c := by
  simp only [pair_eq, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma pair_leray {k : Wave} {a c : Vec} (hc : dot c (kc k) = 0) :
    pair (lerayL k a) c = pair a c := by
  rw [pair, pair, lerayL_apply, dot_leray hc]

lemma nsq_sub (a b : Vec) : nsq (a - b) = nsq a + nsq b - 2 * pair a b := by
  rw [← pair_self, ← pair_self, ← pair_self]
  simp only [pair_eq, Pi.sub_apply, Complex.sub_re, Complex.sub_im, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma nsq_eq_zero {a : Vec} (h : nsq a = 0) : a = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖a i‖)).1 h i (mem_univ _)
  simpa using this

/-- The real coordinates of a vector. -/
noncomputable def reC (i : Fin 3) : Vec →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj i)

noncomputable def imC (i : Fin 3) : Vec →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj i)

lemma reC_apply (i : Fin 3) (a : Vec) : reC i a = (a i).re := rfl

lemma imC_apply (i : Fin 3) (a : Vec) : imC i a = (a i).im := rfl

lemma _root_.IntervalIntegrable.clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x => L (f x)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

lemma intervalIntegrable_fsum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  convert IntervalIntegrable.sum s h using 1
  funext x; simp [Finset.sum_apply]

lemma intervalIntegrable_pair {f G : ℝ → Vec} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (hG : ContinuousOn G (uIcc a b)) :
    IntervalIntegrable (fun s => pair (f s) (G s)) volume a b := by
  simp only [pair_eq]
  refine intervalIntegrable_fsum _ fun i _ => ?_
  refine IntervalIntegrable.add ?_ ?_
  · exact (hf.clm (reC i)).mul_continuousOn ((reC i).continuous.comp_continuousOn hG)
  · exact (hf.clm (imC i)).mul_continuousOn ((imC i).continuous.comp_continuousOn hG)

lemma intervalIntegrable_pair' {F g : ℝ → Vec} {a b : ℝ} (hF : ContinuousOn F (uIcc a b))
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s => pair (F s) (g s)) volume a b := by
  simp only [pair_comm (F _)]
  exact intervalIntegrable_pair hg hF

lemma coord_of_integral (L : Vec →L[ℝ] ℝ) {F f : ℝ → Vec} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t)
    (hF : ∀ s ∈ Icc 0 t, F s = F 0 + ∫ r in (0 : ℝ)..s, f r) :
    ∀ s ∈ Icc 0 t, L (F s) = L (F 0) + ∫ r in (0 : ℝ)..s, L (f r) := by
  intro s hs
  have hfs : IntervalIntegrable f volume 0 s :=
    hf.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hs.2)
  rw [hF s hs, map_add, L.intervalIntegral_comp_comm hfs]

/-- **The product rule for primitives, vector form**: for the real pairing,
`⟨F(t), G(t)⟩ = ⟨F(0), G(0)⟩ + ∫₀ᵗ (⟨f, G⟩ + ⟨F, g⟩)`. -/
lemma pair_of_integral {F G f g : ℝ → Vec} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hFc : ContinuousOn F (uIcc 0 t)) (hGc : ContinuousOn G (uIcc 0 t))
    (hF : ∀ s ∈ Icc 0 t, F s = F 0 + ∫ r in (0 : ℝ)..s, f r)
    (hG : ∀ s ∈ Icc 0 t, G s = G 0 + ∫ r in (0 : ℝ)..s, g r) :
    pair (F t) (G t) = pair (F 0) (G 0) +
      ∫ s in (0 : ℝ)..t, (pair (f s) (G s) + pair (F s) (g s)) := by
  have hcoord : ∀ L : Vec →L[ℝ] ℝ, ∀ L' : Vec →L[ℝ] ℝ,
      L (F t) * L' (G t) = L (F 0) * L' (G 0) +
        ∫ s in (0 : ℝ)..t, (L (f s) * L' (G s) + L (F s) * L' (g s)) := fun L L' =>
    mul_of_integral (F := fun s => L (F s)) (G := fun s => L' (G s)) ht (hf.clm L) (hg.clm L')
      (coord_of_integral L ht hf hF) (coord_of_integral L' ht hg hG)
  have hint : ∀ L L' : Vec →L[ℝ] ℝ, IntervalIntegrable
      (fun s => L (f s) * L' (G s) + L (F s) * L' (g s)) volume 0 t := fun L L' =>
    ((hf.clm L).mul_continuousOn (L'.continuous.comp_continuousOn hGc)).add
      ((hg.clm L').continuousOn_mul (L.continuous.comp_continuousOn hFc))
  have e : ∀ s, pair (f s) (G s) + pair (F s) (g s) = ∑ i,
      ((reC i (f s) * reC i (G s) + reC i (F s) * reC i (g s)) +
        (imC i (f s) * imC i (G s) + imC i (F s) * imC i (g s))) := fun s => by
    simp only [pair_eq, reC_apply, imC_apply, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun i _ => (hint _ _).add (hint _ _)]
  simp only [pair_eq, ← reC_apply, ← imC_apply]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_add (hint _ _) (hint _ _), hcoord (reC i) (reC i),
    hcoord (imC i) (imC i)]
  ring

/-! ### Gronwall with a zero constant -/

/-- **Gronwall**: an integrable `φ ≥ 0` with `φ(t) ≤ C ∫₀ᵗ φ` on `[0, T]` vanishes there. This is
TauCeti's integral Grönwall inequality with a constant kernel
(`TauCeti.le_mul_exp_of_le_add_mul_integral`), whose bound is `0 · e^{Ct}`. -/
theorem eq_zero_of_le_integral {φ : ℝ → ℝ} {T C : ℝ} (hC : 0 ≤ C)
    (hφ0 : ∀ t ∈ Icc 0 T, 0 ≤ φ t) (hint : IntervalIntegrable φ volume 0 T)
    (h : ∀ t ∈ Icc 0 T, φ t ≤ C * ∫ s in (0 : ℝ)..t, φ s) : ∀ t ∈ Icc 0 T, φ t = 0 := by
  intro t ht
  have hφ : IntegrableOn φ (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hint.1
  have key := TauCeti.le_mul_exp_of_le_add_mul_integral (c := 0) hφ hC
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs => by
      simpa using h s hs)) ht (by simpa using h t ht)
  rw [zero_mul] at key
  exact le_antisymm key (hφ0 t ht)

/-! ### The trilinear form -/

lemma dot_csmul_left (c : ℂ) (a b : Vec) : dot (c • a) b = c * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma dot_add_right (a b c : Vec) : dot a (b + c) = dot a b + dot a c := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

/-- The term of `b(x, y, z)` at `(k, p)`: `i (x̂_p · (k − p)) (ŷ_{k−p} · conj ẑ_k)`. -/
noncomputable def tt (x y z : Wave → Vec) (kp : Wave × Wave) : ℂ :=
  Complex.I * dot (x kp.2) (kc (kp.1 - kp.2)) * dot (y (kp.1 - kp.2)) (star (z kp.1))

/-- The trilinear form `b(x, y, z) = ∑_{k,p} tt x y z (k, p)`, the Fourier form of
`∫ ((x · ∇) y) · z`. -/
noncomputable def tri (x y z : Wave → Vec) : ℂ := ∑' kp, tt x y z kp

lemma dot_trm_star (k p : Wave) (u z : Wave → Vec) :
    dot (trm k u p) (star (z k)) = tt u u z (k, p) := by
  simp only [trm, tt, dot_csmul_left]

/-- The swap `(k, p) ↦ (p − k, p)`, an involution of `ℤ³ × ℤ³`. -/
def swapEquiv : Wave × Wave ≃ Wave × Wave where
  toFun kp := (kp.2 - kp.1, kp.2)
  invFun kp := (kp.2 - kp.1, kp.2)
  left_inv kp := by ext <;> simp
  right_inv kp := by ext <;> simp

/-- **Antisymmetry**: `b(x, z, y) = −b(x, y, z)` for divergence-free `x` and real `y`, `z`.
Termwise along the involution `(k, p) ↦ (p − k, p)`. -/
theorem tri_swap {x y z : Wave → Vec} (hx : ∀ p, dot (x p) (kc p) = 0)
    (hy : ∀ k, y (-k) = star (y k)) (hz : ∀ k, z (-k) = star (z k)) :
    tri x z y = -tri x y z := by
  rw [tri, ← swapEquiv.tsum_eq, tri, ← tsum_neg]
  congr 1
  funext kp
  obtain ⟨k, p⟩ := kp
  simp only [swapEquiv, Equiv.coe_fn_mk, tt]
  have e1 : p - k - p = -k := by abel
  have e2 : p - k = -(k - p) := by abel
  rw [e1, e2, dot_kc_neg, hz, hy, star_star, dot_kc_sub, hx p, sub_zero,
    dot_comm (star (z k))]
  ring

theorem tri_self {x y : Wave → Vec} (hx : ∀ p, dot (x p) (kc p) = 0)
    (hy : ∀ k, y (-k) = star (y k)) : tri x y y = 0 := by
  have h := tri_swap hx hy hy
  linear_combination h / 2

/-! ### Bounds -/

lemma norm_dot_le (a b : Vec) : ‖dot a b‖ ≤ 3 * (‖a‖ * ‖b‖) := by
  unfold dot
  calc ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i * b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖a‖ * ‖b‖ := sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i) (norm_nonneg _)
          (norm_nonneg _)
    _ = 3 * (‖a‖ * ‖b‖) := by simp

lemma norm_dot_kc_le (a : Vec) (q : Wave) : ‖dot a (kc q)‖ ≤ ‖dotL q‖ * ‖a‖ := by
  rw [← dotL_apply]; exact (dotL q).le_opNorm a

/-- **The Wiener-algebra bound** `∑_k |k| |ŷ_k| ≤ M` on every finite set of modes, with
`|k| = ‖v ↦ v · k‖`. -/
def Wiener (y : Wave → Vec) (M : ℝ) : Prop := ∀ K : Finset Wave, ∑ k ∈ K, ‖dotL k‖ * ‖y k‖ ≤ M

lemma Wiener.nonneg {y : Wave → Vec} {M : ℝ} (h : Wiener y M) : 0 ≤ M := by simpa using h ∅

lemma ebound_sum_shift_add {z : Wave → Vec} {E : ℝ} (h : EBound z E) (F : Finset Wave)
    (q : Wave) : ∑ p ∈ F, nsq (z (q + p)) ≤ E := by
  have hinj : ∀ a ∈ F, ∀ b ∈ F, q + a = q + b → a = b := fun a _ b _ hab => by
    simpa using hab
  rw [← Finset.sum_image (f := fun r => nsq (z r)) hinj]
  exact h _

lemma sum_mul_norm_add_le {x z : Wave → Vec} {Ex Ez : ℝ} (hx : EBound x Ex) (hz : EBound z Ez)
    (F : Finset Wave) (q : Wave) : ∑ p ∈ F, ‖x p‖ * ‖z (q + p)‖ ≤ (Ex + Ez) / 2 := by
  calc ∑ p ∈ F, ‖x p‖ * ‖z (q + p)‖ ≤ ∑ p ∈ F, (nsq (x p) + nsq (z (q + p))) / 2 :=
        sum_le_sum fun p _ => mul_norm_le _ _
    _ = ((∑ p ∈ F, nsq (x p)) + ∑ p ∈ F, nsq (z (q + p))) / 2 := by
        rw [← sum_add_distrib, sum_div]
    _ ≤ (Ex + Ez) / 2 := by linarith [hx F, ebound_sum_shift_add hz F q]

lemma sum_mul_norm_sub_le {x y : Wave → Vec} {Ex Ey : ℝ} (hx : EBound x Ex) (hy : EBound y Ey)
    (F : Finset Wave) (k : Wave) : ∑ p ∈ F, ‖x p‖ * ‖y (k - p)‖ ≤ (Ex + Ey) / 2 := by
  calc ∑ p ∈ F, ‖x p‖ * ‖y (k - p)‖ ≤ ∑ p ∈ F, (nsq (x p) + nsq (y (k - p))) / 2 :=
        sum_le_sum fun p _ => mul_norm_le _ _
    _ = ((∑ p ∈ F, nsq (x p)) + ∑ p ∈ F, nsq (y (k - p))) / 2 := by
        rw [← sum_add_distrib, sum_div]
    _ ≤ (Ex + Ey) / 2 := by linarith [hx F, hy.sum_shift F k]

/-- The shear `(k, p) ↦ (k − p, p)` of `ℤ³ × ℤ³`. -/
def shearEquiv : Wave × Wave ≃ Wave × Wave where
  toFun kp := (kp.1 - kp.2, kp.2)
  invFun qp := (qp.1 + qp.2, qp.2)
  left_inv kp := by ext <;> simp
  right_inv qp := by ext <;> simp

lemma norm_tt_le_mid (x y z : Wave → Vec) (k p : Wave) :
    ‖tt x y z (k, p)‖ ≤ 3 * (‖dotL (k - p)‖ * ‖y (k - p)‖) * (‖x p‖ * ‖z (k - p + p)‖) := by
  rw [sub_add_cancel]
  simp only [tt, norm_mul, Complex.norm_I, one_mul]
  have h1 := norm_dot_kc_le (x p) (k - p)
  have h2 := norm_dot_le (y (k - p)) (star (z k))
  rw [norm_star] at h2
  calc ‖dot (x p) (kc (k - p))‖ * ‖dot (y (k - p)) (star (z k))‖
      ≤ ‖dotL (k - p)‖ * ‖x p‖ * (3 * (‖y (k - p)‖ * ‖z k‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 3 * (‖dotL (k - p)‖ * ‖y (k - p)‖) * (‖x p‖ * ‖z k‖) := by ring

lemma norm_tt_le_last {x : Wave → Vec} (y z : Wave → Vec) {k p : Wave}
    (hx : dot (x p) (kc p) = 0) :
    ‖tt x y z (k, p)‖ ≤ 3 * (‖dotL k‖ * ‖z k‖) * (‖x p‖ * ‖y (k - p)‖) := by
  simp only [tt, norm_mul, Complex.norm_I, one_mul]
  rw [dot_kc_sub, hx, sub_zero]
  have h1 := norm_dot_kc_le (x p) k
  have h2 := norm_dot_le (y (k - p)) (star (z k))
  rw [norm_star] at h2
  calc ‖dot (x p) (kc k)‖ * ‖dot (y (k - p)) (star (z k))‖
      ≤ ‖dotL k‖ * ‖x p‖ * (3 * (‖y (k - p)‖ * ‖z k‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 3 * (‖dotL k‖ * ‖z k‖) * (‖x p‖ * ‖y (k - p)‖) := by ring

/-- **The bound with the Wiener field in the middle**: every finite sum of the terms of
`|b(x, y, z)|` is at most `3M(E_x + E_z)/2`. -/
theorem sum_norm_tt_le_mid {x y z : Wave → Vec} {Ex Ez M : ℝ} (hx : EBound x Ex)
    (hz : EBound z Ez) (hy : Wiener y M) (F : Finset (Wave × Wave)) :
    ∑ kp ∈ F, ‖tt x y z kp‖ ≤ 3 * M * ((Ex + Ez) / 2) := by
  classical
  let g : Wave × Wave → ℝ := fun qp =>
    3 * (‖dotL qp.1‖ * ‖y qp.1‖) * (‖x qp.2‖ * ‖z (qp.1 + qp.2)‖)
  have hg0 : ∀ qp, 0 ≤ g qp := fun qp => by positivity
  have h1 : ∑ kp ∈ F, ‖tt x y z kp‖ ≤ ∑ kp ∈ F, g (shearEquiv kp) :=
    sum_le_sum fun kp _ => norm_tt_le_mid x y z kp.1 kp.2
  set G := F.map shearEquiv.toEmbedding
  have hG : ∑ kp ∈ F, g (shearEquiv kp) = ∑ qp ∈ G, g qp := by
    rw [Finset.sum_map]; rfl
  rw [hG] at h1
  have h2 : ∑ qp ∈ G, g qp ≤ ∑ qp ∈ G.image Prod.fst ×ˢ G.image Prod.snd, g qp :=
    sum_le_sum_of_subset_of_nonneg subset_product fun qp _ _ => hg0 qp
  have h3 : ∑ qp ∈ G.image Prod.fst ×ˢ G.image Prod.snd, g qp ≤
      ∑ q ∈ G.image Prod.fst, 3 * (‖dotL q‖ * ‖y q‖) * ((Ex + Ez) / 2) := by
    rw [sum_product]
    refine sum_le_sum fun q _ => ?_
    simp only [g]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_mul_norm_add_le hx hz _ q) (by positivity)
  have h4 : ∑ q ∈ G.image Prod.fst, 3 * (‖dotL q‖ * ‖y q‖) * ((Ex + Ez) / 2) ≤
      3 * M * ((Ex + Ez) / 2) := by
    rw [← sum_mul, ← mul_sum]
    have := hx.nonneg
    have := hz.nonneg
    gcongr
    exact hy _
  linarith

/-- **The bound with the Wiener field last**, for divergence-free `x`: every finite sum of the
terms of `|b(x, y, z)|` is at most `3M(E_x + E_y)/2`. -/
theorem sum_norm_tt_le_last {x y z : Wave → Vec} {Ex Ey M : ℝ}
    (hxd : ∀ p, dot (x p) (kc p) = 0) (hx : EBound x Ex) (hy : EBound y Ey) (hz : Wiener z M)
    (F : Finset (Wave × Wave)) : ∑ kp ∈ F, ‖tt x y z kp‖ ≤ 3 * M * ((Ex + Ey) / 2) := by
  classical
  let g : Wave × Wave → ℝ := fun kp =>
    3 * (‖dotL kp.1‖ * ‖z kp.1‖) * (‖x kp.2‖ * ‖y (kp.1 - kp.2)‖)
  have hg0 : ∀ kp, 0 ≤ g kp := fun kp => by positivity
  have h1 : ∑ kp ∈ F, ‖tt x y z kp‖ ≤ ∑ kp ∈ F, g kp :=
    sum_le_sum fun kp _ => norm_tt_le_last y z (hxd kp.2)
  have h2 : ∑ kp ∈ F, g kp ≤ ∑ kp ∈ F.image Prod.fst ×ˢ F.image Prod.snd, g kp :=
    sum_le_sum_of_subset_of_nonneg subset_product fun kp _ _ => hg0 kp
  have h3 : ∑ kp ∈ F.image Prod.fst ×ˢ F.image Prod.snd, g kp ≤
      ∑ k ∈ F.image Prod.fst, 3 * (‖dotL k‖ * ‖z k‖) * ((Ex + Ey) / 2) := by
    rw [sum_product]
    refine sum_le_sum fun k _ => ?_
    simp only [g]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_mul_norm_sub_le hx hy _ k) (by positivity)
  have h4 : ∑ k ∈ F.image Prod.fst, 3 * (‖dotL k‖ * ‖z k‖) * ((Ex + Ey) / 2) ≤
      3 * M * ((Ex + Ey) / 2) := by
    rw [← sum_mul, ← mul_sum]
    have := hx.nonneg
    have := hy.nonneg
    gcongr
    exact hz _
  linarith

/-! ### Summation -/

lemma summable_of_bound {g : Wave × Wave → ℂ} {C : ℝ} (h : ∀ F, ∑ kp ∈ F, ‖g kp‖ ≤ C) :
    Summable g :=
  (summable_of_sum_le (fun _ => norm_nonneg _) h).of_norm

lemma norm_tsum_le_of_bound {g : Wave × Wave → ℂ} {C : ℝ} (h : ∀ F, ∑ kp ∈ F, ‖g kp‖ ≤ C) :
    ‖∑' kp, g kp‖ ≤ C :=
  (norm_tsum_le_tsum_norm (summable_of_sum_le (fun _ => norm_nonneg _) h)).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) h)

/-- Summing over `p` first. -/
lemma hasSum_fiber {g : Wave × Wave → ℂ} (hs : Summable g) :
    HasSum (fun k => ∑' p, g (k, p)) (∑' kp, g kp) :=
  hs.hasSum.prod_fiberwise fun k => (hs.prod_factor k).hasSum

lemma sum_norm_fiber_le {g : Wave × Wave → ℂ} {C : ℝ} (h : ∀ F, ∑ kp ∈ F, ‖g kp‖ ≤ C)
    (K : Finset Wave) : ∑ k ∈ K, ‖∑' p, g (k, p)‖ ≤ C := by
  classical
  have hs : Summable fun kp => ‖g kp‖ := summable_of_sum_le (fun _ => norm_nonneg _) h
  calc ∑ k ∈ K, ‖∑' p, g (k, p)‖ ≤ ∑ k ∈ K, ∑' p, ‖g (k, p)‖ :=
        sum_le_sum fun k _ => norm_tsum_le_tsum_norm (hs.prod_factor k)
    _ = ∑' p, ∑ k ∈ K, ‖g (k, p)‖ :=
        (Summable.tsum_finsetSum fun k _ => hs.prod_factor k).symm
    _ ≤ C := Real.tsum_le_of_sum_le (fun _ => sum_nonneg fun _ _ => norm_nonneg _) fun P => by
        rw [sum_comm, ← sum_product']
        exact h _

lemma hasSum_dot {f : Wave → Vec} {a : Vec} (h : HasSum f a) (w : Vec) :
    HasSum (fun p => dot (f p) w) (dot a w) := by
  unfold dot
  exact hasSum_sum fun i _ => (Pi.hasSum.1 h i).mul_right (w i)

/-- **Summing over `p` first gives the pairing of `B_k(u)` with `ẑ_k`.** -/
lemma tsum_fiber_eq {u z : Wave → Vec} {k : Wave} (hs : Summable fun p => trm k u p) :
    ∑' p, tt u u z (k, p) = dot (B k u) (star (z k)) := by
  have := hasSum_dot hs.hasSum (star (z k))
  simp only [dot_trm_star] at this
  exact this.tsum_eq

end TauTrack.S73.WeakStrong
