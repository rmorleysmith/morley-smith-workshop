import TauTrack.S73.LatticeGalerkin
import TauTrack.S73.QuaternionNeighbours

/-!
# Rotation-dilations are symmetries of Navier–Stokes on `T³` (S73 §11, H3–H4)

S73-PLAN §11.3–§11.4. An integer matrix `g` with `gᵀg = c·1` (`c ≠ 0`) is a rotation composed
with the dilation by `√c`. In physical space `v(x, t) = g u(gᵀx, ct)` is again periodic, because
`gᵀ` is integral, and it solves Navier–Stokes whenever `u` does: the rescaling `λu(λx, λ²t)`
composed with a rotation and the isogeny `gᵀ` of `T³`. In Fourier variables `v̂(gk) = g û(k)`,
supported on the sublattice `gℤ³`. For a quaternion `γ` of norm `p`, `x ↦ γxγ̄` is such a `g`
with `c = p²`.

* `IsSimilitude M c`: `MᵀM = c·1`; `isSimilitude_qmat`: the quaternion matrices, `c = N(γ)²`.
* `dot_gV`: `gv · gw = c v · w`; `leray_gW`: `P_{gk}(gw) = g P_k w`; `ksq_gW`: `|gk|² = c|k|²`.
* `push M u`: the field `v̂(gk) = gû(k)`, zero off `gℤ³`; `isGalerkinField_push`.
* `nonlin_push`: **`B_{gk}(v) = c·g B_k(u)`**; `galerkinField_push`: the Galerkin field scales by
  `c` and rotates.
* `galerkinSolution_push`: **if `U` solves the Galerkin system on `S` with viscosity `ν`, then
  `V(t) = push M (U(ct))` solves it on `gS` with the same `ν`.**
* `norm_push_sq`: `|gv|² = c|v|²`.
* `ensemble_P4_moment`, `ensemble_energy`: for the `8(p + 1)` images of one field under the
  quaternions of norm `p = 3`, the energy and the cubic moment of the spectrum are
  **`8(p + 1)p²E` and `8λ_p p² A₄`**. So averaging over the neighbours multiplies the normalised
  anisotropy `A₄/(|k|⁴E)` by `λ_p/(p⁴(p + 1))` exactly (`−13/27` at `p = 3`).

What is proved is a symmetry and an identity about averages. A single solution is not an
average over its images: the flow chooses its branch, and blow-up would need the coherence that
the average removes.
-/

open Complex hiding normSq
open Finset

namespace TauTrack.S73.LatticeSimilitude

open GalerkinEnergy LatticeShells QuaternionNeighbours

variable {M : Matrix (Fin 3) (Fin 3) ℤ} {c : ℤ}

/-- `MᵀM = c·1`. -/
def IsSimilitude (M : Matrix (Fin 3) (Fin 3) ℤ) (c : ℤ) : Prop :=
  ∀ j l, ∑ i, M i j * M i l = if j = l then c else 0

/-- `M` on wavevectors. -/
def gW (M : Matrix (Fin 3) (Fin 3) ℤ) (k : Wave) : Wave := fun i => ∑ j, M i j * k j

/-- `M` on complex vectors. -/
def gV (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Vec) : Vec := fun i => ∑ j, (M i j : ℂ) * v j

theorem gW_sub (M : Matrix (Fin 3) (Fin 3) ℤ) (a b : Wave) : gW M (a - b) = gW M a - gW M b := by
  funext i
  simp [gW, mul_sub, sum_sub_distrib]

theorem gW_neg (M : Matrix (Fin 3) (Fin 3) ℤ) (a : Wave) : gW M (-a) = -gW M a := by
  funext i
  simp [gW, sum_neg_distrib]

theorem gW_zero (M : Matrix (Fin 3) (Fin 3) ℤ) : gW M 0 = 0 := by
  funext i
  simp [gW]

theorem kc_gW (M : Matrix (Fin 3) (Fin 3) ℤ) (k : Wave) : kc (gW M k) = gV M (kc k) := by
  funext i
  simp [kc, gW, gV]

theorem gV_zero (M : Matrix (Fin 3) (Fin 3) ℤ) : gV M 0 = 0 := by
  funext i
  simp [gV]

theorem star_gV (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Vec) : star (gV M v) = gV M (star v) := by
  funext i
  simp [gV, Complex.star_def, map_sum]

theorem gV_sub_smul (M : Matrix (Fin 3) (Fin 3) ℤ) (v w : Vec) (a : ℂ) :
    gV M (fun i => v i - a * w i) = fun i => gV M v i - a * gV M w i := by
  funext i
  simp only [gV, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem isSimilitude_cast (hM : IsSimilitude M c) (j l : Fin 3) :
    ∑ i, (M i j : ℂ) * M i l = if j = l then (c : ℂ) else 0 := by
  have h := congrArg (Int.cast : ℤ → ℂ) (hM j l)
  push_cast at h
  rw [h]

/-- **`gv · gw = c v · w`.** -/
theorem dot_gV (hM : IsSimilitude M c) (v w : Vec) : dot (gV M v) (gV M w) = c * dot v w := by
  have hM' := isSimilitude_cast hM
  calc dot (gV M v) (gV M w) =
      ∑ j, ∑ l, (∑ i, (M i j : ℂ) * M i l) * (v j * w l) := by
        simp only [dot, gV, Fin.sum_univ_three]
        ring
    _ = ∑ j, ∑ l, (if j = l then (c : ℂ) else 0) * (v j * w l) := by simp only [hM']
    _ = c * dot v w := by
        simp [dot, Fin.sum_univ_three]
        ring

theorem gW_transpose (hM : IsSimilitude M c) (x : Wave) (j : Fin 3) :
    ∑ i, M i j * gW M x i = c * x j := by
  have hM' : ∀ j l, ∑ i, M i j * M i l = if j = l then c else 0 := hM
  calc ∑ i, M i j * gW M x i = ∑ l, (∑ i, M i j * M i l) * x l := by
        simp only [gW, Fin.sum_univ_three]
        ring
    _ = ∑ l, (if j = l then c else 0) * x l := by simp only [hM']
    _ = c * x j := by fin_cases j <;> simp [Fin.sum_univ_three]

theorem gW_injective (hM : IsSimilitude M c) (hc : c ≠ 0) : Function.Injective (gW M) := by
  intro x y h
  funext j
  have hx := gW_transpose hM x j
  rw [h, gW_transpose hM y j] at hx
  exact (mul_left_cancel₀ hc hx).symm

theorem dot_kc_self (k : Wave) : dot (kc k) (kc k) = (ksq k : ℂ) := by
  simp [dot, kc, ksq, sq]

/-- **`|gk|² = c|k|²`.** -/
theorem ksq_gW (hM : IsSimilitude M c) (k : Wave) : ksq (gW M k) = c * ksq k := by
  have h := dot_gV hM (kc k) (kc k)
  rw [← kc_gW, dot_kc_self, dot_kc_self] at h
  exact_mod_cast h

/-- **`P_{gk}(gw) = g P_k w`.** -/
theorem leray_gW (hM : IsSimilitude M c) (hc : c ≠ 0) (k : Wave) (w : Vec) :
    leray (gW M k) (gV M w) = gV M (leray k w) := by
  by_cases hk : k = 0
  · subst hk
    rw [gW_zero]
    simp [leray]
  · have hgk : gW M k ≠ 0 := fun h => hk (gW_injective hM hc (h.trans (gW_zero M).symm))
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    unfold leray
    rw [if_neg hgk, if_neg hk, kc_gW, dot_gV hM, dot_gV hM, gV_sub_smul]
    funext i
    rw [mul_div_mul_left _ _ hc']

theorem leray_smul (k : Wave) (a : ℂ) (v : Vec) :
    leray k (fun i => a * v i) = fun i => a * leray k v i := by
  unfold leray
  split_ifs
  · rfl
  · funext i
    simp only [dot, mul_sum]
    rw [show ∑ x, kc k x * (a * v x) = a * ∑ x, kc k x * v x by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
    ring

open Classical in
/-- **The pushed field** `v̂(gk) = gû(k)`, zero off `gℤ³`. -/
noncomputable def push (M : Matrix (Fin 3) (Fin 3) ℤ) (u : Wave → Vec) (k : Wave) : Vec :=
  if h : ∃ x, gW M x = k then gV M (u h.choose) else 0

theorem push_gW (hM : IsSimilitude M c) (hc : c ≠ 0) (u : Wave → Vec) (x : Wave) :
    push M u (gW M x) = gV M (u x) := by
  have h : ∃ y, gW M y = gW M x := ⟨x, rfl⟩
  rw [push, dif_pos h, gW_injective hM hc h.choose_spec]

theorem push_of_notMem (u : Wave → Vec) {k : Wave} (hk : ¬ ∃ x, gW M x = k) : push M u k = 0 := by
  rw [push, dif_neg hk]

/-- The embedding `k ↦ gk`. -/
def gEmb (hM : IsSimilitude M c) (hc : c ≠ 0) : Wave ↪ Wave := ⟨gW M, gW_injective hM hc⟩

/-- **The pushed field is a Galerkin field on `gS`.** -/
theorem isGalerkinField_push (hM : IsSimilitude M c) (hc : c ≠ 0) {S : Finset Wave}
    {u : Wave → Vec} (hu : IsGalerkinField S u) :
    IsGalerkinField (S.map (gEmb hM hc)) (push M u) where
  support k hk := by
    by_cases h : ∃ x, gW M x = k
    · obtain ⟨x, rfl⟩ := h
      have hx : x ∉ S := fun hx => hk (mem_map_of_mem (gEmb hM hc) hx)
      rw [push_gW hM hc, hu.support x hx, gV_zero]
    · exact push_of_notMem u h
  real k := by
    by_cases h : ∃ x, gW M x = k
    · obtain ⟨x, rfl⟩ := h
      rw [← gW_neg, push_gW hM hc, push_gW hM hc, hu.real, star_gV]
    · have h' : ¬ ∃ x, gW M x = -k := fun ⟨x, hx⟩ =>
        h ⟨-x, by rw [gW_neg, hx, neg_neg]⟩
      rw [push_of_notMem u h, push_of_notMem u h', star_zero]
  divFree k := by
    by_cases h : ∃ x, gW M x = k
    · obtain ⟨x, rfl⟩ := h
      rw [push_gW hM hc, kc_gW, dot_gV hM, hu.divFree, mul_zero]
    · rw [push_of_notMem u h, dot_zero_left]

/-- **`B_{gk}(v) = c·gB_k(u)`.** -/
theorem nonlin_push (hM : IsSimilitude M c) (hc : c ≠ 0) (S : Finset Wave) (u : Wave → Vec)
    (k : Wave) :
    nonlin (S.map (gEmb hM hc)) (push M u) (gW M k) =
      fun i => (c : ℂ) * gV M (nonlin S u k) i := by
  funext i
  simp only [nonlin, sum_map, gV, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hgp : (gEmb hM hc) p = gW M p := rfl
  rw [hgp, ← gW_sub, push_gW hM hc, push_gW hM hc, kc_gW, dot_gV hM]
  simp only [gV, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- **The Galerkin field scales by `c` and rotates.** -/
theorem galerkinField_push (hM : IsSimilitude M c) (hc : c ≠ 0) (S : Finset Wave) (ν : ℝ)
    (u : Wave → Vec) (k : Wave) :
    galerkinField (S.map (gEmb hM hc)) ν (push M u) (gW M k) =
      fun i => (c : ℂ) * gV M (galerkinField S ν u k) i := by
  funext i
  show -leray (gW M k) (nonlin (S.map (gEmb hM hc)) (push M u) (gW M k)) i -
      ((ν * ksq (gW M k) : ℝ) : ℂ) * push M u (gW M k) i = _
  rw [nonlin_push hM hc, leray_smul, leray_gW hM hc, push_gW hM hc, ksq_gW hM]
  simp only [gV, galerkinField, Fin.sum_univ_three]
  push_cast
  ring

/-- **Rotation-dilations map Galerkin solutions to Galerkin solutions**: if `U` solves the
Galerkin system on `S`, then `V(t) = push M (U(ct))` solves it on `gS`, with the same `ν`. -/
theorem galerkinSolution_push (hM : IsSimilitude M c) (hc : c ≠ 0) {S : Finset Wave} {ν : ℝ}
    {U : Wave → ℝ → Vec} (hs : GalerkinSolution S ν U) :
    GalerkinSolution (S.map (gEmb hM hc)) ν fun k t => push M (fun x => U x (c * t)) k where
  hasDerivAt k hk i t := by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hk
    have hgx : (gEmb hM hc) x = gW M x := rfl
    simp only [hgx, push_gW hM hc]
    rw [galerkinField_push hM hc]
    simp only [gV, mul_sum]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => (c : ℝ) * t) (c : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (c : ℝ)
    have h2 := (hs.hasDerivAt x hx j ((c : ℝ) * t)).scomp t h1
    have h3 := h2.const_mul (M i j : ℂ)
    refine h3.congr_deriv ?_
    rw [Complex.real_smul]
    push_cast
    ring
  field t := isGalerkinField_push hM hc (hs.field (c * t))

/-! ### Energies under the push -/

/-- `|gv|² = c|v|²`. -/
theorem norm_push_sq (hM : IsSimilitude M c) (v : Vec) :
    ∑ i, ‖gV M v i‖ ^ 2 = c * ∑ i, ‖v i‖ ^ 2 := by
  have h := dot_gV hM v (star v)
  rw [← star_gV] at h
  have h' := congrArg re h
  rw [re_dot_star, ← Complex.ofReal_intCast, re_ofReal_mul, re_dot_star] at h'
  exact h'

/-! ### The quaternion matrices -/

/-- The matrix of `x ↦ γxγ̄`. -/
def qmat (γ : Quat) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![γ.1 ^ 2 + γ.2.1 ^ 2 - γ.2.2.1 ^ 2 - γ.2.2.2 ^ 2, 2 * (γ.2.1 * γ.2.2.1 - γ.1 * γ.2.2.2),
      2 * (γ.2.1 * γ.2.2.2 + γ.1 * γ.2.2.1);
    2 * (γ.2.1 * γ.2.2.1 + γ.1 * γ.2.2.2), γ.1 ^ 2 - γ.2.1 ^ 2 + γ.2.2.1 ^ 2 - γ.2.2.2 ^ 2,
      2 * (γ.2.2.1 * γ.2.2.2 - γ.1 * γ.2.1);
    2 * (γ.2.1 * γ.2.2.2 - γ.1 * γ.2.2.1), 2 * (γ.2.2.1 * γ.2.2.2 + γ.1 * γ.2.1),
      γ.1 ^ 2 - γ.2.1 ^ 2 - γ.2.2.1 ^ 2 + γ.2.2.2 ^ 2]

theorem gW_qmat (γ : Quat) (x : Wave) : gW (qmat γ) x = qact γ x := by
  funext i
  fin_cases i <;> simp [gW, qmat, qact, qx, qy, qz, Fin.sum_univ_three]

/-- **`qmatᵀ qmat = N(γ)²·1`.** -/
theorem isSimilitude_qmat (γ : Quat) : IsSimilitude (qmat γ) (qnorm γ ^ 2) := by
  intro j l
  fin_cases j <;> fin_cases l <;> simp [qmat, qnorm, Fin.sum_univ_three] <;> ring

theorem qnorm_ne_zero {p : ℕ} (hp : 0 < p) {γ : Quat} (hγ : γ ∈ lipschitz p) : qnorm γ ^ 2 ≠ 0 := by
  rw [qnorm_of_mem hγ]
  exact pow_ne_zero 2 (by exact_mod_cast hp.ne')

/-! ### The ensemble of neighbours (H4) -/

/-- **The cubic moment of the ensemble.** For any field `u` on `S`, the `32` images under the
quaternions of norm `3` together carry `8·(−156)·9` times the cubic moment of `u`. -/
theorem ensemble_P4_moment (S : Finset Wave) (u : Wave → Vec) :
    ∑ γ ∈ lipschitz 3, ∑ x ∈ S,
        (∑ i, ‖push (qmat γ) u (qact γ x) i‖ ^ 2) * (P4 (qact γ x) : ℝ) =
      8 * (-156) * 9 * ∑ x ∈ S, (∑ i, ‖u x i‖ ^ 2) * (P4 x : ℝ) := by
  have h : ∀ γ ∈ lipschitz 3, ∀ x, (∑ i, ‖push (qmat γ) u (qact γ x) i‖ ^ 2) =
      9 * ∑ i, ‖u x i‖ ^ 2 := by
    intro γ hγ x
    have hs := isSimilitude_qmat γ
    rw [← gW_qmat, push_gW hs (qnorm_ne_zero (by norm_num) hγ), norm_push_sq hs,
      qnorm_of_mem hγ]
    norm_num
  rw [sum_congr rfl fun γ hγ => sum_congr rfl fun x _ =>
    congrArg (· * (P4 (qact γ x) : ℝ)) (h γ hγ x), sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hP : ∑ γ ∈ lipschitz 3, (P4 (qact γ x) : ℝ) = 8 * (-156) * (P4 x : ℝ) := by
    exact_mod_cast sum_P4_qact_three x
  rw [← mul_sum, hP]
  ring

/-- **The energy of the ensemble**: `8(3 + 1)·9` times the energy of `u`. -/
theorem ensemble_energy (S : Finset Wave) (u : Wave → Vec) :
    ∑ γ ∈ lipschitz 3, ∑ x ∈ S, ∑ i, ‖push (qmat γ) u (qact γ x) i‖ ^ 2 =
      8 * (3 + 1) * 9 * ∑ x ∈ S, ∑ i, ‖u x i‖ ^ 2 := by
  have h : ∀ γ ∈ lipschitz 3, ∀ x, (∑ i, ‖push (qmat γ) u (qact γ x) i‖ ^ 2) =
      9 * ∑ i, ‖u x i‖ ^ 2 := by
    intro γ hγ x
    have hs := isSimilitude_qmat γ
    rw [← gW_qmat, push_gW hs (qnorm_ne_zero (by norm_num) hγ), norm_push_sq hs,
      qnorm_of_mem hγ]
    norm_num
  rw [sum_congr rfl fun γ hγ => sum_congr rfl fun x _ => h γ hγ x, sum_comm]
  simp only [sum_const, card_lipschitz.1, nsmul_eq_mul, ← mul_sum]
  push_cast
  ring

end TauTrack.S73.LatticeSimilitude
