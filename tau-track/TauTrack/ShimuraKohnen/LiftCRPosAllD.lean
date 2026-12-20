module

public import Mathlib

@[expose] public section

namespace TauTrack.ShimuraKohnen

open Complex

/-- Cauchy–Riemann argument at `z₀ = 2i`: the holomorphic functional relation forces `C = 0`. -/
theorem eq_zero_of_holomorphic_rel (C : ℂ) (lam : ℕ) (hlam : 2 ≤ lam) (he : Even lam)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.im})
    (hrel : ∀ z : ℂ, 0 < z.im → F (-1 / z) - z ^ (2 * lam) * F z =
      C * (z ^ (2 * lam) - ((Complex.normSq z : ℝ) : ℂ) ^ (lam - 1)) /
        ((z.im : ℝ) : ℂ) ^ (lam - 1)) : C = 0 := by
  obtain ⟨j, rfl⟩ := he
  obtain ⟨k, hk⟩ : ∃ k, j + j = 2 * k + 2 := ⟨j - 1, by omega⟩
  rw [hk] at hrel
  have e1 : 2 * (2 * k + 2) = 4 * k + 4 := by ring
  have e2 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
  rw [e2, e1] at hrel
  set Gf : ℂ → ℂ := fun z => F (-1 / z) - z ^ (4 * k + 4) * F z with hGf
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h0 : (2 * I : ℂ) ≠ 0 := by simp
  have hv : (-1 / (2 * I) : ℂ) = I / 2 := by
    field_simp
    simp
  have hmem : (-1 / (2 * I) : ℂ) ∈ {w : ℂ | 0 < w.im} := by
    rw [hv]; simp
  have hFd : DifferentiableAt ℂ F (-1 / (2 * I)) :=
    hF.differentiableAt (hopen.mem_nhds hmem)
  have hFd2 : DifferentiableAt ℂ F (2 * I) :=
    hF.differentiableAt (hopen.mem_nhds (by simp))
  have hinv : DifferentiableAt ℂ (fun z : ℂ => -1 / z) (2 * I) :=
    (differentiableAt_const _).div differentiableAt_id h0
  have hGd : DifferentiableAt ℂ Gf (2 * I) := by
    have a := DifferentiableAt.comp (2 * I) hFd hinv
    have b := (differentiableAt_id.pow (4 * k + 4)).mul hFd2
    exact a.sub b
  have hD := hGd.hasDerivAt
  set G' := deriv Gf (2 * I) with hG'
  have hD1 : HasDerivAt (fun w : ℂ => Gf (2 * I + w)) G' 0 :=
    HasDerivAt.comp_const_add (2 * I) 0 (by simpa using hD)
  have hl1 := hD1.comp_ofReal
  have hlin : HasDerivAt (fun w : ℂ => 2 * I + I * w) I 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul I).const_add (2 * I)
  have hD2 : HasDerivAt (fun w : ℂ => Gf (2 * I + I * w)) (G' * I) 0 := by
    have hh : HasDerivAt Gf G' (2 * I + I * 0) := by simpa using hD
    exact HasDerivAt.comp (0 : ℂ) hh hlin
  have hl2 := hD2.comp_ofReal
  have hE1 : HasDerivAt (fun w : ℂ => C * ((2 * I + w) ^ (4 * k + 4) - (w ^ 2 + 4) ^ (2 * k + 1))
      / 2 ^ (2 * k + 1))
      (C * ((4 * (k : ℂ) + 4) * (2 * I) ^ (4 * k + 3) - 0) / 2 ^ (2 * k + 1)) 0 := by
    have a : HasDerivAt (fun w : ℂ => (2 * I + w) ^ (4 * k + 4))
        ((4 * (k : ℂ) + 4) * (2 * I) ^ (4 * k + 3)) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).const_add (2 * I)).fun_pow (4 * k + 4)
      refine this.congr_deriv ?_
      have : 4 * k + 4 - 1 = 4 * k + 3 := by omega
      simp [this]
    have b : HasDerivAt (fun w : ℂ => (w ^ 2 + 4) ^ (2 * k + 1)) 0 0 := by
      have := (((hasDerivAt_id (0 : ℂ)).fun_pow 2).add_const 4).fun_pow (2 * k + 1)
      exact this.congr_deriv (by simp)
    exact ((a.sub b).const_mul C).div_const _
  have hE2 : HasDerivAt (fun w : ℂ => C * ((2 + w) ^ (2 * k + 3) - (2 + w) ^ (2 * k + 1)))
      (C * ((2 * (k : ℂ) + 3) * 2 ^ (2 * k + 2) - (2 * (k : ℂ) + 1) * 2 ^ (2 * k))) 0 := by
    have a := ((hasDerivAt_id (0 : ℂ)).const_add 2).fun_pow (2 * k + 3)
    have b := ((hasDerivAt_id (0 : ℂ)).const_add 2).fun_pow (2 * k + 1)
    refine (a.sub b).const_mul C |>.congr_deriv ?_
    have h1 : 2 * k + 3 - 1 = 2 * k + 2 := by omega
    simp [h1]
  have heq1 : ∀ h : ℝ, Gf (2 * I + (h : ℂ)) =
      C * ((2 * I + (h : ℂ)) ^ (4 * k + 4) - ((h : ℂ) ^ 2 + 4) ^ (2 * k + 1))
        / 2 ^ (2 * k + 1) := by
    intro h
    have him : (2 * I + (h : ℂ)).im = 2 := by simp
    have hns : Complex.normSq (2 * I + (h : ℂ)) = h ^ 2 + 4 := by
      simp [Complex.normSq_apply]; ring
    have := hrel (2 * I + (h : ℂ)) (by rw [him]; norm_num)
    rw [him, hns] at this
    simp only [hGf]
    rw [this]
    push_cast
    rfl
  have heq2 : ∀ h : ℝ, -2 < h → Gf (2 * I + I * (h : ℂ)) =
      C * ((2 + (h : ℂ)) ^ (2 * k + 3) - (2 + (h : ℂ)) ^ (2 * k + 1)) := by
    intro h hh
    have him : (2 * I + I * (h : ℂ)).im = 2 + h := by simp
    have hns : Complex.normSq (2 * I + I * (h : ℂ)) = (2 + h) ^ 2 := by
      simp [Complex.normSq_apply]; ring
    have := hrel (2 * I + I * (h : ℂ)) (by rw [him]; linarith)
    rw [him, hns] at this
    have hz : (2 * I + I * (h : ℂ)) = (2 + (h : ℂ)) * I := by ring
    have hI : I ^ (4 * k + 4) = 1 := by
      rw [pow_add, pow_mul, Complex.I_pow_four]; simp
    have ha : (2 + (h : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 2 + h := by linarith
      exact_mod_cast this.ne'
    simp only [hGf]
    rw [this, hz, mul_pow, hI]
    push_cast
    generalize (2 + (h : ℂ)) = a at ha ⊢
    rw [div_eq_iff (pow_ne_zero _ ha), ← pow_mul]
    ring
  have hev1 : (fun h : ℝ => C * ((2 * I + (h : ℂ)) ^ (4 * k + 4)
      - ((h : ℂ) ^ 2 + 4) ^ (2 * k + 1)) / 2 ^ (2 * k + 1)) =ᶠ[nhds (0 : ℝ)]
      (fun h : ℝ => Gf (2 * I + (h : ℂ))) :=
    Filter.Eventually.of_forall (fun h => (heq1 h).symm)
  have hev2 : (fun h : ℝ => C * ((2 + (h : ℂ)) ^ (2 * k + 3) - (2 + (h : ℂ)) ^ (2 * k + 1)))
      =ᶠ[nhds (0 : ℝ)] (fun h : ℝ => Gf (2 * I + I * (h : ℂ))) := by
    filter_upwards [Ioi_mem_nhds (show (-2 : ℝ) < 0 by norm_num)] with h hh
    exact (heq2 h hh).symm
  have u1 := (hl1.congr_of_eventuallyEq hev1).unique hE1.comp_ofReal
  have u2 := (hl2.congr_of_eventuallyEq hev2).unique hE2.comp_ofReal
  have hI3 : (I : ℂ) ^ (4 * k + 3) = -I := by
    rw [pow_add, pow_mul, Complex.I_pow_four]; simp [pow_succ]
  have hp : (2 * I : ℂ) ^ (4 * k + 3) = -I * 2 ^ (4 * k + 3) := by
    rw [mul_pow, hI3]; ring
  have h2 : (2 : ℂ) ^ (4 * k + 3) = 2 ^ (2 * k + 1) * 2 ^ (2 * k + 2) := by
    rw [← pow_add]; ring_nf
  have hne : (2 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hp, h2] at u1
  rw [u1] at u2
  have hII : (I : ℂ) * I = -1 := Complex.I_mul_I
  have e3 : C * ((4 * (k : ℂ) + 4) * (-I * (2 ^ (2 * k + 1) * 2 ^ (2 * k + 2))) - 0)
      / 2 ^ (2 * k + 1) * I = C * (4 * (k : ℂ) + 4) * 2 ^ (2 * k + 2) := by
    field_simp
    linear_combination (C * (4 * (k : ℂ) + 4) * 2 ^ (2 * k + 1) * 2 ^ (2 * k + 2)) * (-hII)
  rw [e3] at u2
  have e4 : (2 : ℂ) ^ (2 * k + 2) = 4 * 2 ^ (2 * k) := by ring
  rw [e4] at u2
  have key : C * ((10 * (k : ℂ) + 5) * 2 ^ (2 * k)) = 0 := by linear_combination u2
  have hk0 : ((10 * (k : ℂ) + 5) * 2 ^ (2 * k)) ≠ 0 := by
    have : (10 * (k : ℂ) + 5) = ((10 * k + 5 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact mul_ne_zero (by exact_mod_cast (by omega : 10 * k + 5 ≠ 0))
      (pow_ne_zero _ (by norm_num))
  exact (mul_eq_zero.mp key).resolve_right hk0

end TauTrack.ShimuraKohnen
