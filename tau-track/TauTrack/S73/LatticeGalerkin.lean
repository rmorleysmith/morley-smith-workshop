import TauTrack.S73.LatticeShells
import TauTrack.S73.GalerkinHelicity

/-!
# Galerkin truncations on lattice balls: shell budgets (S73 §10, L4)

The natural Galerkin sets on `T³` are the lattice balls `S_N = {k ∈ ℤ³ : 0 < |k|² ≤ N}`, unions
of the shells of `LatticeShells`. On them the Galerkin flow of F3 and F5 splits into a budget
for each shell:

* `ball N`, `mem_ball`, `neg_mem_ball`, `zero_notMem_ball`: `S_N` is symmetric and omits `0`.
* `card_ball`: **`#S_N = ∑_{n=1}^N r₃(n)`**; `card_ball_three`: `#S_3 = 6 + 12 + 8 = 26`.
* `shellEnergy S U n`, `shellTransfer S u n`: the energy `E_n = ∑_{|k|² = n} |û_k|²` of the shell
  and the rate `T_n = −2 Re ∑_{|k|² = n} P_kB_k · conj û_k` at which the nonlinearity feeds it.
* `hasDerivAt_shellEnergy`: **`E_n' = T_n − 2νn E_n`**. The dissipation is diagonal in the
  shells with rate `2νn`: the lattice sees the linear part exactly.
* `sum_shellTransfer`: **`∑_{n=1}^N T_n = 0`** on `S_N` (F3's `pair_leray_nonlin`): the
  nonlinearity only moves energy between shells.
* `energy_eq_sum_shellEnergy`: `E = ∑_n E_n`.
* The same for helicity, with F5's transfer: `shellHelicity`, `shellHelTransfer`,
  `hasDerivAt_shellHelicity` (**`H_n' = T^H_n − 2νn H_n`**) and `sum_shellHelTransfer`
  (**`∑_n T^H_n = 0`**).
* `IsGalerkinField.mono`, `beltrami_isGalerkinField_ball`, `shellHelicity_beltrami`: the Beltrami
  mode of F5 is a Galerkin field on `S_1` with `H_1 = 1` (a witness).

So a function of the shell totals `(E_n)` — a modular form, an `L`-series of `LatticeEpstein` —
evolves only through the `T_n`, and the `T_n` depend on the phases and directions of the `û_k`
inside the shells, through the triads `k = p + q`. The script `s73_lattice_galerkin.py` shows
two fields with the same `(E_n)` and different `(T_n)`.
-/

open Complex hiding normSq
open Finset

namespace TauTrack.S73.LatticeGalerkin

open GalerkinEnergy GalerkinHelicity LatticeShells

/-! ### Lattice balls -/

/-- **The lattice ball** `S_N = {k ∈ ℤ³ : 0 < |k|² ≤ N}`. -/
def ball (N : ℕ) : Finset Wave :=
  (box (Nat.sqrt N)).filter fun k => 0 < normSq k ∧ normSq k ≤ N

theorem mem_ball {k : Wave} {N : ℕ} : k ∈ ball N ↔ 0 < normSq k ∧ normSq k ≤ N := by
  rw [ball, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_box_of_normSq_le h.2, h⟩⟩

theorem normSq_neg (k : Wave) : normSq (-k) = normSq k := by simp [normSq]

theorem neg_mem_ball {k : Wave} {N : ℕ} : -k ∈ ball N ↔ k ∈ ball N := by
  rw [mem_ball, mem_ball, normSq_neg]

theorem zero_notMem_ball (N : ℕ) : (0 : Wave) ∉ ball N := by
  rw [mem_ball]
  simp [normSq]

theorem mapsTo_ball (N : ℕ) : ∀ k ∈ ball N, normSq k ∈ Icc 1 N := fun _ hk =>
  mem_Icc.mpr (mem_ball.mp hk)

/-- **`#S_N = ∑_{n=1}^N r₃(n)`.** -/
theorem card_ball (N : ℕ) : #(ball N) = ∑ n ∈ Icc 1 N, r3 n := by
  rw [card_eq_sum_card_fiberwise (f := normSq) (t := Icc 1 N) fun k hk => mapsTo_ball N k hk]
  refine sum_congr rfl fun n hn => ?_
  rw [r3]
  congr 1
  ext k
  simp only [mem_filter, mem_ball, mem_shell_iff]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨mem_Icc.mp hn, rfl⟩

theorem card_ball_three : #(ball 3) = 26 := by decide +kernel

/-! ### Shell budgets for energy -/

variable {S : Finset Wave} {ν : ℝ} {U : Wave → ℝ → Vec}

/-- The energy of the shell `|k|² = n`. -/
noncomputable def shellEnergy (S : Finset Wave) (U : Wave → ℝ → Vec) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ S.filter (fun k => normSq k = n), ∑ i, ‖U k t i‖ ^ 2

/-- The transfer into the shell: `T_n = −2 Re ∑_{|k|² = n} P_kB_k · conj û_k`. -/
noncomputable def shellTransfer (S : Finset Wave) (u : Wave → Vec) (n : ℕ) : ℝ :=
  ∑ k ∈ S.filter (fun k => normSq k = n), -2 * (dot (leray k (nonlin S u k)) (star (u k))).re

/-- The energy of one mode: `(|û_k|²)' = −2 Re(P_kB_k · conj û_k) − 2ν|k|²|û_k|²`. -/
theorem hasDerivAt_modeEnergy (hs : GalerkinSolution S ν U) {k : Wave} (hk : k ∈ S) (t : ℝ) :
    HasDerivAt (fun t => ∑ i, ‖U k t i‖ ^ 2)
      (-2 * (dot (leray k (nonlin S (fun k => U k t) k)) (star (U k t))).re -
        2 * ν * (ksq k * ∑ i, ‖U k t i‖ ^ 2)) t := by
  have hd := HasDerivAt.fun_sum fun i (_ : i ∈ univ) => (hs.hasDerivAt k hk i t).norm_sq
  refine hd.congr_deriv ?_
  have h1 : ∑ i, 2 * inner ℝ (U k t i) (galerkinField S ν (fun k => U k t) k i) =
      2 * (dot (galerkinField S ν (fun k => U k t) k) (star (U k t))).re := by
    simp only [Complex.inner, dot, re_sum, Finset.mul_sum, Pi.star_apply, Complex.star_def]
  have h2 : dot (galerkinField S ν (fun k => U k t) k) (star (U k t)) =
      -dot (leray k (nonlin S (fun k => U k t) k)) (star (U k t)) -
        ((ν * ksq k : ℝ) : ℂ) * dot (U k t) (star (U k t)) := by
    simp only [galerkinField, dot, Finset.mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h1, h2, sub_re, neg_re, re_ofReal_mul, re_dot_star]
  ring

/-- **The shell budget `E_n' = T_n − 2νn E_n`.** -/
theorem hasDerivAt_shellEnergy (hs : GalerkinSolution S ν U) (n : ℕ) (t : ℝ) :
    HasDerivAt (shellEnergy S U n)
      (shellTransfer S (fun k => U k t) n - 2 * ν * n * shellEnergy S U n t) t := by
  have hd := HasDerivAt.fun_sum fun k (hk : k ∈ S.filter (fun k => normSq k = n)) =>
    hasDerivAt_modeEnergy hs (mem_filter.mp hk).1 t
  refine hd.congr_deriv ?_
  rw [sum_sub_distrib, shellTransfer, shellEnergy, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [ksq_eq_normSq, (mem_filter.mp hk).2]
  ring

theorem energy_eq_sum_shellEnergy (N : ℕ) (U : Wave → ℝ → Vec) (t : ℝ) :
    energy (ball N) U t = ∑ n ∈ Icc 1 N, shellEnergy (ball N) U n t :=
  (sum_fiberwise_of_maps_to (mapsTo_ball N) _).symm

/-- **`∑_{n=1}^N T_n = 0`**: the nonlinearity moves energy between shells. -/
theorem sum_shellTransfer {N : ℕ} {u : Wave → Vec} (hu : IsGalerkinField (ball N) u) :
    ∑ n ∈ Icc 1 N, shellTransfer (ball N) u n = 0 := by
  unfold shellTransfer
  rw [sum_fiberwise_of_maps_to (mapsTo_ball N), ← mul_sum, ← re_sum, pair_leray_nonlin hu,
    zero_re, mul_zero]

/-! ### Shell budgets for helicity -/

/-- The helicity of the shell `|k|² = n`. -/
noncomputable def shellHelicity (S : Finset Wave) (U : Wave → ℝ → Vec) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ S.filter (fun k => normSq k = n), (dot (U k t) (star (vort k (U k t)))).re

/-- The helicity transfer into the shell. -/
noncomputable def shellHelTransfer (S : Finset Wave) (u : Wave → Vec) (n : ℕ) : ℝ :=
  ∑ k ∈ S.filter (fun k => normSq k = n),
    -2 * (dot (leray k (nonlin S u k)) (star (vort k (u k)))).re

theorem hasDerivAt_modeHelicity (hs : GalerkinSolution S ν U) {k : Wave} (hk : k ∈ S) (t : ℝ) :
    HasDerivAt (fun t => (dot (U k t) (star (vort k (U k t)))).re)
      (-2 * (dot (leray k (nonlin S (fun k => U k t) k)) (star (vort k (U k t)))).re -
        2 * ν * (ksq k * (dot (U k t) (star (vort k (U k t)))).re)) t := by
  have hd := hasDerivAt_dot_star_vort (k := k) (hasDerivAt_pi.2 fun i => hs.hasDerivAt k hk i t)
  refine hd.congr_deriv ?_
  have h2 : dot (galerkinField S ν (fun k => U k t) k) (star (vort k (U k t))) =
      -dot (leray k (nonlin S (fun k => U k t) k)) (star (vort k (U k t))) -
        ((ν * ksq k : ℝ) : ℂ) * dot (U k t) (star (vort k (U k t))) := by
    simp only [galerkinField, dot, Finset.mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h2, sub_re, neg_re, re_ofReal_mul]
  ring

/-- **The helicity budget `H_n' = T^H_n − 2νn H_n`.** -/
theorem hasDerivAt_shellHelicity (hs : GalerkinSolution S ν U) (n : ℕ) (t : ℝ) :
    HasDerivAt (shellHelicity S U n)
      (shellHelTransfer S (fun k => U k t) n - 2 * ν * n * shellHelicity S U n t) t := by
  have hd := HasDerivAt.fun_sum fun k (hk : k ∈ S.filter (fun k => normSq k = n)) =>
    hasDerivAt_modeHelicity hs (mem_filter.mp hk).1 t
  refine hd.congr_deriv ?_
  rw [sum_sub_distrib, shellHelTransfer, shellHelicity, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [ksq_eq_normSq, (mem_filter.mp hk).2]
  ring

/-- **`∑_{n=1}^N T^H_n = 0`** (F5's transfer identity). -/
theorem sum_shellHelTransfer {N : ℕ} {u : Wave → Vec} (hu : IsGalerkinField (ball N) u) :
    ∑ n ∈ Icc 1 N, shellHelTransfer (ball N) u n = 0 := by
  unfold shellHelTransfer
  rw [sum_fiberwise_of_maps_to (mapsTo_ball N), ← mul_sum, ← re_sum, transfer_leray_eq_zero hu,
    zero_re, mul_zero]

/-! ### A witness on `S_1` -/

theorem _root_.TauTrack.S73.GalerkinEnergy.IsGalerkinField.mono {S T : Finset Wave}
    {u : Wave → Vec} (hu : IsGalerkinField S u) (h : S ⊆ T) : IsGalerkinField T u where
  support k hk := hu.support k fun hS => hk (h hS)
  real := hu.real
  divFree := hu.divFree

theorem pair_e₃_subset : ({e₃, -e₃} : Finset Wave) ⊆ ball 1 := by decide +kernel

theorem beltrami_isGalerkinField_ball : IsGalerkinField (ball 1) beltrami :=
  beltrami_isGalerkinField.mono pair_e₃_subset

/-- **The Beltrami mode has `H_1 = 1` on `S_1`.** -/
theorem shellHelicity_beltrami (t : ℝ) :
    shellHelicity (ball 1) (fun k _ => beltrami k) 1 t = 1 := by
  rw [shellHelicity, ← helicity_beltrami]
  symm
  refine sum_subset (by decide +kernel) fun k _ hk => ?_
  have h0 : beltrami k = 0 := beltrami_isGalerkinField.support k hk
  simp [h0, dot]

end TauTrack.S73.LatticeGalerkin
