import TauTrack.Orbifold.WeightedHopf
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Hopf fibration as a fluid flow; the trefoil flow on the space of lattices

S73 (`docs/S73-PLAN.md` §8), round 4. A rotation of `ℂ² = ℝ⁴` is an exact steady Euler flow, and
its streamlines on the unit sphere `S³` are the fibres of a Hopf, or weighted Hopf, fibration.

* **The Hopf map** `hopf (z, w) = (2zw̄, |z|² − |w|²)`. It is invariant under `(z, w) ↦ (cz, cw)`
  for `|c| = 1` (`hopf_mul`), satisfies `|h|² = (|z|² + |w|²)²` (`normSq_hopf`), and **its fibres
  on `ℂ² ∖ 0` are exactly the circles** `{(cz, cw) : |c| = 1}` (`hopf_eq_iff`).
* **The `(2, 3)` action** `(z, w) ↦ (c²z, c³w)`, the action of rotating a lattice on
  `(E₄, E₆)` after `c ↦ c²` (`E₄_E₆_smul`). It preserves `|z|`, `|w|` and `z³w̄²`
  (`trefoilInv_mul`), and away from the axes these determine the orbit (`trefoil_fibre`). The
  orbits are `(2, 3)` torus knots, i.e. trefoils.
  - **The discriminant curve `z³ = w²` meets `S³` in one orbit** (`disc_orbit`, with the real
    point of `exists_disc_point`: `disc_one_orbit`): the cusp of
    `Δ = (E₄³ − E₆²)/1728` is a single trefoil. The lattice points avoid it
    (`E₄_cube_ne_E₆_sq` of `WeightedHopf`).
  - **The two exceptional orbits** are `w = 0`, with stabiliser `c² = 1`, and `z = 0`, with
    stabiliser `c³ = 1` (`stab_generic`, `stab_w_zero`, `stab_z_zero`). They hold the lattices of
    `i` (`E₆(i) = 0`) and of `ρ` (`E₄(ρ) = 0`) (`lattice_I_exceptional`, `lattice_ρ_exceptional`):
    the curves `E_i` and `E_ρ` are the cone points of orders 2 and 3.
* **The flows.** `rot p q (z, w) = (p iz, q iw)` and its flow `(e^{ipt}z, e^{iqt}w)`
  (`hasDerivAt_flow`).
  - It is skew (`ip_rot_skew`), hence divergence free and tangent to every sphere
    (`ip_rot_self`).
  - Its convective derivative is `X(Xv)` (`hasDerivAt_rot_along`), and it is balanced by the
    pressure `P = ½|X|²` (`hasDerivAt_pres`, `pres_eq`): **every rotation of `ℝ⁴` is a steady Euler
    flow** (`steady_euler`).
  - For `(p, q) = (2, 3)` the flow is the `(2, 3)` action at `c = e^{it}` (`flow_two_three`), so
    every streamline is a trefoil orbit.
  - For `(1, 1)` it is the Hopf field. It has unit length on `S³`, its flow preserves the Hopf
    map (`hopf_flow_one_one`), and its acceleration `X(Xv) = −v` is normal to `S³`
    (`rot_one_one_rot`): the streamlines are great circles, i.e. geodesics.

TauCeti has the Hopf fibration `S²ⁿ⁺¹ → ℂPⁿ` as a bundle (`Topology/ComplexProjectiveSpace/Hopf/`),
torus knots in `S³` (`KnotTheory/TorusKnot`) and circular flows in a plane as steady Euler flows
(`Analysis/PDE/Incompressible/CircularFlow`). What is added here: the coordinate Hopf map, the
fibres of the weighted action and its exceptional orbits at `i` and `ρ`, and the rotations of `ℝ⁴`
as Euler flows in the coordinates of `ℂ²`.
-/

open Complex ComplexConjugate

namespace TauTrack.S73.HopfFlow

/-! ## The Hopf map and its fibres -/

/-- The Hopf map in coordinates, `(z, w) ↦ (2zw̄, |z|² − |w|²)`. -/
def hopf (z w : ℂ) : ℂ × ℝ := (2 * z * conj w, normSq z - normSq w)

theorem mul_conj_eq_one {c : ℂ} (hc : normSq c = 1) : c * conj c = 1 := by
  rw [mul_conj, hc, ofReal_one]

theorem hopf_mul {c : ℂ} (hc : normSq c = 1) (z w : ℂ) : hopf (c * z) (c * w) = hopf z w := by
  have h := mul_conj_eq_one hc
  simp only [hopf, map_mul, hc, one_mul, Prod.mk.injEq, and_true]
  linear_combination (2 * z * conj w) * h

/-- `|h(z, w)|² = (|z|² + |w|²)²`: the Hopf map sends the sphere of radius `r` to the sphere of
radius `r²`. -/
theorem normSq_hopf (z w : ℂ) :
    normSq (2 * z * conj w) + (normSq z - normSq w) ^ 2 = (normSq z + normSq w) ^ 2 := by
  rw [normSq_mul, normSq_mul, normSq_conj]
  have h2 : normSq (2 : ℂ) = 4 := by norm_num [normSq_apply]
  rw [h2]
  ring

/-- **The fibres of the Hopf map are circles**: on `ℂ² ∖ 0`, `h(z', w') = h(z, w)` iff
`(z', w') = (cz, cw)` for some `|c| = 1`. -/
theorem hopf_eq_iff {z w z' w' : ℂ} (hzw : z ≠ 0 ∨ w ≠ 0) :
    hopf z' w' = hopf z w ↔ ∃ c : ℂ, normSq c = 1 ∧ z' = c * z ∧ w' = c * w := by
  constructor
  · intro h
    have h1 : 2 * z' * conj w' = 2 * z * conj w := congrArg Prod.fst h
    have h2 : normSq z' - normSq w' = normSq z - normSq w := congrArg Prod.snd h
    have hs : normSq z' + normSq w' = normSq z + normSq w := by
      have e1 := normSq_hopf z' w'
      rw [h1, h2, normSq_hopf] at e1
      exact (pow_left_inj₀ (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
        (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) two_ne_zero).1 e1.symm
    have hz : normSq z' = normSq z := by linarith
    have hw : normSq w' = normSq w := by linarith
    by_cases hw0 : w = 0
    · have hz0 : z ≠ 0 := hzw.resolve_right (not_not.2 hw0)
      have hw'0 : w' = 0 := by
        rw [hw0, map_zero] at hw
        exact normSq_eq_zero.1 hw
      refine ⟨z' / z, ?_, (div_mul_cancel₀ z' hz0).symm, by rw [hw0, hw'0, mul_zero]⟩
      rw [normSq_div, hz, div_self (normSq_pos.2 hz0).ne']
    · set c := w' / w with hc_def
      have hc : normSq c = 1 := by
        rw [hc_def, normSq_div, hw, div_self (normSq_pos.2 hw0).ne']
      have hw' : w' = c * w := (div_mul_cancel₀ w' hw0).symm
      have hcc := mul_conj_eq_one hc
      rw [hw', map_mul] at h1
      have key : (z' * conj c - z) * conj w = 0 := by linear_combination h1 / 2
      have e : z' * conj c = z :=
        sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right ((map_ne_zero _).2 hw0))
      exact ⟨c, hc, by linear_combination c * e - z' * hcc, hw'⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hopf_mul hc z w

/-! ## The `(2, 3)` action: trefoils and the two exceptional orbits -/

/-- The invariant `z³w̄²` of the action `(z, w) ↦ (c²z, c³w)`, `|c| = 1`. -/
def trefoilInv (z w : ℂ) : ℂ := z ^ 3 * conj w ^ 2

theorem trefoilInv_mul {c : ℂ} (hc : normSq c = 1) (z w : ℂ) :
    trefoilInv (c ^ 2 * z) (c ^ 3 * w) = trefoilInv z w := by
  have h : c ^ 6 * conj c ^ 6 = 1 := by rw [← mul_pow, mul_conj_eq_one hc, one_pow]
  simp only [trefoilInv, map_mul, map_pow]
  linear_combination (z ^ 3 * conj w ^ 2) * h

/-- **The orbits of the `(2, 3)` action away from the axes**: `|z|`, `|w|` and `z³w̄²` determine
the orbit. -/
theorem trefoil_fibre {z w z' w' : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h1 : normSq z' = normSq z)
    (h2 : normSq w' = normSq w) (h3 : trefoilInv z' w' = trefoilInv z w) :
    ∃ c : ℂ, normSq c = 1 ∧ z' = c ^ 2 * z ∧ w' = c ^ 3 * w := by
  obtain ⟨α, rfl⟩ : ∃ α, z' = α * z := ⟨z' / z, (div_mul_cancel₀ z' hz).symm⟩
  obtain ⟨β, rfl⟩ : ∃ β, w' = β * w := ⟨w' / w, (div_mul_cancel₀ w' hw).symm⟩
  have hα : normSq α = 1 := by
    rw [map_mul] at h1
    exact (mul_eq_right₀ (normSq_pos.2 hz).ne').1 h1
  have hβ : normSq β = 1 := by
    rw [map_mul] at h2
    exact (mul_eq_right₀ (normSq_pos.2 hw).ne').1 h2
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, map_zero] at hα; exact zero_ne_one hα
  have hββ := mul_conj_eq_one hβ
  have hαβ : α ^ 3 = β ^ 2 := by
    rw [trefoilInv, trefoilInv, map_mul] at h3
    have hne : z ^ 3 * conj w ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ ((map_ne_zero _).2 hw))
    have e : (α ^ 3 * conj β ^ 2 - 1) * (z ^ 3 * conj w ^ 2) = 0 := by linear_combination h3
    have e2 : α ^ 3 * conj β ^ 2 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hne)
    linear_combination β ^ 2 * e2 - α ^ 3 * (β * conj β + 1) * hββ
  refine ⟨β / α, by rw [normSq_div, hα, hβ, div_one], ?_, ?_⟩
  · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hα0)]
    linear_combination z * hαβ
  · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 3 hα0)]
    linear_combination (β * w) * hαβ

/-- Comparison of two points of `s³ = t², s + t = const` with `s, t ≥ 0`. -/
theorem le_of_cube_eq_sq {s t s₀ t₀ : ℝ} (ht : 0 ≤ t) (hs₀ : 0 ≤ s₀) (h : s ^ 3 = t ^ 2)
    (h₀ : s₀ ^ 3 = t₀ ^ 2) (hsum : s + t = s₀ + t₀) : s ≤ s₀ := by
  by_contra hlt
  rw [not_le] at hlt
  have htt : t < t₀ := by linarith
  have e1 : s₀ ^ 3 < s ^ 3 := pow_lt_pow_left₀ hlt hs₀ (by norm_num)
  have e2 : t ^ 2 < t₀ ^ 2 := pow_lt_pow_left₀ htt ht (by norm_num)
  linarith

/-- **The discriminant curve is one trefoil**: on `S³`, the points with `z³ = w²` (the cusp of
`Δ`) form a single orbit of the `(2, 3)` action, through any real point `(a, b)` of it. -/
theorem disc_orbit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ^ 3 = b ^ 2)
    (h1 : a ^ 2 + b ^ 2 = 1) (z w : ℂ) :
    (z ^ 3 = w ^ 2 ∧ normSq z + normSq w = 1) ↔
      ∃ c : ℂ, normSq c = 1 ∧ z = c ^ 2 * a ∧ w = c ^ 3 * b := by
  constructor
  · rintro ⟨hzw, hn⟩
    have hst : normSq z ^ 3 = normSq w ^ 2 := by rw [← map_pow, ← map_pow, hzw]
    have h₀ : (a ^ 2) ^ 3 = (b ^ 2) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm, pow_mul, hab,
      ← pow_mul]
    have hs : normSq z = a ^ 2 := le_antisymm
      (le_of_cube_eq_sq (normSq_nonneg w) (sq_nonneg a) hst h₀ (by linarith))
      (le_of_cube_eq_sq (sq_nonneg b) (normSq_nonneg z) h₀ hst (by linarith))
    have ht : normSq w = b ^ 2 := by linarith
    have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    refine trefoil_fibre ha' hb' (by rw [hs, normSq_ofReal]; ring)
      (by rw [ht, normSq_ofReal]; ring) ?_
    rw [trefoilInv, trefoilInv, hzw, conj_ofReal, ← mul_pow, mul_conj, ht]
    push_cast
    rw [show (a : ℂ) ^ 3 = (b : ℂ) ^ 2 by exact_mod_cast hab]
    ring
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (a : ℂ) ^ 3 = (b : ℂ) ^ 2 := by exact_mod_cast hab
      linear_combination c ^ 6 * this
    · simp only [normSq_mul, map_pow, hc, one_pow, one_mul, normSq_ofReal]
      linarith

/-- **Witness for `disc_orbit`**: the cusp curve has a real point on `S³`. Take `a = u²`,
`b = u³` with `u⁴ + u⁶ = 1` (intermediate value theorem on `[0, 1]`). -/
theorem exists_disc_point : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ^ 3 = b ^ 2 ∧ a ^ 2 + b ^ 2 = 1 := by
  have hcont : ContinuousOn (fun u : ℝ => u ^ 4 + u ^ 6) (Set.Icc 0 1) := by fun_prop
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont
    (show (1 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 4 + 0 ^ 6) (1 ^ 4 + 1 ^ 6) by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    norm_num at hfu
  have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  refine ⟨u ^ 2, u ^ 3, by positivity, by positivity, by ring, ?_⟩
  simp only at hfu
  linear_combination hfu

/-- **The discriminant curve on `S³` is one trefoil orbit**, with no hypotheses. -/
theorem disc_one_orbit : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ z w : ℂ,
    (z ^ 3 = w ^ 2 ∧ normSq z + normSq w = 1) ↔
      ∃ c : ℂ, normSq c = 1 ∧ z = c ^ 2 * a ∧ w = c ^ 3 * b := by
  obtain ⟨a, b, ha, hb, hab, h1⟩ := exists_disc_point
  exact ⟨a, b, ha, hb, disc_orbit ha hb hab h1⟩

/-- Away from the axes the `(2, 3)` action is free. -/
theorem stab_generic {c z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h₁ : c ^ 2 * z = z)
    (h₂ : c ^ 3 * w = w) : c = 1 := by
  have e1 : c ^ 2 = 1 := by
    have : (c ^ 2 - 1) * z = 0 := by linear_combination h₁
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hz)
  have e2 : c ^ 3 = 1 := by
    have : (c ^ 3 - 1) * w = 0 := by linear_combination h₂
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hw)
  linear_combination e2 - c * e1

/-- **The exceptional orbit `w = 0`**: the stabiliser of `(z, 0)` is `{c : c² = 1}`, of order 2. -/
theorem stab_w_zero {c z : ℂ} (hz : z ≠ 0) : c ^ 2 * z = z ↔ c ^ 2 = 1 := by
  constructor
  · intro h
    have : (c ^ 2 - 1) * z = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hz)
  · intro h
    rw [h, one_mul]

/-- **The exceptional orbit `z = 0`**: the stabiliser of `(0, w)` is `{c : c³ = 1}`, of order 3. -/
theorem stab_z_zero {c w : ℂ} (hw : w ≠ 0) : c ^ 3 * w = w ↔ c ^ 3 = 1 := by
  constructor
  · intro h
    have : (c ^ 3 - 1) * w = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hw)
  · intro h
    rw [h, one_mul]

section Lattices

open UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- **Rotating a lattice is the `(2, 3)` action**: `(E₄, E₆)(γz) = (u²E₄(z), u³E₆(z))` with
`u = (cz + d)²`. -/
theorem E₄_E₆_smul (γ : SL(2, ℤ)) (z : ℍ) :
    E₄ (γ • z) = (((γ 1 0 : ℂ) * z + γ 1 1) ^ 2) ^ 2 * E₄ z ∧
      E₆ (γ • z) = (((γ 1 0 : ℂ) * z + γ 1 1) ^ 2) ^ 3 * E₆ z := by
  rw [TauTrack.Orbifold.E₄_smul, TauTrack.Orbifold.E₆_smul, ← pow_mul, ← pow_mul]
  exact ⟨rfl, rfl⟩

/-- The lattice of `i` (the curve `E_i`) lies on the exceptional orbit `w = 0`. -/
theorem lattice_I_exceptional : E₆ I = 0 ∧ E₄ I ≠ 0 := by
  refine ⟨TauCeti.ModularForm.E₆_I, fun h => ?_⟩
  have := TauTrack.Orbifold.E₄_E₆_ne_zero I
  rw [h, TauCeti.ModularForm.E₆_I] at this
  exact this rfl

/-- The lattice of `ρ` (the curve `E_ρ`) lies on the exceptional orbit `z = 0`. -/
theorem lattice_ρ_exceptional : E₄ ρ = 0 ∧ E₆ ρ ≠ 0 := by
  refine ⟨TauCeti.ModularForm.E₄_ρ, fun h => ?_⟩
  have := TauTrack.Orbifold.E₄_E₆_ne_zero ρ
  rw [h, TauCeti.ModularForm.E₄_ρ] at this
  exact this rfl

end Lattices

/-! ## Rotations of `ℝ⁴ = ℂ²` are steady Euler flows -/

/-- The real inner product of `ℂ²`. -/
def ip (a h : ℂ × ℂ) : ℝ := (conj a.1 * h.1).re + (conj a.2 * h.2).re

/-- The weighted rotation field `X_{p,q}(z, w) = (p iz, q iw)`. -/
def rot (p q : ℝ) (v : ℂ × ℂ) : ℂ × ℂ := (p * I * v.1, q * I * v.2)

/-- `X` is skew: `⟨a, Xh⟩ = −⟨Xa, h⟩`. So it is divergence free (its trace is zero). -/
theorem ip_rot_skew (p q : ℝ) (a h : ℂ × ℂ) : ip a (rot p q h) = -ip (rot p q a) h := by
  simp [ip, rot]
  ring

/-- `X` is tangent to every sphere `|v| = r`. -/
theorem ip_rot_self (p q : ℝ) (v : ℂ × ℂ) : ip v (rot p q v) = 0 := by
  have h := ip_rot_skew p q v v
  have hs : ip v (rot p q v) = ip (rot p q v) v := by
    simp [ip, rot]
    ring
  linarith

/-- **The convective derivative** `(X · ∇)X` at `v` is `X(Xv)` (`X` is linear). -/
theorem hasDerivAt_rot_along (p q : ℝ) (v : ℂ × ℂ) :
    HasDerivAt (fun t : ℝ => rot p q (v + t • rot p q v)) (rot p q (rot p q v)) 0 := by
  have e : (fun t : ℝ => rot p q (v + t • rot p q v)) =
      fun t : ℝ => rot p q v + t • rot p q (rot p q v) := by
    funext t
    ext <;> simp [rot] <;> ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (rot p q (rot p q v))).const_add (rot p q v)

/-- The pressure `P = ½(p²|z|² + q²|w|²) = ½|X|²`. -/
noncomputable def pres (p q : ℝ) (v : ℂ × ℂ) : ℝ := (p ^ 2 * normSq v.1 + q ^ 2 * normSq v.2) / 2

theorem pres_eq (p q : ℝ) (v : ℂ × ℂ) : pres p q v = ip (rot p q v) (rot p q v) / 2 := by
  simp [pres, ip, rot, normSq_apply]
  ring

/-- **The pressure balances the convective term**: the derivative of `P` in the direction `h` is
`−⟨X(Xv), h⟩`, i.e. `∇P = −(X · ∇)X`. -/
theorem hasDerivAt_pres (p q : ℝ) (v h : ℂ × ℂ) :
    HasDerivAt (fun t : ℝ => pres p q (v + t • h)) (-ip (rot p q (rot p q v)) h) 0 := by
  set B : ℝ := -ip (rot p q (rot p q v)) h
  have e : (fun t : ℝ => pres p q (v + t • h)) =
      fun t : ℝ => pres p q v + t * B + t ^ 2 * pres p q h := by
    funext t
    simp [B, pres, ip, rot, normSq_apply]
    ring
  rw [e]
  have h1 := (((hasDerivAt_id' (0 : ℝ)).mul_const B).const_add (pres p q v)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (pres p q h))
  exact h1.congr_deriv (by simp)

/-- **Every rotation of `ℝ⁴` is a steady Euler flow**: `(X · ∇)X + ∇P = 0` with `P = ½|X|²`, and
`X` is divergence free. Stated pointwise: the convective derivative is `X(Xv)`, and the derivative
of `P` in every direction `h` is `−⟨X(Xv), h⟩`. -/
theorem steady_euler (p q : ℝ) (v : ℂ × ℂ) :
    HasDerivAt (fun t : ℝ => rot p q (v + t • rot p q v)) (rot p q (rot p q v)) 0 ∧
      (∀ h, HasDerivAt (fun t : ℝ => pres p q (v + t • h)) (-ip (rot p q (rot p q v)) h) 0) ∧
      (∀ a h, ip a (rot p q h) = -ip (rot p q a) h) :=
  ⟨hasDerivAt_rot_along p q v, hasDerivAt_pres p q v, ip_rot_skew p q⟩

/-- The flow of `X_{p,q}`: `φ_t(z, w) = (e^{ipt}z, e^{iqt}w)`. -/
noncomputable def flow (p q t : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (exp (p * t * I) * v.1, exp (q * t * I) * v.2)

theorem hasDerivAt_exp_mul (p t : ℝ) (z : ℂ) :
    HasDerivAt (fun s : ℝ => exp (p * s * I) * z) (p * I * (exp (p * t * I) * z)) t := by
  have h : HasDerivAt (fun s : ℝ => (p : ℂ) * s * I) (p * 1 * I) t :=
    ((hasDerivAt_id t).ofReal_comp.const_mul (p : ℂ)).mul_const I
  convert (h.cexp).mul_const z using 1
  ring

/-- **The streamlines of `X_{p,q}`**: `t ↦ φ_t(v)` is an integral curve of `X_{p,q}`. -/
theorem hasDerivAt_flow (p q : ℝ) (v : ℂ × ℂ) (t : ℝ) :
    HasDerivAt (fun s => flow p q s v) (rot p q (flow p q t v)) t :=
  (hasDerivAt_exp_mul p t v.1).prodMk (hasDerivAt_exp_mul q t v.2)

theorem normSq_exp_mul_I (t : ℝ) : normSq (exp (t * I)) = 1 := by
  rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]

/-- **The trefoil flow**: the flow of `X_{2,3}` is the `(2, 3)` action at `c = e^{it}`. So its
streamlines are the orbits of `trefoil_fibre` and `disc_orbit`. -/
theorem flow_two_three (t : ℝ) (v : ℂ × ℂ) :
    flow 2 3 t v = (exp (t * I) ^ 2 * v.1, exp (t * I) ^ 3 * v.2) := by
  simp only [flow, ← exp_natCast_mul]
  push_cast
  ring_nf

/-- **The Hopf field preserves the Hopf map**: its streamlines are the Hopf fibres. -/
theorem hopf_flow_one_one (t : ℝ) (v : ℂ × ℂ) :
    hopf (flow 1 1 t v).1 (flow 1 1 t v).2 = hopf v.1 v.2 := by
  simp only [flow, ofReal_one, one_mul]
  exact hopf_mul (normSq_exp_mul_I t) v.1 v.2

/-- **The Hopf field is geodesic**: its acceleration `X(Xv) = −v` is normal to the sphere, and
`|Xv| = |v|`. -/
theorem rot_one_one_rot (v : ℂ × ℂ) :
    rot 1 1 (rot 1 1 v) = -v ∧ ip (rot 1 1 v) (rot 1 1 v) = ip v v := by
  refine ⟨?_, ?_⟩
  · ext <;> simp [rot] <;> ring_nf <;> simp [I_sq]
  · simp [ip, rot]

end TauTrack.S73.HopfFlow
