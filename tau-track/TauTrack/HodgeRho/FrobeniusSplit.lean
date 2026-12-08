import TauTrack.HodgeRho.LocalInertia

/-!
# The Frobenius at `2` and `3` on the inertia invariants of `⋀⁴ V_ℓ(E_i² × E_ρ²)`

LocalInertia proved `dim (⋀⁴ V_ℓ)^{I_p} = 20` at `p = 2, 3` for the actual inertia groups (given
(iv)). Here an arithmetic Frobenius lift `φ` at `p` acts on these invariants and splits them as
`14` copies of `p²` and `6` of `−p²`: the Euler factor
`(1 − p²X)¹⁴ (1 + p²X)⁶ = (1 − p²X)¹¹ (1 + p²X)³ (1 − p⁴X²)³` of 1.169's product at `p`
(InertiaInvariants' `euler_factor_two_three`; `scripts/numerics/hrho_badprimes.py`).

## Our route

No eigenvector is computed. In the coordinates `Wc` of InertiaInvariants (functions on the
`20` representatives of the `s`-orbits of balanced monomials) the Frobenius is block-monomial
with move `(m₁, 1)`: at `2` it moves `ρ` (`2 ≡ −1 mod 3`), so on the good curve `E_ρ` it swaps
the eigenlines, `c₂c₃ = −χ_ℓ(φ) = −p`, while on `E_i` it has `c₀c₁ = ±p` (`+` if it fixes `i`);
`χ_ℓ(φ) = p` is LocalFrobenius' `chi_glob`. Then

* `phiC_sq`: **`φ² = p⁴` on the invariants**, monomial by monomial (`2a + b + d = 4`);
* `trace_phiW`: **`tr φ = 8p²`**, a signed count of the representatives sent back to their own
  orbit (`sum_wZ`, a kernel `decide`), for both values of `m₁`;
* `finrank_eigenspace_of_sq`: if `A² = a²`, `a ≠ 0`, the `a`-eigenspace is the range of the
  projection `(A + a)/2a`, of dimension `(tr A + a dim)/2a`: `(8 + 20)/2 = 14`, `(20 − 8)/2 = 6`;
  `eigenspace_sup_of_sq`: the `±a`-eigenspaces fill the space.

At `3` the blocks exchange roles: the basis is reindexed by `swapE`, and `φ` moves `i`
(`3 ≡ −1 mod 4`), so the same computation applies with the move `(m_ρ, 1)`.

## Results

* `frobenius_split`: the split on `(⋀⁴ V)^I` for any inertia-shaped `I` (`fixed4 G I` the image
  of `Wc`) and a Frobenius of the shape above.
* `frobenius_split_two`, `frobenius_split_three`: **for the actual inertia group `I_p` and any
  arithmetic Frobenius lift `φ` at `p`, `ℓ ≠ p`**, `⋀⁴ρ_ℓ(φ)` preserves `(⋀⁴ V_ℓ)^{I_p}`, its
  `p²`- and `−p²`-eigenspaces there have dimensions `14` and `6`, and they fill it. Named input:
  (iv) of LocalInertia (an element of `I_p` fixing the CM field of the additive curve and acting
  by a scalar `≠ ±1` on its eigenlines); witness InertiaInvariants' `model_shape`.

Classical sources: Serre–Tate, *Good reduction of abelian varieties* (1968) (the local factor on
inertia invariants); Deuring, Shimura–Taniyama (the CM description of `ρ_ℓ` for `32a2`, `27a3`).
-/

open Module

namespace TauTrack.HodgeRho.FrobeniusSplit

open FourfoldClasses WedgeMonomial CMEigenbasis InertiaInvariants

/-- The move of a Frobenius at `2`: it moves `ρ` (`2 ≡ −1 (3)`), and `i` or not. -/
abbrev mF (m1 : Bool) : Move := (m1, true)

theorem bal_mF : ∀ m1 : Bool, ∀ U ∈ all4, (bal (flipSet (mF m1) U) ↔ bal U) := by
  decide +kernel

theorem flip_comm (m1 : Bool) (U : Finset (Fin 8)) :
    flipSet (mF m1) (flipSet mT U) = flipSet mT (flipSet (mF m1) U) := by
  rw [flipSet_flipSet, flipSet_flipSet]
  cases m1 <;> rfl

theorem sign_Wc : ∀ m1 : Bool, ∀ U ∈ all4, bal U →
    pairSign (mF m1) (flipSet (mF m1) U) * eps (flipSet (mF m1) U) =
      eps U * pairSign (mF m1) (flipSet mT (flipSet (mF m1) U)) := by
  decide +kernel

theorem sign_sq : ∀ m1 : Bool, ∀ U ∈ all4, bal U →
    pairSign (mF m1) (flipSet (mF m1) U) * pairSign (mF m1) U = 1 := by
  decide +kernel

theorem cnt_mF : ∀ m1 : Bool, ∀ U ∈ all4, bal U →
    cnt (flipSet (mF m1) U) 0 = cnt U 0 ∧ cnt (flipSet (mF m1) U) 1 = cnt U 0 ∧
      cnt (flipSet (mF m1) U) 2 = cnt U 3 ∧ cnt (flipSet (mF m1) U) 3 = cnt U 2 ∧
      2 * cnt U 0 + cnt U 2 + cnt U 3 = 4 := by
  decide +kernel

theorem cnt_sT : ∀ U ∈ all4, cnt (flipSet mT U) 0 = cnt U 1 ∧ cnt (flipSet mT U) 1 = cnt U 0 ∧
      cnt (flipSet mT U) 2 = cnt U 2 ∧ cnt (flipSet mT U) 3 = cnt U 3 := by
  decide +kernel

/-- The diagonal coefficient of the Frobenius on the representatives, without the scalars. -/
def DZ (m1 : Bool) (U : Finset (Fin 8)) : ℤ :=
  if flipSet (mF m1) U ∈ reps then (if flipSet (mF m1) U = U then 1 else 0)
  else if flipSet mT (flipSet (mF m1) U) = U then eps (flipSet (mF m1) U) else 0

/-- Its value, with the scalars, divided by `p²`. -/
def wZ (m1 : Bool) (U : Finset (Fin 8)) : ℤ :=
  pairSign (mF m1) (flipSet (mF m1) U) * DZ m1 U * sgnB m1 ^ cnt (flipSet (mF m1) U) 0 *
    (-1) ^ cnt (flipSet (mF m1) U) 2

theorem cnt_DZ : ∀ m1 : Bool, ∀ U ∈ reps, DZ m1 U ≠ 0 →
    cnt (flipSet (mF m1) U) 0 = cnt (flipSet (mF m1) U) 1 ∧
      cnt (flipSet (mF m1) U) 2 = cnt (flipSet (mF m1) U) 3 ∧
      cnt (flipSet (mF m1) U) 0 + cnt (flipSet (mF m1) U) 2 = 2 := by
  decide +kernel

theorem sum_wZ : ∀ m1 : Bool, ∑ U ∈ reps, wZ m1 U = 8 := by
  decide +kernel

/-! ### The Frobenius in coordinates -/

section Coords

variable {k : Type*} [Field k]

/-- **A Frobenius at `2` in coordinates**: `f ↦ (U ↦ λ(mU) f(mU))`, `m = (m₁, 1)`. -/
def phiC (m1 : Bool) (c : Fin 4 → k) : (all4 → k) →ₗ[k] (all4 → k) where
  toFun f U := lam (mF m1) c (actA (mF m1) U) * f (actA (mF m1) U)
  map_add' f g := funext fun U ↦ by simp only [Pi.add_apply]; ring
  map_smul' r f := funext fun U ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem phiC_apply (m1 : Bool) (c : Fin 4 → k) (f : all4 → k) (U : all4) :
    phiC m1 c f U = lam (mF m1) c (actA (mF m1) U) * f (actA (mF m1) U) := rfl

/-- **The shape of a Frobenius at `2`**: `c₀ c₁ = ±p` (`+` if it fixes `i`), `c₂ c₃ = −p` (it moves
`ρ`). -/
structure FrobC (m1 : Bool) (c : Fin 4 → k) (p : k) : Prop where
  h01 : c 0 * c 1 = sgnB m1 * p
  h23 : c 2 * c 3 = -p

theorem sgnB_sq (m1 : Bool) : ((sgnB m1 : ℤ) : k) ^ 2 = 1 := by
  cases m1 <;> simp [sgnB]

theorem mono_p4 {m1 : Bool} {c : Fin 4 → k} {p : k} (hF : FrobC m1 c p) {a b d : ℕ}
    (h : 2 * a + b + d = 4) :
    (c 0 ^ a * c 1 ^ a * c 2 ^ d * c 3 ^ b) * (c 0 ^ a * c 1 ^ a * c 2 ^ b * c 3 ^ d) = p ^ 4 := by
  have e : (c 0 ^ a * c 1 ^ a * c 2 ^ d * c 3 ^ b) * (c 0 ^ a * c 1 ^ a * c 2 ^ b * c 3 ^ d) =
      ((c 0 * c 1) ^ 2) ^ a * (c 2 * c 3) ^ (b + d) := by ring
  obtain ⟨j, hj⟩ : ∃ j, b + d = 2 * j ∧ a + j = 2 := ⟨2 - a, by omega, by omega⟩
  rw [e, hF.h01, hF.h23, hj.1, pow_mul, mul_pow, sgnB_sq, one_mul, neg_sq, ← pow_mul, ← pow_mul,
    ← pow_add, ← mul_add, hj.2]

theorem mono_p2 {m1 : Bool} {c : Fin 4 → k} {p : k} (hF : FrobC m1 c p) {a b : ℕ}
    (h : a + b = 2) :
    c 0 ^ a * c 1 ^ a * c 2 ^ b * c 3 ^ b =
      (((sgnB m1 ^ a * (-1) ^ b : ℤ)) : k) * p ^ 2 := by
  have e : c 0 ^ a * c 1 ^ a * c 2 ^ b * c 3 ^ b = (c 0 * c 1) ^ a * (c 2 * c 3) ^ b := by ring
  rw [e, hF.h01, hF.h23, ← h]
  push_cast
  ring

variable {m1 : Bool} {c : Fin 4 → k} {p : k}

/-- **The Frobenius preserves the invariants** in coordinates. -/
theorem phiC_mem {f : all4 → k} (hf : f ∈ Wc k) : phiC m1 c f ∈ Wc k := by
  rw [mem_Wc]
  intro U
  have hcomm : actA (mF m1) (actA mT U) = actA mT (actA (mF m1) U) :=
    Subtype.ext (flip_comm m1 U)
  refine ⟨fun hb ↦ ?_, ?_⟩
  · rw [phiC_apply, (mem_Wc.mp hf _).1 (fun h ↦ hb ((bal_mF m1 U U.2).mp h)), mul_zero]
  · rw [phiC_apply, phiC_apply, hcomm, (mem_Wc.mp hf (actA (mF m1) U)).2]
    by_cases hb : bal U
    · have hY := (actA (mF m1) U).2
      have hXb : bal (flipSet (mF m1) (U : Finset (Fin 8))) := (bal_mF m1 U U.2).mpr hb
      have hb' : cnt (flipSet (mF m1) (U : Finset (Fin 8))) 0 =
          cnt (flipSet (mF m1) (U : Finset (Fin 8))) 1 := hXb
      have hs := congrArg (fun z : ℤ ↦ (z : k)) (sign_Wc m1 U U.2 hb)
      push_cast at hs
      obtain ⟨a0, a1, a2, a3⟩ := cnt_sT _ hY
      have hsX : ((actA mT (actA (mF m1) U) : all4) : Finset (Fin 8)) =
          flipSet mT (flipSet (mF m1) U) := rfl
      have hX : ((actA (mF m1) U : all4) : Finset (Fin 8)) = flipSet (mF m1) U := rfl
      simp only [lam, prod_cl, hsX, hX] at a0 a1 a2 a3 ⊢
      rw [a0, a1, a2, a3, ← hb']
      linear_combination (c 0 ^ cnt (flipSet (mF m1) (U : Finset (Fin 8))) 0 *
        c 1 ^ cnt (flipSet (mF m1) (U : Finset (Fin 8))) 0 *
        c 2 ^ cnt (flipSet (mF m1) (U : Finset (Fin 8))) 2 *
        c 3 ^ cnt (flipSet (mF m1) (U : Finset (Fin 8))) 3 *
        f (actA mT (actA (mF m1) U))) * hs
    · have h0 : f (actA mT (actA (mF m1) U)) = 0 := (mem_Wc.mp hf _).1 fun h ↦
        hb ((bal_mF m1 U U.2).mp ((bal_flip (actA (mF m1) U).2).mp h))
      rw [h0]
      ring

/-- **`φ² = p⁴` on the invariants.** -/
theorem phiC_sq (hF : FrobC m1 c p) {f : all4 → k} (hf : f ∈ Wc k) :
    phiC m1 c (phiC m1 c f) = p ^ 4 • f := by
  funext U
  rw [phiC_apply, phiC_apply, actA_actA, Pi.smul_apply, smul_eq_mul]
  by_cases hb : bal U
  · obtain ⟨e0, e1, e2, e3, hsum⟩ := cnt_mF m1 U U.2 hb
    have hs := congrArg (fun z : ℤ ↦ (z : k)) (sign_sq m1 U U.2 hb)
    push_cast at hs
    have hU : cnt (U : Finset (Fin 8)) 1 = cnt U 0 := hb.symm
    have hp4 := mono_p4 hF (a := cnt (U : Finset (Fin 8)) 0) (b := cnt (U : Finset (Fin 8)) 2)
      (d := cnt (U : Finset (Fin 8)) 3) (by omega)
    have hXU : ((actA (mF m1) U : all4) : Finset (Fin 8)) = flipSet (mF m1) U := rfl
    simp only [lam, prod_cl, hXU, e0, e1, e2, e3, hU]
    linear_combination (f U * c 0 ^ cnt (U : Finset (Fin 8)) 0 * c 1 ^ cnt (U : Finset (Fin 8)) 0 *
      c 2 ^ cnt (U : Finset (Fin 8)) 3 * c 3 ^ cnt (U : Finset (Fin 8)) 2 *
      (c 0 ^ cnt (U : Finset (Fin 8)) 0 * c 1 ^ cnt (U : Finset (Fin 8)) 0 *
      c 2 ^ cnt (U : Finset (Fin 8)) 2 * c 3 ^ cnt (U : Finset (Fin 8)) 3)) * hs +
      f U * hp4
  · rw [(mem_Wc.mp hf U).1 hb]
    ring

variable (m1 c) in
/-- **The Frobenius on the invariants** `Wc`. -/
def phiW : Wc k →ₗ[k] Wc k := (phiC m1 c).restrict fun _ hf ↦ phiC_mem hf

theorem phiW_coe (f : Wc k) : (phiW m1 c f : all4 → k) = phiC m1 c f := rfl

theorem phiW_sq (hF : FrobC m1 c p) : phiW m1 c * phiW m1 c = (p ^ 2) ^ 2 • 1 := by
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  rw [mul_apply_eq_comp, phiW_coe, phiW_coe, phiC_sq hF f.2, ← pow_mul]
  rfl

variable (k) in
/-- The invariants are the functions on the `20` representatives. -/
noncomputable def eR : Wc k ≃ₗ[k] (reps → k) :=
  LinearEquiv.ofBijective (restr k) ⟨restr_injective k, restr_surjective k⟩

theorem eR_symm_coe (h : reps → k) :
    ((eR k).symm h : all4 → k) = fun U : all4 ↦ extR k h U := by
  have e : (eR k).symm h = ⟨_, extR_mem k h⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    funext r
    change h r = extR k h r
    simp [extR, ofR, r.2]
  rw [e]

theorem trace_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → k) →ₗ[k] (ι → k)) : LinearMap.trace k _ A = ∑ i, A (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k ι), Matrix.trace]
  simp

theorem extR_single (r : reps) :
    extR k (Pi.single r 1) (flipSet (mF m1) r) = (DZ m1 r : k) := by
  have hne {S : Finset (Fin 8)} (hS : S ∈ reps) (h : S ≠ r) :
      (Pi.single r (1 : k) : reps → k) ⟨S, hS⟩ = 0 :=
    Pi.single_eq_of_ne (fun h' ↦ h (congrArg Subtype.val h')) _
  unfold extR DZ ofR
  by_cases h1 : flipSet (mF m1) (r : Finset (Fin 8)) ∈ reps
  · simp only [h1, ↓reduceIte, ↓reduceDIte]
    by_cases h2 : flipSet (mF m1) (r : Finset (Fin 8)) = r
    · simp [h2]
    · simp [h2, hne h1 h2]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : flipSet mT (flipSet (mF m1) (r : Finset (Fin 8))) = r
    · simp [h2]
    · split_ifs with h3
      · simp [hne h3 h2]
      · simp

theorem diag_eq (hF : FrobC m1 c p) (r : reps) :
    lam (mF m1) c (flipSet (mF m1) r) * (DZ m1 r : k) = (wZ m1 r : k) * p ^ 2 := by
  by_cases hD : DZ m1 r = 0
  · simp [wZ, hD]
  obtain ⟨h01, h23, hs⟩ := cnt_DZ m1 r r.2 hD
  rw [lam, prod_cl, ← h01, ← h23, mono_p2 hF hs, wZ]
  push_cast
  ring

/-- **The trace of the Frobenius on the invariants is `8p²`.** -/
theorem trace_phiW (hF : FrobC m1 c p) : LinearMap.trace k (Wc k) (phiW m1 c) = 8 * p ^ 2 := by
  rw [← LinearMap.trace_conj' (phiW m1 c) (eR k), trace_pi]
  have e (r : reps) : ((eR k).conj (phiW m1 c)) (Pi.single r 1) r = (wZ m1 r : k) * p ^ 2 := by
    rw [LinearEquiv.conj_apply_apply]
    change (phiC m1 c ((eR k).symm (Pi.single r 1) : all4 → k)) ⟨r, _⟩ = _
    rw [phiC_apply, eR_symm_coe, ← diag_eq hF r]
    congr 1
    exact extR_single r
  simp_rw [e]
  rw [← Finset.sum_mul, Finset.sum_coe_sort reps (fun U ↦ (wZ m1 U : k)), ← Int.cast_sum,
    sum_wZ]
  norm_num

end Coords

/-! ### An endomorphism with `A² = a²` splits by its trace -/

section Eigen

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] {A : Module.End k M} {a : k}

/-- The projection `(A + a)/2a` onto the `a`-eigenspace. -/
noncomputable def projA (A : Module.End k M) (a : k) : Module.End k M := (2 * a)⁻¹ • (A + a • 1)

theorem projA_apply (x : M) : projA A a x = (2 * a)⁻¹ • (A x + a • x) := by simp [projA]

theorem sq_apply (hA : A * A = a ^ 2 • 1) (x : M) : A (A x) = a ^ 2 • x := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun hA x

theorem projA_idem [CharZero k] (ha : a ≠ 0) (hA : A * A = a ^ 2 • 1) :
    IsIdempotentElem (projA A a) := by
  have h2a : (2 : k) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  refine LinearMap.ext fun x ↦ ?_
  rw [mul_apply_eq_comp, projA_apply (projA A a x), projA_apply x, map_smul, map_add, map_smul,
    sq_apply hA]
  match_scalars <;> field_simp <;> ring

theorem range_projA [CharZero k] (ha : a ≠ 0) (hA : A * A = a ^ 2 • 1) :
    LinearMap.range (projA A a) = Module.End.eigenspace A a := by
  have h2a : (2 : k) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    rw [projA_apply, map_smul, map_add, map_smul, sq_apply hA]
    match_scalars <;> ring
  · intro hx
    refine ⟨x, ?_⟩
    rw [projA_apply, hx]
    match_scalars
    field_simp
    ring

/-- **The eigenspace dimension from the trace**: if `A² = a²`, `a ≠ 0`, the `a`-eigenspace has
dimension `(tr A + a dim M)/2a`. -/
theorem finrank_eigenspace_of_sq [CharZero k] [FiniteDimensional k M] (ha : a ≠ 0)
    (hA : A * A = a ^ 2 • 1) :
    (finrank k (Module.End.eigenspace A a) : k) =
      (2 * a)⁻¹ * (LinearMap.trace k M A + a * finrank k M) := by
  rw [← range_projA ha hA, ← (LinearMap.IsIdempotentElem.isProj_range _ (projA_idem ha hA)).trace,
    projA, map_smul, map_add, map_smul, LinearMap.trace_one, smul_eq_mul, smul_eq_mul]

/-- **The two eigenspaces fill `M`.** -/
theorem eigenspace_sup_of_sq [CharZero k] (ha : a ≠ 0) (hA : A * A = a ^ 2 • 1) :
    Module.End.eigenspace A a ⊔ Module.End.eigenspace A (-a) = ⊤ := by
  have hA' : A * A = (-a) ^ 2 • 1 := by rw [neg_sq]; exact hA
  have h2a : (2 : k) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rw [← range_projA ha hA, ← range_projA (neg_ne_zero.mpr ha) hA']
  have e : x = projA A a x + projA A (-a) x := by
    rw [projA_apply, projA_apply]
    match_scalars <;> field_simp <;> ring
  rw [e]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)

end Eigen

/-! ### The split in coordinates -/

section Split

variable {k : Type*} [Field k] [CharZero k] {m1 : Bool} {c : Fin 4 → k} {p : k}

/-- **The Frobenius split in coordinates**: on the `20`-dimensional invariants, `φ` has
eigenvalue `p²` with multiplicity `14` and `−p²` with multiplicity `6`. -/
theorem finrank_split (hF : FrobC m1 c p) (hp : p ≠ 0) :
    finrank k (Module.End.eigenspace (phiW m1 c) (p ^ 2)) = 14 ∧
      finrank k (Module.End.eigenspace (phiW m1 c) (-p ^ 2)) = 6 := by
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have h20 : (finrank k (Wc k) : k) = 20 := by rw [finrank_Wc]; norm_num
  constructor
  · have h := finrank_eigenspace_of_sq hp2 (phiW_sq hF)
    rw [trace_phiW hF, h20] at h
    have e : (finrank k (Module.End.eigenspace (phiW m1 c) (p ^ 2)) : k) = (14 : ℕ) := by
      rw [h]; field_simp; ring
    exact_mod_cast e
  · have h := finrank_eigenspace_of_sq (neg_ne_zero.mpr hp2)
      (by rw [neg_sq]; exact phiW_sq hF)
    rw [trace_phiW hF, h20] at h
    have e : (finrank k (Module.End.eigenspace (phiW m1 c) (-p ^ 2)) : k) = (6 : ℕ) := by
      rw [h]; field_simp; ring
    exact_mod_cast e

theorem sup_split (hF : FrobC m1 c p) (hp : p ≠ 0) :
    Module.End.eigenspace (phiW m1 c) (p ^ 2) ⊔ Module.End.eigenspace (phiW m1 c) (-p ^ 2) = ⊤ :=
  eigenspace_sup_of_sq (pow_ne_zero 2 hp) (phiW_sq hF)

end Split

/-! ### From coordinates to `⋀⁴ V` -/

section Transport

variable {k V Γ : Type*} [Field k] [AddCommGroup V] [Module k V] {b : Basis (Fin 8) k V}
  {m1 : Bool} {c : Fin 4 → k} {G : Γ → V →ₗ[k] V} {I : Set Γ} {F : V →ₗ[k] V}

/-- The `a`-eigenspace of `⋀F` on the exterior algebra. -/
abbrev eigL (F : V →ₗ[k] V) (a : k) : Submodule k (ExteriorAlgebra k V) :=
  Module.End.eigenspace (ExteriorAlgebra.map F).toLinearMap a

/-- The invariants as the image of `Wc`. -/
noncomputable def psiW (b : Basis (Fin 8) k V) : Wc k →ₗ[k] ExteriorAlgebra k V :=
  coords b all4 ∘ₗ (Wc k).subtype

theorem psiW_injective : Function.Injective (psiW (k := k) b) :=
  (coords_injective b (fun _ hS ↦ card_of_mem_all4 hS)).comp Subtype.val_injective

theorem map_psiW (hF : ∀ j, F (b j) = c (cl j) • b (FourfoldClasses.flip (mF m1) j))
    (f : Wc k) : ExteriorAlgebra.map F (psiW b f) = psiW b (phiW m1 c f) :=
  map_coordsA hF f.1

theorem fixed4_eq_psiW (hI : fixed4 G I = (Wc k).map (coords b all4)) :
    fixed4 G I = (⊤ : Submodule k (Wc k)).map (psiW b) := by
  rw [hI, psiW, Submodule.map_comp, Submodule.map_subtype_top]

/-- **The eigenspaces of the Frobenius on the inertia invariants come from coordinates.** -/
theorem eigen_eq_map (hI : fixed4 G I = (Wc k).map (coords b all4))
    (hF : ∀ j, F (b j) = c (cl j) • b (FourfoldClasses.flip (mF m1) j)) (a : k) :
    fixed4 G I ⊓ eigL F a =
      (Module.End.eigenspace (phiW m1 c) a).map (psiW b) := by
  ext x
  rw [Submodule.mem_inf, fixed4_eq_psiW hI, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨hx, hxe⟩
    obtain ⟨f, -, rfl⟩ := Submodule.mem_map.mp hx
    refine Submodule.mem_map.mpr
      ⟨f, Module.End.mem_eigenspace_iff.mpr (psiW_injective (b := b) ?_), rfl⟩
    rw [← map_psiW hF, map_smul, ← AlgHom.toLinearMap_apply]
    exact hxe
  · rintro ⟨f, hf, rfl⟩
    refine ⟨Submodule.mem_map.mpr ⟨f, trivial, rfl⟩, ?_⟩
    rw [AlgHom.toLinearMap_apply, map_psiW hF, Module.End.mem_eigenspace_iff.mp hf, map_smul]

theorem finrank_eigen (hI : fixed4 G I = (Wc k).map (coords b all4))
    (hF : ∀ j, F (b j) = c (cl j) • b (FourfoldClasses.flip (mF m1) j)) (a : k) :
    finrank k ↥(fixed4 G I ⊓ eigL F a) =
      finrank k (Module.End.eigenspace (phiW m1 c) a) := by
  rw [eigen_eq_map hI hF a]
  exact (Submodule.equivMapOfInjective (psiW b) psiW_injective _).finrank_eq.symm

/-- **The Frobenius split on `(⋀⁴ V)^I`** for an inertia-shaped `I` and a Frobenius `F` of shape
`(m₁, 1)` with `c₀c₁ = ±p`, `c₂c₃ = −p`: it preserves the invariants, its `p²`- and
`−p²`-eigenspaces there have dimensions `14` and `6`, and they span the invariants. -/
theorem frobenius_split [CharZero k] {p : k} (hp : p ≠ 0) (hc : FrobC m1 c p)
    (hI : fixed4 G I = (Wc k).map (coords b all4))
    (hF : ∀ j, F (b j) = c (cl j) • b (FourfoldClasses.flip (mF m1) j)) :
    (∀ x ∈ fixed4 G I, ExteriorAlgebra.map F x ∈ fixed4 G I) ∧
      finrank k ↥(fixed4 G I ⊓ eigL F (p ^ 2)) = 14 ∧
      finrank k ↥(fixed4 G I ⊓ eigL F (-p ^ 2)) = 6 ∧
      fixed4 G I ⊓ eigL F (p ^ 2) ⊔
        fixed4 G I ⊓ eigL F (-p ^ 2) = fixed4 G I := by
  obtain ⟨h14, h6⟩ := finrank_split hc hp
  refine ⟨fun x hx ↦ ?_, by rw [finrank_eigen hI hF, h14], by rw [finrank_eigen hI hF, h6], ?_⟩
  · rw [fixed4_eq_psiW hI] at hx ⊢
    obtain ⟨f, -, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨phiW m1 c f, trivial, (map_psiW hF f).symm⟩
  · rw [eigen_eq_map hI hF, eigen_eq_map hI hF, ← Submodule.map_sup, sup_split hc hp,
      fixed4_eq_psiW hI]

end Transport

/-! ### The genuine Frobenius at `2` and at `3` -/

theorem flip_swap4' : ∀ (m1 m2 : Bool) (j : Fin 8),
    FourfoldClasses.flip (m1, m2) (swap4 j) = swap4 (FourfoldClasses.flip (m2, m1) j) := by
  decide

section Genuine

open TauCeti FourfoldGalois LocalFrobenius LocalInertia

local notation "Qbar" => AlgebraicClosure ℚ

variable {ℓ : ℕ} [Fact ℓ.Prime] {ξ : Qbar} {hξ : IsPrimitiveRoot ξ 12} {k : Type*} [Field k]
  [Algebra ℤ_[ℓ] k] [CharZero k] {li lr : k} {ei : Basis (Fin 2) k (Vi ℓ k)}
  {er : Basis (Fin 2) k (Vr ℓ k)}

/-- **Every Galois element is block-monomial** in the CM eigenbasis, with `c₀c₁ = ±χ_ℓ` (`+` if it
fixes `i`) and `c₂c₃ = ±χ_ℓ` (`+` if it fixes `ρ`). -/
theorem galV_shape (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (hlr : lr ^ 2 + lr + 1 = 0) (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er)
    (σ : Qbar ≃ₐ[ℚ] Qbar) :
    ∃ ci cr : Fin 2 → k, (∀ j, galV ℓ k σ (basis8 ei er j) = ![ci 0, ci 1, cr 0, cr 1] (cl j) •
        basis8 ei er (FourfoldClasses.flip (move (expo hξ σ)) j)) ∧
      ci 0 * ci 1 = (sgnB (move (expo hξ σ)).1 : k) * chiK ℓ k σ ∧
      cr 0 * cr 1 = (sgnB (move (expo hξ σ)).2 : k) * chiK ℓ k σ := by
  obtain ⟨ci, hci, hci'⟩ := pair_mono hei (ne_neg_of_sq hli) _ (rhoI_mul_cmI ℓ hξ k σ li)
  obtain ⟨cr, hcr, hcr'⟩ :=
    pair_mono her (other_root_ne hlr).symm _ (rhoR_mul_cmR ℓ hξ k σ lr)
  refine ⟨ci, cr, fun j ↦ ?_, by rw [hci', det_rhoI], by rw [hcr', det_rhoR]⟩
  rw [galV]
  exact map4_basis8 hci hcr j

omit [CharZero k] in
theorem chiK_frob {p : ℕ} [Fact p.Prime] (hℓ : ℓ ≠ p)
    {φ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]}
    (hφ : IsArithFrobeniusLift ℚ_[p] φ) : chiK ℓ k (glob φ) = p := by
  rw [chiK, chi_glob ℓ hφ hℓ, map_natCast]

/-- **A Frobenius at `2` moves `ρ`**: it sends `ρ` to `ρ² = ρ̄`. -/
theorem frob_two_moves (hξ : IsPrimitiveRoot ξ 12)
    {φ : AlgebraicClosure ℚ_[2] ≃ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2]}
    (hφ : IsArithFrobeniusLift ℚ_[2] φ) : (move (expo hξ (glob φ))).2 = true := by
  have h3 : (ξ ^ 4) ^ 3 = 1 := by rw [← pow_mul, hξ.pow_eq_one]
  have hne : glob φ (ξ ^ 4) ≠ ξ ^ 4 := by
    rw [iota_glob_root hφ (m := 3) (by norm_num) h3, ← pow_mul]
    intro h
    have h1 : ξ ^ 4 = 1 := mul_left_cancel₀ (pow_ne_zero 4 (hξ.ne_zero (by norm_num)))
      (by rw [← pow_add, mul_one]; exact h)
    exact absurd (hξ.dvd_of_pow_eq_one 4 h1) (by norm_num)
  simpa using (fixes_zeta_iff hξ _).not.mp hne

/-- **A Frobenius at `3` moves `i`**: it sends `i` to `i³ = −i`. -/
theorem frob_three_moves (hξ : IsPrimitiveRoot ξ 12)
    {φ : AlgebraicClosure ℚ_[3] ≃ₐ[ℚ_[3]] AlgebraicClosure ℚ_[3]}
    (hφ : IsArithFrobeniusLift ℚ_[3] φ) : (move (expo hξ (glob φ))).1 = true := by
  have h4 : (ξ ^ 3) ^ 4 = 1 := by rw [← pow_mul, hξ.pow_eq_one]
  have hne : glob φ (ξ ^ 3) ≠ ξ ^ 3 := by
    rw [iota_glob_root hφ (m := 4) (by norm_num) h4, ← pow_mul]
    intro h
    have h1 : ξ ^ 6 = 1 := mul_left_cancel₀ (pow_ne_zero 3 (hξ.ne_zero (by norm_num)))
      (by rw [← pow_add, mul_one]; exact h)
    exact absurd (hξ.dvd_of_pow_eq_one 6 h1) (by norm_num)
  simpa using (fixes_iota_iff hξ _).not.mp hne

/-- **`(⋀⁴ V_ℓ)^{I_2}` in coordinates**: the image of `Wc` (given (iv), as in
`finrank_inertia_two_glob`). -/
theorem fixed4_two (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (er : Basis (Fin 2) k (Vr ℓ k)) (hℓ : ℓ ≠ 2)
    (hdiag : ∃ σ ∈ inertiaAt 2, σ (ξ ^ 3) = ξ ^ 3 ∧ rhoI ℓ k σ ≠ 1 ∧ rhoI ℓ k σ ≠ -1) :
    fixed4 (galV ℓ k) (inertiaAt 2) = (Wc k).map (coords (basis8 ei er) all4) := by
  have hχ : ∀ σ ∈ inertiaAt 2, chiK ℓ k σ = 1 := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact chi_inertia ℓ k (by omega) hτ
  have hR : ∀ σ ∈ inertiaAt 2, rhoR ℓ k σ = 1 := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact rhoR_inertia_two ℓ k hℓ hτ
  refine fixed4_eq_map (b := basis8 ei er) (fun σ hσ ↦ ?_) ?_ ?_
  · obtain ⟨ci, -, h⟩ := shape_two (er := er) hli hei (hχ σ hσ) (hR σ hσ)
    exact ⟨_, _, _, h⟩
  · obtain ⟨σ, hσ, hfix, h1, hm1⟩ := hdiag
    have hm := (fixes_iota_iff hξ σ).mp hfix
    obtain ⟨ci, hci, h⟩ := shape_two (er := er) hli hei (hχ σ hσ) (hR σ hσ)
    rw [hm] at hci h
    have h01 : ci 0 * ci 1 = 1 := by simpa [sgnB] using h.1
    exact ⟨σ, hσ, ci 0, ci 1, sq_ne_one_of_diag hci h01 h1 hm1, h⟩
  · obtain ⟨σ, hσ, hmv⟩ := exists_inertia_two_moves (ξ := ξ) hξ
    have hm : (move (expo hξ σ)).1 = true := by
      simpa using (fixes_iota_iff hξ σ).not.mp hmv
    obtain ⟨ci, -, h⟩ := shape_two (er := er) hli hei (hχ σ hσ) (hR σ hσ)
    rw [hm] at h
    exact ⟨σ, hσ, ci 0, ci 1, h⟩

/-- **`(⋀⁴ V_ℓ)^{I_3}` in coordinates**: the image of `Wc` in the basis with the blocks exchanged
(given (iv), as in `finrank_inertia_three_glob`). -/
theorem fixed4_three (hlr : lr ^ 2 + lr + 1 = 0)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (ei : Basis (Fin 2) k (Vi ℓ k))
    (hℓ : ℓ ≠ 3)
    (hdiag : ∃ σ ∈ inertiaAt 3, σ (ξ ^ 4) = ξ ^ 4 ∧ rhoR ℓ k σ ≠ 1 ∧ rhoR ℓ k σ ≠ -1) :
    fixed4 (galV ℓ k) (inertiaAt 3) =
      (Wc k).map (coords ((basis8 ei er).reindex swapE) all4) := by
  have hχ : ∀ σ ∈ inertiaAt 3, chiK ℓ k σ = 1 := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact chi_inertia ℓ k (by omega) hτ
  have hI : ∀ σ ∈ inertiaAt 3, rhoI ℓ k σ = 1 := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact rhoI_inertia_three ℓ k hℓ hτ
  refine fixed4_eq_map (b := (basis8 ei er).reindex swapE) (fun σ hσ ↦ ?_) ?_ ?_
  · obtain ⟨cr, -, h⟩ := shape_three (ei := ei) hlr her (hχ σ hσ) (hI σ hσ)
    exact ⟨_, _, _, h⟩
  · obtain ⟨σ, hσ, hfix, h1, hm1⟩ := hdiag
    have hm := (fixes_zeta_iff hξ σ).mp hfix
    obtain ⟨cr, hcr, h⟩ := shape_three (ei := ei) hlr her (hχ σ hσ) (hI σ hσ)
    rw [hm] at hcr h
    have h01 : cr 0 * cr 1 = 1 := by simpa [sgnB] using h.1
    exact ⟨σ, hσ, cr 0, cr 1, sq_ne_one_of_diag hcr h01 h1 hm1, h⟩
  · obtain ⟨σ, hσ, hmv⟩ := exists_inertia_three_moves (ξ := ξ) hξ
    have hm : (move (expo hξ σ)).2 = true := by
      simpa using (fixes_zeta_iff hξ σ).not.mp hmv
    obtain ⟨cr, -, h⟩ := shape_three (ei := ei) hlr her (hχ σ hσ) (hI σ hσ)
    rw [hm] at h
    exact ⟨σ, hσ, cr 0, cr 1, h⟩

/-- **The Frobenius split at `2`**: for an arithmetic Frobenius lift `φ` at `2` and `ℓ ≠ 2`,
`⋀⁴ρ_ℓ(φ)` preserves `(⋀⁴ V_ℓ)^{I_2}` and acts there with eigenvalue `4` on a `14`-dimensional
and `−4` on a `6`-dimensional subspace, which together fill it: the Euler factor
`(1 − 4X)¹⁴ (1 + 4X)⁶` of `L(H⁴, s)` at `2`. Given (iv), as in `finrank_inertia_two_glob`. -/
theorem frobenius_split_two (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (hlr : lr ^ 2 + lr + 1 = 0) (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (hℓ : ℓ ≠ 2)
    (hdiag : ∃ σ ∈ inertiaAt 2, σ (ξ ^ 3) = ξ ^ 3 ∧ rhoI ℓ k σ ≠ 1 ∧ rhoI ℓ k σ ≠ -1)
    {φ : AlgebraicClosure ℚ_[2] ≃ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2]}
    (hφ : IsArithFrobeniusLift ℚ_[2] φ) :
    (∀ x ∈ fixed4 (galV ℓ k) (inertiaAt 2),
        ExteriorAlgebra.map (galV ℓ k (glob φ)) x ∈ fixed4 (galV ℓ k) (inertiaAt 2)) ∧
      finrank k ↥(fixed4 (galV ℓ k) (inertiaAt 2) ⊓ eigL (galV ℓ k (glob φ)) 4) = 14 ∧
      finrank k ↥(fixed4 (galV ℓ k) (inertiaAt 2) ⊓ eigL (galV ℓ k (glob φ)) (-4)) = 6 ∧
      fixed4 (galV ℓ k) (inertiaAt 2) ⊓ eigL (galV ℓ k (glob φ)) 4 ⊔
        fixed4 (galV ℓ k) (inertiaAt 2) ⊓ eigL (galV ℓ k (glob φ)) (-4) =
          fixed4 (galV ℓ k) (inertiaAt 2) := by
  obtain ⟨ci, cr, hG, hi, hr⟩ := galV_shape hli hei hlr her (glob φ)
  have hmv := frob_two_moves hξ hφ
  have hχ : chiK ℓ k (glob φ) = 2 := by rw [chiK_frob hℓ hφ]; norm_num
  have hF : FrobC (move (expo hξ (glob φ))).1 ![ci 0, ci 1, cr 0, cr 1] 2 :=
    ⟨by rw [← hχ]; exact hi, by
      change cr 0 * cr 1 = -2
      rw [hr, hmv, hχ]
      simp [sgnB]⟩
  have hm : move (expo hξ (glob φ)) = mF (move (expo hξ (glob φ))).1 := Prod.ext rfl hmv
  rw [hm] at hG
  have h := frobenius_split (by norm_num : (2 : k) ≠ 0) hF (fixed4_two hli hei er hℓ hdiag) hG
  rw [show (2 : k) ^ 2 = 4 by norm_num] at h
  exact h

/-- **The Frobenius split at `3`**: for an arithmetic Frobenius lift `φ` at `3` and `ℓ ≠ 3`,
`⋀⁴ρ_ℓ(φ)` preserves `(⋀⁴ V_ℓ)^{I_3}` and acts there with eigenvalue `9` on a `14`-dimensional
and `−9` on a `6`-dimensional subspace, which together fill it: the Euler factor
`(1 − 9X)¹⁴ (1 + 9X)⁶` of `L(H⁴, s)` at `3`. Given (iv), as in `finrank_inertia_three_glob`. -/
theorem frobenius_split_three (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (hlr : lr ^ 2 + lr + 1 = 0) (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (hℓ : ℓ ≠ 3)
    (hdiag : ∃ σ ∈ inertiaAt 3, σ (ξ ^ 4) = ξ ^ 4 ∧ rhoR ℓ k σ ≠ 1 ∧ rhoR ℓ k σ ≠ -1)
    {φ : AlgebraicClosure ℚ_[3] ≃ₐ[ℚ_[3]] AlgebraicClosure ℚ_[3]}
    (hφ : IsArithFrobeniusLift ℚ_[3] φ) :
    (∀ x ∈ fixed4 (galV ℓ k) (inertiaAt 3),
        ExteriorAlgebra.map (galV ℓ k (glob φ)) x ∈ fixed4 (galV ℓ k) (inertiaAt 3)) ∧
      finrank k ↥(fixed4 (galV ℓ k) (inertiaAt 3) ⊓ eigL (galV ℓ k (glob φ)) 9) = 14 ∧
      finrank k ↥(fixed4 (galV ℓ k) (inertiaAt 3) ⊓ eigL (galV ℓ k (glob φ)) (-9)) = 6 ∧
      fixed4 (galV ℓ k) (inertiaAt 3) ⊓ eigL (galV ℓ k (glob φ)) 9 ⊔
        fixed4 (galV ℓ k) (inertiaAt 3) ⊓ eigL (galV ℓ k (glob φ)) (-9) =
          fixed4 (galV ℓ k) (inertiaAt 3) := by
  obtain ⟨ci, cr, hG, hi, hr⟩ := galV_shape hli hei hlr her (glob φ)
  have hmv := frob_three_moves hξ hφ
  have hχ : chiK ℓ k (glob φ) = 3 := by rw [chiK_frob hℓ hφ]; norm_num
  have hF : FrobC (move (expo hξ (glob φ))).2 ![cr 0, cr 1, ci 0, ci 1] 3 :=
    ⟨by rw [← hχ]; exact hr, by
      change ci 0 * ci 1 = -3
      rw [hi, hmv, hχ]
      simp [sgnB]⟩
  have hm : move (expo hξ (glob φ)) = (true, (move (expo hξ (glob φ))).2) := Prod.ext hmv rfl
  rw [hm] at hG
  have hG' (j : Fin 8) : galV ℓ k (glob φ) ((basis8 ei er).reindex swapE j) =
      ![cr 0, cr 1, ci 0, ci 1] (cl j) • (basis8 ei er).reindex swapE
        (FourfoldClasses.flip (mF (move (expo hξ (glob φ))).2) j) := by
    rw [Basis.reindex_apply, Basis.reindex_apply]
    change galV ℓ k (glob φ) (basis8 ei er (swap4 j)) = _ • basis8 ei er (swap4 _)
    rw [hG, flip_swap4', cl_swap4]
  have h := frobenius_split (by norm_num : (3 : k) ≠ 0) hF (fixed4_three hlr her ei hℓ hdiag) hG'
  rw [show (3 : k) ^ 2 = 9 by norm_num] at h
  exact h

end Genuine

end TauTrack.HodgeRho.FrobeniusSplit
