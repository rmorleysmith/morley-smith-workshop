import TauTrack.S73.GalerkinFlow
import TauCeti.Dynamics.Flow.Variational
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Liouville's theorem for the inviscid Galerkin flow (S73 round 14)

S73-PLAN §18, modelling only. For a symmetric set of modes `S ⊆ ℤ³ ∖ {0}` the inviscid Galerkin
system `û_k' = −P_k B_k(u, u)` has a global flow `φ_t` on the truncation subspace `V(S)`
(`GalerkinFlow.lean`). This file proves that **every time-`t` map preserves the Lebesgue (Haar)
measure of `V(S)`** (`measurePreserving_flowMap`), the theorem of T. D. Lee (1952) that underlies
the absolute equilibrium ensembles of truncated Euler flows. With the conservation of energy and
helicity, every **absolute equilibrium** `e^{−αE − βH} dμ` is invariant too
(`measurePreserving_absEquilibrium`, Kraichnan 1973; the Gibbs measures `β = 0` are Lee's).

## Lee's observation

The velocity of mode `k` does not depend on the modes `±k` themselves. In
`B_k(u, u) = ∑_p i (û_p · (k − p)) û_{k−p}` the mode `±k` can enter only as `û_p` with
`p ∈ {k, −k}` or as `û_{k−p}` with `p ∈ {0, 2k}`. Then

* `p = k`: the coefficient is `û_k · 0 = 0`;
* `p = −k`: the coefficient is `û_{−k} · 2k = −2 û_{−k} · (−k) = 0` (divergence free);
* `p = 0`: `û_0 = 0`, since `0 ∉ S`;
* `p = 2k`: the coefficient is `û_{2k} · (−k) = −½ û_{2k} · 2k = 0` (divergence free).

So along any line `x + s h` with `h` supported on `{k, −k}`, the `k`-th component of the field is
constant (`F_add_smul_apply`), and the derivative of the field has no diagonal blocks
(`fderiv_F_apply_self`). Its trace on `V(S)` is therefore zero (`trace_fderiv_gA`): the field is
divergence free on the phase space.

## The proof in Lean

* **The trace on the subspace.** A concrete projection `proj : St(S) → V(S)`, symmetrise then apply
  Leray mode by mode (`proj`, `projFun_of_mem`), keeps supports inside `{k, −k}`
  (`extZ_projFun_of_single`). The trace of `P ∘ DF ∘ ι` on `V(S)` equals the trace of `DF ∘ ι ∘ P`
  on `St(S)` (`LinearMap.trace_comp_comm'`), and in the standard basis of `St(S)` every diagonal
  entry of the latter vanishes by Lee's observation (`trace_fderiv_F_comp_proj`).
* **A globally Lipschitz field with the same orbits.** The cut-off field `G_A` of
  `GalerkinExistence` is projected to `g_A = P ∘ G_A ∘ ι : V(S) → V(S)`, a globally Lipschitz `C¹`
  field. Its flow `Φ^A` is Tau Ceti's `flowOfLipschitz`, which is differentiable in the initial
  condition and satisfies the variational equation `d/dt DΦ_t = Dg_A(Φ_t) ∘ DΦ_t`
  (`TauCeti.hasDerivAt_fderiv_flowOfLipschitz`). Below the energy `A` it is the Galerkin flow
  (`PhiA_eq`, by energy conservation and uniqueness).
* **Jacobi's formula** along a curve, `d/dt det J = tr(A) det J` when `J' = A ∘ J`
  (`hasDerivAt_det`): from `det(J + s A J) = det(1 + s A) det J` and the Mathlib expansion
  `det(1 + s M) = 1 + tr(M) s + O(s²)` (`Matrix.det_one_add_smul`), the same expansion as the
  corpus's `hasDerivAt_det_line` (`Siegel/KaehlerCalculus.lean`). So `det DΦ_t = 1`
  (`det_fderiv_PhiA`), and `det Dφ_t = 1` (`det_fderiv_flowMap`).
* **Change of variables** (`MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image`), as in the
  corpus's proof of Siegel's invariant measure (`Siegel/InvariantMeasure.lean`), gives
  `μ(φ_{−t} s) = ∫_s |det Dφ_{−t}| dμ = μ(s)`.

## Links

* Siegel's invariant measure on `ℍ_m` (corpus, `Siegel/InvariantMeasure.lean`): the same change of
  variables, with the Jacobian cancelled by a density there and equal to `1` here.
* The shear of `Haberland/ShearGreen.lean` has Jacobian `1` because its moving coordinate does not
  depend on itself; Lee's observation is the same triangular-block structure, mode by mode.
* Tau Ceti's Liouville theorem for Hamiltonian flows (`Geometry/Symplectic/Manifold/
  LiouvilleMeasure.lean`) proves invariance through the symplectic volume form; the Galerkin–Euler
  system is not written in canonical coordinates, and the divergence is computed directly here.

Classical sources: T. D. Lee, *On some statistical properties of hydrodynamical and
magneto-hydrodynamical fields*, Quart. Appl. Math. 10 (1952); E. Hopf, J. Rat. Mech. Anal. 1
(1952); R. H. Kraichnan, J. Fluid Mech. 59 (1973) (absolute equilibria with energy and helicity).
-/

open Finset Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace TauTrack.S73.GalerkinLiouville

open GalerkinEnergy GalerkinExistence GalerkinFlow

/-! ### Jacobi's formula along a curve -/

section Jacobi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant is a polynomial in the entries, hence differentiable. -/
lemma differentiable_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Differentiable ℝ fun M : ι → ι → ℝ => Matrix.det (Matrix.of M) := by
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  fun_prop

omit [FiniteDimensional ℝ E] in
lemma det_eq_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (f : E →L[ℝ] E) : f.det = Matrix.det (Matrix.of fun i j => b.repr (f (b j)) i) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.of_apply]
  rfl

/-- **The determinant of operators is differentiable** (finite dimension). -/
lemma differentiable_det : Differentiable ℝ fun f : E →L[ℝ] E => f.det := by
  let b := Module.finBasis ℝ E
  have e : (fun f : E →L[ℝ] E => f.det) =
      (fun M : Fin _ → Fin _ → ℝ => Matrix.det (Matrix.of M)) ∘
        fun f : E →L[ℝ] E => fun i j => b.repr (f (b j)) i :=
    funext (det_eq_matrix b)
  rw [e]
  refine differentiable_matrix_det.comp
    (differentiable_pi.2 fun i => differentiable_pi.2 fun j => ?_)
  have h := ((LinearMap.toContinuousLinearMap (b.coord i)).comp
    (ContinuousLinearMap.apply ℝ E (b j))).differentiable
  convert h using 1
  funext f
  simp

/-- `d/ds det(1 + s A) = tr A` at `s = 0`. -/
lemma hasDerivAt_det_one_add_smul (A : E →L[ℝ] E) :
    HasDerivAt (fun s : ℝ => (1 + s • A).det) (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) 0 := by
  let b := Module.finBasis ℝ E
  set M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  set p : Polynomial ℝ :=
    (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
  have e : (fun s : ℝ => (1 + s • A).det) = fun s => 1 + M.trace * s + p.eval s * s ^ 2 := by
    funext s
    rw [← Matrix.det_one_add_smul, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
      map_smul]
    congr 1
    exact LinearMap.toMatrix_one b
  rw [e, LinearMap.trace_eq_matrix_trace ℝ b]
  have ha := ((hasDerivAt_id (0 : ℝ)).const_mul M.trace).const_add 1
  have hb := (p.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ))
  convert ha.add hb using 1
  · funext s; simp
  · simp
    rfl

/-- **Jacobi's formula along a curve**: if `J' = A ∘ J` at `t`, then
`(det J)' = tr(A) · det J` at `t`. -/
theorem hasDerivAt_det {J : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E} {t : ℝ}
    (hJ : HasDerivAt J (A.comp (J t)) t) :
    HasDerivAt (fun s => (J s).det) (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) * (J t).det) t := by
  set J₀ := J t
  have hD := (differentiable_det (E := E) J₀).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => J₀ + s • A.comp J₀) (A.comp J₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A.comp J₀)).const_add J₀
  have h1 := hD.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hl (by simp)
  have h2 : HasDerivAt (fun s : ℝ => (J₀ + s • A.comp J₀).det)
      (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) * J₀.det) 0 := by
    have e : (fun s : ℝ => (J₀ + s • A.comp J₀).det) = fun s => (1 + s • A).det * J₀.det := by
      funext s
      have : J₀ + s • A.comp J₀ = (1 + s • A).comp J₀ := by ext x; simp
      rw [this]
      exact LinearMap.det_comp _ _
    rw [e]
    exact (hasDerivAt_det_one_add_smul A).mul_const _
  have hval : fderiv ℝ (fun f : E →L[ℝ] E => f.det) J₀ (A.comp J₀) =
      LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) * J₀.det := h1.unique h2
  have h3 := hD.comp_hasDerivAt t hJ
  rw [hval] at h3
  exact h3

end Jacobi

/-! ### Lee's observation: no self-interaction -/

lemma kc_zero : kc 0 = 0 := by funext i; simp [kc]

lemma dot_zero_right (v : Vec) : dot v 0 = 0 := by simp [dot]

lemma dot_kc_of_double {v : Vec} {k : Wave} (h : dot v (kc (k + k)) = 0) : dot v (kc k) = 0 := by
  rw [dot_kc_add] at h
  have h2 : (2 : ℂ) * dot v (kc k) = 0 := by rw [two_mul]; exact h
  simpa using h2

/-- **Lee's observation, for the nonlinearity**: if `b` is supported on `{k, −k}` and divergence
free there, and `a` vanishes at `0` and is divergence free at `2k`, then the `k`-th coefficient of
`B(a + s b, a + s b)` does not depend on `s`. -/
theorem nonlin_add_smul {S : Finset Wave} {a b : Wave → Vec} {k : Wave} (s : ℝ)
    (ha0 : a 0 = 0) (ha : dot (a (k + k)) (kc (k + k)) = 0)
    (hb : ∀ m, m ≠ k → m ≠ -k → b m = 0) (hbk : dot (b (-k)) (kc (-k)) = 0) :
    nonlin S (a + s • b) k = nonlin S a k := by
  have hb1 : ∀ p, dot (b p) (kc (k - p)) = 0 := by
    intro p
    by_cases h1 : p = k
    · subst h1; rw [sub_self, kc_zero, dot_zero_right]
    by_cases h2 : p = -k
    · subst h2
      have e : dot (b (-k)) (kc k) = 0 := by
        have := dot_kc_neg (b (-k)) k
        rw [hbk] at this
        exact neg_eq_zero.mp this.symm
      rw [sub_neg_eq_add, dot_kc_add, e, add_zero]
    · rw [hb p h1 h2, dot_zero_left]
  have hb2 : ∀ p i, dot (a p) (kc (k - p)) * b (k - p) i = 0 := by
    intro p i
    by_cases h1 : k - p = k
    · have hp : p = 0 := sub_eq_self.mp h1
      rw [hp, ha0, dot_zero_left, zero_mul]
    by_cases h2 : k - p = -k
    · have hp : p = k + k := by rw [← sub_neg_eq_add, ← h2, sub_sub_cancel]
      have e : dot (a p) (kc (k - p)) = 0 := by
        rw [hp, sub_add_cancel_left, dot_kc_neg, dot_kc_of_double ha, neg_zero]
      rw [e, zero_mul]
    · rw [hb _ h1 h2, Pi.zero_apply, mul_zero]
  funext i
  unfold nonlin
  refine Finset.sum_congr rfl fun p _ => ?_
  have e1 : (a + s • b) p = a p + s • b p := rfl
  have e2 : (a + s • b) (k - p) i = a (k - p) i + (s : ℂ) * b (k - p) i := by
    simp [Complex.real_smul]
  rw [e2, e1, dot_add_left, dot_smul_left, hb1 p, mul_zero, add_zero]
  linear_combination (Complex.I * (s : ℂ)) * hb2 p i

variable {S : Finset Wave}

/-- **Lee's observation for the field**: along a line `x + s h` in `V(S)` with `h` supported on
`{k, −k}`, the `k`-th component of the inviscid Galerkin field is constant. -/
theorem F_add_smul_apply (h0 : (0 : Wave) ∉ S) {x h : St S} (hx : x ∈ V S) (hh : h ∈ V S)
    {k : S} (hsupp : ∀ m : Wave, m ≠ k → m ≠ -k → extZ h m = 0) (s : ℝ) :
    F S 0 (x + s • h) k = F S 0 x k := by
  show galerkinField S 0 (extZ (x + s • h)) k = galerkinField S 0 (extZ x) k
  have e : extZ (x + s • h) = extZ x + s • extZ h := by
    funext m; rw [extZ_add, extZ_smul]; rfl
  rw [e]
  unfold galerkinField
  rw [nonlin_add_smul s (extZ_of_notMem _ h0) (hx.divFree _) hsupp (hh.divFree _)]
  simp

/-- **The derivative of the field has no diagonal blocks**: `(DF(x) h)_k = 0` for `h ∈ V(S)`
supported on `{k, −k}`. -/
theorem fderiv_F_apply_self (h0 : (0 : Wave) ∉ S) {x h : St S} (hx : x ∈ V S) (hh : h ∈ V S)
    {k : S} (hsupp : ∀ m : Wave, m ≠ k → m ≠ -k → extZ h m = 0) :
    fderiv ℝ (F S 0) x h k = 0 := by
  have hd : HasFDerivAt (F S 0) (fderiv ℝ (F S 0) x) x :=
    ((contDiff_F (S := S) (ν := 0)).differentiable one_ne_zero x).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have h1 := hd.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hl (by simp)
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Vec) k).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun s : ℝ => F S 0 (x + s • h) k) 0 0 := by
    simp_rw [F_add_smul_apply h0 hx hh hsupp]
    exact hasDerivAt_const _ _
  exact h2.unique h3

/-! ### A projection onto the truncation subspace that keeps supports -/

lemma leray_add (k : Wave) (v w : Vec) : leray k (v + w) = leray k v + leray k w := by
  unfold leray
  split_ifs with h
  · rfl
  · have e : dot (kc k) (v + w) = dot (kc k) v + dot (kc k) w := by
      rw [dot_comm, dot_add_left, dot_comm v, dot_comm w]
    funext i
    simp only [Pi.add_apply, e]
    ring

lemma leray_smul (k : Wave) (c : ℝ) (v : Vec) : leray k (c • v) = c • leray k v := by
  unfold leray
  split_ifs with h
  · rfl
  · have e : dot (kc k) (c • v) = c * dot (kc k) v := by
      rw [dot_comm, dot_smul_left, dot_comm]
    funext i
    simp only [Pi.smul_apply, Complex.real_smul, e]
    ring

lemma leray_zero (k : Wave) : leray k 0 = 0 := by
  simpa using leray_smul k 0 0

lemma leray_of_dot (k : Wave) {v : Vec} (hv : dot v (kc k) = 0) : leray k v = v := by
  unfold leray
  split_ifs with h
  · rfl
  · rw [dot_comm, hv]
    funext i
    simp

/-- Symmetrise, then apply Leray, mode by mode. -/
noncomputable def projFun (v : St S) : St S :=
  fun k => (1 / 2 : ℝ) • leray k (extZ v k + star (extZ v (-k)))

lemma extZ_projFun (hS : NegStable S) (v : St S) (k : Wave) :
    extZ (projFun v) k = (1 / 2 : ℝ) • leray k (extZ v k + star (extZ v (-k))) := by
  by_cases hk : k ∈ S
  · rw [extZ_of_mem _ hk]; rfl
  · have hk' : -k ∉ S := fun h => hk (by simpa using hS _ h)
    rw [extZ_of_notMem _ hk, extZ_of_notMem _ hk, extZ_of_notMem _ hk', star_zero, add_zero,
      leray_zero, smul_zero]

lemma projFun_mem (hS : NegStable S) (v : St S) : projFun v ∈ V S where
  support k hk := extZ_of_notMem _ hk
  real k := by
    rw [extZ_projFun hS, extZ_projFun hS, star_real_smul, ← leray_neg_star, star_add, star_star,
      neg_neg, add_comm]
  divFree k := by
    rw [extZ_projFun hS, dot_smul_left, dot_leray_kc, mul_zero]

lemma projFun_of_mem {v : St S} (hv : v ∈ V S) : projFun v = v := by
  funext k
  show (1 / 2 : ℝ) • leray k (extZ v k + star (extZ v (-k))) = v k
  rw [hv.real, star_star, leray_add, leray_of_dot _ (hv.divFree k), ← two_smul ℝ, smul_smul,
    extZ_of_mem _ k.2]
  norm_num

/-- **The projection** `P : St(S) → V(S)`. -/
noncomputable def proj (hS : NegStable S) : St S →ₗ[ℝ] V S where
  toFun v := ⟨projFun v, projFun_mem hS v⟩
  map_add' v w := by
    refine Subtype.ext (funext fun k => ?_)
    show (1 / 2 : ℝ) • leray k (extZ (v + w) k + star (extZ (v + w) (-k))) =
      (1 / 2 : ℝ) • leray k (extZ v k + star (extZ v (-k))) +
        (1 / 2 : ℝ) • leray k (extZ w k + star (extZ w (-k)))
    rw [extZ_add, extZ_add, star_add, add_add_add_comm, leray_add, smul_add]
  map_smul' c v := by
    refine Subtype.ext (funext fun k => ?_)
    show (1 / 2 : ℝ) • leray k (extZ (c • v) k + star (extZ (c • v) (-k))) =
      c • ((1 / 2 : ℝ) • leray k (extZ v k + star (extZ v (-k))))
    rw [extZ_smul, extZ_smul, star_real_smul, ← smul_add, leray_smul, smul_comm]

lemma coe_proj (hS : NegStable S) (v : St S) : (proj hS v : St S) = projFun v := rfl

/-- The projection as a continuous linear map. -/
noncomputable def projL (hS : NegStable S) : St S →L[ℝ] V S :=
  LinearMap.toContinuousLinearMap (proj hS)

lemma projL_apply (hS : NegStable S) (v : St S) : projL hS v = proj hS v := rfl

lemma projL_of_mem (hS : NegStable S) (w : V S) : projL hS (w : St S) = w :=
  Subtype.ext (projFun_of_mem w.2)

/-- **The projection keeps supports**: a vector carried by the mode `k` projects to one carried by
`{k, −k}`. -/
lemma extZ_projFun_of_single (hS : NegStable S) {e : St S} {k : S}
    (he : ∀ m : Wave, m ≠ k → extZ e m = 0) (m : Wave) (h1 : m ≠ k) (h2 : m ≠ -k) :
    extZ (projFun e) m = 0 := by
  have h2' : -m ≠ (k : Wave) := fun h => h2 (by rw [← h, neg_neg])
  rw [extZ_projFun hS, he m h1, he (-m) h2', star_zero, add_zero, leray_zero, smul_zero]

/-! ### The trace vanishes -/

/-- **In the standard basis every diagonal entry of `DF(x) ∘ ι ∘ P` vanishes**, so its trace on
`St(S)` is zero. -/
theorem trace_fderiv_F_comp_proj (hS : NegStable S) (h0 : (0 : Wave) ∉ S) {x : St S}
    (hx : x ∈ V S) :
    LinearMap.trace ℝ (St S) ((fderiv ℝ (F S 0) x : St S →ₗ[ℝ] St S) ∘ₗ
      ((V S).subtype ∘ₗ proj hS)) = 0 := by
  let b := Pi.basis fun _ : S => Pi.basis fun _ : Fin 3 => Complex.basisOneI
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  obtain ⟨k, i, c⟩ := j
  set e : St S := b ⟨k, ⟨i, c⟩⟩
  have he : ∀ m : Wave, m ≠ k → extZ e m = 0 := by
    intro m hm
    by_cases hmS : m ∈ S
    · rw [extZ_of_mem _ hmS]
      show (Pi.basis fun _ : S => Pi.basis fun _ : Fin 3 => Complex.basisOneI) ⟨k, ⟨i, c⟩⟩
        ⟨m, hmS⟩ = 0
      rw [Pi.basis_apply]
      exact Pi.single_eq_of_ne (fun h => hm (congrArg Subtype.val h)) _
    · exact extZ_of_notMem _ hmS
  have hk : fderiv ℝ (F S 0) x (projFun e) k = 0 :=
    fderiv_F_apply_self h0 hx (projFun_mem hS e) (extZ_projFun_of_single hS he)
  rw [Pi.basis_repr]
  show (Pi.basis fun _ : Fin 3 => Complex.basisOneI).repr
    (fderiv ℝ (F S 0) x (projFun e) k) ⟨i, c⟩ = 0
  rw [hk, map_zero, Finsupp.zero_apply]

/-- The projected cut-off field `g_A = P ∘ G_A ∘ ι` on `V(S)`, inviscid. -/
noncomputable def gA (hS : NegStable S) (A : ℝ) (w : V S) : V S := projL hS (G S 0 A w)

lemma contDiff_gA (hS : NegStable S) (A : ℝ) : ContDiff ℝ 1 (gA hS A) :=
  (projL hS).contDiff.comp (contDiff_G.comp (V S).subtypeL.contDiff)

lemma exists_lipschitzWith_gA (hS : NegStable S) {A : ℝ} (hA : 0 < A) :
    ∃ K, LipschitzWith K (gA hS A) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_G (S := S) (ν := 0) hA
  exact ⟨_, (projL hS).lipschitzWith.comp (hK.comp (LipschitzWith.subtypeVal _))⟩

/-- **The phase-space divergence of the field vanishes below the cut-off**:
`tr Dg_A(w) = 0` on `V(S)` where `E(w) < A`. -/
theorem trace_fderiv_gA (hS : NegStable S) (h0 : (0 : Wave) ∉ S) {A : ℝ} (hA : 0 < A)
    {w : V S} (hw : En S w < A) :
    LinearMap.trace ℝ (V S) (fderiv ℝ (gA hS A) w : V S →ₗ[ℝ] V S) = 0 := by
  have hGF : G S 0 A =ᶠ[𝓝 (w : St S)] F S 0 := by
    have ho : IsOpen {v : St S | En S v < A} :=
      isOpen_lt (contDiff_En (S := S)).continuous continuous_const
    filter_upwards [ho.mem_nhds hw] with v hv using G_eq_F hA (le_of_lt hv)
  have hG : HasFDerivAt (G S 0 A) (fderiv ℝ (F S 0) w) w := by
    rw [← hGF.fderiv_eq]
    exact ((contDiff_G (S := S) (ν := 0) (A := A)).differentiable one_ne_zero _).hasFDerivAt
  have hg : HasFDerivAt (gA hS A)
      ((projL hS).comp ((fderiv ℝ (F S 0) w).comp (V S).subtypeL)) w :=
    (projL hS).hasFDerivAt.comp w (hG.comp w (V S).subtypeL.hasFDerivAt)
  rw [hg.fderiv]
  have e : (((projL hS).comp ((fderiv ℝ (F S 0) w).comp (V S).subtypeL) :
      V S →L[ℝ] V S) : V S →ₗ[ℝ] V S) =
      proj hS ∘ₗ ((fderiv ℝ (F S 0) w : St S →ₗ[ℝ] St S) ∘ₗ (V S).subtype) := rfl
  rw [e, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  exact trace_fderiv_F_comp_proj hS h0 w.2

/-! ### The cut-off flow: differentiable, determinant one -/

/-- The flow of the globally Lipschitz field `g_A` (Tau Ceti's `flowOfLipschitz`). -/
noncomputable abbrev PhiA (hS : NegStable S) {A : ℝ} (hA : 0 < A) : Flow ℝ (V S) :=
  TauCeti.flowOfLipschitz (gA hS A) (Classical.choose_spec (exists_lipschitzWith_gA hS hA))

/-- **Below the cut-off the two flows agree**: `Φ^A_t w = φ_t w` when `E(w) < A`. -/
theorem PhiA_eq (hS : NegStable S) {A : ℝ} (hA : 0 < A) {w : V S} (hw : En S w < A) (t : ℝ) :
    PhiA hS hA t w = flowMap hS 0 t w := by
  have hγ : ∀ s, HasDerivAt (fun s => flowMap hS 0 s w) (gA hS A (flowMap hS 0 s w)) s := by
    intro s
    have h := (projL hS).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_traj hS 0 w s)
    have e1 : (fun s => projL hS (traj hS 0 w s)) = fun s => flowMap hS 0 s w :=
      funext fun s => projL_of_mem hS (flowMap hS 0 s w)
    have hE : En S (traj hS 0 w s) ≤ A := by
      rw [← coe_flowMap, En_flowMap_inviscid]; exact hw.le
    have e2 : projL hS (F S 0 (traj hS 0 w s)) = gA hS A (flowMap hS 0 s w) := by
      unfold gA; rw [coe_flowMap, G_eq_F hA hE]
    rw [Function.comp_def, e1, e2] at h
    exact h
  have h := TauCeti.eq_flowOfLipschitz
    (Classical.choose_spec (exists_lipschitzWith_gA hS hA)) hγ t
  rw [flowMap_zero] at h
  exact h.symm

/-- **The Jacobian of the cut-off flow is one** below the cut-off. -/
theorem det_fderiv_PhiA (hS : NegStable S) (h0 : (0 : Wave) ∉ S) {A : ℝ} (hA : 0 < A)
    {w : V S} (hw : En S w < A) (t : ℝ) : (fderiv ℝ (PhiA hS hA t) w).det = 1 := by
  have hv := Classical.choose_spec (exists_lipschitzWith_gA hS hA)
  have hD : ∀ s, HasDerivAt (fun s => (fderiv ℝ (PhiA hS hA s) w).det) 0 s := by
    intro s
    have h := hasDerivAt_det (TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv (contDiff_gA hS A) w s)
    have hEs : En S (PhiA hS hA s w) < A := by
      rw [PhiA_eq hS hA hw, En_flowMap_inviscid]; exact hw
    rw [trace_fderiv_gA hS h0 hA hEs, zero_mul] at h
    exact h
  have hc := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv)
    t 0
  rw [hc]
  have e : ((PhiA hS hA 0 : V S → V S)) = id := funext fun x => (PhiA hS hA).map_zero_apply x
  rw [e, fderiv_id]
  simp [ContinuousLinearMap.det]

/-! ### Liouville's theorem -/

/-- The time-`t` map of the inviscid flow is differentiable, with the derivative of the cut-off
flow at any energy above `E(w)`. -/
theorem hasFDerivAt_flowMap (hS : NegStable S) (t : ℝ) (w : V S) :
    HasFDerivAt (flowMap hS 0 t)
      (fderiv ℝ (PhiA hS (A := En S w + 1) (by linarith [En_nonneg (S := S) w]) t) w) w := by
  have hA : 0 < En S w + 1 := by linarith [En_nonneg (S := S) w]
  have hv := Classical.choose_spec (exists_lipschitzWith_gA hS hA)
  have hd := (TauCeti.differentiable_flowOfLipschitz_apply hv (contDiff_gA hS _) t w).hasFDerivAt
  have ho : IsOpen {w' : V S | En S w' < En S w + 1} :=
    isOpen_lt ((contDiff_En (S := S)).continuous.comp continuous_subtypeVal) continuous_const
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds (show En S w < En S w + 1 from lt_add_one _)] with w' hw'
    using (PhiA_eq hS hA hw' t).symm

/-- **The Jacobian of the inviscid flow is one**: `det Dφ_t(w) = 1`. -/
theorem det_fderiv_flowMap (hS : NegStable S) (h0 : (0 : Wave) ∉ S) (t : ℝ) (w : V S) :
    (fderiv ℝ (flowMap hS 0 t) w).det = 1 := by
  rw [(hasFDerivAt_flowMap hS t w).fderiv]
  exact det_fderiv_PhiA hS h0 _ (lt_add_one _) t

/-- **Liouville's theorem for the inviscid Galerkin flow** (Lee 1952): on a symmetric set of
nonzero modes, every time-`t` map preserves every Haar measure of `V(S)`. -/
theorem measurePreserving_flowMap (hS : NegStable S) (h0 : (0 : Wave) ∉ S) (μ : Measure (V S))
    [μ.IsAddHaarMeasure] (t : ℝ) : MeasurePreserving (flowMap hS 0 t) μ μ := by
  have hc : ∀ r, Continuous (flowMap hS 0 r) := fun r =>
    (continuous_flowMap hS 0).comp (continuous_const.prodMk continuous_id)
  refine ⟨(hc t).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (hc t).measurable hs]
  have hl : Function.LeftInverse (flowMap hS 0 t) (flowMap hS 0 (-t)) := fun x => by
    rw [← flowMap_add, add_neg_cancel, flowMap_zero]
  have hr : Function.RightInverse (flowMap hS 0 t) (flowMap hS 0 (-t)) := fun x => by
    rw [← flowMap_add, neg_add_cancel, flowMap_zero]
  have himg : flowMap hS 0 t ⁻¹' s = flowMap hS 0 (-t) '' s :=
    (congrFun (Set.image_eq_preimage_of_inverse hl hr) s).symm
  rw [himg, ← lintegral_abs_det_fderiv_eq_addHaar_image μ hs
    (fun x _ => (hasFDerivAt_flowMap hS (-t) x).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (hl.injective.injOn)]
  have e : ∀ x, ENNReal.ofReal |(fderiv ℝ (flowMap hS 0 (-t)) x).det| = 1 := fun x => by
    rw [det_fderiv_flowMap hS h0]; simp
  simp only [e, setLIntegral_one]

/-- A flow-invariant measurable density turns an invariant measure into an invariant measure. -/
lemma measurePreserving_withDensity {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : X → X}
    (hφ : MeasurePreserving φ μ μ) {ρ : X → ℝ≥0∞} (hρ : Measurable ρ)
    (hinv : ∀ x, ρ (φ x) = ρ x) : MeasurePreserving φ (μ.withDensity ρ) (μ.withDensity ρ) := by
  refine ⟨hφ.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hφ.measurable hs, withDensity_apply _ (hφ.measurable hs),
    withDensity_apply _ hs]
  calc ∫⁻ x in φ ⁻¹' s, ρ x ∂μ = ∫⁻ x in φ ⁻¹' s, ρ (φ x) ∂μ := by simp only [hinv]
    _ = ∫⁻ x in s, ρ x ∂μ := hφ.setLIntegral_comp_preimage hs hρ

/-! ### Helicity and Kraichnan's absolute equilibria -/

/-- The helicity `H = ∑_{k ∈ S} Re(û_k · conj ω̂_k)` as a function on the state space
(`GalerkinHelicity.helicity` along a curve). -/
noncomputable def Hel (S : Finset Wave) (w : St S) : ℝ :=
  ∑ k ∈ S, (dot (extZ w k) (star (GalerkinHelicity.vort k (extZ w k)))).re

/-- **The inviscid flow conserves helicity** (`GalerkinHelicity.helicity_const` along an orbit). -/
theorem Hel_flowMap_inviscid (hS : NegStable S) (w : V S) (t : ℝ) :
    Hel S (flowMap hS 0 t w) = Hel S w := by
  have h := GalerkinHelicity.helicity_const (galerkinSolution_flowMap hS 0 w) t 0
  simp only [GalerkinHelicity.helicity, flowMap_zero] at h
  exact h

lemma continuous_extZ (k : Wave) : Continuous fun w : St S => extZ w k :=
  continuous_pi fun j => (contDiff_extZ k j).continuous

lemma continuous_dot {X : Type*} [TopologicalSpace X] {a b : X → Vec} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => dot (a x) (b x) := by
  unfold dot
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp ha).mul ((continuous_apply i).comp hb)

lemma continuous_Hel : Continuous (Hel S) := by
  unfold Hel
  refine continuous_finsetSum _ fun k _ =>
    Complex.continuous_re.comp (continuous_dot (continuous_extZ k) (continuous_star.comp ?_))
  have e : (fun w : St S => GalerkinHelicity.vort k (extZ w k)) =
      fun w => Complex.I • GalerkinHelicity.crossCLM k (extZ w k) :=
    funext fun w => GalerkinHelicity.vort_eq_crossCLM k _
  rw [e]
  exact ((GalerkinHelicity.crossCLM k).continuous.comp (continuous_extZ k)).const_smul Complex.I

/-- **Kraichnan's absolute equilibria are invariant**: for all `α, β`, the measure
`e^{−αE − βH} dμ` is preserved by the inviscid Galerkin flow (Liouville's theorem with the
conservation of energy and helicity). With `β = 0` these are the Gibbs measures of Lee (1952). -/
theorem measurePreserving_absEquilibrium (hS : NegStable S) (h0 : (0 : Wave) ∉ S)
    (μ : Measure (V S)) [μ.IsAddHaarMeasure] (α β t : ℝ) :
    MeasurePreserving (flowMap hS 0 t)
      (μ.withDensity fun w => ENNReal.ofReal (Real.exp (-(α * En S w + β * Hel S w))))
      (μ.withDensity fun w => ENNReal.ofReal (Real.exp (-(α * En S w + β * Hel S w)))) := by
  have hc : Continuous fun w : V S => -(α * En S w + β * Hel S w) := by
    have h1 : Continuous fun w : V S => En S w :=
      (contDiff_En (S := S)).continuous.comp continuous_subtypeVal
    have h2 : Continuous fun w : V S => Hel S w :=
      (continuous_Hel (S := S)).comp continuous_subtypeVal
    exact ((h1.const_mul α).add (h2.const_mul β)).neg
  refine measurePreserving_withDensity (measurePreserving_flowMap hS h0 μ t)
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hc).measurable) fun w => ?_
  simp only [En_flowMap_inviscid, Hel_flowMap_inviscid]

/-! ### On the lattice ball -/

/-- **Liouville's theorem on the lattice ball** `S_N = {0 < |k|² ≤ N}`. -/
theorem measurePreserving_flowMap_ball (N : ℕ) (μ : Measure (V (LatticeGalerkin.ball N)))
    [μ.IsAddHaarMeasure] (t : ℝ) :
    MeasurePreserving (flowMap (negStable_ball N) 0 t) μ μ :=
  measurePreserving_flowMap (negStable_ball N) (LatticeGalerkin.zero_notMem_ball N) μ t

end TauTrack.S73.GalerkinLiouville
