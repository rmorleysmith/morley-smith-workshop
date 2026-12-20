module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Descent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LocallyContinuous
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Topology.Algebra.ContinuousMonoidHom
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauTrack.S73.PrincipalPolarisation

/-!
# The descent class of a point invariant modulo `p`

Let `G` be a topological group acting on an abelian group `M`, let `N` be an open normal subgroup
of `G`, and let `p` be a natural number. Write `M^N` for the points fixed by `N`. Suppose that
`M^N` has no `p`-torsion, and that `P ∈ M^N` is invariant modulo `p M^N` under `G`: for every
`g ∈ G` there is `Q_g ∈ M^N` with `p Q_g = g P - P` (`DescentDatum`).

* **The cocycle of `Q`** (`DescentDatum.Q_mul`, `DescentDatum.Q_mem_Z1`). `Q_g` is unique, and
  `g ↦ Q_g` is a continuous `1`-cocycle on `G` with values in `M`: by uniqueness,
  `Q_{gh} = g Q_h + Q_g`, and `Q` vanishes on `N`, so it is locally constant.
* **The descent cochain** (`DescentDatum.cochain_mem_Z1`). For `R ∈ M` with `p R = P`, the cochain
  `g ↦ g R - R - Q_g` is a continuous `1`-cocycle killed by `p`.

For an elliptic curve `W` over a field `K`, `G = G_K` and `M = E(Kˢ)` (Tau Ceti's `PointCoeff`),
this gives:

* **The descent class** (`descentClass`). The class `κ(P) ∈ H¹(K, E[p])` of
  `g ↦ g R - R - Q_g`. It does not depend on `R` (`descentClass_eq_descentClass`).
* **Its image in `H¹(K, E)`** (`toPointH1_descentClass`) is minus the class of `Q`. The class of
  `Q` is inflated from `Gal(K[n]/K)` with values in `E(K[n])`, where `K[n]` is the fixed field
  of `N`; the local conditions of `κ(P)` are read from it.
* **Its restriction to `N`** (`coe_descentCocycle_of_mem`) is the Kummer cocycle `n ↦ n R - R`
  of `P` over `K[n]`.
* **Over `K` itself** (`descentClass_eq_kummerMap`). If `P` comes from `E(K)`, then `Q = 0` and
  `κ(P)` is Tau Ceti's Kummer class of `P`.

In Kolyvagin's argument, `N = G_{K[n]}` for a ring class field `K[n]`, `P = P_n` is the derivative
of a Heegner point (`TauTrack.Kolyvagin.smul_sum_sub_sum_mem` gives the invariance modulo `p`),
and `κ_n = κ(P_n)` (step B4 of the sheet `CS-KOLYVAGIN-K1`).

Classical: Kolyvagin (1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991), §4;
Rubin, *Euler Systems* (2000), §4.4.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open TauCeti TauCeti.ContCohomology

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [AddCommGroup M]
  [DistribMulAction G M]

/-- **Descent data** for a point `P` of `M` relative to a subgroup `N` of `G`, modulo `p`:
`N` is open and normal, `P` is fixed by `N`, the fixed points `M^N` have no `p`-torsion, and for
every `g ∈ G` the point `Q g ∈ M^N` satisfies `p • Q g = g • P - P`. -/
structure DescentDatum (N : Subgroup G) (p : ℕ) (P : M) where
  /-- `N` is normal in `G`. -/
  normal : N.Normal
  /-- `N` is open in `G`. -/
  isOpen : IsOpen (N : Set G)
  /-- `P` is fixed by `N`. -/
  smul_P : ∀ n ∈ N, n • P = P
  /-- The fixed points of `N` have no `p`-torsion. -/
  eq_zero_of_nsmul : ∀ T : M, (∀ n ∈ N, n • T = T) → p • T = 0 → T = 0
  /-- The quotient `(g P - P) / p` in `M^N`. -/
  Q : G → M
  smul_Q : ∀ g, ∀ n ∈ N, n • Q g = Q g
  nsmul_Q : ∀ g, p • Q g = g • P - P

namespace DescentDatum

variable {N : Subgroup G} {p : ℕ} {P : M}

/-- **Descent data from invariance modulo `p`.** If `g • P - P ∈ p M^N` for every `g`, the
quotients can be chosen. -/
noncomputable def ofForall (normal : N.Normal) (isOpen : IsOpen (N : Set G))
    (smul_P : ∀ n ∈ N, n • P = P)
    (eq_zero_of_nsmul : ∀ T : M, (∀ n ∈ N, n • T = T) → p • T = 0 → T = 0)
    (h : ∀ g : G, ∃ Q : M, (∀ n ∈ N, n • Q = Q) ∧ p • Q = g • P - P) : DescentDatum N p P where
  normal := normal
  isOpen := isOpen
  smul_P := smul_P
  eq_zero_of_nsmul := eq_zero_of_nsmul
  Q g := (h g).choose
  smul_Q g := (h g).choose_spec.1
  nsmul_Q g := (h g).choose_spec.2

variable (D : DescentDatum N p P)

include D in
/-- **Uniqueness of `p`-th parts in `M^N`.** -/
theorem eq_of_nsmul_eq {T T' : M} (hT : ∀ n ∈ N, n • T = T) (hT' : ∀ n ∈ N, n • T' = T')
    (h : p • T = p • T') : T = T' := by
  refine sub_eq_zero.1 (D.eq_zero_of_nsmul _ (fun n hn => ?_) ?_)
  · rw [smul_sub, hT n hn, hT' n hn]
  · rw [nsmul_sub, h, sub_self]

omit [TopologicalSpace G] in
/-- `g` maps `M^N` to itself, `N` being normal. -/
theorem _root_.TauTrack.Kolyvagin.smul_smul_eq_of_normal (hN : N.Normal) {T : M}
    (hT : ∀ n ∈ N, n • T = T) (g : G) : ∀ n ∈ N, n • g • T = g • T := by
  intro n hn
  have hc : g⁻¹ * n * g ∈ N := by
    simpa only [inv_inv] using hN.conj_mem n hn g⁻¹
  calc n • g • T = (g * (g⁻¹ * n * g)) • T := by rw [smul_smul]; group
    _ = g • T := by rw [mul_smul, hT _ hc]

include D in
/-- `g` maps `M^N` to itself, `N` being normal. -/
theorem smul_smul_eq {T : M} (hT : ∀ n ∈ N, n • T = T) (g : G) : ∀ n ∈ N, n • g • T = g • T :=
  smul_smul_eq_of_normal D.normal hT g

/-- **`Q` is a `1`-cocycle**: `Q (g h) = g • Q h + Q g`. -/
theorem Q_mul (g h : G) : D.Q (g * h) = g • D.Q h + D.Q g := by
  refine D.eq_of_nsmul_eq (D.smul_Q _) (fun n hn => ?_) ?_
  · rw [smul_add, D.smul_smul_eq (D.smul_Q h) g n hn, D.smul_Q g n hn]
  · rw [nsmul_add, smul_comm p g, D.nsmul_Q, D.nsmul_Q, D.nsmul_Q, smul_sub, mul_smul]
    abel

/-- **`Q` vanishes on `N`**, since `N` fixes `P`. -/
theorem Q_eq_zero_of_mem {n : G} (hn : n ∈ N) : D.Q n = 0 :=
  D.eq_of_nsmul_eq (D.smul_Q n) (fun _ _ => smul_zero _)
    (by rw [D.nsmul_Q, D.smul_P n hn, sub_self, nsmul_zero])

/-- **`Q` is constant on the cosets of `N`.** -/
theorem Q_mul_of_mem (g : G) {n : G} (hn : n ∈ N) : D.Q (g * n) = D.Q g := by
  rw [D.Q_mul, D.Q_eq_zero_of_mem hn, smul_zero, zero_add]

/-- **`Q` vanishes when `P` is fixed by `G`.** -/
theorem Q_eq_zero_of_forall_smul (hP : ∀ g : G, g • P = P) (g : G) : D.Q g = 0 :=
  D.eq_of_nsmul_eq (D.smul_Q g) (fun _ _ => smul_zero _)
    (by rw [D.nsmul_Q, hP g, sub_self, nsmul_zero])

/-- **Any two descent data of `P` have the same `Q`.** -/
theorem Q_eq (D' : DescentDatum N p P) : D.Q = D'.Q :=
  funext fun g => D.eq_of_nsmul_eq (D.smul_Q g) (D'.smul_Q g) (by rw [D.nsmul_Q, D'.nsmul_Q])

/-- **Descent data of a sum.** -/
def add {P' : M} (D' : DescentDatum N p P') : DescentDatum N p (P + P') where
  normal := D.normal
  isOpen := D.isOpen
  smul_P n hn := by rw [smul_add, D.smul_P n hn, D'.smul_P n hn]
  eq_zero_of_nsmul := D.eq_zero_of_nsmul
  Q g := D.Q g + D'.Q g
  smul_Q g n hn := by rw [smul_add, D.smul_Q g n hn, D'.smul_Q g n hn]
  nsmul_Q g := by
    rw [nsmul_add, D.nsmul_Q, D'.nsmul_Q, smul_add]
    abel

/-- **Descent data of an integer multiple.** -/
def zsmul (z : ℤ) : DescentDatum N p (z • P) where
  normal := D.normal
  isOpen := D.isOpen
  smul_P n hn := by rw [smul_comm, D.smul_P n hn]
  eq_zero_of_nsmul := D.eq_zero_of_nsmul
  Q g := z • D.Q g
  smul_Q g n hn := by rw [smul_comm, D.smul_Q g n hn]
  nsmul_Q g := by rw [smul_comm, D.nsmul_Q, smul_sub, smul_comm]

omit [TopologicalSpace G] in
/-- **Descent data of `p T` for `T ∈ M^N`**, with `Q g = g T - T`. -/
def ofNsmul (normal : N.Normal) (isOpen : IsOpen (N : Set G))
    (eq_zero_of_nsmul : ∀ T : M, (∀ n ∈ N, n • T = T) → p • T = 0 → T = 0) {T : M}
    (hT : ∀ n ∈ N, n • T = T) : DescentDatum N p (p • T) where
  normal := normal
  isOpen := isOpen
  smul_P n hn := by rw [smul_comm, hT n hn]
  eq_zero_of_nsmul := eq_zero_of_nsmul
  Q g := g • T - T
  smul_Q g n hn := by rw [smul_sub, smul_smul_eq_of_normal normal hT g n hn, hT n hn]
  nsmul_Q g := by rw [nsmul_sub, smul_comm]

/-- **The descent cochain is killed by `p`.** -/
theorem nsmul_cochain {R : M} (hR : p • R = P) (g : G) : p • (g • R - R - D.Q g) = 0 := by
  rw [nsmul_sub, nsmul_sub, smul_comm p g, hR, D.nsmul_Q, sub_self]

variable [TopologicalSpace M] [IsTopologicalAddGroup M]

/-- **`Q` is a continuous `1`-cocycle**: it vanishes on the open subgroup `N`, so it is
continuous at `1`. -/
theorem Q_mem_Z1 [SeparatelyContinuousMul G] [ContinuousConstSMul G M] : D.Q ∈ Z1 G M := by
  refine mem_Z1_iff_continuousAt_one.2 ⟨?_, D.Q_mul⟩
  have hev : (fun _ : G => (0 : M)) =ᶠ[nhds 1] D.Q :=
    Filter.mem_of_superset (D.isOpen.mem_nhds N.one_mem) fun n hn =>
      (D.Q_eq_zero_of_mem hn).symm
  exact continuousAt_const.congr hev

/-- **The descent cochain** `g ↦ g • R - R - Q g` is a continuous `1`-cocycle. -/
theorem cochain_mem_Z1 [SeparatelyContinuousMul G] [ContinuousSMul G M] (R : M) :
    (fun g : G => g • R - R - D.Q g) ∈ Z1 G M :=
  sub_mem (B1_le_Z1 G M (d0_mem_B1 R)) D.Q_mem_Z1

end DescentDatum

end Generic

section Curve

variable {K : Type*} [Field K] {W : WeierstrassCurve K} {p : ℕ}
  {N : Subgroup (AbsoluteGaloisGroup K)} {P : W.PointCoeff}

namespace DescentDatum

variable (D : DescentDatum N p P) {R : W.PointCoeff} (hR : p • R = P)

/-- **The descent cocycle** `g ↦ g R - R - Q_g`, with values in `E[p]`. -/
noncomputable def descentCocycle : AbsoluteGaloisGroup K → W.TorsionCoeff p := fun g =>
  ⟨g • R - R - D.Q g, AddSubgroup.torsionBy.nsmul_iff.2 (D.nsmul_cochain hR g)⟩

@[simp]
theorem coe_descentCocycle (g : AbsoluteGaloisGroup K) :
    (D.descentCocycle hR g : W.PointCoeff) = g • R - R - D.Q g :=
  rfl

/-- **On `N` the descent cocycle is the Kummer cocycle** `n ↦ n R - R` of `P`. -/
theorem coe_descentCocycle_of_mem {n : AbsoluteGaloisGroup K} (hn : n ∈ N) :
    (D.descentCocycle hR n : W.PointCoeff) = n • R - R := by
  rw [coe_descentCocycle, D.Q_eq_zero_of_mem hn, sub_zero]

theorem descentCocycle_mem_Z1 :
    D.descentCocycle hR ∈ Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p) :=
  mem_Z1_of_injective_comp_mem_Z1 (φ := (AddSubgroup.torsionBy W.PointCoeff p).subtype)
    Subtype.val_injective (fun _ _ => rfl) (fun _ => rfl) (D.cochain_mem_Z1 R)

/-- **The descent class** `κ(P) ∈ H¹(K, E[p])`. -/
noncomputable def descentClass : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p) :=
  H1pi _ _ ⟨D.descentCocycle hR, D.descentCocycle_mem_Z1 hR⟩

/-- **The descent class does not depend on the choice of `R`.** -/
theorem descentClass_eq_descentClass {R' : W.PointCoeff} (hR' : p • R' = P) :
    D.descentClass hR = D.descentClass hR' := by
  have hT : p • (R - R') = 0 := by rw [nsmul_sub, hR, hR', sub_self]
  refine H1pi_eq_iff.2 ⟨⟨R - R', AddSubgroup.torsionBy.nsmul_iff.2 hT⟩, funext fun g => ?_⟩
  refine Subtype.ext ?_
  change g • (R - R') - (R - R') = (g • R - R - D.Q g) - (g • R' - R' - D.Q g)
  rw [smul_sub]
  abel

/-- **The descent class depends only on `P`**, not on the descent data. -/
theorem descentClass_congr (D' : DescentDatum N p P) {R' : W.PointCoeff} (hR' : p • R' = P) :
    D.descentClass hR = D'.descentClass hR' := by
  rw [D.descentClass_eq_descentClass hR hR', descentClass, descentClass]
  congr 2
  funext g
  refine Subtype.ext ?_
  rw [coe_descentCocycle, coe_descentCocycle, D.Q_eq D']

/-- **The descent class is additive.** -/
theorem descentClass_add {P' : W.PointCoeff} (D' : DescentDatum N p P') {R' : W.PointCoeff}
    (hR' : p • R' = P') :
    (D.add D').descentClass (by rw [nsmul_add, hR, hR'] : p • (R + R') = P + P') =
      D.descentClass hR + D'.descentClass hR' := by
  rw [descentClass, descentClass, descentClass, ← map_add]
  congr 1
  refine Subtype.ext (funext fun g => Subtype.ext ?_)
  change g • (R + R') - (R + R') - (D.Q g + D'.Q g) =
    (g • R - R - D.Q g) + (g • R' - R' - D'.Q g)
  rw [smul_add]
  abel

/-- **The descent class is `ℤ`-linear.** -/
theorem descentClass_zsmul (z : ℤ) :
    (D.zsmul z).descentClass (by rw [smul_comm, hR] : p • (z • R) = z • P) =
      z • D.descentClass hR := by
  rw [descentClass, descentClass, ← map_zsmul]
  congr 1
  refine Subtype.ext (funext fun g => Subtype.ext ?_)
  change g • (z • R) - z • R - z • D.Q g = z • (g • R - R - D.Q g)
  rw [smul_sub, smul_sub, smul_comm]

omit D in
/-- **`p T` has trivial descent class for `T ∈ M^N`.** -/
theorem descentClass_ofNsmul (normal : N.Normal)
    (isOpen : IsOpen (N : Set (AbsoluteGaloisGroup K)))
    (eq_zero_of_nsmul : ∀ T : W.PointCoeff, (∀ n ∈ N, n • T = T) → p • T = 0 → T = 0)
    {T : W.PointCoeff} (hT : ∀ n ∈ N, n • T = T) :
    (ofNsmul normal isOpen eq_zero_of_nsmul hT).descentClass (rfl : p • T = p • T) = 0 := by
  rw [descentClass, ← map_zero (H1pi _ _)]
  congr 1
  refine Subtype.ext (funext fun g => Subtype.ext ?_)
  change g • T - T - (g • T - T) = 0
  rw [sub_self]

/-- **Congruences modulo `p M^N` give relations between descent classes**: if
`P' = z P + p T` with `T ∈ M^N`, then `κ(P') = z κ(P)`. -/
theorem descentClass_eq_zsmul {P' : W.PointCoeff} (D' : DescentDatum N p P')
    {R' : W.PointCoeff} (hR' : p • R' = P') (z : ℤ) {T : W.PointCoeff}
    (hT : ∀ n ∈ N, n • T = T) (hP' : P' = z • P + p • T) :
    D'.descentClass hR' = z • D.descentClass hR := by
  subst hP'
  let D₀ := (D.zsmul z).add (ofNsmul D.normal D.isOpen D.eq_zero_of_nsmul hT)
  have hR₀ : p • (z • R + T) = z • P + p • T := by rw [nsmul_add, smul_comm, hR]
  have hzR : p • (z • R) = z • P := by rw [smul_comm, hR]
  rw [D'.descentClass_congr hR' D₀ hR₀, (D.zsmul z).descentClass_add hzR
      (ofNsmul D.normal D.isOpen D.eq_zero_of_nsmul hT) rfl,
    D.descentClass_zsmul hR z, descentClass_ofNsmul, add_zero]

/-- The class of the cocycle `Q` in `H¹(K, E)`. -/
noncomputable def classQ : H1 (AbsoluteGaloisGroup K) W.PointCoeff :=
  H1pi _ _ ⟨D.Q, D.Q_mem_Z1⟩

/-- **The image of `κ(P)` in `H¹(K, E)` is minus the class of `Q`.** -/
theorem explicitCoeff1_descentClass :
    explicitCoeff1 _ _ (W.torsionCoeffIncl p) continuous_of_discreteTopology
        (D.descentClass hR) = -D.classQ := by
  simp only [descentClass, H1pi, QuotientAddGroup.mk'_apply]
  rw [explicitCoeff1_mk, classQ, ← map_neg]
  refine H1pi_eq_iff.2 ⟨R, funext fun g => ?_⟩
  change g • R - R = (g • R - R - D.Q g) - -D.Q g
  abel

section Kappa

variable [W.IsElliptic] (hm : IsUnit (p : K))

include hm in
/-- `E(Kˢ)` is divisible by `p` when `p` is invertible in `K` (Tau Ceti's Kummer sequence). -/
theorem _root_.TauTrack.Kolyvagin.exists_nsmul_eq_of_isUnit (P : W.PointCoeff) :
    ∃ R : W.PointCoeff, p • R = P :=
  (W.kummerShortExact p hm).proj_surjective P

/-- **The descent class** `κ(P)`, for a chosen `R` with `p R = P`. -/
noncomputable def kappa : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p) :=
  D.descentClass (exists_nsmul_eq_of_isUnit hm P).choose_spec

theorem kappa_eq_descentClass {R : W.PointCoeff} (hR : p • R = P) :
    D.kappa hm = D.descentClass hR :=
  D.descentClass_eq_descentClass _ hR

end Kappa

section Kummer

variable [DecidableEq K] [W.IsElliptic] (hm : IsUnit (p : K))

/-- **Over `K` the descent class is the Kummer class.** If `P` is the image of a point `P₀` of
`E(K)`, then `κ(P)` is Tau Ceti's `kummerMap` of `P₀`. -/
theorem descentClass_eq_kummerMap {P₀ : W.toAffine.Point} (hP₀ : P = W.basePointCoeff P₀)
    (hR₀ : p • R = W.basePointCoeff P₀) :
    D.descentClass hR = W.kummerMap p hm P₀ := by
  rw [WeierstrassCurve.kummerMap_eq_H1pi hm hR₀, descentClass]
  congr 2
  funext g
  refine Subtype.ext ?_
  have hQ := D.Q_eq_zero_of_forall_smul fun g => by
    rw [hP₀, WeierstrassCurve.smul_basePointCoeff]
  rw [coe_descentCocycle, WeierstrassCurve.coe_kummerCocycle, hQ, sub_zero]

include hm in
/-- **A point of `E(K)` has nonzero descent class exactly when it is not divisible by `p` in
`E(K)`.** -/
theorem descentClass_ne_zero_iff {P₀ : W.toAffine.Point} (hP₀ : P = W.basePointCoeff P₀)
    (hR₀ : p • R = W.basePointCoeff P₀) :
    D.descentClass hR ≠ 0 ↔ ∀ Q : W.toAffine.Point, p • Q ≠ P₀ := by
  rw [D.descentClass_eq_kummerMap hR hm hP₀ hR₀, Ne, WeierstrassCurve.kummerMap_eq_zero_iff hm,
    not_exists]

end Kummer

end DescentDatum

end Curve

end TauTrack.Kolyvagin
