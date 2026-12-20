/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.System
public import TauTrack.Corners.InertTwists.OddImage
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients

/-!
# Relative traces of points in an abelian tower

Use the actual restriction kernels, including at split conductor primes.
The section in the tower calculation is only a choice of coset representatives.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

private theorem sum_kernel {A B C X : Type} [Group A] [Group B] [Group C] [AddCommMonoid X]
    (f : A →* B) (g : B →* C) (h : A →* C) (comp : ∀ x, g (f x) = h x)
    [Fintype f.ker] [Fintype g.ker] [Fintype h.ker]
    (s : B → A) (hs : ∀ b, f (s b) = b) (F : A → X) :
    (∑ b : g.ker, ∑ a : f.ker, F (s b.val * a.val)) = ∑ a : h.ker, F a.val := by
  let e : g.ker × f.ker ≃ h.ker :=
    { toFun := fun z => ⟨s z.1.val * z.2.val, by
        rw [MonoidHom.mem_ker, ← comp, map_mul, hs, MonoidHom.mem_ker.mp z.2.property,
          mul_one, MonoidHom.mem_ker.mp z.1.property]⟩
      invFun := fun a => (⟨f a.val, by rw [MonoidHom.mem_ker, comp]; exact a.property⟩,
        ⟨(s (f a.val))⁻¹ * a.val, by rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]⟩)
      left_inv := fun z => by
        apply Prod.ext <;> apply Subtype.ext <;>
          simp [hs, MonoidHom.mem_ker.mp z.2.property]
      right_inv := fun a => Subtype.ext (mul_inv_cancel_left _ _) }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable {K : Type} [Field K] (V : WeierstrassCurve K)
  {L M T : IntermediateField K (SeparableClosure K)}
  [FiniteDimensional K L] [IsAbelianGalois K L]
  [FiniteDimensional K M] [IsAbelianGalois K M]
  [FiniteDimensional K T] [IsAbelianGalois K T]

scoped instance projKerFinite (h : L ≤ M) : Fintype (abelianGalProj h).ker :=
  letI : Finite (AbelianGal K M) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  Fintype.ofFinite _

def orbitSum (h : L ≤ M) (P : (V⁄M).toAffine.Point) :=
  ∑ g : (abelianGalProj h).ker, g.val • P

theorem trace_exists (h : L ≤ M) (P : (V⁄M).toAffine.Point) :
    ∃ Q, (abelianGaloisLevel V L).incl Q = (abelianGaloisLevel V M).incl (orbitSum V h P) := by
  apply (abelianGaloisLevel V L).exists_incl_eq
  intro g hg
  let γ : (abelianGalProj h).ker := ⟨(abelianGaloisLevel V M).res g, by
    rw [MonoidHom.mem_ker, abelianGalProj_res, (abelianGaloisLevel V L).res_eq_one g hg]⟩
  rw [← (abelianGaloisLevel V M).incl_smul, orbitSum, Finset.smul_sum]
  congr 1
  simp_rw [smul_smul]
  exact Fintype.sum_bijective (γ * ·) (Group.mulLeft_bijective γ) _ _ (fun _ => rfl)

/-- Sum over the relative Galois group, descended to the lower field. -/
def relTrace (h : L ≤ M) : (V⁄M).toAffine.Point →+ (V⁄L).toAffine.Point where
  toFun P := (trace_exists V h P).choose
  map_zero' := by
    apply (abelianGaloisLevel V L).incl_injective
    rw [(trace_exists V h _).choose_spec]
    simp [orbitSum]
  map_add' P Q := by
    apply (abelianGaloisLevel V L).incl_injective
    rw [map_add, (trace_exists V h _).choose_spec, (trace_exists V h P).choose_spec,
      (trace_exists V h Q).choose_spec]
    simp [orbitSum, smul_add, Finset.sum_add_distrib]

theorem incl_relTrace (h : L ≤ M) (P : (V⁄M).toAffine.Point) :
    (abelianGaloisLevel V L).incl (relTrace V h P) =
    (abelianGaloisLevel V M).incl (orbitSum V h P) := (trace_exists V h P).choose_spec

theorem incl_smul_relTrace (h : L ≤ M) (P : (V⁄M).toAffine.Point) (σ : AbelianGal K M) :
    (abelianGaloisLevel V L).incl (abelianGalProj h σ • relTrace V h P) =
    (abelianGaloisLevel V M).incl (σ • orbitSum V h P) := by
  obtain ⟨g, rfl⟩ := (abelianGaloisLevel V M).res_surjective σ
  rw [abelianGalProj_res, GaloisLevel.incl_smul, incl_relTrace, GaloisLevel.incl_smul]

theorem relTrace_trans (a : L ≤ M) (b : M ≤ T) (P : (V⁄T).toAffine.Point) :
    relTrace V a (relTrace V b P) = relTrace V (a.trans b) P := by
  choose s hs using abelianGalProj_surjective b
  apply (abelianGaloisLevel V L).incl_injective
  rw [incl_relTrace, incl_relTrace, orbitSum, orbitSum, ← sum_kernel _ _ _
    (abelianGalProj_comp a b) s hs (fun g => g • P), map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have he := incl_smul_relTrace V b P (s σ.val)
  rw [hs, orbitSum, Finset.smul_sum] at he
  simp_rw [mul_smul]
  exact he

end TauTrack.Corners.InertTwists
