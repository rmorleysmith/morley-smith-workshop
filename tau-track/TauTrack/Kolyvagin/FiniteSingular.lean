module

public import TauTrack.Kolyvagin.HeegnerLocal
public import TauTrack.Kolyvagin.UnramifiedEvaluation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.LocalField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Inertia
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel.ValuativeExtension
public import Mathlib.FieldTheory.Normal.Closure

/-!
# The finite-singular relation: group, finite-field, and local core (B7)

This file supplies the three non-modular components of Kolyvagin's finite-singular relation (step
B7 of `docs/CS-KOLYVAGIN-K1.md`):

1. **Finite abelian groups** (`range_nsmul_eq_ker_nsmul_of_card_eq_mul`,
   `exists_nsmul_eq_of_involution`). If a finite abelian group `H` has order `p * c` and `#H[p] ≤ p`
   (cyclic `p`-Sylow part), then `c • h = 0 ↔ h ∈ p H`: the `p`-Sylow torsion satisfies
   `#H[p^j d] ≤ p^j d` by induction on `j`, forcing `#H[c] ≤ c ≤ #pH` with `pH ≤ H[c]`. For an
   involution `F` on a finite abelian group `G` and an odd prime `p` with `#G^± = p (m' ∓ a')` and
   `#G^±[p] ≤ p`, `m' • F x - a' • x = 0` therefore forces `x ∈ p G`.
2. **Elliptic curves over quadratic finite fields** (`natCard_ker_frob_sub_id`,
   `natCard_ker_frob_add_id`, `exists_nsmul_eq_of_frob_combo`). For an elliptic curve `C/F` over a
   finite field of order `q` and a quadratic extension `F₂/F`, the `q`-power Frobenius `Fr` on
   `C(F₂)` is an involution whose `±1`-eigenspaces have orders `q + 1 ∓ a_q` (by Tau Ceti's
   `ncard_fixedPoints_zsmul_ofIsogeny_baseChangeFrobenius` at `r = ±1`). When `Fr` acts on
   `C(F₂)[p]` neither as `+1` nor as `−1`, both eigenspaces have `p`-rank `≤ 1`, so
   `((q + 1)/p) • Fr P − (a_q/p) • P = 0` forces `P ∈ p C(F₂)`.
3. **Local lift and inertia reduction** (`kummerMap_eq_zero_of_reductionHom_mem_nsmul`,
   `DescentDatum.reductionHom_Q_eq_zero_of_mem_unramified`). At good reduction away from `p`,
   `red(P) ∈ p Ẽ(𝓀[L])` lifts to `P ∈ p E(L)` (so `kummerMap P = 0`), by `reductionHom_surjective`
   and `nsmul_ker_nonsingularReductionHom_bijective_of_localField`. Conversely, if a descent class
   `κ(P)` is unramified at `L`, its cocycle vanishes on inertia `I_L`, so for every `g ∈ I_L` the
   point `Q(g) = g R - R` reduces to `0` over any finite extension `F/L` where it is defined.

Classical: Gross, *Kolyvagin's work on modular elliptic curves* (1991), Propositions 3.7 and 6.2;
Kolyvagin, *Euler systems* (1990).
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.Isogeny ValuativeRel IsLocalRing

section FiniteAbelian

variable {H : Type*} [AddCommGroup H] [Finite H]

/-- In a finite abelian group of order `p^(k+1) * d` with `p ∤ d`, the `d`-torsion has order
at most `d`. -/
theorem natCard_ker_nsmul_le_of_coprime {p : ℕ} [Fact p.Prime] {k d : ℕ}
    (hcard : Nat.card H = p ^ (k + 1) * d) (hpd : ¬ p ∣ d) :
    Nat.card (nsmulAddMonoidHom (α := H) d).ker ≤ d := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcard; omega
  have hdvd : Nat.card (nsmulAddMonoidHom (α := H) d).ker ∣ p ^ (k + 1) * d := by
    rw [← hcard]
    exact ⟨(nsmulAddMonoidHom (α := H) d).ker.index, by rw [mul_comm, AddSubgroup.index_mul_card]⟩
  have hnot : ¬ p ∣ Nat.card (nsmulAddMonoidHom (α := H) d).ker := by
    intro hdiv
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdiv
    have hpx : p • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
    have hdx : d • x = 0 := Subtype.ext x.2
    have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
    have hx0 : x = 0 := by
      have h1 : addOrderOf x ∣ Nat.gcd p d :=
        Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hpx) (addOrderOf_dvd_of_nsmul_eq_zero hdx)
      rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h1
      exact h1
    rw [hx0, addOrderOf_zero] at hx
    exact hp.ne_one hx.symm
  have hcop : (Nat.card (nsmulAddMonoidHom (α := H) d).ker).Coprime (p ^ (k + 1)) :=
    (hp.coprime_iff_not_dvd.mpr hnot).symm.pow_right _
  exact Nat.le_of_dvd hdpos (hcop.dvd_of_dvd_mul_left hdvd)

/-- If `#H[p] ≤ p` and `#H[d] ≤ d`, then `#H[p^j * d] ≤ p^j * d` for all `j`. -/
theorem natCard_ker_nsmul_pow_mul_le {p d : ℕ}
    (htors : Nat.card (nsmulAddMonoidHom (α := H) p).ker ≤ p)
    (hd : Nat.card (nsmulAddMonoidHom (α := H) d).ker ≤ d) (j : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := H) (p ^ j * d)).ker ≤ p ^ j * d := by
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    let f : (nsmulAddMonoidHom (α := H) (p ^ (j + 1) * d)).ker →+
        (nsmulAddMonoidHom (α := H) (p ^ j * d)).ker :=
      { toFun := fun x => ⟨p • x.1, by
          change (p ^ j * d) • (p • x.1) = 0
          rw [← mul_smul, show p ^ j * d * p = p ^ (j + 1) * d by ring]
          exact x.2⟩
        map_zero' := Subtype.ext (nsmul_zero p)
        map_add' := fun x y => Subtype.ext (smul_add p x.1 y.1) }
    have hker : Nat.card f.ker ≤ p := by
      let g : f.ker → (nsmulAddMonoidHom (α := H) p).ker :=
        fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      have hinj : Function.Injective g := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : (nsmulAddMonoidHom (α := H) p).ker => z.1) h))
      exact (Nat.card_le_card_of_injective g hinj).trans htors
    have hrange : Nat.card f.range ≤ p ^ j * d :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ih
    have hmul : Nat.card (nsmulAddMonoidHom (α := H) (p ^ (j + 1) * d)).ker =
        Nat.card f.range * Nat.card f.ker := by
      rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker]
    calc Nat.card (nsmulAddMonoidHom (α := H) (p ^ (j + 1) * d)).ker
        = Nat.card f.range * Nat.card f.ker := hmul
      _ ≤ (p ^ j * d) * p := Nat.mul_le_mul hrange hker
      _ = p ^ (j + 1) * d := by ring

/-- **Cyclic `p`-Sylow divisibility criterion**: if `#H = p * c` and `#H[p] ≤ p`, then
`p H = H[c]`, i.e., `c • h = 0 ↔ ∃ y, p • y = h`. -/
theorem range_nsmul_eq_ker_nsmul_of_card_eq_mul {p : ℕ} [Fact p.Prime] {c : ℕ}
    (hcard : Nat.card H = p * c) (htors : Nat.card (nsmulAddMonoidHom (α := H) p).ker ≤ p) :
    (nsmulAddMonoidHom (α := H) p).range = (nsmulAddMonoidHom (α := H) c).ker := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hcard; omega
  set k := c.factorization p
  set d := ordCompl[p] c
  have hcd : p ^ k * d = c := Nat.ordProj_mul_ordCompl_eq_self c p
  have hpd : ¬ p ∣ d := Nat.not_dvd_ordCompl hp hc0
  have hcard' : Nat.card H = p ^ (k + 1) * d := by rw [hcard, ← hcd]; ring
  have hker_le : Nat.card (nsmulAddMonoidHom (α := H) c).ker ≤ c := by
    rw [← hcd]
    exact natCard_ker_nsmul_pow_mul_le htors (natCard_ker_nsmul_le_of_coprime hcard' hpd) k
  have hle : (nsmulAddMonoidHom (α := H) p).range ≤ (nsmulAddMonoidHom (α := H) c).ker := by
    rintro _ ⟨y, rfl⟩
    change c • (p • y) = 0
    rw [← mul_smul, mul_comm, ← hcard]
    exact card_nsmul_eq_zero'
  have hmul : Nat.card (nsmulAddMonoidHom (α := H) p).range *
      Nat.card (nsmulAddMonoidHom (α := H) p).ker = p * c := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange
        (nsmulAddMonoidHom (α := H) p)).toEquiv,
      ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, hcard]
  have hrange_ge : c ≤ Nat.card (nsmulAddMonoidHom (α := H) p).range := by
    have hker_pos : 0 < Nat.card (nsmulAddMonoidHom (α := H) p).ker := Nat.card_pos
    nlinarith
  exact AddSubgroup.eq_of_le_of_card_ge hle (hker_le.trans hrange_ge)

/-- **Involution criterion (finite-group core of B7)**: on a finite abelian group `G` with an
involution `F` and an odd prime `p`, if `#G^± = p (m' ∓ a')` and `#G^±[p] ≤ p`, then
`m' • F x - a' • x = 0` implies `x ∈ p G`. -/
theorem exists_nsmul_eq_of_involution {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (F : G →+ G) (hF2 : ∀ x, F (F x) = x)
    {m' a' : ℤ}
    (hplus : (Nat.card (F - AddMonoidHom.id G).ker : ℤ) = (p : ℤ) * (m' - a'))
    (hminus : (Nat.card (F + AddMonoidHom.id G).ker : ℤ) = (p : ℤ) * (m' + a'))
    (htplus : Nat.card (nsmulAddMonoidHom (α := (F - AddMonoidHom.id G).ker) p).ker ≤ p)
    (htminus : Nat.card (nsmulAddMonoidHom (α := (F + AddMonoidHom.id G).ker) p).ker ≤ p)
    {x : G} (hx : m' • F x - a' • x = 0) : ∃ y : G, p • y = x := by
  have hp : p.Prime := Fact.out
  have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hcplus_pos : 0 ≤ m' - a' := by
    have h1 : (0 : ℤ) ≤ (Nat.card (F - AddMonoidHom.id G).ker : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hcminus_pos : 0 ≤ m' + a' := by
    have h1 : (0 : ℤ) ≤ (Nat.card (F + AddMonoidHom.id G).ker : ℤ) := Nat.cast_nonneg _
    nlinarith
  set cp := (m' - a').toNat
  set cm := (m' + a').toNat
  have hcp : (cp : ℤ) = m' - a' := Int.toNat_of_nonneg hcplus_pos
  have hcm : (cm : ℤ) = m' + a' := Int.toNat_of_nonneg hcminus_pos
  have hcardp : Nat.card (F - AddMonoidHom.id G).ker = p * cp := by
    exact_mod_cast (show (Nat.card (F - AddMonoidHom.id G).ker : ℤ) = (p : ℤ) * (cp : ℤ) by
      rw [hcp, hplus])
  have hcardm : Nat.card (F + AddMonoidHom.id G).ker = p * cm := by
    exact_mod_cast (show (Nat.card (F + AddMonoidHom.id G).ker : ℤ) = (p : ℤ) * (cm : ℤ) by
      rw [hcm, hminus])
  let xplus : (F - AddMonoidHom.id G).ker := ⟨x + F x, by
    change F (x + F x) - (x + F x) = 0
    rw [map_add, hF2]; abel⟩
  let xminus : (F + AddMonoidHom.id G).ker := ⟨x - F x, by
    change F (x - F x) + (x - F x) = 0
    rw [map_sub, hF2]; abel⟩
  have hxplus_ker : xplus ∈ (nsmulAddMonoidHom (α := (F - AddMonoidHom.id G).ker) cp).ker := by
    apply Subtype.ext
    change cp • (x + F x) = 0
    rw [← natCast_zsmul, hcp]
    have hFx := congrArg F hx
    rw [map_sub, map_zsmul, map_zsmul, hF2, map_zero] at hFx
    have hsum : (m' - a') • (x + F x) = (m' • F x - a' • x) + (m' • x - a' • F x) := by
      rw [sub_smul, smul_add, smul_add]; abel
    rw [hsum, hx, hFx, add_zero]
  have hxminus_ker : xminus ∈ (nsmulAddMonoidHom (α := (F + AddMonoidHom.id G).ker) cm).ker := by
    apply Subtype.ext
    change cm • (x - F x) = 0
    rw [← natCast_zsmul, hcm]
    have hFx := congrArg F hx
    rw [map_sub, map_zsmul, map_zsmul, hF2, map_zero] at hFx
    have hdiff : (m' + a') • (x - F x) = (m' • x - a' • F x) - (m' • F x - a' • x) := by
      rw [add_smul, smul_sub, smul_sub]; abel
    rw [hdiff, hFx, hx, sub_self]
  rw [← range_nsmul_eq_ker_nsmul_of_card_eq_mul hcardp htplus] at hxplus_ker
  rw [← range_nsmul_eq_ker_nsmul_of_card_eq_mul hcardm htminus] at hxminus_ker
  obtain ⟨yp, hyp⟩ := hxplus_ker
  obtain ⟨ym, hym⟩ := hxminus_ker
  have h2x : p • (yp.1 + ym.1) = 2 • x := by
    have hp1 : p • yp.1 = x + F x := congrArg Subtype.val hyp
    have hm1 : p • ym.1 = x - F x := congrArg Subtype.val hym
    rw [nsmul_add, hp1, hm1, two_nsmul]; abel
  have hcop2 : Nat.Coprime 2 p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_dvd_prime_iff_eq
      Nat.prime_two hp).mp h).symm)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop2
  push_cast at huv
  refine ⟨u • (yp.1 + ym.1) + v • x, ?_⟩
  calc p • (u • (yp.1 + ym.1) + v • x)
      = u • (p • (yp.1 + ym.1)) + (v * (p : ℤ)) • x := by
        rw [nsmul_add, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, mul_comm (p : ℤ) u,
          mul_comm (p : ℤ) v, ← smul_smul, natCast_zsmul]
    _ = (u * (2 : ℤ) + v * (p : ℤ)) • x := by
        rw [h2x, ← natCast_zsmul, smul_smul, add_smul]
        norm_cast
    _ = x := by rw [huv, one_smul]

end FiniteAbelian

section QuadraticFiniteField

variable {F F₂ : Type*} [Field F] [Fintype F] [Field F₂] [Fintype F₂] [Algebra F F₂]
  [DecidableEq F₂] (C : WeierstrassCurve F) [C.IsElliptic]

/-- The `q`-power Frobenius endomorphism on `C(F₂)`, where `q = #F`. -/
noncomputable def quadFrob : (C⁄F₂).toAffine.Point →+ (C⁄F₂).toAffine.Point :=
  Affine.Point.map (FiniteField.frobeniusAlgHom F F₂)

omit [C.IsElliptic] in
/-- Over a quadratic extension `F₂/F`, `Fr ∘ Fr = id` on `C(F₂)`. -/
theorem quadFrob_quadFrob (hdeg : Module.finrank F F₂ = 2) (P : (C⁄F₂).toAffine.Point) :
    quadFrob C (quadFrob C P) = P := by
  have hcard : Fintype.card F₂ = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := F₂), hdeg]
  have hf : ∀ x : F₂, FiniteField.frobeniusAlgHom F F₂ (FiniteField.frobeniusAlgHom F F₂ x) = x :=
    fun x => by
      simp only [FiniteField.frobeniusAlgHom_apply, ← pow_mul, ← sq, ← hcard]
      exact FiniteField.pow_card x
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · simp only [quadFrob, Affine.Point.map_some, hf]

omit [DecidableEq F₂] in
/-- In any field extension of a finite field `F₂`, the solutions of `z ^ #F₂ = z` are precisely the
elements of `F₂`. -/
theorem mem_range_algebraMap_of_pow_card_eq {K : Type*} [Field K] [Algebra F₂ K]
    {z : K} (hz : z ^ Fintype.card F₂ = z) : z ∈ Set.range (algebraMap F₂ K) := by
  classical
  let f : Polynomial K := Polynomial.X ^ Fintype.card F₂ - Polynomial.X
  have hf : f ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff 1) h0
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
      Polynomial.coeff_zero] at hcoeff
    have h1 : 1 ≠ Fintype.card F₂ := Fintype.one_lt_card.ne
    simp [h1] at hcoeff
  have hdeg : f.natDegree ≤ Fintype.card F₂ := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) ?_)
    exact Polynomial.natDegree_X_le.trans Fintype.one_lt_card.le
  have himg_sub : (Finset.univ.image (algebraMap F₂ K)).val ⊆ f.roots := by
    intro w hw
    rw [Finset.mem_val, Finset.mem_image] at hw
    obtain ⟨a, -, rfl⟩ := hw
    rw [Polynomial.mem_roots hf, Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
      FiniteField.pow_card, sub_self]
  have hle : Fintype.card F₂ ≤ f.roots.card := by
    have hinj : (Finset.univ.image (algebraMap F₂ K)).card = Fintype.card F₂ := by
      rw [Finset.card_image_of_injective _ (algebraMap F₂ K).injective, Finset.card_univ]
    rw [← hinj]
    exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr himg_sub)
  have hroots_le : f.roots.card ≤ Fintype.card F₂ := (Polynomial.card_roots' f).trans hdeg
  have hcard_eq : (Finset.univ.image (algebraMap F₂ K)).val.card = f.roots.card := by
    have hinj : (Finset.univ.image (algebraMap F₂ K)).card = Fintype.card F₂ := by
      rw [Finset.card_image_of_injective _ (algebraMap F₂ K).injective, Finset.card_univ]
    change (Finset.univ.image (algebraMap F₂ K)).card = f.roots.card
    omega
  have heq := Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset (Finset.nodup _)).mpr himg_sub) hcard_eq.ge
  have hzroot : z ∈ f.roots := by
    rw [Polynomial.mem_roots hf, Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hz, sub_self]
  rw [← heq, Finset.mem_val, Finset.mem_image] at hzroot
  obtain ⟨a, -, rfl⟩ := hzroot
  exact ⟨a, rfl⟩

/-- **`#C(F₂)^{Fr = ε} = q + 1 − ε a_q`** for `ε = ±1` and `[F₂ : F] = 2`. -/
theorem natCard_fixedPoints_quadFrob (hdeg : Module.finrank F F₂ = 2) {ε : ℤ} (hε : ε * ε = 1) :
    (Nat.card {P : (C⁄F₂).toAffine.Point // ε • quadFrob C P = P} : ℤ) =
      (Nat.card F : ℤ) + 1 - ε * C.frobeniusTrace := by
  classical
  let K := AlgebraicClosure F₂
  let ι : F₂ →ₐ[F] K := IsScalarTower.toAlgHom F F₂ K
  have hcard2 : Fintype.card F₂ = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := F₂), hdeg]
  have hcomm : ∀ P : (C⁄F₂).toAffine.Point,
      Affine.Point.map (FiniteField.frobeniusAlgHom F K) (Affine.Point.map ι P) =
        Affine.Point.map ι (quadFrob C P) := by
    intro P
    rw [quadFrob, Affine.Point.map_map, Affine.Point.map_map]
    congr 1
    ext x
    simp [ι]
  let S : Set (C⁄K).toAffine.Point :=
    {P | (ε • Hom.ofIsogeny (baseChangeFrobenius K C.toAffine)).pointMap P = P}
  have hmemS : ∀ P : (C⁄K).toAffine.Point,
      P ∈ S ↔ ε • Affine.Point.map (FiniteField.frobeniusAlgHom F K) P = P := fun P => by
    simp only [S, Set.mem_ofPred_eq, Hom.zsmul_pointMap,
      Hom.pointMap_ofIsogeny_baseChangeFrobenius]
  let e : {P : (C⁄F₂).toAffine.Point // ε • quadFrob C P = P} ≃ S :=
    Equiv.ofBijective
      (fun P => ⟨Affine.Point.map ι P.1, by
        rw [hmemS, hcomm, ← map_zsmul, P.2]⟩)
      ⟨fun P Q h => Subtype.ext (Affine.Point.map_injective ι (congrArg Subtype.val h)),
       fun ⟨P, hP⟩ => by
         rw [hmemS] at hP
         have hfr2 : Affine.Point.map (FiniteField.frobeniusAlgHom F K)
             (Affine.Point.map (FiniteField.frobeniusAlgHom F K) P) = P := by
           have h1 := congrArg (fun Q => ε • Affine.Point.map (FiniteField.frobeniusAlgHom F K) Q)
             hP
           rw [map_zsmul, smul_smul, hε, one_smul] at h1
           exact h1.trans hP
         rcases P with _ | ⟨x, y, hxy⟩
         · exact ⟨⟨0, by simp only [quadFrob, map_zero, smul_zero]⟩,
             Subtype.ext (by dsimp only; rw [← Affine.Point.zero_def, map_zero])⟩
         · simp only [Affine.Point.map_some, FiniteField.frobeniusAlgHom_apply, ← pow_mul, ← sq,
             ← hcard2, WeierstrassCurve.Affine.Point.some.injEq] at hfr2
           obtain ⟨x₀, rfl⟩ := mem_range_algebraMap_of_pow_card_eq hfr2.1
           obtain ⟨y₀, rfl⟩ := mem_range_algebraMap_of_pow_card_eq hfr2.2
           have hns : (C⁄F₂).toAffine.Nonsingular x₀ y₀ :=
             (C.toAffine.baseChange_nonsingular ι.injective x₀ y₀).mp hxy
           refine ⟨⟨Affine.Point.some x₀ y₀ hns, Affine.Point.map_injective ι ?_⟩,
             Subtype.ext (by simp [ι, Affine.Point.map_some])⟩
           rw [map_zsmul, ← hcomm]
           exact hP⟩
  have h1 := Hom.ncard_fixedPoints_zsmul_ofIsogeny_baseChangeFrobenius (K := K) C.toAffine ε
  rw [Nat.card_congr e, Nat.card_coe_set_eq]
  change (S.ncard : ℤ) = _
  rw [h1]
  have hε2 : ε ^ 2 = 1 := by rw [sq, hε]
  rw [hε2, mul_one]
  ring

/-- **`#C(F₂)^{Fr = 1} = q + 1 − a_q`**. -/
theorem natCard_ker_quadFrob_sub_id (hdeg : Module.finrank F F₂ = 2) :
    (Nat.card (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker : ℤ) =
      (Nat.card F : ℤ) + 1 - C.frobeniusTrace := by
  have heq : (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker ≃
      {P : (C⁄F₂).toAffine.Point // (1 : ℤ) • quadFrob C P = P} :=
    { toFun := fun ⟨P, hP⟩ => ⟨P, by rw [one_smul]; exact sub_eq_zero.mp hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨P, sub_eq_zero.mpr (by rwa [one_smul] at hP)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, natCard_fixedPoints_quadFrob C hdeg (by norm_num), one_mul]

/-- **`#C(F₂)^{Fr = -1} = q + 1 + a_q`**. -/
theorem natCard_ker_quadFrob_add_id (hdeg : Module.finrank F F₂ = 2) :
    (Nat.card (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker : ℤ) =
      (Nat.card F : ℤ) + 1 + C.frobeniusTrace := by
  have heq : (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker ≃
      {P : (C⁄F₂).toAffine.Point // (-1 : ℤ) • quadFrob C P = P} :=
    { toFun := fun ⟨P, hP⟩ => ⟨P, by
        rw [neg_one_smul]
        exact neg_eq_iff_add_eq_zero.mpr hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨P, by
        rw [neg_one_smul] at hP
        exact neg_eq_iff_add_eq_zero.mp hP⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, natCard_fixedPoints_quadFrob C hdeg (by norm_num)]
  ring

/-- If `Fr` acts on `C(F₂)[p]` neither as `+1` nor as `−1`, both `±1`-eigenspaces of `C(F₂)[p]`
have order at most `p`. -/
theorem natCard_torsion_quadFrob_le (hdeg : Module.finrank F F₂ = 2) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hpF : (p : F₂) ≠ 0)
    (hne1 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ P)
    (hne2 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ -P) :
    Nat.card (nsmulAddMonoidHom
      (α := (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker) p).ker ≤ p ∧
      Nat.card (nsmulAddMonoidHom
        (α := (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker) p).ker ≤ p := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite (C⁄F₂).toAffine.Point :=
    Finite.of_injective (fun Q : (C⁄F₂).toAffine.Point => match Q with
      | .zero => (none : Option (F₂ × F₂))
      | .some x y _ => some (x, y))
      (fun a b h => by cases a <;> cases b <;> simp_all)
  set Tp := (nsmulAddMonoidHom
    (α := (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker) p).ker
  set Tm := (nsmulAddMonoidHom
    (α := (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker) p).ker
  have hTcard : Nat.card (AddSubgroup.torsionBy (C⁄F₂).toAffine.Point p) ≤ p ^ 2 := by
    rw [← (C⁄F₂).natCard_torsionCoeff hpF.isUnit]
    exact Nat.card_le_card_of_injective _ ((C⁄F₂).baseTorsionCoeff_injective p)
  have h2cop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hadd_inj : Function.Injective (fun ab : Tp × Tm =>
      (⟨ab.1.1.1 + ab.2.1.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, smul_add]
        have h1 : p • ab.1.1.1 = 0 := congrArg Subtype.val ab.1.2
        have h2 : p • ab.2.1.1 = 0 := congrArg Subtype.val ab.2.2
        rw [h1, h2, add_zero]⟩ : AddSubgroup.torsionBy (C⁄F₂).toAffine.Point p)) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have heq : a₁.1.1 + b₁.1.1 = a₂.1.1 + b₂.1.1 := congrArg Subtype.val h
    have hd : a₁.1.1 - a₂.1.1 = b₂.1.1 - b₁.1.1 :=
      eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, heq, add_sub_cancel_left])
    have hfp : quadFrob C (a₁.1.1 - a₂.1.1) = a₁.1.1 - a₂.1.1 := by
      rw [map_sub, sub_eq_zero.mp a₁.1.2, sub_eq_zero.mp a₂.1.2]
      rfl
    have hfm : quadFrob C (b₂.1.1 - b₁.1.1) = -(b₂.1.1 - b₁.1.1) := by
      rw [map_sub, eq_neg_of_add_eq_zero_left b₂.1.2, eq_neg_of_add_eq_zero_left b₁.1.2]; abel
    have h2z : 2 • (a₁.1.1 - a₂.1.1) = 0 := by
      rw [two_nsmul]
      calc (a₁.1.1 - a₂.1.1) + (a₁.1.1 - a₂.1.1)
          = quadFrob C (a₁.1.1 - a₂.1.1) + (a₁.1.1 - a₂.1.1) := by rw [hfp]
        _ = quadFrob C (b₂.1.1 - b₁.1.1) + (b₂.1.1 - b₁.1.1) := by rw [hd]
        _ = 0 := by rw [hfm, neg_add_cancel]
    have hpz : p • (a₁.1.1 - a₂.1.1) = 0 := by
      have h1 : p • a₁.1.1 = 0 := congrArg Subtype.val a₁.2
      have h2 : p • a₂.1.1 = 0 := congrArg Subtype.val a₂.2
      rw [smul_sub, h1, h2, sub_self]
    have hz : a₁.1.1 - a₂.1.1 = 0 := by
      have h1 : addOrderOf (a₁.1.1 - a₂.1.1) ∣ Nat.gcd 2 p :=
        Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2z) (addOrderOf_dvd_of_nsmul_eq_zero hpz)
      rwa [h2cop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h1
    have ha : a₁ = a₂ := Subtype.ext (Subtype.ext (sub_eq_zero.mp hz))
    have hb : b₁ = b₂ := Subtype.ext (Subtype.ext (sub_eq_zero.mp (hz ▸ hd).symm).symm)
    exact Prod.ext ha hb
  have hprod : Nat.card Tp * Nat.card Tm ≤ p ^ 2 := by
    rw [← Nat.card_prod]
    exact (Nat.card_le_card_of_injective _ hadd_inj).trans hTcard
  have hTp_ge : p ≤ Nat.card Tp := by
    obtain ⟨P, hP, hne⟩ := hne2
    let x : Tp := ⟨⟨P + quadFrob C P, by
      change quadFrob C (P + quadFrob C P) - (P + quadFrob C P) = 0
      rw [map_add, quadFrob_quadFrob C hdeg]; abel⟩, Subtype.ext <| by
        change p • (P + quadFrob C P) = 0
        rw [smul_add, hP, ← map_nsmul, hP, map_zero, add_zero]⟩
    have hxne : x ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_right (congrArg (fun z => z.1.1) h0))
    have hpx : p • x = 0 := Subtype.ext (Subtype.ext (congrArg Subtype.val x.2))
    have hord : addOrderOf x = p :=
      ((hp.dvd_iff_eq (AddMonoid.addOrderOf_eq_one_iff.not.mpr hxne)).mp
        (addOrderOf_dvd_of_nsmul_eq_zero hpx)).symm
    exact Nat.le_of_dvd Nat.card_pos (hord ▸ addOrderOf_dvd_natCard x)
  have hTm_ge : p ≤ Nat.card Tm := by
    obtain ⟨P, hP, hne⟩ := hne1
    let x : Tm := ⟨⟨P - quadFrob C P, by
      change quadFrob C (P - quadFrob C P) + (P - quadFrob C P) = 0
      rw [map_sub, quadFrob_quadFrob C hdeg]; abel⟩, Subtype.ext <| by
        change p • (P - quadFrob C P) = 0
        rw [smul_sub, hP, ← map_nsmul, hP, map_zero, sub_self]⟩
    have hxne : x ≠ 0 := fun h0 => hne (sub_eq_zero.mp (congrArg (fun z => z.1.1) h0)).symm
    have hpx : p • x = 0 := Subtype.ext (Subtype.ext (congrArg Subtype.val x.2))
    have hord : addOrderOf x = p :=
      ((hp.dvd_iff_eq (AddMonoid.addOrderOf_eq_one_iff.not.mpr hxne)).mp
        (addOrderOf_dvd_of_nsmul_eq_zero hpx)).symm
    exact Nat.le_of_dvd Nat.card_pos (hord ▸ addOrderOf_dvd_natCard x)
  have hppos : 0 < p := hp.pos
  constructor <;> nlinarith

omit [Fintype F] [DecidableEq F₂] [C.IsElliptic] in
private theorem finite_point_baseChange : Finite (C⁄F₂).toAffine.Point :=
  Finite.of_injective (fun Q : (C⁄F₂).toAffine.Point => match Q with
    | .zero => (none : Option (F₂ × F₂))
    | .some x y _ => some (x, y))
    (fun a b h => by
      cases a with
      | zero => cases b with | zero => rfl | some => cases h
      | some x₁ y₁ h₁ => cases b with
        | zero => cases h
        | some x₂ y₂ h₂ =>
          cases h
          rfl)

/-- **Finite-field core of B7**: over a quadratic extension `F₂/F`, if `p` is an odd prime
dividing `#F + 1` and `a_q`, with `Fr` neither `+1` nor `−1` on `C(F₂)[p]`, then
`m' • Fr P - a' • P = 0` forces `P ∈ p C(F₂)`. -/
theorem exists_nsmul_eq_of_quadFrob_combo (hdeg : Module.finrank F F₂ = 2) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hpF : (p : F₂) ≠ 0) {m' a' : ℤ}
    (hm : (p : ℤ) * m' = (Nat.card F : ℤ) + 1) (ha : (p : ℤ) * a' = C.frobeniusTrace)
    (hne1 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ P)
    (hne2 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ -P)
    {P : (C⁄F₂).toAffine.Point} (hP : m' • quadFrob C P - a' • P = 0) :
    ∃ Y : (C⁄F₂).toAffine.Point, p • Y = P := by
  have ⟨htp, htm⟩ := natCard_torsion_quadFrob_le C hdeg hp2 hpF hne1 hne2
  refine @exists_nsmul_eq_of_involution (C⁄F₂).toAffine.Point _ (finite_point_baseChange C)
    p _ hp2 (quadFrob C) (quadFrob_quadFrob C hdeg) m' a' ?_ ?_ htp htm P hP
  · rw [natCard_ker_quadFrob_sub_id C hdeg, ← hm, ← ha]; ring
  · rw [natCard_ker_quadFrob_add_id C hdeg, ← hm, ← ha]; ring

end QuadraticFiniteField

section LocalCore

/-- **Local lift from the reduced curve**: at good reduction away from `p`, if `red(P) ∈ p Ẽ(𝓀[L])`
then `P ∈ p E(L)`. -/
theorem exists_nsmul_eq_of_reductionHom_mem_nsmul {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [DecidableEq L] [DecidableEq 𝓀[L]]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]
    {p : ℕ} (hp : (p : 𝓀[L]) ≠ 0) {P : E.toAffine.Point}
    (hred : letI : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
        inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
      ∃ y, p • y = Affine.Point.reductionHom (valuation L) P) :
    ∃ Y : E.toAffine.Point, p • Y = P := by
  have : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
  have : E.IsElliptic := by rw [← baseChange_integralModel_eq 𝒪[L] E]; infer_instance
  obtain ⟨y, hy⟩ := hred
  obtain ⟨Y₀, hY₀⟩ := Affine.Point.reductionHom_surjective (valuation L) (W := E.toAffine) y
  have hmem : P - p • Y₀ ∈ E.toAffine.nonsingularReduction (valuation L) := by simp
  have hker : (⟨P - p • Y₀, hmem⟩ : E.toAffine.nonsingularReduction (valuation L)) ∈
      (E.toAffine.nonsingularReductionHom (valuation L)).ker := by
    change E.toAffine.nonsingularReductionHom (valuation L) ⟨P - p • Y₀, hmem⟩ = 0
    rw [← Affine.Point.reductionHom_apply (valuation L), map_sub, map_nsmul, hY₀, hy, sub_self]
  obtain ⟨z, hz⟩ :=
    (Affine.nsmul_ker_nonsingularReductionHom_bijective_of_localField E.toAffine hp).2
      ⟨⟨P - p • Y₀, hmem⟩, hker⟩
  refine ⟨Y₀ + z.1.1, ?_⟩
  have hZeq : p • z.1.1 = P - p • Y₀ := congrArg (fun w => w.1.1) hz
  rw [smul_add, hZeq, add_sub_cancel]

/-- **Kummer vanishing from the reduced curve**: at good reduction away from `p`, if
`red(P) ∈ p Ẽ(𝓀[L])` then `kummerMap p P = 0`. -/
theorem kummerMap_eq_zero_of_reductionHom_mem_nsmul {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [DecidableEq L] [DecidableEq 𝓀[L]]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]
    {p : ℕ} (hp : (p : 𝓀[L]) ≠ 0) (hpL : IsUnit (p : L)) {P : E.toAffine.Point}
    (hred : letI : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
        inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
      ∃ y, p • y = Affine.Point.reductionHom (valuation L) P) :
    haveI : E.IsElliptic := by rw [← baseChange_integralModel_eq 𝒪[L] E]; infer_instance
    E.kummerMap p hpL P = 0 := by
  have : E.IsElliptic := by rw [← baseChange_integralModel_eq 𝒪[L] E]; infer_instance
  exact (E.kummerMap_eq_zero_iff hpL).mpr (exists_nsmul_eq_of_reductionHom_mem_nsmul E hp hred)

/-- An integral elliptic model over `𝒪[L]` stays elliptic after base change along a compatible
valuation extension `M/L`. -/
private theorem isElliptic_integralModel_baseChange {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x => Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  have : (integralModel 𝒪[M] (E⁄M)).IsElliptic := by rw [h]; infer_instance
  exact inferInstanceAs ((integralModel 𝒪[M] (E⁄M)).IsElliptic)

/-- **Inertia reduction of a descent cocycle**: if `κ(P)` is unramified at a local field `L` of
good reduction away from `p`, then for every `g ∈ I_L` the point `Q(g)` reduces to `0` over any
finite extension `F/L` inside `L^{alg}` where `Q(g)` is defined. -/
theorem DescentDatum.reductionHom_Q_eq_zero_of_mem_unramified
    {K L : Type*} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {W : WeierstrassCurve K} [IsIntegral 𝒪[L] (W⁄L)] [(integralModel 𝒪[L] (W⁄L)).IsElliptic]
    {N : Subgroup (AbsoluteGaloisGroup K)} {p : ℕ} {P : W.PointCoeff} (D : DescentDatum N p P)
    {R : W.PointCoeff} (hR : p • R = P) (hp : (p : 𝓀[L]) ≠ 0)
    (hu : W.torsionRes ρ p (D.descentClass hR) ∈ (W⁄L).unramifiedTorsionCohomology p)
    {g : AbsoluteGaloisGroup L} (hg : g ∈ separableClosureInertiaSubgroup L)
    (F : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L F]
    [DecidableEq F]
    (Q_F : ((W⁄L)⁄F).toAffine.Point)
    (hQF : letI := Classical.decEq (AlgebraicClosure L)
      Affine.Point.map F.val Q_F =
        Affine.Point.map (separableClosure L (AlgebraicClosure L)).val
          ((W⁄L).pointCoeffEquiv.symm
            (W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ g))))) :
    letI := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
    letI := finiteIntermediateFieldTopology L (AlgebraicClosure L) F
    haveI := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) F
    haveI := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
    haveI := isElliptic_integralModel_baseChange (M := F) (W⁄L)
    letI := Classical.decEq 𝓀[F]
    Affine.Point.reductionHom (valuation F) Q_F = 0 := by
  classical
  -- Step 1: `g • ρ(R) - ρ(R) = ρ(Q(φ(g)))` since `κ` is unramified and `I_L` fixes `E[p]`.
  have hI : ∀ i ∈ separableClosureInertiaSubgroup L, ∀ T : (W⁄L).TorsionCoeff p, i • T = T :=
    fun i hi T => smul_torsionCoeff_eq_self_of_mem_inertia (W⁄L) hp hi T
  rw [mem_unramifiedTorsionCohomology_iff, DescentDatum.descentClass,
    W.torsionRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply, explicitMap1_mk] at hu
  have hcoc := apply_eq_zero_of_explicitRes1_eq_zero (separableClosureInertiaSubgroup L) hI _ hu hg
  have hQeq : g • W.pointCoeffBaseChange ρ R - W.pointCoeffBaseChange ρ R =
      W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ g)) := by
    have h0 := congrArg Subtype.val hcoc
    rw [cocyclesMap1_apply, coe_torsionCoeffBaseChange, D.coe_descentCocycle, map_sub, map_sub,
      W.pointCoeffBaseChange_smul] at h0
    exact sub_eq_zero.mp h0
  -- Step 2: lift `g` to `σ ∈ inertiaSubgroup L` and pass to a finite normal `M ≥ F` containing `R`.
  rw [separableClosureInertiaSubgroup_def] at hg
  obtain ⟨σ, hσ, rfl⟩ := hg
  let i : SeparableClosure L →ₐ[L] AlgebraicClosure L :=
    (separableClosure L (AlgebraicClosure L)).val
  let R_alg := Affine.Point.map i ((W⁄L).pointCoeffEquiv.symm (W.pointCoeffBaseChange ρ R))
  obtain ⟨M₀, _, _, hM₀⟩ := Affine.Point.exists_finiteDimensional_normal_map_val_eq R_alg
  obtain ⟨R₀, hR₀⟩ := hM₀
  let N : IntermediateField L (AlgebraicClosure L) := F ⊔ M₀
  have : FiniteDimensional L N := IntermediateField.finiteDimensional_sup F M₀
  let M : IntermediateField L (AlgebraicClosure L) :=
    IntermediateField.normalClosure L N (AlgebraicClosure L)
  have : FiniteDimensional L M := normalClosure.is_finiteDimensional L N (AlgebraicClosure L)
  have : Normal L M := normalClosure.normal L N (AlgebraicClosure L)
  have hFM : F ≤ M := le_sup_left.trans (IntermediateField.le_normalClosure N)
  have hM₀M : M₀ ≤ M := le_sup_right.trans (IntermediateField.le_normalClosure N)
  let ιF : F →ₐ[L] M := IntermediateField.inclusion hFM
  let ιM₀ : M₀ →ₐ[L] M := IntermediateField.inclusion hM₀M
  let R_M : ((W⁄L)⁄M).toAffine.Point := Affine.Point.map ιM₀ R₀
  let Q_M : ((W⁄L)⁄M).toAffine.Point := Affine.Point.map ιF Q_F
  have hRM : Affine.Point.map M.val R_M = R_alg := by
    rw [← hR₀, Affine.Point.map_map]; rfl
  have hQM : Affine.Point.map M.val Q_M =
      Affine.Point.map i ((W⁄L).pointCoeffEquiv.symm
        (W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ
          (absoluteGaloisGroupRestrictEquiv L σ))))) := by
    rw [Affine.Point.map_map]
    exact hQF
  -- Step 3: `Q_M = σ_M(R_M) - R_M` in `E(M)`.
  change (absoluteGaloisGroupRestrictEquiv L σ) • W.pointCoeffBaseChange ρ R -
      W.pointCoeffBaseChange ρ R =
    W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ
      (absoluteGaloisGroupRestrictEquiv L σ))) at hQeq
  let σ' : Gal(AlgebraicClosure L/L) := σ
  let σ_M : Gal(M/L) := AlgEquiv.restrictNormal σ' M
  have hQM_eq : Q_M = Affine.Point.map σ_M.toAlgHom R_M - R_M := by
    apply Affine.Point.map_injective M.val
    have h1 := Affine.Point.map_map_val_eq_map_val_map_restrictNormal (W := W⁄L) (σ := σ') (M := M)
      R_M
    rw [map_sub, ← h1, hRM, hQM, ← hQeq, map_sub, map_sub, pointCoeffEquiv_symm_smul]
    have h2 := Affine.Point.map_map_separableClosure_val (W := W⁄L) (σ := σ')
      ((W⁄L).pointCoeffEquiv.symm (W.pointCoeffBaseChange ρ R))
    exact congrArg (· - R_alg) h2.symm
  -- Step 4: `σ_M` lies in the inertia group of `M/L`, so `red_M(Q_M) = 0`.
  let := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) M
  let := finiteIntermediateFieldTopology L (AlgebraicClosure L) M
  have := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) M
  have := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) M
  have := isElliptic_integralModel_baseChange (M := M) (W⁄L)
  have hσM : σ_M ∈ LocalFieldsRamification.lowerRamificationGroup L M 0 :=
    restrictNormal_mem_lowerRamificationGroup_zero M hσ
  have hdec : σ_M ∈ (valuation M).valuationSubring.decompositionSubgroup L := by
    rw [TauCeti.decompositionSubgroup_valuationSubring_eq_top]
    exact Subgroup.mem_top σ_M
  have hinert : (⟨σ_M, hdec⟩ : (valuation M).valuationSubring.decompositionSubgroup L) ∈
      (valuation M).valuationSubring.inertiaSubgroup L := by
    rw [← TauCeti.IsLocalRing.ramificationGroup_zero_eq_inertiaSubgroup,
      TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff]
    rintro ⟨x, hx⟩
    rw [LocalFieldsRamification.lowerRamificationGroup_def,
      TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff] at hσM
    have h := hσM ⟨x, hx⟩
    rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h
    exact (Valuation.mem_maximalIdeal_iff _ _).mpr h
  have hredM : Affine.Point.reductionHom (valuation M) Q_M = 0 := by
    rw [hQM_eq, map_sub, Affine.Point.reductionHom_map_of_mem_inertiaSubgroup (valuation M) hinert,
      sub_self]
  -- Step 5: descend `red_M(ιF(Q_F)) = 0` to `red_F(Q_F) = 0` via the valuation extension `F ≤ M`.
  let := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  let := finiteIntermediateFieldTopology L (AlgebraicClosure L) F
  have := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) F
  have := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  rw [Affine.Point.reductionHom_eq_zero_iff] at hredM ⊢
  rcases hredM with h0 | hpole
  · exact Or.inl (Affine.Point.map_injective ιF (h0.trans (map_zero _).symm))
  · refine Or.inr ?_
    have hval_eq : ∀ x : F, 1 < valuation M (ιF x) ↔ 1 < valuation F x := by
      intro x
      let : Algebra F M := ιF.toRingHom.toAlgebra
      have : IsScalarTower L F M := IsScalarTower.of_algebraMap_eq fun c => (ιF.commutes c).symm
      have : ValuativeExtension F M := ValuativeExtension.of_isScalarTower (K := L)
      exact (ValuativeRel.isEquiv (valuation F)
        ((valuation M).comap (algebraMap F M))).one_lt_iff_one_lt.symm
    have hx : Q_M.xCoord = ιF Q_F.xCoord := Affine.Point.xCoord_map ιF Q_F
    rw [hx] at hpole
    exact (hval_eq Q_F.xCoord).mp hpole

end LocalCore

end TauTrack.Kolyvagin
