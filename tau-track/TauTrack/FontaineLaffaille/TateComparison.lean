module

public import TauTrack.FontaineLaffaille.RankTwoKummerClass
public import TauTrack.FontaineLaffaille.RankTwoDevissage
public import TauTrack.FontaineLaffaille.RankTwoBridge
import all Mathlib.Tactic.ITauto
import all Mathlib.Tactic.Inclusion.Core.ToSet
import all Mathlib.Tactic.Linter.Style
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Concentrated
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import all TauCeti.NumberTheory.Padics.MultiplicativeCompletion.LayerTateModule.Basic
import all TauCeti.RepresentationTheory.Subrepresentation
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.FontaineLaffaille.PeriodCris
import all TauTrack.FontaineLaffaille.RankTwo
import all TauTrack.FontaineLaffaille.WildPeriod
import all TauTrack.S73.RibetWalk
import Mathlib.Topology.Homotopy.Path

/-!
# The comparison for the Tate curve: `T*(M) ≅ E_q[p]` as `G_{ℚ_p}`-modules

Tate's uniformization gives `E_q(K̄) = K̄^×/q^ℤ` for `q ∈ ℚ_p^×`, `|q| < 1`, so
`E_q[p] = (K̄^×/q^ℤ)[p]` (`TateQuot`, `tateTors`), with `σ ∈ G_{ℚ_p}` acting through `K̄^×`
(`tateGal`). Here `K̄ = PadicAlgCl p`, the field on which our Galois group and period live.

* **`exists_tate_comparison_of_eq`** (the comparison `Φ`): if `q = (1 + pk) γ^p` with
  `γ ∈ ℚ_p^×` and `q` is not a root of unity, there is an additive bijection
  `Φ : T*(M(1, 1, 1, −k)) ≃ E_q[p]` with `Φ(σ t) = σ Φ(t)` for every `σ ∈ G_{ℚ_p}`. It sends
  `i (π ≫ g_ζ) + j f_β` to `ζ^i (βγ)^j`, where `f_β`, `g_ζ` are the points of
  `exists_kummer_extModule`; both sides have `σ` acting by `(i, j) ↦ (ai + bj, j)` in these
  coordinates (`flCoord_comp_gal`, `tateGal_kummerCoord`).
* **`exists_tate_comparison`**: for every Tate parameter `q ∈ pℤ_p ∖ 0` with `p ∣ v(q)`,
  `E_q[p] ≅ T*(M(1, 1, 1, −k))` as `G_{ℚ_p}`-modules for some `k`: `q` is `1 + pk` times a
  `p`-th power (`exists_eq_one_add_mul_mul_pow`: the Teichmüller part and `1 + p²ℤ_p` are
  `p`-th powers). This is the finite flat case of Serre's criterion for Tate curves; the class
  `c = −k mod p` is the Kummer class of `q`.
* `exists_kummer_comparison`: the same for `q = 1 + pk`, `k ≠ 0` (the Kummer module of a unit).
* **`not_resSplit_of_tateComparison`**: the bridge (`not_resSplit_of_flComparison`) with the
  comparison discharged: if the reduction of `σ : H → GL₂(O)` is `E_q[p]` (an additive
  equivariant bijection `Ψ : k² ≃ E_q[p]`) and `p ∤ k`, the reduction does not split.

Coordinates: `kummerCoord` on `E_q[p]` (`(i, j) ↦ ζ^i β^j`, bijective by `kummerCoord_eq_one` and
`exists_kummerCoord_eq`), `flCoord` on `T*(M)` (bijective by `flCoord_eq_zero` and
`#T*(M) = p²`).

Classical: Tate (1959, the uniformization); Serre (1987, §2.4: `E_q[p]` is finite flat iff
`p ∣ v(q)`, and then it is peu ramifié); Fontaine–Laffaille (1982).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Matrix
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer TauTrack.S73.RibetWalk

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Residues mod `p` as exponents -/

theorem val_add_nsmul {G : Type*} [AddMonoid G] {x : G} (hx : p • x = 0) (i i' : ZMod p) :
    (i + i').val • x = i.val • x + i'.val • x := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [ZMod.val_add, ← nsmul_eq_mod_nsmul _ hx, add_nsmul]

theorem natCast_val_nsmul {G : Type*} [AddMonoid G] {x : G} (hx : p • x = 0) (n : ℕ) :
    (n : ZMod p).val • x = n • x := by
  rw [ZMod.val_natCast, ← nsmul_eq_mod_nsmul _ hx]

theorem pow_val_add {G : Type*} [Monoid G] {x : G} (hx : x ^ p = 1) (i i' : ZMod p) :
    x ^ (i + i').val = x ^ i.val * x ^ i'.val := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

theorem pow_natCast_val {G : Type*} [Monoid G] {x : G} (hx : x ^ p = 1) (n : ℕ) :
    x ^ (n : ZMod p).val = x ^ n := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hx]

theorem pow_intCast_val {G : Type*} [Group G] {x : G} (hx : x ^ p = 1) (m : ℤ) :
    x ^ (m : ZMod p).val = x ^ m := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← zpow_natCast, ZMod.val_intCast, ← zpow_eq_zpow_emod' m hx]

/-! ## The Tate curve over `K̄`: `E_q(K̄) = K̄^×/q^ℤ` -/

/-- `ℚ_p^× → K̄^×`. -/
noncomputable def toAlgClUnits : ℚ_[p]ˣ →* (PadicAlgCl p)ˣ :=
  Units.map (algebraMap ℚ_[p] (PadicAlgCl p)).toMonoidHom

@[simp]
theorem val_toAlgClUnits (q : ℚ_[p]ˣ) :
    ((toAlgClUnits q : (PadicAlgCl p)ˣ) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) q :=
  rfl

/-- **`K̄^×/q^ℤ`**, Tate's uniformization of `E_q(K̄)`. -/
abbrev TateQuot (q : ℚ_[p]ˣ) : Type := (PadicAlgCl p)ˣ ⧸ Subgroup.zpowers (toAlgClUnits q)

noncomputable instance (q : ℚ_[p]ˣ) : CommGroup (TateQuot q) :=
  QuotientGroup.Quotient.commGroup _

/-- **`E_q[p] = (K̄^×/q^ℤ)[p]`**. -/
noncomputable abbrev tateTors (q : ℚ_[p]ˣ) : Subgroup (TateQuot q) :=
  (powMonoidHom p : TateQuot q →* TateQuot q).ker

/-- `σ ∈ G_{ℚ_p}` on `K̄^×`. -/
noncomputable def galUnits (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    (PadicAlgCl p)ˣ →* (PadicAlgCl p)ˣ :=
  Units.map σ.toAlgHom.toRingHom.toMonoidHom

@[simp]
theorem val_galUnits (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : (PadicAlgCl p)ˣ) :
    ((galUnits σ x : (PadicAlgCl p)ˣ) : PadicAlgCl p) = σ x :=
  rfl

theorem galUnits_toAlgClUnits (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (q : ℚ_[p]ˣ) :
    galUnits σ (toAlgClUnits q) = toAlgClUnits q :=
  Units.ext (σ.commutes (q : ℚ_[p]))

/-- **`σ` on `K̄^×/q^ℤ`**: `σ` fixes `q ∈ ℚ_p`. -/
noncomputable def tateGal (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (q : ℚ_[p]ˣ) :
    TateQuot q →* TateQuot q :=
  QuotientGroup.map _ _ (galUnits σ) (by
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    exact Subgroup.mem_comap.2
      (Subgroup.mem_zpowers_iff.2 ⟨n, by rw [map_zpow, galUnits_toAlgClUnits]⟩))

theorem tateGal_mk (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (q : ℚ_[p]ˣ)
    (x : (PadicAlgCl p)ˣ) :
    tateGal σ q (QuotientGroup.mk x) = (QuotientGroup.mk (galUnits σ x) : TateQuot q) :=
  rfl

/-! ## Kummer coordinates on `E_q[p]` -/

section kummerCoord

variable {q : ℚ_[p]ˣ} {ζ β : (PadicAlgCl p)ˣ}

/-- **Kummer coordinates on `E_q[p]`**: `(i, j) ↦ ζ^i β^j mod q^ℤ`. -/
noncomputable def kummerCoord (ζ β : (PadicAlgCl p)ˣ) (q : ℚ_[p]ˣ) (v : ZMod p × ZMod p) :
    TateQuot q :=
  (QuotientGroup.mk ζ : TateQuot q) ^ v.1.val * (QuotientGroup.mk β : TateQuot q) ^ v.2.val

theorem units_pow_eq_one (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) p) : ζ ^ p = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one])

theorem mk_zeta_pow (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) p) :
    (QuotientGroup.mk ζ : TateQuot q) ^ p = 1 := by
  rw [← QuotientGroup.mk_pow, units_pow_eq_one hζ, QuotientGroup.mk_one]

theorem mk_beta_pow (hβ : β ^ p = toAlgClUnits q) :
    (QuotientGroup.mk β : TateQuot q) ^ p = 1 := by
  rw [← QuotientGroup.mk_pow, hβ, QuotientGroup.eq_one_iff]
  exact Subgroup.mem_zpowers _

theorem kummerCoord_mem (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) p)
    (hβ : β ^ p = toAlgClUnits q) (v : ZMod p × ZMod p) : kummerCoord ζ β q v ∈ tateTors q := by
  refine MonoidHom.mem_ker.2 ?_
  rw [powMonoidHom_apply, kummerCoord, mul_pow, ← pow_mul, ← pow_mul,
    mul_comm v.1.val, mul_comm v.2.val, pow_mul, pow_mul, mk_zeta_pow hζ, mk_beta_pow hβ,
    one_pow, one_pow, one_mul]

theorem kummerCoord_add (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) p)
    (hβ : β ^ p = toAlgClUnits q) (v w : ZMod p × ZMod p) :
    kummerCoord ζ β q (v + w) = kummerCoord ζ β q v * kummerCoord ζ β q w := by
  rw [kummerCoord, kummerCoord, kummerCoord, Prod.fst_add, Prod.snd_add,
    pow_val_add (mk_zeta_pow (q := q) hζ), pow_val_add (mk_beta_pow (q := q) hβ),
    mul_mul_mul_comm]

/-- **Only `(0, 0)` lands on `q^ℤ`**: from `ζ^i β^j = q^m`, the `p`-th power gives
`q^{mp} = q^j`, so `p ∣ j`, `j = 0`, `m = 0`, and then `ζ^i = 1`. -/
theorem kummerCoord_eq_one (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) p)
    (hβ : β ^ p = toAlgClUnits q) (hq : ∀ n : ℤ, toAlgClUnits q ^ n = 1 → n = 0)
    {v : ZMod p × ZMod p} (hv : kummerCoord ζ β q v = 1) : v = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, toAlgClUnits q ^ m = ζ ^ v.1.val * β ^ v.2.val := by
    rw [kummerCoord, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul,
      QuotientGroup.eq_one_iff] at hv
    exact Subgroup.mem_zpowers_iff.1 hv
  have e1 : toAlgClUnits q ^ (m * p) = toAlgClUnits q ^ ((v.2.val : ℕ) : ℤ) := by
    rw [zpow_mul, hm, zpow_natCast, zpow_natCast, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm v.1.val, mul_comm v.2.val, pow_mul, pow_mul, units_pow_eq_one hζ, hβ, one_pow,
      one_mul]
  have e2 := hq (m * p - ((v.2.val : ℕ) : ℤ)) (by rw [zpow_sub, e1, mul_inv_cancel])
  have hdvd : p ∣ v.2.val := Int.natCast_dvd_natCast.1 ⟨m, by linear_combination -e2⟩
  have hj : v.2.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
  have hm0 : m = 0 := by
    rw [hj, Nat.cast_zero, sub_zero] at e2
    exact (mul_eq_zero.1 e2).resolve_right (by exact_mod_cast hp.out.ne_zero)
  rw [hm0, hj, zpow_zero, pow_zero, mul_one] at hm
  have hi : p ∣ v.1.val := hζ.dvd_of_pow_eq_one _ (by
    rw [← Units.val_pow_eq_pow_val, ← hm, Units.val_one])
  exact Prod.ext ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt hi (ZMod.val_lt _)))
    ((ZMod.val_eq_zero _).1 hj)

theorem kummerCoord_injective (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) p)
    (hβ : β ^ p = toAlgClUnits q) (hq : ∀ n : ℤ, toAlgClUnits q ^ n = 1 → n = 0) :
    Function.Injective (kummerCoord ζ β q) := by
  intro v w hvw
  have e : kummerCoord ζ β q (v - w) * kummerCoord ζ β q w = kummerCoord ζ β q w := by
    rw [← kummerCoord_add hζ hβ, sub_add_cancel, hvw]
  exact sub_eq_zero.1 (kummerCoord_eq_one hζ hβ hq (mul_eq_right.1 e))

/-- **Every point of `E_q[p]` is `ζ^i β^j`**: if `y^p = q^m` then `(y β^{−m})^p = 1`, so
`y = ζ^i β^m`. -/
theorem exists_kummerCoord_eq (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) p)
    (hβ : β ^ p = toAlgClUnits q) {x : TateQuot q} (hx : x ∈ tateTors q) :
    ∃ v, kummerCoord ζ β q v = x := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  have hx' : (QuotientGroup.mk (y ^ p) : TateQuot q) = 1 := by
    rw [QuotientGroup.mk_pow]
    exact MonoidHom.mem_ker.1 hx
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 hx')
  have hw : (y * β ^ (-m)) ^ p = 1 := by
    rw [mul_pow, ← hm, ← zpow_natCast (β ^ (-m)), ← zpow_mul, mul_comm (-m), zpow_mul,
      zpow_natCast, hβ, ← zpow_add, add_neg_cancel, zpow_zero]
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (ξ := ((y * β ^ (-m) : (PadicAlgCl p)ˣ) :
    PadicAlgCl p)) (by rw [← Units.val_pow_eq_pow_val, hw, Units.val_one])
  have hu : ζ ^ a = y * β ^ (-m) := Units.ext (by rw [Units.val_pow_eq_pow_val, ha])
  have hy : y = ζ ^ a * β ^ m := by
    rw [hu, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨((a : ZMod p), (m : ZMod p)), ?_⟩
  rw [kummerCoord]
  dsimp only
  rw [pow_natCast_val (mk_zeta_pow (q := q) hζ), pow_intCast_val (mk_beta_pow (q := q) hβ),
    hy,
    QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_zpow]

/-- **`σ` in Kummer coordinates**: with `σ ζ = ζ^a` and `σ β = ζ^b β`,
`σ(ζ^i β^j) = ζ^{ia + jb} β^j`. -/
theorem tateGal_kummerCoord (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {a b : ℕ}
    (ha : σ (ζ : PadicAlgCl p) = (ζ : PadicAlgCl p) ^ a)
    (hb : σ (β : PadicAlgCl p) = (ζ : PadicAlgCl p) ^ b * β) (v : ZMod p × ZMod p) :
    tateGal σ q (kummerCoord ζ β q v) =
      (QuotientGroup.mk ζ : TateQuot q) ^ (v.1.val * a + v.2.val * b) *
        (QuotientGroup.mk β : TateQuot q) ^ v.2.val := by
  have hX : tateGal σ q (QuotientGroup.mk ζ) = (QuotientGroup.mk ζ : TateQuot q) ^ a := by
    rw [tateGal_mk, ← QuotientGroup.mk_pow]
    exact congrArg _ (Units.ext (by rw [val_galUnits, ha, Units.val_pow_eq_pow_val]))
  have hY : tateGal σ q (QuotientGroup.mk β) =
      (QuotientGroup.mk ζ : TateQuot q) ^ b * QuotientGroup.mk β := by
    rw [tateGal_mk, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul]
    exact congrArg _ (Units.ext (by
      rw [val_galUnits, hb, Units.val_mul, Units.val_pow_eq_pow_val]))
  rw [kummerCoord, map_mul, map_pow, map_pow, hX, hY, mul_pow, ← pow_mul, ← pow_mul, pow_add,
    mul_assoc, mul_comm a, mul_comm b]

end kummerCoord

/-! ## Coordinates on `T*(M)` -/

section flCoord

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))

omit hϖ in
/-- `T*` of anything is killed by `p`. -/
theorem nsmul_p_eq_zero {X Y : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)}
    (t : X ⟶ Y) : p • t = 0 := by
  refine hom_ext (LinearMap.ext fun x ↦ ?_)
  show p • t.hom x = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

variable {c : ZMod p}

/-- **Coordinates on `T*(M)`**: `(i, j) ↦ i (π ≫ g_ζ) + j f_β`. -/
noncomputable def flCoord (f : extModule 1 le_rfl (1 : ZMod p) 1 c ⟶ crisPeriod hϖ)
    (g : concentrated (0 : ZMod p) ((1 : ZMod p) • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)
      ((1 : ℕ) : ℤ) ⟶ crisPeriod hϖ) (v : ZMod p × ZMod p) :
    extModule 1 le_rfl (1 : ZMod p) 1 c ⟶ crisPeriod hϖ :=
  v.1.val • (extProj 1 le_rfl (1 : ZMod p) 1 c ≫ g) + v.2.val • f

variable {hϖ} (f : extModule 1 le_rfl (1 : ZMod p) 1 c ⟶ crisPeriod hϖ)
  (g : concentrated (0 : ZMod p) ((1 : ZMod p) • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)
      ((1 : ℕ) : ℤ) ⟶ crisPeriod hϖ)

theorem flCoord_add (v w : ZMod p × ZMod p) :
    flCoord hϖ f g (v + w) = flCoord hϖ f g v + flCoord hϖ f g w := by
  rw [flCoord, flCoord, flCoord, Prod.fst_add, Prod.snd_add, val_add_nsmul (nsmul_p_eq_zero _),
    val_add_nsmul (nsmul_p_eq_zero _)]
  abel

/-- **Only `(0, 0)` gives `0`**: at `(1, 0)` the value is `j · 1`, at `(0, 1)` it is
`i g_ζ(1) + j f_β(0, 1)`. -/
theorem flCoord_eq_zero (hg : g ≠ 0) (hf : f.hom ((1 : ZMod p), (0 : ZMod p)) = (1 : WildPeriod p))
    {v : ZMod p × ZMod p} (hv : flCoord hϖ f g v = 0) : v = 0 := by
  have h10 := congrArg (fun t ↦ t.hom ((1 : ZMod p), (0 : ZMod p))) hv
  have h01 := congrArg (fun t ↦ t.hom ((0 : ZMod p), (1 : ZMod p))) hv
  change v.1.val • g.hom (0 : ZMod p) + v.2.val • f.hom ((1 : ZMod p), (0 : ZMod p)) = 0
    at h10
  change v.1.val • g.hom (1 : ZMod p) + v.2.val • f.hom ((0 : ZMod p), (1 : ZMod p)) = 0
    at h01
  rw [map_zero, nsmul_zero, zero_add, hf] at h10
  have h10' : ((v.2.val : ℕ) : WildPeriod p) = 0 := (nsmul_one v.2.val).symm.trans h10
  have hj : v.2.val = 0 := Nat.eq_zero_of_dvd_of_lt
    ((CharP.cast_eq_zero_iff (WildPeriod p) p _).1 h10') (ZMod.val_lt _)
  rw [hj, zero_nsmul, add_zero, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] at h01
  rcases smul_eq_zero.1 h01 with hi | hg1
  · exact Prod.ext hi ((ZMod.val_eq_zero _).1 hj)
  · refine absurd (hom_ext (LinearMap.ext fun w ↦ ?_)) hg
    show g.hom w = 0
    rw [rankOne_hom_apply g w, hg1, smul_zero]

theorem flCoord_injective (hg : g ≠ 0)
    (hf : f.hom ((1 : ZMod p), (0 : ZMod p)) = (1 : WildPeriod p)) :
    Function.Injective (flCoord hϖ f g) := by
  intro v w hvw
  have e : flCoord hϖ f g (v - w) + flCoord hϖ f g w = flCoord hϖ f g w := by
    rw [← flCoord_add, sub_add_cancel, hvw]
  exact sub_eq_zero.1 (flCoord_eq_zero f g hg hf (add_eq_right.1 e))

/-- `#T*(M(1, 1, 1, c)) = p²` (`p` odd). -/
theorem nat_card_hom_extModule_one (hp2 : p ≠ 2) :
    Nat.card (extModule 1 le_rfl (1 : ZMod p) 1 c ⟶ crisPeriod hϖ) = p ^ 2 := by
  have h3 : 3 ≤ p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
  exact (isStrictExact_ext le_rfl (1 : ZMod p) 1 c).nat_card_hom_cris hϖ (a := 0) (b := 1)
    one_ne_zero one_ne_zero (by omega) (by omega)

theorem flCoord_bijective (hp2 : p ≠ 2) (hg : g ≠ 0)
    (hf : f.hom ((1 : ZMod p), (0 : ZMod p)) = (1 : WildPeriod p)) :
    Function.Bijective (flCoord hϖ f g) := by
  have hcard := nat_card_hom_extModule_one (hϖ := hϖ) (c := c) hp2
  have : Finite (extModule 1 le_rfl (1 : ZMod p) 1 c ⟶ crisPeriod hϖ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.out.ne_zero)
  refine (flCoord_injective f g hg hf).bijective_of_nat_card_le (hcard.trans ?_).le
  rw [Nat.card_prod, Nat.card_zmod, sq]

/-- **`σ` in the coordinates of `T*(M)`**: with `σ g_ζ = a g_ζ` and `σ f_β = f_β + b (π ≫ g_ζ)`,
`σ (i, j) = (ia + jb, j)`. -/
theorem flCoord_comp_gal (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {a b : ℕ}
    (hga : g ≫ crisPeriodGal σ hϖ = a • g)
    (hfb : f ≫ crisPeriodGal σ hϖ = f + b • (extProj 1 le_rfl (1 : ZMod p) 1 c ≫ g))
    (v : ZMod p × ZMod p) :
    flCoord hϖ f g v ≫ crisPeriodGal σ hϖ =
      flCoord hϖ f g (((v.1.val * a + v.2.val * b : ℕ) : ZMod p), v.2) := by
  rw [flCoord, flCoord, Preadditive.add_comp, Preadditive.nsmul_comp, Preadditive.nsmul_comp,
    Category.assoc, hga, hfb, Preadditive.comp_nsmul,
    natCast_val_nsmul (nsmul_p_eq_zero _), smul_add, smul_smul, smul_smul, add_nsmul]
  abel

end flCoord

/-! ## The comparison -/

section comparison

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))

/-- The Tate parameter `1 + pk ∈ ℚ_p^×`. -/
noncomputable def onePK (k : ℤ) : ℚ_[p]ˣ :=
  Units.mk0 (1 + (p : ℚ_[p]) * k) (fun h ↦ one_add_p_mul_ne_zero (p := p) k (by
    have := congrArg (algebraMap ℚ_[p] (PadicAlgCl p)) h
    rwa [map_add, map_one, map_mul, map_natCast, map_intCast, map_zero] at this))

theorem val_toAlgClUnits_onePK (k : ℤ) :
    ((toAlgClUnits (onePK (p := p) k) : (PadicAlgCl p)ˣ) : PadicAlgCl p) =
      1 + (p : PadicAlgCl p) * k := by
  rw [val_toAlgClUnits]
  show algebraMap ℚ_[p] (PadicAlgCl p) (1 + (p : ℚ_[p]) * k) = _
  rw [map_add, map_one, map_mul, map_natCast, map_intCast]

include hϖ in
/-- **The comparison `Φ : T*(M(1, 1, 1, −k)) ≃ E_q[p]`** for `q = (1 + pk) γ^p`, `γ ∈ ℚ_p^×`,
`q` not a root of unity (`p` odd): `Φ` is additive and `G_{ℚ_p}`-equivariant. -/
theorem exists_tate_comparison_of_eq (hp2 : p ≠ 2) {k : ℤ} {q γ : ℚ_[p]ˣ}
    (hq : q = onePK k * γ ^ p) (hq1 : ∀ n : ℤ, toAlgClUnits q ^ n = 1 → n = 0) :
    ∃ Φ : (extModule 1 le_rfl (1 : ZMod p) 1 (-(k : ZMod p)) ⟶ crisPeriod hϖ) ≃ tateTors q,
      (∀ t t', Φ (t + t') = Φ t * Φ t') ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) t,
        (Φ (t ≫ crisPeriodGal σ hϖ) : TateQuot q) = tateGal σ q (Φ t : TateQuot q) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_integer (p := p)
  obtain ⟨β, hβ⟩ := exists_pow_eq_one_add_mul (p := p) k
  obtain ⟨f, g, hg0, hf10, hgσ, hfσ⟩ := exists_kummer_extModule hϖ hp2 hζ hβ
  have hζK : IsPrimitiveRoot (ζ : PadicAlgCl p) p :=
    hζ.map_of_injective (f := (𝒪[PadicAlgCl p]).subtype) Subtype.val_injective
  have hβK : (β : PadicAlgCl p) ^ p = 1 + (p : PadicAlgCl p) * k := by
    rw [← SubmonoidClass.coe_pow, hβ]
    simp
  have hβ0 : (β : PadicAlgCl p) ≠ 0 := fun h0 ↦ one_add_p_mul_ne_zero (p := p) k (by
    rw [← hβK, h0, zero_pow hp.out.ne_zero])
  obtain ⟨ζu, hζu, hζuv⟩ : ∃ ζu : (PadicAlgCl p)ˣ, IsPrimitiveRoot (ζu : PadicAlgCl p) p ∧
      (ζu : PadicAlgCl p) = ζ :=
    ⟨Units.mk0 (ζ : PadicAlgCl p) (hζK.ne_zero hp.out.ne_zero), hζK, rfl⟩
  obtain ⟨βu, hβu, hβσ⟩ : ∃ βu : (PadicAlgCl p)ˣ, βu ^ p = toAlgClUnits q ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (b : ℕ),
        σ (β : PadicAlgCl p) = (ζ : PadicAlgCl p) ^ b * β →
          σ (βu : PadicAlgCl p) = (ζu : PadicAlgCl p) ^ b * βu := by
    refine ⟨Units.mk0 (β : PadicAlgCl p) hβ0 * toAlgClUnits γ, ?_, fun σ b hb ↦ ?_⟩
    · rw [hq, map_mul, map_pow, mul_pow]
      congr 1
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hβK,
        val_toAlgClUnits_onePK])
    · rw [Units.val_mul, Units.val_mk0, val_toAlgClUnits, map_mul, hb, σ.commutes, mul_assoc,
        hζuv]
  -- the exponents of `σ`
  have hab : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∃ a b : ℕ,
      σ (ζ : PadicAlgCl p) = (ζ : PadicAlgCl p) ^ a ∧
      σ (β : PadicAlgCl p) = (ζ : PadicAlgCl p) ^ b * β := fun σ ↦ by
    have hσp : (σ (ζ : PadicAlgCl p)) ^ p = 1 := by rw [← map_pow, hζK.pow_eq_one, map_one]
    obtain ⟨a, -, ha⟩ := hζK.eq_pow_of_pow_eq_one hσp
    obtain ⟨b, hb⟩ := exists_apply_eq_zeta_pow_mul hζ hβ σ
    exact ⟨a, b, ha.symm, hb⟩
  -- the two coordinate systems
  set ΨT := Equiv.ofBijective _ (flCoord_bijective f g hp2 hg0 hf10)
  have hΨV : Function.Bijective (fun v ↦ (⟨kummerCoord ζu βu q v,
      kummerCoord_mem hζu hβu v⟩ : tateTors q)) :=
    ⟨fun v w h ↦ kummerCoord_injective hζu hβu hq1 (congrArg Subtype.val h),
      fun x ↦ by
        obtain ⟨v, hv⟩ := exists_kummerCoord_eq hζu hβu x.2
        exact ⟨v, Subtype.ext hv⟩⟩
  set ΨV := Equiv.ofBijective _ hΨV
  have hΦ : ∀ v, (ΨT.symm.trans ΨV) (flCoord hϖ f g v) = ΨV v := fun v ↦ by
    rw [Equiv.trans_apply]
    exact congrArg ΨV (ΨT.symm_apply_apply v)
  refine ⟨ΨT.symm.trans ΨV, fun t t' ↦ ?_, fun σ t ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := ΨT.surjective t
    obtain ⟨w, rfl⟩ := ΨT.surjective t'
    show (ΨT.symm.trans ΨV) (flCoord hϖ f g v + flCoord hϖ f g w) =
      (ΨT.symm.trans ΨV) (flCoord hϖ f g v) * (ΨT.symm.trans ΨV) (flCoord hϖ f g w)
    rw [← flCoord_add, hΦ, hΦ, hΦ]
    exact Subtype.ext (kummerCoord_add hζu hβu v w)
  · obtain ⟨v, rfl⟩ := ΨT.surjective t
    obtain ⟨a, b, ha, hb⟩ := hab σ
    have ha' : σ (ζu : PadicAlgCl p) = (ζu : PadicAlgCl p) ^ a := by rw [hζuv, ha]
    show ((ΨT.symm.trans ΨV) (flCoord hϖ f g v ≫ crisPeriodGal σ hϖ) : TateQuot q) =
      tateGal σ q ((ΨT.symm.trans ΨV) (flCoord hϖ f g v))
    rw [flCoord_comp_gal f g σ (hgσ σ a ha) (hfσ σ b hb), hΦ, hΦ]
    show kummerCoord ζu βu q _ = tateGal σ q (kummerCoord ζu βu q v)
    rw [tateGal_kummerCoord σ ha' (hβσ σ b hb), kummerCoord]
    dsimp only
    rw [pow_natCast_val (mk_zeta_pow (q := q) hζu)]

/-- `1 + pk` (`k ≠ 0`, `p` odd) is not a root of unity: `(1 + pk)^N = 1` in `ℤ` forces
`1 + pk = ±1`. -/
theorem onePK_zpow_eq_one (hp2 : p ≠ 2) {k : ℤ} (hk : k ≠ 0) {n : ℤ}
    (h : toAlgClUnits (onePK (p := p) k) ^ n = 1) : n = 0 := by
  rw [← pow_natAbs_eq_one] at h
  have hK := congrArg (fun u : (PadicAlgCl p)ˣ ↦ (u : PadicAlgCl p)) h
  simp only [Units.val_pow_eq_pow_val, val_toAlgClUnits_onePK, Units.val_one] at hK
  have hZ : (1 + (p : ℤ) * k) ^ n.natAbs = 1 := by
    have : (((1 + (p : ℤ) * k) ^ n.natAbs : ℤ) : PadicAlgCl p) = ((1 : ℤ) : PadicAlgCl p) := by
      push_cast
      exact hK
    exact Int.cast_injective this
  have hN := congrArg Int.natAbs hZ
  rw [Int.natAbs_pow, Int.natAbs_one, Nat.pow_eq_one] at hN
  rcases hN with h1 | h0
  · exfalso
    rcases Int.natAbs_eq (1 + (p : ℤ) * k) with e | e <;> rw [h1] at e
    · exact hk ((mul_eq_zero.1 (show (p : ℤ) * k = 0 by linear_combination e)).resolve_left
        (by exact_mod_cast hp.out.ne_zero))
    · have hd : (p : ℤ) ∣ 2 := ⟨-k, by linear_combination e⟩
      have hd' : p ∣ 2 := by exact_mod_cast hd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 hd')
  · exact Int.natAbs_eq_zero.1 h0

include hϖ in
/-- **The Kummer module of a unit**: `T*(M(1, 1, 1, −k)) ≅ (K̄^×/(1 + pk)^ℤ)[p]` for `k ≠ 0`. -/
theorem exists_kummer_comparison (hp2 : p ≠ 2) {k : ℤ} (hk : k ≠ 0) :
    ∃ Φ : (extModule 1 le_rfl (1 : ZMod p) 1 (-(k : ZMod p)) ⟶ crisPeriod hϖ) ≃
        tateTors (onePK (p := p) k),
      (∀ t t', Φ (t + t') = Φ t * Φ t') ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) t,
        (Φ (t ≫ crisPeriodGal σ hϖ) : TateQuot (onePK (p := p) k)) =
          tateGal σ (onePK (p := p) k) (Φ t : TateQuot (onePK (p := p) k)) :=
  exists_tate_comparison_of_eq hϖ hp2 (γ := 1) (by rw [one_pow, mul_one])
    (fun _ h ↦ onePK_zpow_eq_one hp2 hk h)

/-- **A Tate parameter with `p ∣ v(q)` is `1 + pk` times a `p`-th power** (`p` odd):
`q = u p^{pm}`, `u = u^p · u^{1−p}` with `u^{1−p} ∈ 1 + pℤ_p` (Fermat), and
`1 + pz = (1 + pk)(1 + p²z')` with `1 + p²z'` a `p`-th power (`exists_pow_eq_one_add_p_sq`). -/
theorem exists_eq_one_add_mul_mul_pow (hp2 : p ≠ 2) {q : ℤ_[p]} (hq0 : q ≠ 0)
    (hv : p ∣ q.valuation) :
    ∃ k : ℤ, ∃ γ : ℤ_[p], q = (1 + (p : ℤ_[p]) * k) * γ ^ p := by
  obtain ⟨m, hm⟩ := hv
  set u := PadicInt.unitCoeff hq0
  have hqu : q = (u : ℤ_[p]) * ((p : ℤ_[p]) ^ m) ^ p := by
    rw [← pow_mul, mul_comm m, ← hm]
    exact PadicInt.unitCoeff_spec hq0
  -- `w = u^{1 − p}` is a principal unit
  have huw : u = u ^ p * u⁻¹ ^ (p - 1) := by
    rw [inv_pow, ← pow_sub _ (Nat.sub_le p 1), Nat.sub_sub_self hp.out.one_le, pow_one]
  have hw1 : PadicInt.toZMod ((u⁻¹ ^ (p - 1) : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact ZMod.pow_card_sub_one_eq_one ((u⁻¹).isUnit.map PadicInt.toZMod).ne_zero
  obtain ⟨z, hz⟩ : (p : ℤ_[p]) ∣ ((u⁻¹ ^ (p - 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, hw1, map_one, sub_self]
  -- `k ≡ z mod p`
  set k : ℤ := ((PadicInt.toZMod z).val : ℤ)
  obtain ⟨z₁, hz₁⟩ : (p : ℤ_[p]) ∣ z - k := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_intCast]
    simp [k]
  have hε : IsUnit (1 + (p : ℤ_[p]) * k) := PadicInt.isUnit_iff.2 (norm_one_add_p_mul _)
  obtain ⟨ε, hεe⟩ := hε
  obtain ⟨γ₁, hγ₁⟩ := exists_pow_eq_one_add_p_sq hp2 (z₁ * ((ε⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
  have hwε : ((u⁻¹ ^ (p - 1) : ℤ_[p]ˣ) : ℤ_[p]) = (1 + (p : ℤ_[p]) * k) * γ₁ ^ p := by
    rw [hγ₁]
    linear_combination hz + (p : ℤ_[p]) * hz₁ - (p : ℤ_[p]) ^ 2 * z₁ * ε.mul_inv +
      (p : ℤ_[p]) ^ 2 * z₁ * ((ε⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * hεe
  have hu' : (u : ℤ_[p]) = (u : ℤ_[p]) ^ p * ((1 + (p : ℤ_[p]) * k) * γ₁ ^ p) := by
    rw [← hwε, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← huw]
  refine ⟨k, (u : ℤ_[p]) * γ₁ * (p : ℤ_[p]) ^ m, ?_⟩
  rw [hqu]
  linear_combination ((p : ℤ_[p]) ^ m) ^ p * hu'

/-- The Tate parameter `q ∈ ℤ_p ∖ 0` in `ℚ_p^×`. -/
noncomputable def tateParam {q : ℤ_[p]} (hq0 : q ≠ 0) : ℚ_[p]ˣ :=
  Units.mk0 (q : ℚ_[p]) (fun h ↦ hq0 (PadicInt.coe_eq_zero.1 h))

include hϖ in
/-- **`E_q[p] ≅ T*(M(1, 1, 1, −k))` for every Tate curve with `p ∣ v(q)`** (`p` odd,
`0 < |q| < 1`): Serre's finite flat case, with the class of `T*(M)` the Kummer class of `q`. -/
theorem exists_tate_comparison (hp2 : p ≠ 2) {q : ℤ_[p]} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hv : p ∣ q.valuation) :
    ∃ k : ℤ, ∃ Φ : (extModule 1 le_rfl (1 : ZMod p) 1 (-(k : ZMod p)) ⟶ crisPeriod hϖ) ≃
        tateTors (tateParam hq0),
      (∀ t t', Φ (t + t') = Φ t * Φ t') ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) t,
        (Φ (t ≫ crisPeriodGal σ hϖ) : TateQuot (tateParam hq0)) =
          tateGal σ (tateParam hq0) (Φ t : TateQuot (tateParam hq0)) := by
  obtain ⟨k, γ, hkγ⟩ := exists_eq_one_add_mul_mul_pow hp2 hq0 hv
  have hγ0 : γ ≠ 0 := fun h ↦ hq0 (by rw [hkγ, h, zero_pow hp.out.ne_zero, mul_zero])
  refine ⟨k, exists_tate_comparison_of_eq hϖ hp2
    (γ := Units.mk0 (γ : ℚ_[p]) (fun h ↦ hγ0 (PadicInt.coe_eq_zero.1 h))) ?_ ?_⟩
  · refine Units.ext ?_
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    show (q : ℚ_[p]) = (1 + (p : ℚ_[p]) * k) * (γ : ℚ_[p]) ^ p
    rw [hkγ]
    push_cast
    rfl
  · intro n hn
    have hK := congrArg (fun u : (PadicAlgCl p)ˣ ↦ ‖(u : PadicAlgCl p)‖) hn
    simp only [Units.val_zpow_eq_zpow_val, val_toAlgClUnits, norm_zpow, Units.val_one,
      norm_one] at hK
    have hn' : ‖algebraMap ℚ_[p] (PadicAlgCl p) (tateParam hq0 : ℚ_[p])‖ = ‖q‖ := by
      rw [PadicAlgCl.norm_extends]
      rfl
    rw [hn'] at hK
    exact (zpow_eq_one_iff_right₀ (norm_nonneg _) hq1.ne).1 hK

end comparison

/-! ## Back to the bridge -/

section bridge

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖO : O}

include hϖ in
/-- **The bridge with the comparison discharged** (Tate curves with `p ∣ v(q)`, or `q = 1 + pk`):
if the reduction of `σ : H → GL₂(O)` is `E_q[p]` through an additive bijection `Ψ` equivariant
along `κ` (whose image contains inertia), and the Kummer class `−k mod p` of `q` is nonzero,
then the reduction does not split. The Fontaine–Laffaille comparison is `Φ` of
`exists_tate_comparison_of_eq`; only the identification of `σ mod ϖ` with `E_q[p]` remains. -/
theorem not_resSplit_of_tateComparison (hp2 : p ≠ 2) (hϖO : Irreducible ϖO) {H : Type*}
    [Monoid H] (σ : H →* Matrix (Fin 2) (Fin 2) O) (hc' : ∀ h, ϖO ∣ σ h 1 0)
    (hk : Nat.card (ResidueField O) = p) (κ : H →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (hκ : ∀ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, τ ∈ inertiaSubgroup ℚ_[p] → ∃ h, κ h = τ)
    {k : ℤ} {q γ : ℚ_[p]ˣ} (hq : q = onePK k * γ ^ p)
    (hq1 : ∀ n : ℤ, toAlgClUnits q ^ n = 1 → n = 0) (hkp : (k : ZMod p) ≠ 0)
    (Ψ : (Fin 2 → ResidueField O) ≃ tateTors q) (hΨ : ∀ v w, Ψ (v + w) = Ψ v * Ψ w)
    (hΨσ : ∀ h v, (Ψ ((σ h).map (residue O) *ᵥ v) : TateQuot q) =
      tateGal (κ h) q (Ψ v : TateQuot q)) :
    ¬ ResSplit σ := by
  have h3 : 3 ≤ p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
  obtain ⟨Φ, hΦ, hΦσ⟩ := exists_tate_comparison_of_eq hϖ hp2 hq hq1
  refine not_resSplit_of_flComparison hϖ hϖO σ hc' hk κ hκ le_rfl (by omega) one_ne_zero
    one_ne_zero (neg_ne_zero.2 hkp) (Ψ.trans Φ.symm) (fun v w ↦ ?_) (fun h v ↦ ?_)
  · show Φ.symm (Ψ (v + w)) = Φ.symm (Ψ v) + Φ.symm (Ψ w)
    apply Φ.injective
    rw [hΦ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hΨ]
  · show Φ.symm (Ψ ((σ h).map (residue O) *ᵥ v)) = Φ.symm (Ψ v) ≫ crisPeriodGal (κ h) hϖ
    apply Φ.injective
    refine Subtype.ext ?_
    rw [Equiv.apply_symm_apply, hΦσ, Equiv.apply_symm_apply, hΨσ]

end bridge

end TauTrack.FontaineLaffaille
