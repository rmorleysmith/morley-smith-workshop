module

public import TauTrack.Siegel.KohnenPlusDimension
public import TauTrack.Siegel.PhiFourteen
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Hecke operators on both sides of `J^cusp_{k,1} ≅ S⁺_{k−½}(Γ₀(4))` (P2 stage 5 (b))

The corpus identifies the coefficient space of Jacobi cusp forms of weight `k` and index one
(`jacobiCuspCoeffs k`, functions `d` of the discriminant `N = 4n − r²`) with that of Kohnen's plus
space `S⁺_{k−½}(Γ₀(4))` (`mem_jacobiCuspCoeffs_iff_plus`). On a coefficient function `c`,
Kohnen's operator `T(p²)` is

  `(T(p²)c)(N) = c(p²N) + (−N/p) p^{k−2} c(N) + p^{2k−3} c(N/p²)`        (`N ≡ 0, 3 mod 4`),

with `(−N/p)` the Kronecker symbol (`kronDisc`) and `c(N/p²) = 0` unless `p² ∣ N`. In the variables
`(n, r)` of a Jacobi form of index one this is Eichler–Zagier's formula for `T_p`
(`jc_kohnenT`). This file proves:

* **`kohnenT_mem`**: `T(p²)` maps `jacobiCuspCoeffs k` to itself, for every prime `p` and every
  even `k ≥ 1`. The proof is our own route through the corpus's Siegel Hecke operator: the first
  Fourier–Jacobi coefficient of `T(p)` applied to the Maass lift of `φ` has coefficients
  `T(p²)c + (p^{k−1} + p^{k−2})c` (`coeff_hecke_maassLiftOfCusp_one`), and it is a Jacobi cusp
  form, so its coefficient function lies in the space; subtract the multiple of `c`.
* **`coeff_hecke_maassLift_one_eq`**: the intertwining `T_S(p) ∘ V = V ∘ (T_J(p) + p^{k−2}(p + 1))`
  read on the first Fourier–Jacobi coefficient (Eichler–Zagier §6).
* **`exists_jacobiHecke`**, **`toPlusCuspForm_jacobiHecke`**: for every Jacobi cusp form `φ` of
  index one there is a Jacobi cusp form `T_J(p)φ` whose coefficients are Eichler–Zagier's, and
  under `φ ↦ h` it goes to Kohnen's `T(p²)h`. **`plusCuspForm_exists_kohnenT`**, `plusHecke`:
  `T(p²)` preserves `S⁺_{k−½}(Γ₀(4))`.
* **`kohnenT_comm`**: the operators commute, `T(p²)T(q²) = T(q²)T(p²)`, on every function
  supported on `N ≡ 0, 3 (mod 4)`, including `p = 2`.
* **`exists_common_eigenform`**: whenever `S_{2k−2}(SL₂(ℤ)) ≠ 0`, there is a non-zero plus cusp form
  of weight `k − ½` that is an eigenform of every `T(p²)` (TauCeti's joint eigenvector theorem).
* **`kohnenT_line`**, `kohnenT_phiTen`, `kohnenT_phiTwelve`: in the weights where `J^cusp_{k,1}` is
  a line (`k = 10, 12, 14`), the generator with `c(3) = 1` is a `T(p²)`-eigenform for every `p`,
  with eigenvalue `λ_p = c(3p²) + (−3/p)p^{k−2}`.

Classical: Eichler–Zagier, *The theory of Jacobi forms* (1985), Theorem 4.5 (the coefficients of
`T_ℓ`), Theorem 5.4 and §6 (`T_ℓ` corresponds to `T(ℓ²)` on `M⁺_{k−½}`; the Maass lift intertwines
the Hecke operators); Kohnen, *Math. Ann.* 248 (1980), for `T(p²)` on the plus space, including
`p = 2` `[memory]`. No novelty is claimed; the link that reaches the classical stability is the
corpus's Siegel Hecke operator on the Maass lift (`Siegel/MaassHecke.lean`,
`Siegel/JacobiDimBound.lean`).
-/

@[expose] public section

open Complex
open scoped Real MatrixGroups

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## Kohnen's operator on coefficient functions -/

/-- Kohnen's `T(p²)` formula on a coefficient function, before restricting to `N ≡ 0, 3 (4)`. -/
noncomputable def kohnenRaw (k : ℤ) (p : ℕ) (c : ℤ → ℂ) (N : ℤ) : ℂ :=
  c ((p : ℤ) ^ 2 * N) + (kronDisc (-N) p : ℂ) * (p : ℂ) ^ (k - 2) * c N +
    (p : ℂ) ^ (2 * k - 3) * (if (p : ℤ) ^ 2 ∣ N then c (N / (p : ℤ) ^ 2) else 0)

/-- **Kohnen's `T(p²)`** on coefficient functions of the plus space of weight `k − ½`. -/
noncomputable def kohnenT (k : ℤ) (p : ℕ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun c := discPart (kohnenRaw k p c)
  map_add' c d := by
    funext N
    simp only [discPart, kohnenRaw, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a c := by
    funext N
    simp only [discPart, kohnenRaw, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem kohnenT_apply (k : ℤ) (p : ℕ) (c : ℤ → ℂ) (N : ℤ) :
    kohnenT k p c N = discPart (kohnenRaw k p c) N := rfl

theorem kohnenT_of_disc (k : ℤ) (p : ℕ) (c : ℤ → ℂ) {N : ℤ} (hN : N % 4 = 0 ∨ N % 4 = 3) :
    kohnenT k p c N = kohnenRaw k p c N := by
  rw [kohnenT_apply, discPart, ite_eq_left hN]

theorem kohnenT_of_not_disc (k : ℤ) (p : ℕ) (c : ℤ → ℂ) {N : ℤ}
    (hN : ¬ (N % 4 = 0 ∨ N % 4 = 3)) : kohnenT k p c N = 0 := by
  rw [kohnenT_apply, discPart, ite_eq_right hN]

theorem disc_four_mul_sub (n r : ℤ) : (4 * n - r ^ 2) % 4 = 0 ∨ (4 * n - r ^ 2) % 4 = 3 := by
  have h := disc3_mod4 n r 1
  simpa only [disc3, mul_one] using h

theorem discPart_eq_self {c : ℤ → ℂ} (hc : DiscSupported c) : discPart c = c := by
  funext N
  unfold discPart
  split_ifs with h
  · rfl
  · exact (hc N (by omega)).symm

theorem discPart_discPart (c : ℤ → ℂ) : discPart (discPart c) = discPart c :=
  discPart_eq_self (discSupported_discPart c)

theorem discSupported_kohnenT (k : ℤ) (p : ℕ) (c : ℤ → ℂ) : DiscSupported (kohnenT k p c) :=
  discSupported_discPart _

/-- The corpus's `kohnenShift` (the first Fourier–Jacobi coefficient of `T(p)` of a Maass lift) is
Kohnen's formula plus `(p^{k−1} + p^{k−2})c`. -/
theorem kohnenShift_eq (k : ℤ) (c : ℤ → ℂ) (p : ℕ) (N : ℤ) :
    kohnenShift k c p N = kohnenRaw k p c N + ((p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) * c N :=
  rfl

/-- The corpus's `KohnenEigen` is the eigen-equation of `kohnenT` on discriminant-supported `c`. -/
theorem kohnenEigen_iff {k : ℤ} {p : ℕ} {c : ℤ → ℂ} (hc : DiscSupported c) (l : ℂ) :
    KohnenEigen p k c l ↔ kohnenT k p c = l • c := by
  constructor
  · intro h
    funext N
    rw [kohnenT_apply, Pi.smul_apply, smul_eq_mul]
    unfold discPart
    split_ifs with hN
    · exact h N hN
    · rw [hc N (by omega), mul_zero]
  · intro h N hN
    have := congrFun h N
    rw [kohnenT_of_disc k p c hN, Pi.smul_apply, smul_eq_mul] at this
    exact this

/-- **Eichler–Zagier's Theorem 4.5 at index one**: on `c(n, r) = d(4n − r²)` the operator is
`c(p²(4n − r²)) + ((r² − 4n)/p) p^{k−2} c(4n − r²) + p^{2k−3} c((4n − r²)/p²)`. -/
theorem jc_kohnenT (k : ℤ) (p : ℕ) (c : ℤ → ℂ) (n r : ℤ) :
    jc (kohnenT k p c) n r =
      c ((p : ℤ) ^ 2 * (4 * n - r ^ 2)) +
        (kronDisc (r ^ 2 - 4 * n) p : ℂ) * (p : ℂ) ^ (k - 2) * c (4 * n - r ^ 2) +
        (p : ℂ) ^ (2 * k - 3) *
          (if (p : ℤ) ^ 2 ∣ 4 * n - r ^ 2 then c ((4 * n - r ^ 2) / (p : ℤ) ^ 2) else 0) := by
  have e : jc (kohnenT k p c) n r = jc (kohnenRaw k p c) n r := jc_discPart _ n r
  rw [e]
  simp only [jc, kohnenRaw, neg_sub]

/-! ## Stability of the cusp space, through the Siegel Hecke operator -/

section Stability

variable {k : ℤ} (hk : 1 ≤ k) (hke : Even k) {p : ℕ} (hp : p.Prime)

include hk hke hp in
/-- **The intertwining on the first Fourier–Jacobi coefficient**: for a Jacobi cusp form `φ` of
weight `k` and index one, the coefficient of `T(p)` of its Maass lift at `(n, r/2; r/2, 1)` is
`(T_J(p)φ + (p^{k−1} + p^{k−2})φ)(n, r)`. -/
theorem coeff_hecke_maassLift_one_eq [NeZero p] {c₀ : ℤ → ℂ} (hneg : ∀ N ≤ 0, c₀ N = 0)
    (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) (n r : ℤ) :
    (hecke k p (maassLiftOfCusp hk hke hneg φ hφ)).coeff (fjMatrix 1 n r) =
      jc (kohnenT k p (discPart c₀)) n r +
        ((p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) * jc (discPart c₀) n r := by
  rw [coeff_hecke_maassLiftOfCusp_one hk hke hneg φ hφ hp]
  simp only [jc]
  rw [kohnenShift_eq, kohnenT_of_disc _ _ _ (disc_four_mul_sub n r)]

include hk hke hp in
/-- **Kohnen's `T(p²)` preserves the coefficient space of `J^cusp_{k,1}`**, every prime `p`. -/
theorem kohnenT_mem {d : ℤ → ℂ} (hd : d ∈ jacobiCuspCoeffs k) :
    kohnenT k p d ∈ jacobiCuspCoeffs k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨φ, hφ⟩ := exists_jacobiForm_of_mem hd
  have hdd : discPart d = d := discPart_eq_self hd.2.1
  have h1 : discPart (kohnenShift k (discPart d) p) ∈ jacobiCuspCoeffs k :=
    discPart_mem_jacobiCuspCoeffs ((hecke k p (maassLiftOfCusp hk hke hd.1 φ hφ)).fourierJacobi 1)
      (fun τ hτ z ↦ by
        have h := hasSum_fjCoeff (hecke k p (maassLiftOfCusp hk hke hd.1 φ hφ)) 1 hτ z
        simp only [coeff_hecke_maassLiftOfCusp_one hk hke hd.1 φ hφ hp] at h
        exact h)
      (kohnenShift_nonpos (discPart_neg hd.1) p)
  rw [hdd] at h1
  have e : kohnenT k p d =
      discPart (kohnenShift k d p) - ((p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) • d := by
    funext N
    simp only [kohnenT_apply, discPart, kohnenShift_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · ring
    · rw [hd.2.1 N (by omega)]
      ring
  rw [e]
  exact sub_mem h1 (Submodule.smul_mem _ _ hd)

/-- `T(p²)` as an endomorphism of the coefficient space of `J^cusp_{k,1}`. -/
noncomputable def kohnenTEnd : Module.End ℂ (jacobiCuspCoeffs k) :=
  (kohnenT k p).restrict fun _ hd ↦ kohnenT_mem hk hke hp hd

theorem kohnenTEnd_apply (d : jacobiCuspCoeffs k) :
    (kohnenTEnd hk hke hp d : ℤ → ℂ) = kohnenT k p d := rfl

include hk hke hp in
/-- **The Jacobi `T_p`**: every Jacobi cusp form `φ` of weight `k` and index one has an image
`ψ = T_J(p)φ`, a Jacobi cusp form whose coefficients are Eichler–Zagier's
`c*(n, r) = (T(p²)c)(4n − r²)`. -/
theorem exists_jacobiHecke {c₀ : ℤ → ℂ} (hneg : ∀ N ≤ 0, c₀ N = 0) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    ∃ ψ : JacobiForm k 1, ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦
        jc (kohnenT k p (discPart c₀)) nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (ψ.toFun τ z) :=
  exists_jacobiForm_of_mem (kohnenT_mem hk hke hp (discPart_mem_jacobiCuspCoeffs φ hφ hneg))

end Stability

/-- `T(p²)c` vanishes at `N ≤ 0` when `c` does. -/
theorem kohnenT_nonpos (k : ℤ) (p : ℕ) {c : ℤ → ℂ} (hz : ∀ N ≤ 0, c N = 0) :
    ∀ N ≤ 0, kohnenT k p c N = 0 := by
  intro N hN
  rw [kohnenT_apply]
  refine discPart_neg (fun M hM ↦ ?_) N hN
  have h := kohnenShift_nonpos (k := k) hz p M hM
  rw [kohnenShift_eq, hz M hM, mul_zero, add_zero] at h
  exact h

/-- **`T_J(p)` corresponds to `T(p²)` under `φ ↦ h`**: for every Jacobi cusp form `φ` of weight
`k = 2m ≥ 4` and index one, the Jacobi form `T_J(p)φ` of `exists_jacobiHecke` has plus form
`T(p²)h`, where `h` is the plus form of `φ` (stage 2's `toPlusCuspForm`). -/
theorem toPlusCuspForm_jacobiHecke {k : ℤ} {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) {p : ℕ}
    (hp : p.Prime) {c₀ : ℤ → ℂ} (hneg : ∀ N ≤ 0, c₀ N = 0) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    ∃ (ψ : JacobiForm k 1) (hψ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦
        jc (kohnenT k p (discPart c₀)) nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (ψ.toFun τ z)),
      (toPlusCuspForm hkm hm (kohnenT_nonpos k p (discPart_neg hneg)) ψ hψ).coeff =
        kohnenT k p (toPlusCuspForm hkm hm hneg φ hφ).coeff := by
  obtain ⟨ψ, hψ⟩ := exists_jacobiHecke (by omega) ⟨m, by omega⟩ hp hneg φ hφ
  refine ⟨ψ, hψ, ?_⟩
  rw [toPlusCuspForm_coeff, toPlusCuspForm_coeff, discPart_eq_self (discSupported_kohnenT _ _ _)]

/-- **`T(p²)` preserves `S⁺_{k−½}(Γ₀(4))`**, `k = 2m ≥ 4`, every prime `p` (including `2`). -/
theorem plusCuspForm_exists_kohnenT {k : ℤ} {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) {p : ℕ}
    (hp : p.Prime) (H : PlusCuspForm k) : ∃ H' : PlusCuspForm k, H'.coeff = kohnenT k p H.coeff :=
  (mem_jacobiCuspCoeffs_iff_plus hkm hm _).mp (kohnenT_mem (by omega) ⟨m, by omega⟩ hp
    ((mem_jacobiCuspCoeffs_iff_plus hkm hm _).mpr ⟨H, rfl⟩))

/-- `T(p²)` on the plus space, `S⁺_{k−½}(Γ₀(4)) → S⁺_{k−½}(Γ₀(4))`. -/
noncomputable def plusHecke {k : ℤ} {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) {p : ℕ}
    (hp : p.Prime) (H : PlusCuspForm k) : PlusCuspForm k :=
  (plusCuspForm_exists_kohnenT hkm hm hp H).choose

theorem plusHecke_coeff {k : ℤ} {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) {p : ℕ}
    (hp : p.Prime) (H : PlusCuspForm k) :
    (plusHecke hkm hm hp H).coeff = kohnenT k p H.coeff :=
  (plusCuspForm_exists_kohnenT hkm hm hp H).choose_spec

/-! ## The operators commute -/

section Commute

theorem sq_emod_four_of_ne_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : (p : ℤ) ^ 2 % 4 = 1 := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two h2
  have e : (p : ℤ) ^ 2 = 1 + 4 * ((t : ℤ) ^ 2 + t) := by rw [ht]; push_cast; ring
  rw [e, Int.add_mul_emod_self_left]
  norm_num

theorem disc_sq_mul {p : ℕ} {N : ℤ} (hN : N % 4 = 0 ∨ N % 4 = 3) :
    ((p : ℤ) ^ 2 * N) % 4 = 0 ∨ ((p : ℤ) ^ 2 * N) % 4 = 3 := by
  rw [Int.mul_emod]
  rcases sq_mod_four (p : ℤ) with h | h <;> rw [h] <;> omega

/-- For an odd prime `p`, multiplying by `p²` keeps `N mod 4`. -/
theorem sq_mul_emod_four {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (N : ℤ) :
    ((p : ℤ) ^ 2 * N) % 4 = N % 4 := by
  rw [Int.mul_emod, sq_emod_four_of_ne_two hp h2]
  omega

theorem div_sq_emod_four {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {N : ℤ} (hd : (p : ℤ) ^ 2 ∣ N) :
    (N / (p : ℤ) ^ 2) % 4 = N % 4 := by
  obtain ⟨M, rfl⟩ := hd
  rw [Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)),
    sq_mul_emod_four hp h2]

theorem sq_dvd_sq_mul_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (N : ℤ) :
    (q : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * N ↔ (q : ℤ) ^ 2 ∣ N := by
  have hc : IsCoprime ((q : ℤ) ^ 2) ((p : ℤ) ^ 2) :=
    (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hp).mpr hpq.symm)).pow
  exact ⟨fun h ↦ hc.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h _⟩

theorem kronDisc_neg_sq_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (N : ℤ) :
    kronDisc (-((p : ℤ) ^ 2 * N)) q = kronDisc (-N) q := by
  rw [show -((p : ℤ) ^ 2 * N) = -N * (p : ℤ) ^ 2 by ring]
  exact kronDisc_mul_sq hq (-N) ((Nat.coprime_primes hq hp).mpr hpq.symm)

theorem kronDisc_neg_div_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {N : ℤ}
    (h : (p : ℤ) ^ 2 ∣ N) : kronDisc (-(N / (p : ℤ) ^ 2)) q = kronDisc (-N) q := by
  obtain ⟨M, rfl⟩ := h
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  rw [Int.mul_ediv_cancel_left _ hp0, kronDisc_neg_sq_mul hp hq hpq]

/-- `c ↦ c(p²N)`. -/
noncomputable def sqMul (p : ℕ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun c N := c ((p : ℤ) ^ 2 * N)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `c ↦ (−N/p)c(N)`. -/
noncomputable def kronMul (p : ℕ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun c N := (kronDisc (-N) p : ℂ) * c N
  map_add' _ _ := by funext N; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by funext N; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `c ↦ c(N/p²)`, zero unless `p² ∣ N`. -/
noncomputable def sqDiv (p : ℕ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun c N := if (p : ℤ) ^ 2 ∣ N then c (N / (p : ℤ) ^ 2) else 0
  map_add' _ _ := by funext N; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    funext N; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Kohnen's formula as a linear map, `T = A + p^{k−2}B + p^{2k−3}C`. -/
noncomputable def rawT (k : ℤ) (p : ℕ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) :=
  sqMul p + ((p : ℂ) ^ (k - 2)) • kronMul p + ((p : ℂ) ^ (2 * k - 3)) • sqDiv p

theorem rawT_apply (k : ℤ) (p : ℕ) (c : ℤ → ℂ) : rawT k p c = kohnenRaw k p c := by
  funext N
  simp only [rawT, LinearMap.add_apply, LinearMap.smul_apply, sqMul, kronMul, sqDiv,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, kohnenRaw]
  ring

variable {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)

theorem commute_sqMul_sqMul : Commute (sqMul p) (sqMul q) := by
  refine LinearMap.ext fun c ↦ funext fun N ↦ ?_
  change c ((q : ℤ) ^ 2 * ((p : ℤ) ^ 2 * N)) = c ((p : ℤ) ^ 2 * ((q : ℤ) ^ 2 * N))
  congr 1
  ring

include hp hq hpq in
theorem commute_sqMul_kronMul : Commute (sqMul p) (kronMul q) := by
  refine LinearMap.ext fun c ↦ funext fun N ↦ ?_
  change (kronDisc (-((p : ℤ) ^ 2 * N)) q : ℂ) * c ((p : ℤ) ^ 2 * N) =
    (kronDisc (-N) q : ℂ) * c ((p : ℤ) ^ 2 * N)
  rw [kronDisc_neg_sq_mul hp hq hpq]

include hp hq hpq in
theorem commute_sqMul_sqDiv : Commute (sqMul p) (sqDiv q) := by
  refine LinearMap.ext fun c ↦ funext fun N ↦ ?_
  change (if (q : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * N then c ((p : ℤ) ^ 2 * N / (q : ℤ) ^ 2) else 0) =
    (if (q : ℤ) ^ 2 ∣ N then c ((p : ℤ) ^ 2 * (N / (q : ℤ) ^ 2)) else 0)
  by_cases h : (q : ℤ) ^ 2 ∣ N
  · rw [ite_eq_left ((sq_dvd_sq_mul_iff hp hq hpq N).mpr h), ite_eq_left h,
      Int.mul_ediv_assoc _ h]
  · rw [ite_eq_right (fun h' ↦ h ((sq_dvd_sq_mul_iff hp hq hpq N).mp h')), ite_eq_right h]

theorem commute_kronMul_kronMul : Commute (kronMul p) (kronMul q) := by
  refine LinearMap.ext fun c ↦ funext fun N ↦ ?_
  change (kronDisc (-N) p : ℂ) * ((kronDisc (-N) q : ℂ) * c N) =
    (kronDisc (-N) q : ℂ) * ((kronDisc (-N) p : ℂ) * c N)
  ring

include hp hq hpq in
theorem commute_kronMul_sqDiv : Commute (kronMul p) (sqDiv q) := by
  refine LinearMap.ext fun c ↦ funext fun N ↦ ?_
  change (kronDisc (-N) p : ℂ) * (if (q : ℤ) ^ 2 ∣ N then c (N / (q : ℤ) ^ 2) else 0) =
    (if (q : ℤ) ^ 2 ∣ N then (kronDisc (-(N / (q : ℤ) ^ 2)) p : ℂ) * c (N / (q : ℤ) ^ 2) else 0)
  by_cases h : (q : ℤ) ^ 2 ∣ N
  · rw [ite_eq_left h, ite_eq_left h, kronDisc_neg_div_sq hq hp hpq.symm h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

include hp hq in
theorem commute_sqDiv_sqDiv : Commute (sqDiv p) (sqDiv q) := by
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  have hq0 : (q : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hq.ne_zero)
  rcases eq_or_ne p q with rfl | hpq
  · exact Commute.refl _
  refine LinearMap.ext fun c ↦ funext fun N ↦ ?_
  change (if (p : ℤ) ^ 2 ∣ N then (if (q : ℤ) ^ 2 ∣ N / (p : ℤ) ^ 2 then
      c (N / (p : ℤ) ^ 2 / (q : ℤ) ^ 2) else 0) else 0) =
    (if (q : ℤ) ^ 2 ∣ N then (if (p : ℤ) ^ 2 ∣ N / (q : ℤ) ^ 2 then
      c (N / (q : ℤ) ^ 2 / (p : ℤ) ^ 2) else 0) else 0)
  by_cases hpN : (p : ℤ) ^ 2 ∣ N
  · obtain ⟨M, rfl⟩ := hpN
    rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hp0]
    by_cases hqM : (q : ℤ) ^ 2 ∣ M
    · obtain ⟨L, rfl⟩ := hqM
      have e1 : (q : ℤ) ^ 2 * L / (q : ℤ) ^ 2 = L := Int.mul_ediv_cancel_left _ hq0
      have e2 : (p : ℤ) ^ 2 * ((q : ℤ) ^ 2 * L) / (q : ℤ) ^ 2 = (p : ℤ) ^ 2 * L := by
        rw [show (p : ℤ) ^ 2 * ((q : ℤ) ^ 2 * L) = (q : ℤ) ^ 2 * ((p : ℤ) ^ 2 * L) by ring,
          Int.mul_ediv_cancel_left _ hq0]
      have e3 : (p : ℤ) ^ 2 * L / (p : ℤ) ^ 2 = L := Int.mul_ediv_cancel_left _ hp0
      rw [ite_eq_left (dvd_mul_right _ _), e1,
        ite_eq_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _), e2,
        ite_eq_left (dvd_mul_right _ _), e3]
    · rw [ite_eq_right hqM,
        ite_eq_right (fun h ↦ hqM ((sq_dvd_sq_mul_iff hp hq hpq M).mp h))]
  · rw [ite_eq_right hpN]
    by_cases hqN : (q : ℤ) ^ 2 ∣ N
    · obtain ⟨M, rfl⟩ := hqN
      rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hq0,
        ite_eq_right (fun h ↦ hpN (dvd_mul_of_dvd_right h _))]
    · rw [ite_eq_right hqN]

include hp hq in
/-- **Kohnen's formulas commute**, as linear maps on all functions `ℤ → ℂ`. -/
theorem commute_rawT (k : ℤ) : Commute (rawT k p) (rawT k q) := by
  rcases eq_or_ne p q with rfl | hpq
  · exact Commute.refl _
  have h1 := commute_sqMul_sqMul (p := p) (q := q)
  have h2 := commute_sqMul_kronMul hp hq hpq
  have h2' := (commute_sqMul_kronMul hq hp hpq.symm).symm
  have h3 := commute_sqMul_sqDiv hp hq hpq
  have h3' := (commute_sqMul_sqDiv hq hp hpq.symm).symm
  have h4 := commute_kronMul_kronMul (p := p) (q := q)
  have h5 := commute_kronMul_sqDiv hp hq hpq
  have h5' := (commute_kronMul_sqDiv hq hp hpq.symm).symm
  have h6 := commute_sqDiv_sqDiv hp hq
  unfold rawT
  refine Commute.add_left (Commute.add_left ?_ ?_) ?_ <;>
    refine Commute.add_right (Commute.add_right ?_ ?_) ?_
  · exact h1
  · exact h2.smul_right _
  · exact h3.smul_right _
  · exact h2'.smul_left _
  · exact (h4.smul_left _).smul_right _
  · exact (h5.smul_left _).smul_right _
  · exact h3'.smul_left _
  · exact (h5'.smul_left _).smul_right _
  · exact (h6.smul_left _).smul_right _

omit hp in
include hq in
/-- For odd `q`, Kohnen's formula commutes with the projection to `N ≡ 0, 3 (mod 4)`. -/
theorem discPart_kohnenRaw (k : ℤ) (hq2 : q ≠ 2) (X : ℤ → ℂ) :
    discPart (kohnenRaw k q X) = kohnenRaw k q (discPart X) := by
  funext N
  have h1 := sq_mul_emod_four hq hq2 N
  simp only [kohnenRaw, discPart]
  by_cases hN : N % 4 = 0 ∨ N % 4 = 3
  · have hN1 : ((q : ℤ) ^ 2 * N) % 4 = 0 ∨ ((q : ℤ) ^ 2 * N) % 4 = 3 := by rw [h1]; exact hN
    rw [ite_eq_left hN, ite_eq_left hN, ite_eq_left hN1]
    by_cases hd : (q : ℤ) ^ 2 ∣ N
    · rw [ite_eq_left hd, ite_eq_left hd,
        ite_eq_left (by rw [div_sq_emod_four hq hq2 hd]; exact hN)]
    · rw [ite_eq_right hd, ite_eq_right hd]
  · have hN1 : ¬ (((q : ℤ) ^ 2 * N) % 4 = 0 ∨ ((q : ℤ) ^ 2 * N) % 4 = 3) := by rw [h1]; exact hN
    rw [ite_eq_right hN, ite_eq_right hN, ite_eq_right hN1]
    by_cases hd : (q : ℤ) ^ 2 ∣ N
    · rw [ite_eq_left hd, ite_eq_right (by rw [div_sq_emod_four hq hq2 hd]; exact hN)]
      ring
    · rw [ite_eq_right hd]
      ring

omit hpq in
include hp hq in
theorem kohnenT_kohnenT (k : ℤ) (hpq : p ≠ q) {c : ℤ → ℂ} (hc : DiscSupported c) :
    kohnenT k p (kohnenT k q c) = discPart (rawT k p (rawT k q c)) := by
  rw [rawT_apply, rawT_apply]
  change discPart (kohnenRaw k p (discPart (kohnenRaw k q c))) = _
  by_cases hq2 : q = 2
  · have hp2 : p ≠ 2 := fun h ↦ hpq (h.trans hq2.symm)
    rw [← discPart_kohnenRaw hp k hp2, discPart_discPart]
  · rw [discPart_kohnenRaw hq k hq2, discPart_eq_self hc]

include hp hq in
/-- **The Hecke operators of the plus space commute**: `T(p²)T(q²) = T(q²)T(p²)` on every
coefficient function supported on `N ≡ 0, 3 (mod 4)`, for all primes `p`, `q` (including `2`). -/
theorem kohnenT_comm (k : ℤ) {c : ℤ → ℂ} (hc : DiscSupported c) :
    kohnenT k p (kohnenT k q c) = kohnenT k q (kohnenT k p c) := by
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  rw [kohnenT_kohnenT hp hq k hpq hc, kohnenT_kohnenT hq hp k hpq.symm hc]
  exact congrArg discPart (LinearMap.congr_fun (commute_rawT hp hq k).eq c)

end Commute

/-! ## Common eigenforms -/

/-- **Common Hecke eigenforms in the plus space.** For `k = 2m ≥ 4` with `S_{2k−2}(SL₂(ℤ)) ≠ 0`,
there is a non-zero `h ∈ S⁺_{k−½}(Γ₀(4))` with `T(p²)h = λ_p h` for every prime `p`. -/
theorem exists_common_eigenform {m : ℕ} (hm : 2 ≤ m)
    (hS : 0 < Module.finrank ℂ (CuspForm 𝒮ℒ (4 * m - 2))) :
    ∃ (H : PlusCuspForm ((2 * m : ℕ) : ℤ)) (lam : Nat.Primes → ℂ), H.coeff ≠ 0 ∧
      ∀ p : Nat.Primes, kohnenT ((2 * m : ℕ) : ℤ) p H.coeff = lam p • H.coeff := by
  set k : ℤ := ((2 * m : ℕ) : ℤ) with hk
  have hkm : k = 2 * m := by rw [hk]; push_cast; ring
  have hk1 : 1 ≤ k := by omega
  have hke : Even k := ⟨m, by omega⟩
  have : Nontrivial (jacobiCuspCoeffs k) :=
    Module.nontrivial_of_finrank_pos (finrank_plusCuspCoeffs m ▸ hS)
  let f : Nat.Primes → Module.End ℂ (jacobiCuspCoeffs k) := fun p ↦ kohnenTEnd hk1 hke p.prop
  have hcomm : Pairwise fun i j ↦ Commute (f i) (f j) := by
    intro i j _
    refine LinearMap.ext fun d ↦ Subtype.ext ?_
    exact kohnenT_comm i.prop j.prop k d.prop.2.1
  obtain ⟨lam, v, hv, hmem⟩ :=
    TauCeti.exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed f hcomm
  obtain ⟨H, hH⟩ := (mem_jacobiCuspCoeffs_iff_plus hkm hm (v : ℤ → ℂ)).mp v.prop
  refine ⟨H, lam, ?_, fun p ↦ ?_⟩
  · rw [hH]
    exact fun h ↦ hv (Subtype.ext h)
  · have h := Module.End.mem_eigenspace_iff.mp (hmem p)
    rw [hH]
    exact congrArg Subtype.val h

/-! ## The lines `k = 10, 12, 14` -/

/-- **On a line, every element is an eigenform**, with the eigenvalue read off at `N = 3`:
if `J^cusp_{k,1}` has dimension one and `d(3) = 1`, then
`T(p²)d = (d(3p²) + (−3/p)p^{k−2})·d`. -/
theorem kohnenT_line {k : ℕ} (hk1 : 1 ≤ k) (hke : Even k)
    (hdim : Module.finrank ℂ (jacobiCuspCoeffs k) = 1) {d : ℤ → ℂ} (hd : d ∈ jacobiCuspCoeffs k)
    (hd3 : d 3 = 1) {p : ℕ} (hp : p.Prime) :
    kohnenT k p d =
      (d ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ ((k : ℤ) - 2)) • d := by
  have hk1' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hke' : Even (k : ℤ) := by exact_mod_cast hke
  have hT := kohnenT_mem hk1' hke' hp hd
  have hd0 : (⟨d, hd⟩ : jacobiCuspCoeffs k) ≠ 0 := by
    intro h
    have := congrArg (fun x : jacobiCuspCoeffs k ↦ (x : ℤ → ℂ) 3) h
    simp [hd3] at this
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' _ hd0).mp hdim ⟨_, hT⟩
  have ha' : a • d = kohnenT k p d := congrArg Subtype.val ha
  have h3 : kohnenT k p d 3 =
      d ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ ((k : ℤ) - 2) := by
    rw [kohnenT_of_disc _ _ _ (by norm_num), kohnenRaw, hd3, ite_eq_right]
    · ring
    · intro h
      have := Int.le_of_dvd (by norm_num) h
      have : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by
        have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        nlinarith
      omega
  have hA : a = kohnenT k p d 3 := by
    have := congrFun ha' 3
    rw [Pi.smul_apply, smul_eq_mul, hd3, mul_one] at this
    exact this
  rw [← ha', hA, h3]

/-- **`φ_{10,1}`'s plus form is a `T(p²)`-eigenform for every `p`**, with eigenvalue
`c(3p²) + (−3/p)p⁸`. -/
theorem kohnenT_phiTen {p : ℕ} (hp : p.Prime) :
    kohnenT 10 p phiTenCoeff =
      (phiTenCoeff ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ ((10 : ℕ) - 2 : ℤ)) •
        phiTenCoeff := by
  have hdim : Module.finrank ℂ (jacobiCuspCoeffs (10 : ℕ)) = 1 := by
    rw [finrank_jacobiCuspCoeffs ⟨5, rfl⟩]; decide
  have h3 : phiTenCoeff 3 = 1 := by
    simp [phiTenCoeff, discPart, phiC0_three]
  exact kohnenT_line (k := 10) (by norm_num) ⟨5, rfl⟩ hdim phiTenCoeff_mem h3 hp

/-- **`φ_{12,1}`'s plus form is a `T(p²)`-eigenform for every `p`**, with eigenvalue
`c(3p²) + (−3/p)p^{10}`. -/
theorem kohnenT_phiTwelve {p : ℕ} (hp : p.Prime) :
    kohnenT 12 p phiTwelveCoeff =
      (phiTwelveCoeff ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ ((12 : ℕ) - 2 : ℤ)) •
        phiTwelveCoeff := by
  have hdim : Module.finrank ℂ (jacobiCuspCoeffs (12 : ℕ)) = 1 := by
    rw [finrank_jacobiCuspCoeffs ⟨6, rfl⟩]; decide
  have h3 : phiTwelveCoeff 3 = 1 := by
    simp [phiTwelveCoeff, discPart, phiTwelveC0_three]
  exact kohnenT_line (k := 12) (by norm_num) ⟨6, rfl⟩ hdim phiTwelveCoeff_mem h3 hp

/-- **`φ_{14,1} = E₄φ_{10,1}` gives a `T(p²)`-eigenform for every `p`**, with eigenvalue
`c(3p²) + (−3/p)p^{12}`. -/
theorem kohnenT_phiFourteen {p : ℕ} (hp : p.Prime) :
    kohnenT 14 p (discPart phiC14) =
      (discPart phiC14 ((p : ℤ) ^ 2 * 3) +
        (kronDisc (-3) p : ℂ) * (p : ℂ) ^ ((14 : ℕ) - 2 : ℤ)) • discPart phiC14 := by
  have hdim : Module.finrank ℂ (jacobiCuspCoeffs (14 : ℕ)) = 1 := by
    rw [finrank_jacobiCuspCoeffs ⟨7, rfl⟩]; decide
  have hmem : discPart phiC14 ∈ jacobiCuspCoeffs ((14 : ℕ) : ℤ) :=
    discPart_mem_jacobiCuspCoeffs phiFourteenForm hasSum_jc_phiC14 phiC14_nonpos
  have h3 : discPart phiC14 3 = 1 := by
    simp [discPart, phiC14_three]
  exact kohnenT_line (k := 14) (by norm_num) ⟨7, rfl⟩ hdim hmem h3 hp

end TauTrack.ShimuraKohnen
