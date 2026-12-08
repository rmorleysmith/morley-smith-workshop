import TauTrack.ShimuraKohnen.ShimuraPlus

/-!
# Fundamental classes and the converse of the ray identity (P2 stage 5 (c), converse direction)

Every `N > 0` with `N ≡ 0, 3 (mod 4)` is `N = t f²` with `−t` a fundamental discriminant of the
plus space (`PlusFundamental t`) and `f ≥ 1`, and the pair `(t, f)` is unique:

* **`exists_plusFundamental`**: existence, by dividing out `p²` while the quotient stays in the
  plus space (for odd `p`, `p² ≡ 1 (mod 4)`; for `p = 2`, the condition `N/4 ≡ 0, 3`);
* **`plusFundamental_unique`**: uniqueness. If `tf² = t′f′²`, write `f = gu`, `f′ = gu′` with
  `u, u′` coprime; then `u² ∣ t′`, which forces `u = 1`, or `u = 2` with `t′/4 ≡ 1, 2 (mod 4)`
  (`sq_dvd_plusFundamental`); `u = 2, u′ = 1` gives `t′ = 4t` and `t ≡ 1, 2`, impossible.

With this, the ray identity of `ShimuraPlus.lean` has a converse:

* **`kohnenEigen_of_ray`**: if `c` vanishes at `N ≤ 0`, is supported on `N ≡ 0, 3`, and
  `c(tf²) = c(t)·ρ_t(f)` on every fundamental class (`ρ_t = rayMult k t λ`), then `T(p²)c = λ_pc`
  for every prime `p`, including `p = 2`.
* **`kohnenEigen_iff_ray`**: so, on such `c`, being a common eigenvector of all `T(p²)` with
  eigenvalues `λ_p` is equivalent to the ray identity on every fundamental class.
* **`exists_kohnenEigen`**: for any values `L(t)` on the fundamental `t` there is a unique such `c`
  with `c(t) = L(t)`, namely `c(tf²) = L(t)ρ_t(f)` (`exists_kohnenEigen_apply`). The joint
  eigenspace of the `T(p²)` on coefficient functions (no modularity) is parametrised by the values
  on fundamental classes; Cohen's numbers (`L(t) = L(2 − k, χ_{−t})`, `λ_p = 1 + p^{2k−3}`) are the
  Eisenstein instance (`CohenEisenstein.lean`).

Classical: the decomposition `D = D₀f²` of a discriminant (Gauss; Cohen 1975, Kohnen 1980 for the
plus-space form at `2`) `[memory]`. No novelty is claimed.
-/

open ArithmeticFunction PowerSeries

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## Existence and uniqueness of the decomposition -/

/-- **Every `N > 0`, `N ≡ 0, 3 (mod 4)` is `t f²` with `t` fundamental.** -/
theorem exists_plusFundamental {N : ℤ} (hN : 0 < N) (h4 : N % 4 = 0 ∨ N % 4 = 3) :
    ∃ t : ℤ, ∃ f : ℕ, PlusFundamental t ∧ 0 < f ∧ N = t * (f : ℤ) ^ 2 := by
  induction h : N.toNat using Nat.strong_induction_on generalizing N with | _ n ih =>
  by_cases hF : PlusFundamental N
  · exact ⟨N, 1, hF, one_pos, by ring⟩
  simp only [PlusFundamental, hN, h4, true_and, not_forall] at hF
  obtain ⟨p, hp, hd, hbad⟩ := hF
  obtain ⟨M, rfl⟩ := hd
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) 2
  have hp4 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  have hM : 0 < M := pos_of_mul_pos_right hN hp2.le
  have hM4 : M % 4 = 0 ∨ M % 4 = 3 := by
    by_cases h2 : p = 2
    · subst h2
      have e : ((2 : ℕ) : ℤ) ^ 2 * M = 4 * M := by norm_num
      have e2 : 4 * M / 4 = M := by omega
      rw [e, e2] at hbad
      simp only [true_and, not_or] at hbad
      omega
    · rwa [sq_mul_emod_four hp h2] at h4
  have hlt : M.toNat < n := by
    rw [← h]
    have : M < (p : ℤ) ^ 2 * M := by nlinarith
    omega
  obtain ⟨t, f, ht, hf, rfl⟩ := ih _ hlt hM hM4 rfl
  exact ⟨t, p * f, ht, Nat.mul_pos hp.pos hf, by push_cast; ring⟩

/-- A square dividing a fundamental `t` is `1` or `4`, the latter only with `t/4 ≡ 1, 2`. -/
theorem sq_dvd_plusFundamental {t : ℤ} (ht : PlusFundamental t) {u : ℕ} (hu : 0 < u)
    (h : (u : ℤ) ^ 2 ∣ t) : u = 1 ∨ (u = 2 ∧ (t / 4 % 4 = 1 ∨ t / 4 % 4 = 2)) := by
  rcases eq_or_ne u 1 with rfl | h1
  · exact Or.inl rfl
  have hq : u.minFac.Prime := Nat.minFac_prime h1
  have hqd : ((u.minFac : ℕ) : ℤ) ^ 2 ∣ t :=
    dvd_trans (pow_dvd_pow_of_dvd (by exact_mod_cast Nat.minFac_dvd u) 2) h
  obtain ⟨h2, hcond⟩ := ht.2.2 _ hq hqd
  obtain ⟨v, rfl⟩ : 2 ∣ u := h2 ▸ Nat.minFac_dvd u
  rcases eq_or_ne v 1 with rfl | hv
  · exact Or.inr ⟨rfl, hcond⟩
  exfalso
  have hv0 : 0 < v := by omega
  have hr : v.minFac.Prime := Nat.minFac_prime hv
  have h4r : (4 : ℤ) * ((v.minFac : ℕ) : ℤ) ^ 2 ∣ t := by
    refine dvd_trans ?_ h
    obtain ⟨w, hw⟩ : ((v.minFac : ℕ) : ℤ) ∣ (v : ℤ) := by exact_mod_cast Nat.minFac_dvd v
    exact ⟨w ^ 2, by push_cast; rw [hw]; ring⟩
  obtain ⟨hr2, -⟩ := ht.2.2 _ hr (dvd_trans (dvd_mul_left _ _) h4r)
  rw [hr2] at h4r
  obtain ⟨s, hs⟩ := h4r
  have : t / 4 = 4 * s := by rw [hs]; push_cast; omega
  omega

/-- **Uniqueness of the decomposition `N = t f²`.** -/
theorem plusFundamental_unique {t t' : ℤ} {f f' : ℕ} (ht : PlusFundamental t)
    (ht' : PlusFundamental t') (hf : 0 < f) (hf' : 0 < f')
    (h : t * (f : ℤ) ^ 2 = t' * (f' : ℤ) ^ 2) : t = t' ∧ f = f' := by
  obtain ⟨g, u, u', hg, hco, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left f' hf)
  have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hf)
  have hu' : 0 < u' := Nat.pos_of_ne_zero (by rintro rfl; simp at hf')
  have hg2 : ((g : ℕ) : ℤ) ^ 2 ≠ 0 := by positivity
  have h' : t * (u : ℤ) ^ 2 = t' * (u' : ℤ) ^ 2 := by
    apply mul_right_cancel₀ hg2
    push_cast at h
    linear_combination h
  have hcop : IsCoprime ((u : ℤ) ^ 2) ((u' : ℤ) ^ 2) :=
    (Nat.isCoprime_iff_coprime.mpr hco).pow
  have hdu : (u : ℤ) ^ 2 ∣ t' := hcop.dvd_of_dvd_mul_right ⟨t, by rw [← h']; ring⟩
  have hdu' : (u' : ℤ) ^ 2 ∣ t := hcop.symm.dvd_of_dvd_mul_right ⟨t', by rw [h']; ring⟩
  have key : u = 1 ∧ u' = 1 := by
    rcases sq_dvd_plusFundamental ht' hu hdu with h1 | ⟨h2, hc⟩ <;>
      rcases sq_dvd_plusFundamental ht hu' hdu' with h1' | ⟨h2', hc'⟩
    · exact ⟨h1, h1'⟩
    · subst h1 h2'
      have : t / 4 = t' := by push_cast at h'; omega
      rw [this] at hc'
      have := ht'.2.1
      omega
    · subst h2 h1'
      have : t' / 4 = t := by push_cast at h'; omega
      rw [this] at hc
      have := ht.2.1
      omega
    · subst h2 h2'
      norm_num at hco
  obtain ⟨rfl, rfl⟩ := key
  refine ⟨by simpa using h', rfl⟩

/-! ## The converse of the ray identity -/

/-- `ρ_t(mp^j) = ρ_t(m)·ρ_{t,p}(j)` for `p ∤ m`. -/
theorem rayMult_mul_prime_pow (k t : ℤ) (lam : ℕ → ℂ) {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m)
    (j : ℕ) :
    rayMult k t lam (m * p ^ j) =
      rayMult k t lam m * coeff j (twistPoly k t p * invOfUnit (heckeLocal k lam p) 1) := by
  rw [(isMultiplicative_rayMult k t lam).map_mul_of_coprime
    (Nat.Coprime.pow_right j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm), ← coeff_bell,
    bell_rayMult k t lam hp]

/-- **The converse of the ray identity**: the ray identity on every fundamental class makes `c` an
eigenvector of `T(p²)` with eigenvalue `λ_p`, at every prime `p`. -/
theorem kohnenEigen_of_ray {k : ℤ} {c : ℤ → ℂ} (hc : DiscSupported c) (hneg : ∀ N ≤ 0, c N = 0)
    {lam : ℕ → ℂ}
    (hray : ∀ t, PlusFundamental t → ∀ f : ℕ, f ≠ 0 → c (t * (f : ℤ) ^ 2) = c t * rayMult k t lam f)
    {p : ℕ} (hp : p.Prime) : KohnenEigen p k c (lam p) := by
  intro N hN
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  rcases le_or_gt N 0 with hN0 | hN0
  · have h1 : c ((p : ℤ) ^ 2 * N) = 0 := hneg _ (by nlinarith [sq_nonneg (p : ℤ)])
    have h3 : (if (p : ℤ) ^ 2 ∣ N then c (N / (p : ℤ) ^ 2) else 0) = 0 := by
      split_ifs with hd
      · obtain ⟨M, rfl⟩ := hd
        rw [Int.mul_ediv_cancel_left _ hp0]
        exact hneg _ (by nlinarith [sq_nonneg (p : ℤ), pow_pos (show (0 : ℤ) < p by
          exact_mod_cast hp.pos) 2])
      · rfl
    rw [h1, h3, hneg N hN0]
    ring
  obtain ⟨t, f, ht, hf, rfl⟩ := exists_plusFundamental hN0 hN
  obtain ⟨j, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hf.ne' p hp.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨hF0, hF1, hF2⟩ := coeff_rayLocal k t lam p
  set F := twistPoly k t p * invOfUnit (heckeLocal k lam p) 1
  have hc_at : ∀ i : ℕ,
      c (t * ((m * p ^ i : ℕ) : ℤ) ^ 2) = c t * rayMult k t lam m * coeff i F := by
    intro i
    rw [hray t ht _ (Nat.mul_ne_zero hm0 (pow_ne_zero _ hp.ne_zero)),
      rayMult_mul_prime_pow k t lam hp hpm i, mul_assoc]
  have e0 : t * ((p ^ j * m : ℕ) : ℤ) ^ 2 = t * ((m * p ^ j : ℕ) : ℤ) ^ 2 := by push_cast; ring
  have e1 : (p : ℤ) ^ 2 * (t * ((m * p ^ j : ℕ) : ℤ) ^ 2) =
      t * ((m * p ^ (j + 1) : ℕ) : ℤ) ^ 2 := by
    push_cast; ring
  rw [e0, e1, hc_at, hc_at]
  rcases j with _ | i
  · -- `p ∤ f`: the middle term carries `(−t/p)`, the last vanishes
    have hk : kronDisc (-(t * ((m * p ^ 0 : ℕ) : ℤ) ^ 2)) p = kronDisc (-t) p := by
      rw [show -(t * ((m * p ^ 0 : ℕ) : ℤ) ^ 2) = -t * (m : ℤ) ^ 2 by push_cast; ring]
      exact kronDisc_mul_sq hp (-t) ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
    have h3 : (if (p : ℤ) ^ 2 ∣ t * ((m * p ^ 0 : ℕ) : ℤ) ^ 2 then
        c (t * ((m * p ^ 0 : ℕ) : ℤ) ^ 2 / (p : ℤ) ^ 2) else 0) = 0 := by
      split_ifs with hd
      · have e : t * ((m * p ^ 0 : ℕ) : ℤ) ^ 2 = t * (m : ℤ) ^ 2 := by push_cast; ring
        rw [e] at hd ⊢
        exact coeff_div_sq_eq_zero ht hc hp hpm hd
      · rfl
    rw [hk, h3, hF1, hF0]
    simp only [rayChar]
    ring
  · -- `p ∣ f`: the middle term vanishes, the last is one step down
    have hk : kronDisc (-(t * ((m * p ^ (i + 1) : ℕ) : ℤ) ^ 2)) p = 0 := by
      apply kronDisc_of_dvd hp
      exact Dvd.dvd.neg_right (Dvd.intro (t * ((m * p ^ i : ℕ) : ℤ) ^ 2 * p) (by push_cast; ring))
    have ed : t * ((m * p ^ (i + 1) : ℕ) : ℤ) ^ 2 =
        (p : ℤ) ^ 2 * (t * ((m * p ^ i : ℕ) : ℤ) ^ 2) := by push_cast; ring
    have hd : (p : ℤ) ^ 2 ∣ t * ((m * p ^ (i + 1) : ℕ) : ℤ) ^ 2 := ⟨_, ed⟩
    rw [hk, ite_eq_left hd, ed, Int.mul_ediv_cancel_left _ hp0, hc_at,
      show i + 1 + 1 = i + 2 from rfl, hF2 i]
    push_cast
    ring

/-- **The joint eigenvectors of the `T(p²)` are exactly the ray-identity functions.** -/
theorem kohnenEigen_iff_ray {k : ℤ} {c : ℤ → ℂ} (hc : DiscSupported c) (hneg : ∀ N ≤ 0, c N = 0)
    {lam : ℕ → ℂ} :
    (∀ p : ℕ, p.Prime → KohnenEigen p k c (lam p)) ↔
      ∀ t, PlusFundamental t → ∀ f : ℕ, f ≠ 0 → c (t * (f : ℤ) ^ 2) = c t * rayMult k t lam f :=
  ⟨fun hK _ ht f hf ↦ ray_eq ht hc hK f hf, fun hray _ hp ↦ kohnenEigen_of_ray hc hneg hray hp⟩

theorem exists_fundPair {N : ℤ} (hN : 0 < N) (h4 : N % 4 = 0 ∨ N % 4 = 3) :
    ∃ q : ℤ × ℕ, PlusFundamental q.1 ∧ 0 < q.2 ∧ N = q.1 * (q.2 : ℤ) ^ 2 :=
  let ⟨t, f, h⟩ := exists_plusFundamental hN h4
  ⟨(t, f), h⟩

/-- The coefficient function with values `L(t)` on the fundamental classes:
`N = tf² ↦ L(t)·ρ_t(f)`, and `0` off `N > 0`, `N ≡ 0, 3`. -/
noncomputable def rayExtend (k : ℤ) (lam : ℕ → ℂ) (L : ℤ → ℂ) (N : ℤ) : ℂ := by
  classical
  exact if h : 0 < N ∧ (N % 4 = 0 ∨ N % 4 = 3) then
    L (exists_fundPair h.1 h.2).choose.1 *
      rayMult k (exists_fundPair h.1 h.2).choose.1 lam (exists_fundPair h.1 h.2).choose.2
  else 0

theorem rayExtend_apply {k : ℤ} {lam : ℕ → ℂ} (L : ℤ → ℂ) {t : ℤ} (ht : PlusFundamental t)
    {f : ℕ} (hf : 0 < f) : rayExtend k lam L (t * (f : ℤ) ^ 2) = L t * rayMult k t lam f := by
  have hN : 0 < t * (f : ℤ) ^ 2 := mul_pos ht.1 (by positivity)
  have h4 := disc_mul_sq_int ht.2.1 (f : ℤ)
  rw [rayExtend, dite_eq_left ⟨hN, h4⟩]
  obtain ⟨ht', hf', he⟩ := (exists_fundPair hN h4).choose_spec
  obtain ⟨h1, h2⟩ := plusFundamental_unique ht' ht hf' hf he.symm
  rw [h1, h2]

/-- **Every choice of values on the fundamental classes extends to a joint eigenvector**:
`c(tf²) = L(t)ρ_t(f)` is supported on `N ≡ 0, 3`, vanishes at `N ≤ 0`, takes the values `L(t)`,
and has `T(p²)c = λ_pc` for every prime `p`. -/
theorem exists_kohnenEigen (k : ℤ) (lam : ℕ → ℂ) (L : ℤ → ℂ) :
    DiscSupported (rayExtend k lam L) ∧ (∀ N ≤ 0, rayExtend k lam L N = 0) ∧
      (∀ t, PlusFundamental t → rayExtend k lam L t = L t) ∧
      ∀ p : ℕ, p.Prime → KohnenEigen p k (rayExtend k lam L) (lam p) := by
  have hc : DiscSupported (rayExtend k lam L) := fun N hN ↦ by
    rw [rayExtend, dite_eq_right (by omega)]
  have hneg : ∀ N ≤ 0, rayExtend k lam L N = 0 := fun N hN ↦ by
    rw [rayExtend, dite_eq_right (by omega)]
  have hval : ∀ t, PlusFundamental t → rayExtend k lam L t = L t := fun t ht ↦ by
    have := rayExtend_apply (k := k) (lam := lam) L ht one_pos
    rw [Nat.cast_one, one_pow, mul_one, (isMultiplicative_rayMult k t lam).map_one,
      mul_one] at this
    exact this
  refine ⟨hc, hneg, hval, fun p hp ↦ kohnenEigen_of_ray hc hneg (fun t ht f hf ↦ ?_) hp⟩
  rw [rayExtend_apply L ht (Nat.pos_of_ne_zero hf), hval t ht]

end TauTrack.ShimuraKohnen
