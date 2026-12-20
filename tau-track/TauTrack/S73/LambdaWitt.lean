module

public import TauTrack.CauchyDirichlet.Witt
public import TauTrack.CauchyDirichlet.LogDerivation
public import TauCeti.RingTheory.LambdaRing.Adams
public import TauCeti.RingTheory.LambdaRing.MonoidAlgebra

/-!
# λ-rings, big Witt vectors and the logarithmic derivative of an Euler factor

S73-PLAN §8.12, proposal P1 ("the Witt reading"). A pre-λ structure turns sums into products,
`λ_t(x + y) = λ_t(x) λ_t(y)`; the big Witt ring `W(R)` is the ring whose addition is the product of
power series with constant term `1`. So every pre-λ ring maps additively to `W(R)`, and the map
reads the Adams operations as the ghost components. On the Dirichlet side the same identity is the
logarithmic derivative of an Euler factor.

* `wittSeries_ofSeries`, `oneSeriesEquiv`: every power series with constant term `1` is
  `E(x) = ∏ (1 − x_n Xⁿ)` for exactly one big Witt vector `x`, so
  `W(R) ≅ (1 + X R⟦X⟧, ×)`. The coordinates are found one at a time (`wittCoord_succ`).
* `toWitt L : R →+ W(R)` and `wittSeries_toWitt`: `E(σ z) = λ_{−X}(z)`.
* `toWitt_of_isLine`: a line goes to its Teichmüller vector, `σ(l) = [l]`.
* `ghostSeries_toWitt`, `ghostMap_toWitt`: **the ghost components of `σ z` are the Adams
  operations**, `w_n(σ z) = ψⁿ z`. This is the identity `θ log λ_{−X}(z) = −ψ_X(z)` read through
  the corpus's `theta_wittSeries`.
* `map_toWitt`: `σ` is natural for morphisms of pre-λ structures.
* `bell_logDeriv_eq`: if the Bell series of `f` at `p` is `1/E` and `θE = −ψE`, then the Bell
  series of `f⁻¹ ⋆ D_{v_p} f` is `ψ`. Three readings:
  - `bell_logDeriv_lambda`, `logDeriv_apply_prime_pow`: if the Euler factor of `f` at `p` is
    `1/ε(λ_{−X}(z))` for a ring map `ε` out of a pre-λ ring, then
    `(f⁻¹ ⋆ D_{v_p} f)(pⁿ) = ε(ψⁿ z)`: the trace of the `n`-th power of Frobenius;
  - `bell_logDeriv_witt`: for a Witt vector the answer is its ghost series;
  - `logDeriv_heckePoly`: for the Hecke factor `1 − (α + β)X + αβX²` the answer is `αⁿ + βⁿ`;
    `logDeriv_zeta`: `(μ ⋆ D_{v_p} ζ)(pⁿ) = 1`, von Mangoldt's `Λ(pⁿ) = log p`.

The map `λ-ring → W(R)` is classical: Grothendieck's λ-rings (1958), Atiyah–Tall, *Group
representations, λ-rings and the J-homomorphism* (1969), Hazewinkel, *Witt vectors. Part 1*
(2009), §16. DeepMind's PaperLib has the same map (`oppositeSeries`, with ghost components the
Adams operations, `ghostComponent_oppositeSeries`) on its own `PreLambdaRing` class; this file
builds it on TauCeti's `PreLambdaStructure` and the corpus's `wittSeries`, so that it meets the
Bell series of the Dirichlet algebra.
-/

@[expose] public section

open PowerSeries TauCeti TauCeti.BigWitt ArithmeticFunction
open TauTrack TauTrack.CauchyDirichlet
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace TauTrack.S73.LambdaWitt

/-! ## Every series with constant term `1` is a Witt vector -/

section Series

variable {R : Type*} [CommRing R]

/-- Successive approximations to the coordinates of `F`: `approx F n` has the right coordinates
`1, …, n`. -/
noncomputable def approx (F : R⟦X⟧) : ℕ → ℕ → R
  | 0 => 0
  | n + 1 => Function.update (approx F n) (n + 1)
      (coeff (n + 1) (wittProd (approx F n) n) - coeff (n + 1) F)

theorem approx_stable (F : R⟦X⟧) {k n : ℕ} (hk : k ≤ n) {m : ℕ} (hm : n ≤ m) :
    approx F m k = approx F n k := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => rw [approx, Function.update_of_ne (by omega), ih]

/-- The coordinates of `F`: `x_k` is fixed at stage `k`. -/
noncomputable def wittCoord (F : R⟦X⟧) (k : ℕ) : R := approx F k k

theorem wittProd_wittCoord (F : R⟦X⟧) (n : ℕ) :
    wittProd (wittCoord F) n = wittProd (approx F n) n :=
  wittProd_congr fun _ _ hkn => (approx_stable F le_rfl hkn).symm

/-- **The recursion for the coordinates**:
`x_{n+1} = [X^{n+1}] ∏_{k ≤ n} (1 − x_k Xᵏ) − F_{n+1}`. -/
theorem wittCoord_succ (F : R⟦X⟧) (n : ℕ) :
    wittCoord F (n + 1) = coeff (n + 1) (wittProd (wittCoord F) n) - coeff (n + 1) F := by
  rw [wittProd_wittCoord, wittCoord, approx, Function.update_self]

theorem wittSeries_wittCoord {F : R⟦X⟧} (hF : constantCoeff F = 1) :
    wittSeries (wittCoord F) = F := by
  ext m
  rcases m with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_wittSeries, hF]
  · rw [coeff_wittSeries_succ, wittCoord_succ, sub_sub_cancel]

/-- The big Witt vector `x` with `E(x) = F`. -/
noncomputable def ofSeries (F : R⟦X⟧) : BigWittVector ⊤ R := BigWittVector.mk' (wittCoord F)

/-- **Every series with constant term `1` is `E(x)`.** -/
theorem wittSeries_ofSeries {F : R⟦X⟧} (hF : constantCoeff F = 1) :
    wittSeries (ofSeries F).coeff = F :=
  (wittSeries_congr (x := (ofSeries F).coeff) (y := wittCoord F) fun n hn =>
    BigWittVector.coeff_mk'_of_mem _ (TruncationSet.mem_top.mpr (by omega))).trans
    (wittSeries_wittCoord hF)

theorem ofSeries_wittSeries (x : BigWittVector ⊤ R) : ofSeries (wittSeries x.coeff) = x :=
  wittSeries_injective (wittSeries_ofSeries (constantCoeff_wittSeries _))

/-- **`W(R) ≅ (1 + X R⟦X⟧, ×)`**: Witt addition is the product of local factors. -/
noncomputable def oneSeriesEquiv : Multiplicative (BigWittVector ⊤ R) ≃* oneSeries R where
  toFun x := ⟨wittSeries x.toAdd.coeff, constantCoeff_wittSeries _⟩
  invFun F := Multiplicative.ofAdd (ofSeries (F : R⟦X⟧))
  left_inv x := by
    change Multiplicative.ofAdd (ofSeries (wittSeries x.toAdd.coeff)) = x
    rw [ofSeries_wittSeries]
    rfl
  right_inv F := Subtype.ext (wittSeries_ofSeries F.2)
  map_mul' x y := Subtype.ext (wittSeries_add x.toAdd y.toAdd)

end Series

/-! ## The Witt vector of a λ-ring element -/

section Lambda

variable {R S : Type*} [CommRing R] [CommRing S] (L : PreLambdaStructure R)

theorem constantCoeff_rescale_totalSeries (z : R) :
    constantCoeff (rescale (-1 : R) (L.totalSeries z)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply, L.constantCoeff_totalSeries]

/-- **The Witt vector of a λ-ring element**: `σ z` with `E(σ z) = λ_{−X}(z)`. Additive because
`λ_t` turns sums into products and Witt addition is the product of series. -/
noncomputable def toWitt : R →+ BigWittVector ⊤ R :=
  AddMonoidHom.mk' (fun z => ofSeries (rescale (-1 : R) (L.totalSeries z))) fun z w =>
    wittSeries_injective (by
      rw [wittSeries_add, wittSeries_ofSeries (constantCoeff_rescale_totalSeries L _),
        wittSeries_ofSeries (constantCoeff_rescale_totalSeries L _),
        wittSeries_ofSeries (constantCoeff_rescale_totalSeries L _), L.totalSeries_add, map_mul])

/-- **`E(σ z) = λ_{−X}(z)`.** -/
theorem wittSeries_toWitt (z : R) :
    wittSeries (toWitt L z).coeff = rescale (-1 : R) (L.totalSeries z) :=
  wittSeries_ofSeries (constantCoeff_rescale_totalSeries L z)

/-- **A line goes to its Teichmüller vector**: `λ_{−X}(l) = 1 − lX = E([l])`. -/
theorem toWitt_of_isLine {l : R} (h : L.IsLine l) : toWitt L l = teichmuller l := by
  refine wittSeries_injective ?_
  rw [wittSeries_toWitt, wittSeries_teichmuller, h.totalSeries_eq]
  ext n
  rw [coeff_rescale]
  rcases n with _ | _ | n <;> simp [coeff_one]

/-- Two lines: `σ(a + b) = [a] + [b]`, the Witt vector of the Hecke polynomial
`1 − (a + b)X + abX²` (`heckePoly_eq_wittSeries`). -/
theorem toWitt_add_of_isLine {a b : R} (ha : L.IsLine a) (hb : L.IsLine b) :
    toWitt L (a + b) = teichmuller a + teichmuller b := by
  rw [map_add, toWitt_of_isLine L ha, toWitt_of_isLine L hb]

theorem theta_eq_thetaX (F : S⟦X⟧) : theta F = thetaX F := by
  ext n
  rw [coeff_theta, coeff_thetaX]

theorem theta_map (ε : R →+* S) (F : R⟦X⟧) :
    theta (PowerSeries.map ε F) = PowerSeries.map ε (theta F) := by
  ext n
  simp [coeff_theta, coeff_map]

/-- `θ λ_{−X}(z) = −ψ_X(z) λ_{−X}(z)`: TauCeti's generating-series identity, with `θ = X d/dX`. -/
theorem theta_rescale_totalSeries (z : R) :
    theta (rescale (-1 : R) (L.totalSeries z)) =
      -(L.adamsSeries z * rescale (-1 : R) (L.totalSeries z)) := by
  rw [theta_eq_thetaX, mul_comm, L.rescale_totalSeries_mul_adamsSeries, neg_neg]
  rfl

/-- **The ghost series of `σ z` is the Adams series of `z`.** -/
theorem ghostSeries_toWitt (z : R) : ghostSeries (toWitt L z).coeff = L.adamsSeries z := by
  have hE := theta_wittSeries (toWitt L z).coeff
  rw [wittSeries_toWitt, theta_rescale_totalSeries, neg_inj] at hE
  exact ((L.isUnit_rescale_totalSeries z).mul_left_inj.1 hE).symm

/-- **The ghost components of `σ z` are the Adams operations**: `w_n(σ z) = ψⁿ z` for `n ≥ 1`. -/
theorem ghostMap_toWitt (z : R) {n : ℕ} (hn : 0 < n) :
    BigWittVector.ghostMap (toWitt L z) ⟨n, TruncationSet.mem_top.mpr hn⟩ = L.adams n z := by
  rw [BigWittVector.ghostMap_apply, ← L.coeff_adamsSeries, ← ghostSeries_toWitt]
  simp [ghostSeries, hn.ne']

/-- **Naturality**: a morphism of pre-λ structures commutes with `σ`. -/
theorem map_toWitt {L' : PreLambdaStructure S} (f : PreLambdaHom L L') (z : R) :
    toWitt L' (f z) = BigWittVector.map (f : R →+* S) (toWitt L z) := by
  refine wittSeries_injective ?_
  have e : (BigWittVector.map (f : R →+* S) (toWitt L z)).coeff =
      (f : R →+* S) ∘ (toWitt L z).coeff :=
    funext fun n => BigWittVector.coeff_map _ _ _
  rw [e, ← wittSeries_map, wittSeries_toWitt, wittSeries_toWitt, ← f.map_totalSeries]
  ext n
  simp [coeff_rescale, coeff_map]

/-- In `ℤ[M]` with the line-monomial structure every monomial `[m]` goes to `[[m]]`. -/
theorem toWitt_lineMonomial_of (M : Type*) [CommMonoid M] (m : M) :
    toWitt (PreLambdaStructure.lineMonomial M) (MonoidAlgebra.of ℤ M m) =
      teichmuller (MonoidAlgebra.of ℤ M m) :=
  toWitt_of_isLine _ (PreLambdaStructure.isLine_lineMonomial_of m)

end Lambda

/-! ## The logarithmic derivative of an Euler factor -/

section Bell

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **The logarithmic derivative of a local factor.** If the Bell series of `f` at `p` is `1/E`
and `θE = −ψE`, then the Bell series of `f⁻¹ ⋆ D_{v_p} f` is `ψ`. -/
theorem bell_logDeriv_eq {p : ℕ} (hp : p.Prime) {f g : ArithmeticFunction S} {E ψ : S⟦X⟧}
    (hf : bell p f * E = 1) (hE : theta E = -(ψ * E)) (hg : g * f = 1) :
    bell p (g * valDerivation p f) = ψ := by
  have h0 : theta (bell p f * E) = 0 := by
    rw [hf]
    ext n
    rcases n with _ | n <;> simp [coeff_theta, coeff_one]
  rw [theta_mul, hE] at h0
  have h1 : theta (bell p f) * E = ψ * bell p f * E := by linear_combination h0
  have hB : theta (bell p f) = ψ * bell p f :=
    calc theta (bell p f) = theta (bell p f) * E * bell p f := by
            rw [mul_assoc, mul_comm E, hf, mul_one]
      _ = ψ * bell p f * (bell p f * E) := by rw [h1]; ring
      _ = ψ * bell p f := by rw [hf, mul_one]
  rw [bell_mul hp, bell_valDerivation hp, ← theta_eq_thetaX, hB, ← mul_assoc,
    mul_comm (bell p g) ψ, mul_assoc, ← bell_mul hp, hg, bell_one hp.one_lt, mul_one]

/-- **The λ-ring reading**: if the Euler factor of `f` at `p` is `1/ε(λ_{−X}(z))`, the Bell
series of `f⁻¹ ⋆ D_{v_p} f` is `ε(ψ_X(z))`. -/
theorem bell_logDeriv_lambda (L : PreLambdaStructure R) {p : ℕ} (hp : p.Prime) (ε : R →+* S)
    (z : R) {f g : ArithmeticFunction S}
    (hf : bell p f * PowerSeries.map ε (rescale (-1 : R) (L.totalSeries z)) = 1)
    (hg : g * f = 1) :
    bell p (g * valDerivation p f) = PowerSeries.map ε (L.adamsSeries z) := by
  refine bell_logDeriv_eq hp hf ?_ hg
  rw [theta_map, theta_rescale_totalSeries, map_neg, map_mul]

/-- **Traces of powers of Frobenius**: `(f⁻¹ ⋆ D_{v_p} f)(pⁿ) = ε(ψⁿ z)`. -/
theorem logDeriv_apply_prime_pow (L : PreLambdaStructure R) {p : ℕ} (hp : p.Prime)
    (ε : R →+* S) (z : R) {f g : ArithmeticFunction S}
    (hf : bell p f * PowerSeries.map ε (rescale (-1 : R) (L.totalSeries z)) = 1)
    (hg : g * f = 1) (n : ℕ) :
    (g * valDerivation p f) (p ^ n) = ε (L.adams n z) := by
  have h := congrArg (coeff n) (bell_logDeriv_lambda L hp ε z hf hg)
  rwa [coeff_bell, coeff_map, L.coeff_adamsSeries] at h

/-- **The Witt reading**: for an Euler factor `1/E(x)`, the answer is the ghost series of `x`. -/
theorem bell_logDeriv_witt {p : ℕ} (hp : p.Prime) (x : BigWittVector ⊤ S)
    {f g : ArithmeticFunction S} (hf : bell p f * wittSeries x.coeff = 1) (hg : g * f = 1) :
    bell p (g * valDerivation p f) = ghostSeries x.coeff :=
  bell_logDeriv_eq hp hf (theta_wittSeries _) hg

/-- **The Hecke reading**: for the Euler factor `1/(1 − (α + β)X + αβX²)`,
`(f⁻¹ ⋆ D_{v_p} f)(pⁿ) = αⁿ + βⁿ` for `n ≥ 1`. -/
theorem logDeriv_heckePoly {p : ℕ} (hp : p.Prime) (α β : S) {f g : ArithmeticFunction S}
    (hf : bell p f * heckePoly (α + β) (α * β) = 1) (hg : g * f = 1) {n : ℕ} (hn : n ≠ 0) :
    (g * valDerivation p f) (p ^ n) = α ^ n + β ^ n := by
  rw [heckePoly_eq_wittSeries] at hf
  have h := congrArg (coeff n) (bell_logDeriv_witt hp _ hf hg)
  rw [coeff_bell] at h
  rw [h, ghostSeries_add, map_add]
  simp only [ghostSeries, coeff_mk, ite_eq_right hn, ghostPolynomial_teichmuller _ hn]

theorem bell_zeta_mul {p : ℕ} (hp : p.Prime) :
    bell p (ζ : ArithmeticFunction S) * heckePoly (1 + 0) (1 * 0) = 1 := by
  have h : ∀ k, (ζ : ArithmeticFunction S) (p ^ k) = 1 := fun k => by
    rw [natCoe_apply, zeta_apply_ne (pow_ne_zero k hp.ne_zero), Nat.cast_one]
  have hp1 : (ζ : ArithmeticFunction S) p = 1 := by simpa using h 1
  have := bell_mul_heckePoly_of_isMultiplicative (p := p) (c := (0 : S))
    isMultiplicative_zeta.natCast fun e => by rw [h, h, h, hp1]; ring
  rw [hp1] at this
  simpa using this

/-- **von Mangoldt**: `(μ ⋆ D_{v_p} ζ)(pⁿ) = 1` for `n ≥ 1`, the Hecke reading with `α = 1`,
`β = 0`; with `D_log = Σ_p log p · D_{v_p}` this is `Λ(pⁿ) = log p`. -/
theorem logDeriv_zeta {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ((μ : ArithmeticFunction S) * valDerivation p (ζ : ArithmeticFunction S)) (p ^ n) = 1 := by
  rw [logDeriv_heckePoly hp 1 0 (bell_zeta_mul hp) (coe_moebius_mul_coe_zeta) hn, one_pow,
    zero_pow hn, add_zero]

end Bell

end TauTrack.S73.LambdaWitt
