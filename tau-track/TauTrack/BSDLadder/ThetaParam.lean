module

public import TauTrack.BSDLadder.KroneckerTheta
public import TauTrack.BSDLadder.X0ThreeEightyNineCurve

/-!
# A parametrization by theta series of prime level: the weight-20 identity from a table

`X0FortyThreeShells.lean` and `X0FortyThreeCurve.lean` prove the equation of 43a1 for two series
built from theta series of quaternary lattices of level 43: a Kronecker certificate for the
coefficients up to Sturm's bound, then Sturm's theorem in `M₂₀(Γ₀(43))`. Neither step depends on
the level or on the curve; this file states both for a prime level `N`, a family
`lat : ℕ → EvenQuatGram N` and a `Table` of numerical data.

Let `θ_k = Σ r_k(2m) qᵐ ∈ ℤ⟦q⟧` be the theta series of `lat k`. For a table `T` put

* `φ = θ_{i₁} − θ_{i₂}` (`phiZ`),
* `F = Σ c θᵢθⱼ` over `T.cF`, `G = Σ c θᵢθⱼ` over `T.cG` (`FZ`, `GZ`), of weight 4,
* `h = F·θG − G·θF` with `θ = q d/dq` (`hint`), of weight 10,
* `I = 4G³ + b₂G²F + c₄GF² + b₆F³` (`inner`), of weight 12.

`Rel lat T` is the identity `4h² = φ²·F·I` in `ℤ⟦q⟧`. When `F = φ²` it is the Weierstrass equation
`(2y + a₁x + a₃)² = 4x³ + b₂x² + 2b₄x + b₆` (`c₄ = 2b₄`) for `x = G/F` and
`2y + a₁x + a₃ = 2h/(F²φ)`, with `q dx/dq = (φ/2)·(2y + a₁x + a₃)`.

* `Table.Valid lat T`: the tables `T.sh k` are the coefficients of `θ_k` up to `q^M`, the indices
  are in range, and the two kernel checks hold: `B^{M+1}` divides the evaluation `T.eS` of
  `S = 4h² − φ²·F·I` and the `ℓ¹` bound `T.mS` is below `B`.
* `coeffs`: for a valid table, **the identity holds for the coefficients `q⁰, …, q^M`**
  (`Kronecker.Cert`).
* `agree_pairSum`: the coefficients of `Σ c θᵢθⱼ` up to `q^M` from the tables (`T.pairC`).
* `map_pairSum`, `map_phiZ`, `map_hint`: the integral series are `q`-expansions of modular forms
  on `Γ₀(N)` (`pairMF`, `phiMF`, `hMF`; the `E₂` terms of the Serre derivatives cancel).
* `sturm20`, `rel`: for `N` prime and `M ≥ ⌊20(N + 1)/12⌋`, **`Rel lat T` holds** (TauCeti's
  `ModularForm.eq_of_sturm_bound`).

Classical sources: J. Sturm, *On the congruence of modular forms* (1987); B. Mazur and
P. Swinnerton-Dyer, Invent. Math. 25 (1974) (`[memory]`). Templates: `X0FortyThreeShells.lean`,
`X0FortyThreeCurve.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.BSDLadder.ThetaParam

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
  TauTrack.BSDLadder.X0ThreeEightyNine

/-- The numerical data of a parametrization by theta series: tables of the theta series of `K`
lattices up to `q^M`, the coefficients of `F` and `G` on the products `θᵢθⱼ`, the indices of
`φ = θ_{i₁} − θ_{i₂}`, the coefficients `b₂, c₄ = 2b₄, b₆` of the cubic, and the evaluation
base `BB`. -/
structure Table where
  /-- The number of lattices. -/
  K : ℕ
  /-- The tables reach `q^M`. -/
  M : ℕ
  /-- The tables `r_k(2m)`, `m ≤ M`. -/
  sh : ℕ → List ℕ
  /-- The terms `(i, j, c)` of `F`. -/
  cF : List (ℕ × ℕ × ℤ)
  /-- The terms `(i, j, c)` of `G`. -/
  cG : List (ℕ × ℕ × ℤ)
  /-- `φ = θ_{i₁} − θ_{i₂}`. -/
  i₁ : ℕ
  /-- `φ = θ_{i₁} − θ_{i₂}`. -/
  i₂ : ℕ
  /-- The coefficient `b₂` of the cubic. -/
  b₂ : ℤ
  /-- The coefficient `2b₄` of the cubic. -/
  c₄ : ℤ
  /-- The coefficient `b₆` of the cubic. -/
  b₆ : ℤ
  /-- The evaluation base. -/
  BB : ℤ

/-! ## The integral series -/

section Series

variable {N : ℕ} (lat : ℕ → EvenQuatGram N) (T : Table)

/-- `Σ c θᵢθⱼ` over a list of triples `(i, j, c)`. -/
noncomputable def pairSum (l : List (ℕ × ℕ × ℤ)) : ℤ⟦X⟧ :=
  (l.map fun t ↦ C t.2.2 * (Kronecker.thetaZ (lat t.1) * Kronecker.thetaZ (lat t.2.1))).sum

/-- `φ = θ_{i₁} − θ_{i₂}`. -/
noncomputable def phiZ : ℤ⟦X⟧ := Kronecker.thetaZ (lat T.i₁) - Kronecker.thetaZ (lat T.i₂)

/-- `F`, of weight 4. -/
noncomputable def FZ : ℤ⟦X⟧ := pairSum lat T.cF

/-- `G`, of weight 4; `x = G/F`. -/
noncomputable def GZ : ℤ⟦X⟧ := pairSum lat T.cG

/-- `h = F·θG − G·θF` (weight 10): `θx = h/F²`. -/
noncomputable def hint : ℤ⟦X⟧ :=
  FZ lat T * Szpiro.Cartier.theta (GZ lat T) - GZ lat T * Szpiro.Cartier.theta (FZ lat T)

/-- `I = 4G³ + b₂G²F + c₄GF² + b₆F³`. -/
noncomputable def inner : ℤ⟦X⟧ :=
  4 * GZ lat T ^ 3 + C T.b₂ * GZ lat T ^ 2 * FZ lat T + C T.c₄ * GZ lat T * FZ lat T ^ 2 +
    C T.b₆ * FZ lat T ^ 3

/-- **The weight-20 identity** `4h² = φ²·F·I` in `ℤ⟦q⟧`. -/
def Rel : Prop := 4 * hint lat T ^ 2 = phiZ lat T ^ 2 * (FZ lat T * inner lat T)

theorem coeff_phiZ (m : ℕ) : coeff m (phiZ lat T) =
    ((lat T.i₁).lattice.representationNumber (2 * m) : ℤ) -
      (lat T.i₂).lattice.representationNumber (2 * m) := by
  rw [phiZ, map_sub, Kronecker.coeff_thetaZ, Kronecker.coeff_thetaZ]

end Series

/-! ## The numbers of the certificate -/

namespace Table

variable (T : Table)

/-- The coefficients of `Σ c θᵢθⱼ` from the tables. -/
def pairC (l : List (ℕ × ℕ × ℤ)) (n : ℕ) : ℤ :=
  (l.map fun t ↦ t.2.2 * cv (zN (T.sh t.1)) (zN (T.sh t.2.1)) n).sum

/-- `θ_k(B)`, truncated at `q^M`. -/
def E (k : ℕ) : ℤ := packI T.BB (T.sh k)

/-- The `ℓ¹` norm of `θ_k` up to `q^M`. -/
def Mn (k : ℕ) : ℤ := packI 1 (T.sh k)

/-- `(q dθ_k/dq)(B)`, truncated at `q^M`. -/
def DE (k : ℕ) : ℤ := packD T.BB 0 (T.sh k)

/-- The `ℓ¹` norm of `q dθ_k/dq` up to `q^M`. -/
def DM (k : ℕ) : ℤ := packD 1 0 (T.sh k)

/-- The evaluation of `Σ c θᵢθⱼ`. -/
def pairE (l : List (ℕ × ℕ × ℤ)) : ℤ := (l.map fun t ↦ t.2.2 * (T.E t.1 * T.E t.2.1)).sum

/-- The bound of `Σ c θᵢθⱼ`. -/
def pairM (l : List (ℕ × ℕ × ℤ)) : ℤ := (l.map fun t ↦ |t.2.2| * (T.Mn t.1 * T.Mn t.2.1)).sum

/-- The evaluation of `θ(Σ c θᵢθⱼ)`. -/
def pairDE (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2.2 * (T.DE t.1 * T.E t.2.1 + T.E t.1 * T.DE t.2.1)).sum

/-- The bound of `θ(Σ c θᵢθⱼ)`. -/
def pairDM (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2.2| * (T.DM t.1 * T.Mn t.2.1 + T.Mn t.1 * T.DM t.2.1)).sum

/-- The evaluation of `F`. -/
def eF : ℤ := T.pairE T.cF

/-- The evaluation of `G`. -/
def eG : ℤ := T.pairE T.cG

/-- The evaluation of `h = F·θG − G·θF`. -/
def eH : ℤ := T.eF * T.pairDE T.cG - T.eG * T.pairDE T.cF

/-- The evaluation of `φ`. -/
def ePhi : ℤ := T.E T.i₁ - T.E T.i₂

/-- The evaluation of `S = 4h² − φ²·F·(4G³ + b₂G²F + c₄GF² + b₆F³)`. -/
def eS : ℤ :=
  4 * (T.eH * T.eH) - T.ePhi * T.ePhi * (T.eF * (4 * (T.eG * T.eG * T.eG) +
    T.b₂ * (T.eG * T.eG * T.eF) + T.c₄ * (T.eG * (T.eF * T.eF)) + T.b₆ * (T.eF * T.eF * T.eF)))

/-- The bound of `F`. -/
def mF : ℤ := T.pairM T.cF

/-- The bound of `G`. -/
def mG : ℤ := T.pairM T.cG

/-- The bound of `h`. -/
def mH : ℤ := T.mF * T.pairDM T.cG + T.mG * T.pairDM T.cF

/-- The bound of `φ`. -/
def mPhi : ℤ := T.Mn T.i₁ + T.Mn T.i₂

/-- The bound of `S`. -/
def mS : ℤ :=
  |4| * (T.mH * T.mH) + T.mPhi * T.mPhi * (T.mF * (|4| * (T.mG * T.mG * T.mG) +
    |T.b₂| * (T.mG * T.mG * T.mF) + |T.c₄| * (T.mG * (T.mF * T.mF)) +
    |T.b₆| * (T.mF * T.mF * T.mF)))

/-- **A valid table** for the lattices `lat`: the tables are the theta series up to `q^M`, the
indices are in range, `B^{M+1}` divides the evaluation of `S`, and the `ℓ¹` bound of `S` is
below `B`. -/
structure Valid {N : ℕ} (lat : ℕ → EvenQuatGram N) (T : Table) : Prop where
  agree : ∀ k < T.K, AgreeTo T.M (Kronecker.thetaZ (lat k)) (zN (T.sh k))
  length : ∀ k < T.K, (T.sh k).length = T.M + 1
  cF_lt : ∀ t ∈ T.cF, t.1 < T.K ∧ t.2.1 < T.K
  cG_lt : ∀ t ∈ T.cG, t.1 < T.K ∧ t.2.1 < T.K
  i₁_lt : T.i₁ < T.K
  i₂_lt : T.i₂ < T.K
  eS_mod : T.eS % T.BB ^ (T.M + 1) = 0
  mS_lt : T.mS < T.BB

end Table

/-! ## The certificate -/

section Cert

variable {N : ℕ} {lat : ℕ → EvenQuatGram N} {T : Table} (V : T.Valid lat)
include V

/-- The coefficients of `Σ c θᵢθⱼ` up to `q^M`, from the tables. -/
theorem agree_pairSum (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 < T.K ∧ t.2.1 < T.K) :
    AgreeTo T.M (pairSum lat l) (T.pairC l) := by
  induction l with
  | nil =>
    intro n _
    simp [pairSum, Table.pairC]
  | cons t l ih =>
    intro n hn
    have ht := hl t List.mem_cons_self
    have h := ((V.agree _ ht.1).mul (V.agree _ ht.2)) n hn
    have hr := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) n hn
    simp only [pairSum, Table.pairC, List.map_cons, List.sum_cons, map_add, coeff_C_mul] at hr ⊢
    rw [h, hr]

theorem coeff_FZ {n : ℕ} (hn : n ≤ T.M) : coeff n (FZ lat T) = T.pairC T.cF n :=
  agree_pairSum V T.cF V.cF_lt n hn

theorem coeff_GZ {n : ℕ} (hn : n ≤ T.M) : coeff n (GZ lat T) = T.pairC T.cG n :=
  agree_pairSum V T.cG V.cG_lt n hn

theorem cert_th {k : ℕ} (hk : k < T.K) : Cert T.BB T.M (Kronecker.thetaZ (lat k)) (T.E k) (T.Mn k) :=
  cert_of_agree T.BB (V.agree k hk) (V.length k hk)

theorem cert_dth {k : ℕ} (hk : k < T.K) :
    Cert T.BB T.M (Szpiro.Cartier.theta (Kronecker.thetaZ (lat k))) (T.DE k) (T.DM k) :=
  cert_theta_of_agree T.BB (V.agree k hk) (V.length k hk)

omit V in
theorem pairSum_cons (t : ℕ × ℕ × ℤ) (l : List (ℕ × ℕ × ℤ)) :
    pairSum lat (t :: l) =
      C t.2.2 * (Kronecker.thetaZ (lat t.1) * Kronecker.thetaZ (lat t.2.1)) + pairSum lat l := by
  rw [pairSum, pairSum, List.map_cons, List.sum_cons]

theorem cert_pairSum (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 < T.K ∧ t.2.1 < T.K) :
    Cert T.BB T.M (pairSum lat l) (T.pairE l) (T.pairM l) := by
  induction l with
  | nil => exact Cert.zero T.BB T.M
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have h := ((cert_th V ht.1).mul (cert_th V ht.2)).C_mul t.2.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [pairSum_cons, Table.pairE, Table.pairM, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons]
    exact h.add hr

theorem cert_theta_pairSum (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 < T.K ∧ t.2.1 < T.K) :
    Cert T.BB T.M (Szpiro.Cartier.theta (pairSum lat l)) (T.pairDE l) (T.pairDM l) := by
  induction l with
  | nil =>
    have h : Szpiro.Cartier.theta (pairSum lat []) = 0 := by
      have h0 := Szpiro.Cartier.theta_C_mul (0 : ℤ) (0 : ℤ⟦X⟧)
      simpa [pairSum] using h0
    rw [h]
    exact Cert.zero T.BB T.M
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have h := (((cert_dth V ht.1).mul (cert_th V ht.2)).add
      ((cert_th V ht.1).mul (cert_dth V ht.2))).C_mul t.2.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [pairSum_cons, Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul,
      Szpiro.Cartier.theta_mul, Table.pairDE, Table.pairDM, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    exact h.add hr

omit V in
/-- `S = 4h² − φ²·F·I`, written with products of two factors. -/
theorem S_eq : C 4 * (hint lat T * hint lat T) - phiZ lat T * phiZ lat T * (FZ lat T *
      (C 4 * (GZ lat T * GZ lat T * GZ lat T) + C T.b₂ * (GZ lat T * GZ lat T * FZ lat T) +
        C T.c₄ * (GZ lat T * (FZ lat T * FZ lat T)) +
        C T.b₆ * (FZ lat T * FZ lat T * FZ lat T))) =
    4 * hint lat T ^ 2 - phiZ lat T ^ 2 * (FZ lat T * inner lat T) := by
  rw [inner]
  simp only [map_ofNat]
  ring

theorem cert_S : Cert T.BB T.M (4 * hint lat T ^ 2 - phiZ lat T ^ 2 * (FZ lat T * inner lat T))
    T.eS T.mS := by
  have hF : Cert T.BB T.M (FZ lat T) T.eF T.mF := cert_pairSum V T.cF V.cF_lt
  have hG : Cert T.BB T.M (GZ lat T) T.eG T.mG := cert_pairSum V T.cG V.cG_lt
  have hDF : Cert T.BB T.M (Szpiro.Cartier.theta (FZ lat T)) (T.pairDE T.cF) (T.pairDM T.cF) :=
    cert_theta_pairSum V T.cF V.cF_lt
  have hDG : Cert T.BB T.M (Szpiro.Cartier.theta (GZ lat T)) (T.pairDE T.cG) (T.pairDM T.cG) :=
    cert_theta_pairSum V T.cG V.cG_lt
  have hH : Cert T.BB T.M (hint lat T) T.eH T.mH := (hF.mul hDG).sub (hG.mul hDF)
  have hP : Cert T.BB T.M (phiZ lat T) T.ePhi T.mPhi :=
    (cert_th V V.i₁_lt).sub (cert_th V V.i₂_lt)
  have h1 := ((hG.mul hG).mul hG).C_mul 4
  have h2 := ((hG.mul hG).mul hF).C_mul T.b₂
  have h3 := (hG.mul (hF.mul hF)).C_mul T.c₄
  have h4 := ((hF.mul hF).mul hF).C_mul T.b₆
  rw [← S_eq]
  exact ((hH.mul hH).C_mul 4).sub ((hP.mul hP).mul (hF.mul (((h1.add h2).add h3).add h4)))

/-- **The weight-20 identity for the coefficients `q⁰, …, q^M`.** -/
theorem coeffs : ∀ n ≤ T.M,
    coeff n (4 * hint lat T ^ 2) = coeff n (phiZ lat T ^ 2 * (FZ lat T * inner lat T)) := by
  intro n hn
  have h := (cert_S V).coeff_eq_zero V.eS_mod V.mS_lt n hn
  rw [map_sub, sub_eq_zero] at h
  exact h

end Cert

/-! ## Modular forms on `Γ₀(N)` -/

noncomputable section Forms

variable {N : ℕ} [NeZero N] (lat : ℕ → EvenQuatGram N) (T : Table)

/-- `Γ₀(N)` in `GL₂(ℝ)`. -/
abbrev Γ (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (mapGL ℝ)

omit [NeZero N] in
theorem Γ_le : Γ N ≤ 𝒮ℒ := Subgroup.map_le_range _ _

theorem isQNice {k : ℤ} (f : ModularForm (Γ N) k) : IsQNice ⇑f where
  per := SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0_map N)
  hol := f.holo'
  bdd := ModularFormClass.bdd_at_infty f

theorem qExpansion_eq_qExpansionAt {k : ℤ} (f : ModularForm (Γ N) k) :
    qExpansion 1 f = qExpansionAt 1 f := by
  rw [qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

theorem qExpansion_mul' {a b : ℤ} (f : ModularForm (Γ N) a) (g : ModularForm (Γ N) b) :
    qExpansion 1 (f.mul g) = qExpansion 1 f * qExpansion 1 g :=
  ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_Gamma0_map N) f g

/-- `θᵢθⱼ`, of weight 4. -/
def tt (i j : ℕ) : ModularForm (Γ N) 4 :=
  ModularForm.mcast (by norm_num) ((lat i).thetaForm.mul (lat j).thetaForm)

theorem qExpansion_tt (i j : ℕ) :
    qExpansion 1 (tt lat i j) =
      qExpansion 1 (lat i).thetaForm * qExpansion 1 (lat j).thetaForm := by
  rw [tt, ModularForm.qExpansion_mcast, qExpansion_mul']

/-- `Σ c θᵢθⱼ` as a modular form of weight 4. -/
def pairMF (l : List (ℕ × ℕ × ℤ)) : ModularForm (Γ N) 4 :=
  (l.map fun t ↦ (t.2.2 : ℂ) • tt lat t.1 t.2.1).sum

theorem map_pairSum (l : List (ℕ × ℕ × ℤ)) :
    PowerSeries.map (Int.castRingHom ℂ) (pairSum lat l) = qExpansion 1 (pairMF lat l) := by
  induction l with
  | nil =>
    rw [pairSum, pairMF, List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, map_zero,
      qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    rw [pairSum, pairMF, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons] at *
    rw [map_add, ih, qExpansion_eq_qExpansionAt (_ + _), map_add, map_smul,
      ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt, qExpansion_tt, map_mul,
      map_mul, map_C, Kronecker.map_thetaZ, Kronecker.map_thetaZ, smul_eq_C_mul]
    simp

/-- `F`, of weight 4. -/
def FF : ModularForm (Γ N) 4 := pairMF lat T.cF

/-- `G`, of weight 4. -/
def GG : ModularForm (Γ N) 4 := pairMF lat T.cG

theorem map_FZ : PowerSeries.map (Int.castRingHom ℂ) (FZ lat T) = qExpansion 1 (FF lat T) :=
  map_pairSum lat T.cF

theorem map_GZ : PowerSeries.map (Int.castRingHom ℂ) (GZ lat T) = qExpansion 1 (GG lat T) :=
  map_pairSum lat T.cG

/-- `φ = θ_{i₁} − θ_{i₂}`, of weight 2. -/
def phiMF : ModularForm (Γ N) 2 := (lat T.i₁).thetaForm - (lat T.i₂).thetaForm

theorem map_phiZ :
    PowerSeries.map (Int.castRingHom ℂ) (phiZ lat T) = qExpansion 1 (phiMF lat T) := by
  rw [phiZ, map_sub, Kronecker.map_thetaZ, Kronecker.map_thetaZ, phiMF,
    qExpansion_eq_qExpansionAt ((lat T.i₁).thetaForm - (lat T.i₂).thetaForm), map_sub,
    ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt]

/-- `h = F·ϑ₄G − G·ϑ₄F`, of weight 10. -/
def hMF : ModularForm (Γ N) 10 :=
  ModularForm.mcast (by norm_num)
      ((FF lat T).mul (Derivative.serreDerivativeMF 4 (GG lat T) Γ_le)) -
    ModularForm.mcast (by norm_num)
      ((GG lat T).mul (Derivative.serreDerivativeMF 4 (FF lat T) Γ_le))

open Derivative in
theorem coe_hMF : ⇑(hMF lat T) = ⇑(FF lat T) * D ⇑(GG lat T) - ⇑(GG lat T) * D ⇑(FF lat T) := by
  funext τ
  simp only [hMF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change FF lat T τ * serreDerivative 4 (GG lat T) τ - GG lat T τ * serreDerivative 4 (FF lat T) τ
    = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_hMF : qExpansion 1 (hMF lat T) =
    qExpansion 1 (FF lat T) * TauTrack.theta (qExpansion 1 (GG lat T)) -
      qExpansion 1 (GG lat T) * TauTrack.theta (qExpansion 1 (FF lat T)) := by
  have hf := isQNice (FF lat T)
  have hg := isQNice (GG lat T)
  rw [coe_hMF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_hint :
    PowerSeries.map (Int.castRingHom ℂ) (hint lat T) = qExpansion 1 (hMF lat T) := by
  rw [hint, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_FZ, map_GZ, qExpansion_hMF, X0ThirtySeven.cartier_theta_eq,
    X0ThirtySeven.cartier_theta_eq]

/-! ## The weight-20 identity -/

/-- `I = 4G³ + b₂G²F + c₄GF² + b₆F³`, of weight 12. -/
def iMF : ModularForm (Γ N) 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) ((GG lat T).mul ((GG lat T).mul (GG lat T))) +
    (T.b₂ : ℂ) • ModularForm.mcast (by norm_num) (((GG lat T).mul (GG lat T)).mul (FF lat T)) +
    (T.c₄ : ℂ) • ModularForm.mcast (by norm_num) ((GG lat T).mul ((FF lat T).mul (FF lat T))) +
    (T.b₆ : ℂ) • ModularForm.mcast (by norm_num) ((FF lat T).mul ((FF lat T).mul (FF lat T)))

/-- `4h²`. -/
def lhs20 : ModularForm (Γ N) 20 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) ((hMF lat T).mul (hMF lat T))

/-- `φ²·F·I`. -/
def rhs20 : ModularForm (Γ N) 20 :=
  ModularForm.mcast (by norm_num)
    (((phiMF lat T).mul (phiMF lat T)).mul ((FF lat T).mul (iMF lat T)))

theorem qExpansion_lhs20 : qExpansion 1 (lhs20 lat T) =
    PowerSeries.map (Int.castRingHom ℂ) (4 * hint lat T ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs20, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_hint, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_iMF :
    qExpansion 1 (iMF lat T) = PowerSeries.map (Int.castRingHom ℂ) (inner lat T) := by
  rw [qExpansion_eq_qExpansionAt, iMF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', smul_eq_C_mul, map_ofNat C]
  simp only [inner, map_mul, map_add, map_pow, map_ofNat, map_FZ, map_GZ, PowerSeries.map_C]
  simp only [eq_intCast]
  ring

theorem qExpansion_rhs20 : qExpansion 1 (rhs20 lat T) =
    PowerSeries.map (Int.castRingHom ℂ) (phiZ lat T ^ 2 * (FZ lat T * inner lat T)) := by
  rw [rhs20, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',
    qExpansion_mul', qExpansion_iMF, map_mul, map_mul, map_pow, map_phiZ, map_FZ]
  ring

omit [NeZero N] in
theorem card_quotient_Γ (hN : N.Prime) : Nat.card (𝒮ℒ ⧸ (Γ N).subgroupOf 𝒮ℒ) = N + 1 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, Gamma0_prime_index N hN]

variable {lat T}

/-- **The weight-20 identity `4h² = φ²·F·I` in `M₂₀(Γ₀(N))`**, `N` prime, by Sturm's bound, from
the coefficients `q⁰, …, q^M` with `M ≥ ⌊20(N + 1)/12⌋`. -/
theorem sturm20 (hN : N.Prime) (hM : ((20 : ℤ) * ((N + 1 : ℕ) : ℤ)).toNat / 12 ≤ T.M)
    (hc : ∀ n ≤ T.M,
      coeff n (4 * hint lat T ^ 2) = coeff n (phiZ lat T ^ 2 * (FZ lat T * inner lat T))) :
    lhs20 lat T = rhs20 lat T := by
  have hw : (Γ N).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 N
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ hN] at hi
  rw [hw, qExpansion_lhs20, qExpansion_rhs20, coeff_map, coeff_map, hc i (hi.trans hM)]

/-- **The weight-20 identity `4h² = φ²·F·(4G³ + b₂G²F + c₄GF² + b₆F³)` in `ℤ⟦q⟧`**, for a valid
table that reaches Sturm's bound of `M₂₀(Γ₀(N))`, `N` prime. -/
theorem rel (hN : N.Prime) (V : T.Valid lat)
    (hM : ((20 : ℤ) * ((N + 1 : ℕ) : ℤ)).toNat / 12 ≤ T.M) : Rel lat T := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← qExpansion_lhs20, ← qExpansion_rhs20, sturm20 hN hM (coeffs V)]

end Forms

end TauTrack.BSDLadder.ThetaParam
