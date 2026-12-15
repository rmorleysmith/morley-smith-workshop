/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.Cert37bShells
import TauTrack.S52.ThetaRelation37
import TauTrack.Heegner.Level37Identities

/-!
# Certified level-37 modular-form identities for the 37b1 denominator bridge and base point

Constructs two weight-12 modular forms `MA_scaledF` and `MC_scaledF` in `M₁₂(Γ₀(37))` (built
solely from `gramA..C.thetaForm`, `e4F`, and `etaForm 8..12`) and proves three identities on
`Γ₀(37)` by Sturm's bound and Kronecker certificates:

* `sturm16_MA` (weight 16, Sturm bound 50):
  `FbF · MA_scaledF = denA · GbF · (η₁₁ + 2η₁₀ + η₉)`, certifying
  `A_t = x_b · (t + 1)² = (MA_scaledF / denA) / η₉`.
* `sturm22_MC` (weight 22, Sturm bound 69):
  `FbF² · phibF · MC_scaledF = 2 · denC · hbF · (η₁₁ + 3η₁₀ + 3η₉ + η₈)`, certifying
  `(2y_b + 1) · (t + 1)³ = (MC_scaledF / denC) / η₈`.
* `sturm24_tauQ` (weight 24, Sturm bound 76):
  `GbF · φ² · (φ² η₂ + (g₄ − 4φ²) η₁ + (g₄ − 5φ²) η₀) + FbF · (−(g₄φ² + 4φ⁴) η₂ + (g₄² − 28g₄φ² + 33φ⁴) η₁ − (8g₄φ² + 293φ⁴) η₀) = 0`,
  expressing `x_b` rationally in `(x_a, t)` so that `x_b(τ_Q) = (−27 − √−7)/8` follows directly
  from `Heegner.Level37.XY_tauQ37` and `etaSq_tauQ37`.
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

noncomputable section

namespace TauTrack.HeegnerDenom

open TauTrack.S52 TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
  TauTrack.BSDLadder.X0ThirtySevenB TauTrack.Heegner.Level37

/-! ## Modular form powers and `q`-expansions on `Γ₀(37)` -/

/-- `f ^ n` as a modular form of weight `n * k` on `Γ₀(37)`. -/
def mfPow37 {k : ℤ} (f : ModularForm Γ₃₇ k) : (n : ℕ) → ModularForm Γ₃₇ (n * k)
  | 0 => ModularForm.mcast (by simp) (1 : ModularForm Γ₃₇ 0)
  | n + 1 => ModularForm.mcast (by push_cast; ring) ((mfPow37 f n).mul f)

theorem qExpansion_mfPow37 {k : ℤ} (f : ModularForm Γ₃₇ k) (n : ℕ) :
    qExpansion 1 (mfPow37 f n) = (qExpansion 1 f) ^ n := by
  induction n with
  | zero =>
    rw [mfPow37, ModularForm.qExpansion_mcast, pow_zero]
    ext m
    have h1 := UpperHalfPlane.qExpansion_coeff_unique (f := (1 : ModularForm Γ₃₇ 0))
      (c := fun m ↦ if m = 0 then (1 : ℂ) else 0) zero_lt_one
      (ModularFormClass.analyticAt_cuspFunction_zero _ zero_lt_one
        (one_mem_strictPeriods_Gamma0_map 37))
      (fun τ ↦ by
        have h : (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else 0) •
            Function.Periodic.qParam 1 (τ : ℂ) ^ m) =
            fun m ↦ if m = 0 then 1 else 0 := by
          funext m; split_ifs with h0 <;> simp [h0]
        rw [h]
        exact hasSum_ite_eq 0 (1 : ℂ)) m
    rw [← h1, coeff_one]
  | succ n ih =>
    rw [mfPow37, ModularForm.qExpansion_mcast, qExpansion_mul37, ih, pow_succ]

theorem qExpansion_add37 {k : ℤ} (f g : ModularForm Γ₃₇ k) :
    qExpansion 1 ⇑(f + g) = qExpansion 1 f + qExpansion 1 g := by
  rw [qExpansion_eq_qExpansionAt (f + g), map_add, ← qExpansion_eq_qExpansionAt,
    ← qExpansion_eq_qExpansionAt]

theorem qExpansion_sub37 {k : ℤ} (f g : ModularForm Γ₃₇ k) :
    qExpansion 1 ⇑(f - g) = qExpansion 1 f - qExpansion 1 g := by
  rw [qExpansion_eq_qExpansionAt (f - g), map_sub, ← qExpansion_eq_qExpansionAt,
    ← qExpansion_eq_qExpansionAt]

theorem qExpansion_smul37 {k : ℤ} (c : ℂ) (f : ModularForm Γ₃₇ k) :
    qExpansion 1 ⇑(c • f) = C c * qExpansion 1 f := by
  rw [qExpansion_eq_qExpansionAt (c • f), map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]

theorem qExpansion_neg37 {k : ℤ} (f : ModularForm Γ₃₇ k) :
    qExpansion 1 ⇑(-f) = -qExpansion 1 f := by
  rw [qExpansion_eq_qExpansionAt (-f), map_neg, ← qExpansion_eq_qExpansionAt]

/-- `phi2 = 2 * tC - tA - tB` from `θ_A + θ_B = θ_C + θ_D`. -/
theorem phi2_eq_sub : phi2 = C 2 * tC - tA - tB := by
  have hrel : qExpansion 1 ⇑(gramA.thetaForm + gramB.thetaForm) =
      qExpansion 1 ⇑(gramC.thetaForm + gramD.thetaForm) :=
    congrArg (qExpansion 1) (funext thetaForm_add_eq)
  rw [qExpansion_add37, qExpansion_add37, ← map_thetaZ, ← map_thetaZ, ← map_thetaZ, ← map_thetaZ,
    ← map_add, ← map_add] at hrel
  have hint : tA + tB = tC + tD :=
    PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective hrel
  rw [phi2]
  have : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := by simp
  rw [this]
  linear_combination hint

/-- `g4` in `pairSum37` form. -/
def cG4 : List (ℕ × ℕ × ℤ) :=
  [(0, 0, -9), (0, 1, 11), (0, 2, 3), (1, 1, -1), (1, 2, 3), (2, 2, -3)]

theorem g4_eq_pairSum37 : g4 = pairSum37 cG4 := by
  simp only [g4, pairSum37, cG4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    th37, lat37, tA, tB, tC, add_zero]
  simp only [map_neg, map_ofNat, map_one]
  ring

/-! ## Weight-12 basis of `M₁₂(Γ₀(37))` -/

/-- Basis element of `M₁₂(Γ₀(37))` built from `E₄`, `φ`, `φ_b`, `θ_A`, and `η_{a, 12-a}`. -/
inductive Basis12Item
  | monom (e i j k : ℕ) (h : 4 * e + 2 * i + 2 * j + 2 * k = 12)
  | eta (a : ℕ) (ha : a ≤ 12)

/-- The modular form of weight 12 attached to a `Basis12Item`. -/
def basis12ItemMF : Basis12Item → ModularForm Γ₃₇ 12
  | .monom e i j k h =>
    ModularForm.mcast (b := 12) (by omega)
      (((mfPow37 e4F e).mul (mfPow37 phiF i)).mul ((mfPow37 phibF j).mul (mfPow37 gramA.thetaForm k)))
  | .eta a ha => etaForm a (12 - a) (by omega)

/-- The integral power series attached to a `Basis12Item`. -/
def basis12ItemPS : Basis12Item → ℤ⟦X⟧
  | .monom e i j k _ => e4Z ^ e * phi2 ^ i * (phib2 ^ j * tA ^ k)
  | .eta a _ => etaSeries a (12 - a)

theorem map_basis12Item (item : Basis12Item) :
    PowerSeries.map (Int.castRingHom ℂ) (basis12ItemPS item) = qExpansion 1 (basis12ItemMF item) := by
  cases item with
  | monom e i j k h =>
    simp only [basis12ItemPS, basis12ItemMF, ModularForm.qExpansion_mcast, qExpansion_mul37,
      qExpansion_mfPow37, map_mul, map_pow, map_e4Z, map_phi2F, map_phib2]
    rw [tA, map_thetaZ]
  | eta a ha =>
    simp only [basis12ItemPS, basis12ItemMF]
    exact map_etaSeries a (12 - a) (by omega)

/-- Linear combination of `Basis12Item`s as a modular form of weight 12. -/
def basis12MF (l : List (Basis12Item × ℤ)) : ModularForm Γ₃₇ 12 :=
  (l.map fun t ↦ (t.2 : ℂ) • basis12ItemMF t.1).sum

/-- Linear combination of `Basis12Item`s as an integral power series. -/
def basis12PS (l : List (Basis12Item × ℤ)) : ℤ⟦X⟧ :=
  (l.map fun t ↦ C t.2 * basis12ItemPS t.1).sum

theorem map_basis12 (l : List (Basis12Item × ℤ)) :
    PowerSeries.map (Int.castRingHom ℂ) (basis12PS l) = qExpansion 1 (basis12MF l) := by
  induction l with
  | nil =>
    simp only [basis12PS, basis12MF, List.map_nil, List.sum_nil, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    simp only [basis12PS, basis12MF, List.map_cons, List.sum_cons, map_add, map_mul, map_C] at ih ⊢
    rw [ih, qExpansion_add37 ((t.2 : ℂ) • basis12ItemMF t.1) _,
      qExpansion_smul37 (t.2 : ℂ) (basis12ItemMF t.1), map_basis12Item]
    simp

/-! ## Kronecker evaluation of `basis12PS` and `pairSum37` at arbitrary `N ≤ 76` -/

def E_N (B : ℤ) (N k : ℕ) : ℤ := packI B ((sh76 k).take (N + 1))
def M_N (N k : ℕ) : ℤ := packI 1 ((sh76 k).take (N + 1))
def DE_N (B : ℤ) (N k : ℕ) : ℤ := packD B 0 ((sh76 k).take (N + 1))
def DM_N (N k : ℕ) : ℤ := packD 1 0 ((sh76 k).take (N + 1))
def eE4_N (B : ℤ) (N : ℕ) : ℤ := packI B (e4L76.take (N + 1))
def mE4_N (N : ℕ) : ℤ := packI 1 (e4L76.take (N + 1))
def ePa_N (B : ℤ) (N : ℕ) : ℤ := 2 * E_N B N 2 - E_N B N 0 - E_N B N 1
def mPa_N (N : ℕ) : ℤ := 2 * M_N N 2 + M_N N 0 + M_N N 1
def ePb_N (B : ℤ) (N : ℕ) : ℤ := E_N B N 0 - E_N B N 1
def mPb_N (N : ℕ) : ℤ := M_N N 0 + M_N N 1

theorem cert_phi2_N (B : ℤ) {N : ℕ} (hN : N ≤ 76) :
    Cert B N phi2 (ePa_N B N) (mPa_N N) := by
  rw [phi2_eq_sub, ePa_N, mPa_N]
  have hC : Cert B N (C 2 * tC) (2 * E_N B N 2) (2 * M_N N 2) := by
    simpa [th37, lat37, tC, E_N, M_N] using (cert_th_N B hN 2).C_mul 2
  have hA : Cert B N tA (E_N B N 0) (M_N N 0) := cert_th_N B hN 0
  have hB : Cert B N tB (E_N B N 1) (M_N N 1) := cert_th_N B hN 1
  exact (hC.sub hA).sub hB

theorem cert_phib2_N (B : ℤ) {N : ℕ} (hN : N ≤ 76) :
    Cert B N phib2 (ePb_N B N) (mPb_N N) := by
  rw [phib2_eq, ePb_N, mPb_N]
  exact (cert_th_N B hN 0).sub (cert_th_N B hN 1)

def basis12ItemE (B : ℤ) (N : ℕ) : Basis12Item → ℤ
  | .monom e i j k _ =>
    mulMod B N
      (mulMod B N (powMod B N (eE4_N B N) e) (powMod B N (ePa_N B N) i))
      (mulMod B N (powMod B N (ePb_N B N) j) (powMod B N (E_N B N 0) k))
  | .eta a _ => evEta B N a (12 - a)

def basis12ItemM (N : ℕ) : Basis12Item → ℤ
  | .monom e i j k _ =>
    (mE4_N N ^ e * mPa_N N ^ i) * (mPb_N N ^ j * M_N N 0 ^ k)
  | .eta a _ => nuEta N a (12 - a)

theorem cert_basis12Item (B : ℤ) {N : ℕ} (hN : N ≤ 76) (item : Basis12Item)
    (heta : ∀ a ha, item = .eta a ha → 37 - 3 * a ≤ N) :
    Cert B N (basis12ItemPS item) (basis12ItemE B N item) (basis12ItemM N item) := by
  cases item with
  | monom e i j k h =>
    simp only [basis12ItemPS, basis12ItemE, basis12ItemM]
    have h1 := cert_mulMod (cert_powMod (cert_e4Z_N B hN) e) (cert_powMod (cert_phi2_N B hN) i)
    have h2 := cert_mulMod (cert_powMod (cert_phib2_N B hN) j) (cert_powMod (cert_th_N B hN 0) k)
    exact cert_mulMod h1 h2
  | eta a ha =>
    simp only [basis12ItemPS, basis12ItemE, basis12ItemM]
    exact cert_etaSeries B (heta a ha rfl) hN

def basis12E (B : ℤ) (N : ℕ) (l : List (Basis12Item × ℤ)) : ℤ :=
  (l.foldl (fun acc t ↦ (acc + t.2 * basis12ItemE B N t.1) % B ^ (N + 1)) 0)

def basis12M (N : ℕ) (l : List (Basis12Item × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2| * basis12ItemM N t.1).sum

private theorem cert_basis12_aux (B : ℤ) {N : ℕ} (hN : N ≤ 76) (l : List (Basis12Item × ℤ))
    (heta : ∀ x ∈ l, ∀ a ha, x.1 = .eta a ha → 37 - 3 * a ≤ N)
    {S0 : ℤ⟦X⟧} {e0 m0 : ℤ} (h0 : Cert B N S0 e0 m0) :
    Cert B N (S0 + basis12PS l)
      (l.foldl (fun acc t ↦ (acc + t.2 * basis12ItemE B N t.1) % B ^ (N + 1)) e0)
      (m0 + basis12M N l) := by
  induction l generalizing S0 e0 m0 with
  | nil =>
    simpa [basis12PS, basis12M] using h0
  | cons t l ih =>
    have ht : Cert B N (C t.2 * basis12ItemPS t.1) (t.2 * basis12ItemE B N t.1)
        (|t.2| * basis12ItemM N t.1) :=
      (cert_basis12Item B hN t.1 (fun a ha h ↦ heta t (by simp) a ha h)).C_mul t.2
    have hstep := cert_emod (h0.add ht)
    have hrec := ih (fun x hx ↦ heta x (by simp [hx])) hstep
    simpa only [basis12PS, basis12M, List.map_cons, List.sum_cons, List.foldl_cons, add_assoc] using hrec

theorem cert_basis12 (B : ℤ) {N : ℕ} (hN : N ≤ 76) (l : List (Basis12Item × ℤ))
    (heta : ∀ x ∈ l, ∀ a ha, x.1 = .eta a ha → 37 - 3 * a ≤ N) :
    Cert B N (basis12PS l) (basis12E B N l) (basis12M N l) := by
  have h := cert_basis12_aux B hN l heta (Cert.zero B N)
  simpa only [zero_add, basis12E] using h

def pairE_N (B : ℤ) (N : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2.2 * mulMod B N (E_N B N t.1) (E_N B N t.2.1)).sum % B ^ (N + 1)

def pairM_N (N : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2.2| * (M_N N t.1 * M_N N t.2.1)).sum

def pairDE_N (B : ℤ) (N : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2.2 * (mulMod B N (DE_N B N t.1) (E_N B N t.2.1) +
    mulMod B N (E_N B N t.1) (DE_N B N t.2.1))).sum % B ^ (N + 1)

def pairDM_N (N : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2.2| * (DM_N N t.1 * M_N N t.2.1 + M_N N t.1 * DM_N N t.2.1)).sum

theorem cert_pairSum37_N (B : ℤ) {N : ℕ} (hN : N ≤ 76) (l : List (ℕ × ℕ × ℤ)) :
    Cert B N (pairSum37 l) (pairE_N B N l) (pairM_N N l) := by
  apply cert_emod
  induction l with
  | nil => exact Cert.zero B N
  | cons t l ih =>
    have h := (cert_mulMod (cert_th_N B hN t.1) (cert_th_N B hN t.2.1)).C_mul t.2.2
    rw [pairSum37_cons, pairM_N, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact h.add ih

theorem cert_theta_pairSum37_N (B : ℤ) {N : ℕ} (hN : N ≤ 76) (l : List (ℕ × ℕ × ℤ)) :
    Cert B N (Szpiro.Cartier.theta (pairSum37 l)) (pairDE_N B N l) (pairDM_N N l) := by
  apply cert_emod
  induction l with
  | nil =>
    have h : Szpiro.Cartier.theta (pairSum37 []) = 0 := theta_zero
    rw [h]
    exact Cert.zero B N
  | cons t l ih =>
    have h := ((cert_mulMod (cert_dth_N B hN t.1) (cert_th_N B hN t.2.1)).add
      (cert_mulMod (cert_th_N B hN t.1) (cert_dth_N B hN t.2.1))).C_mul t.2.2
    rw [pairSum37_cons, Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul,
      Szpiro.Cartier.theta_mul, pairDM_N, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons]
    exact h.add ih

/-! ## Certificate 1: `M_A` (weight 16, Sturm bound 50) -/

/-- Scaling denominator of `M_A`. -/
def denA : ℤ := 1841176116864000

/-- Coefficients of `denA · M_A` in the weight-12 basis. -/
def cMA : List (Basis12Item × ℤ) := [
  (.monom 0 0 0 6 (by decide), 380148188716246320),
  (.monom 0 0 1 5 (by decide), 661421696365324530754),
  (.monom 0 0 2 4 (by decide), -2181240739056951094644),
  (.monom 0 0 3 3 (by decide), 1555764270154699698067),
  (.monom 0 0 4 2 (by decide), -225762623771199470623),
  (.monom 0 0 5 1 (by decide), 1690338169703632650),
  (.monom 0 0 6 0 (by decide), 420399851888388900),
  (.monom 0 1 0 5 (by decide), -617936902366257465180),
  (.monom 0 1 1 4 (by decide), 1511452282401279281865),
  (.monom 0 1 2 3 (by decide), -1043851047116699238390),
  (.monom 0 1 3 2 (by decide), 231051407351266736340),
  (.monom 0 1 4 1 (by decide), -14350051122916308375),
  (.monom 0 1 5 0 (by decide), -3067862655310812000),
  (.monom 0 2 0 4 (by decide), 50974848611669679654),
  (.monom 0 2 1 3 (by decide), -271290446163129133475),
  (.monom 0 2 2 2 (by decide), 242075835582114538129),
  (.monom 0 2 3 1 (by decide), -53556335559393132720),
  (.monom 0 2 4 0 (by decide), 2252887857811865100),
  (.monom 0 3 0 3 (by decide), 3776226397928197950),
  (.monom 0 3 1 2 (by decide), 19537508612955586380),
  (.monom 0 3 2 1 (by decide), -17843123893980287625),
  (.monom 0 3 3 0 (by decide), 1868651839206664875),
  (.monom 1 0 0 4 (by decide), -380458672275699000),
  (.monom 1 0 1 3 (by decide), 701925488584551920),
  (.monom 1 0 2 2 (by decide), -314905372862768690),
  (.monom 1 1 0 3 (by decide), 633661491124644936),
  (.monom 1 1 1 2 (by decide), -482712611523265722),
  (.monom 2 0 0 2 (by decide), 310507518869280),
  (.monom 2 0 1 1 (by decide), -266807066070210),
  (.monom 2 1 0 1 (by decide), -23720492852700),
  (.monom 2 1 1 0 (by decide), 9930257919225),
  (.monom 3 0 0 0 (by decide), -23959416600),
  (.eta 12 (by decide), 1523168990937600),
  (.eta 11 (by decide), -23399933960371200),
  (.eta 10 (by decide), 105002613822988800),
  (.eta 9 (by decide), -617641956365107200),
  (.eta 8 (by decide), 1070914786808640000)
]

/-- `denA · M_A ∈ M₁₂(Γ₀(37))`. -/
def MA_scaledF : ModularForm Γ₃₇ 12 := basis12MF cMA

/-- Integral `q`-expansion of `denA · M_A`. -/
def MA_scaledPS : ℤ⟦X⟧ := basis12PS cMA

theorem map_MA_scaled : PowerSeries.map (Int.castRingHom ℂ) MA_scaledPS = qExpansion 1 MA_scaledF :=
  map_basis12 cMA

/-- `η_{11,1} + 2η_{10,2} + η_{9,3} ∈ M₁₂(Γ₀(37))`. -/
def D2F : ModularForm Γ₃₇ 12 :=
  etaForm 11 1 (by norm_num) + (2 : ℂ) • etaForm 10 2 (by norm_num) + etaForm 9 3 (by norm_num)

def D2PS : ℤ⟦X⟧ := etaSeries 11 1 + C 2 * etaSeries 10 2 + etaSeries 9 3

theorem map_D2 : PowerSeries.map (Int.castRingHom ℂ) D2PS = qExpansion 1 D2F := by
  rw [D2PS, D2F, map_add, map_add, map_mul, map_C,
    qExpansion_add37, qExpansion_add37, qExpansion_smul37,
    map_etaSeries 11 1 rfl, map_etaSeries 10 2 rfl, map_etaSeries 9 3 rfl]
  simp

private def B50 : ℤ := 2 ^ 224
private def eS16 : ℤ :=
  mulMod B50 50 (pairE_N B50 50 cFb) (basis12E B50 50 cMA) -
    denA * mulMod B50 50 (pairE_N B50 50 cGb)
      (evEta B50 50 11 1 + 2 * evEta B50 50 10 2 + evEta B50 50 9 3)
private def mS16 : ℤ :=
  pairM_N 50 cFb * basis12M 50 cMA +
    |denA| * (pairM_N 50 cGb * (nuEta 50 11 1 + |2| * nuEta 50 10 2 + nuEta 50 9 3))

set_option maxRecDepth 200000 in
private theorem eS16_mod : eS16 % B50 ^ 51 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem mS16_lt : mS16 < B50 := by decide +kernel

private theorem cert_S16 :
    Cert B50 50 (Fb * MA_scaledPS - C denA * (Gb * D2PS)) eS16 mS16 := by
  have hMA : Cert B50 50 MA_scaledPS (basis12E B50 50 cMA) (basis12M 50 cMA) :=
    cert_basis12 B50 (by norm_num) cMA (fun _ _ _ _ _ ↦ by omega)
  have hD2 : Cert B50 50 D2PS (evEta B50 50 11 1 + 2 * evEta B50 50 10 2 + evEta B50 50 9 3)
      (nuEta 50 11 1 + |2| * nuEta 50 10 2 + nuEta 50 9 3) :=
    ((cert_etaSeries B50 (by norm_num) (by norm_num)).add
      ((cert_etaSeries B50 (by norm_num) (by norm_num)).C_mul 2)).add
      (cert_etaSeries B50 (by norm_num) (by norm_num))
  exact (cert_mulMod (cert_pairSum37_N B50 (N := 50) (by norm_num) cFb) hMA).sub
    ((cert_mulMod (cert_pairSum37_N B50 (N := 50) (by norm_num) cGb) hD2).C_mul denA)

/-- **Weight-16 Sturm identity**: `FbF · MA_scaledF = denA · GbF · (η₁₁ + 2η₁₀ + η₉)` in `M₁₆(Γ₀(37))`. -/
theorem sturm16_MA :
    ModularForm.mcast (b := 16) (by norm_num) (FbF.mul MA_scaledF) =
      (denA : ℂ) • ModularForm.mcast (b := 16) (by norm_num) (GbF.mul D2F) := by
  have hw : Γ₃₇.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 37
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₃₇] at hi
  have hi50 : i ≤ 50 := by simpa using hi
  rw [hw, ModularForm.qExpansion_mcast, qExpansion_smul37, ModularForm.qExpansion_mcast,
    qExpansion_mul37, qExpansion_mul37, ← map_Fb, ← map_MA_scaled, ← map_Gb, ← map_D2]
  have h0 := cert_S16.coeff_eq_zero eS16_mod mS16_lt i hi50
  rw [map_sub, sub_eq_zero] at h0
  have hC : C (denA : ℂ) = PowerSeries.map (Int.castRingHom ℂ) (C denA) := by simp
  rw [← map_mul, ← map_mul, hC, ← map_mul, coeff_map, coeff_map]
  exact congrArg (Int.castRingHom ℂ) h0

/-- Pointwise form of `sturm16_MA` on `ℍ`. -/
theorem apply_MA (τ : ℍ) :
    FbF τ * MA_scaledF τ = (denA : ℂ) * (GbF τ * D2F τ) := by
  have h := congrArg (fun M : ModularForm Γ₃₇ 16 ↦ M τ) sturm16_MA
  exact h

/-! ## Certificate 2: `M_C` (weight 22, Sturm bound 69) -/

/-- Scaling denominator of `M_C`. -/
def denC : ℤ := 11353919387328000

/-- Coefficients of `denC · M_C` in the weight-12 basis. -/
def cMC : List (Basis12Item × ℤ) := [
  (.monom 0 0 0 6 (by decide), -5752028612478962160),
  (.monom 0 0 1 5 (by decide), -10352792004378565602802),
  (.monom 0 0 2 4 (by decide), 34071230990566030578372),
  (.monom 0 0 3 3 (by decide), -24282011597142089141371),
  (.monom 0 0 4 2 (by decide), 3534667860930027131599),
  (.monom 0 0 5 1 (by decide), -36480234324092154450),
  (.monom 0 0 6 0 (by decide), -6500364022389279450),
  (.monom 0 1 0 5 (by decide), 9694667613591800921340),
  (.monom 0 1 1 4 (by decide), -23595871630406268286245),
  (.monom 0 1 2 3 (by decide), 16302391274705651042070),
  (.monom 0 1 3 2 (by decide), -3618044394202142202420),
  (.monom 0 1 4 1 (by decide), 216922175096814181875),
  (.monom 0 1 5 0 (by decide), 45929286333540677250),
  (.monom 0 2 0 4 (by decide), -785888595904944218502),
  (.monom 0 2 1 3 (by decide), 4192223403661760477675),
  (.monom 0 2 2 2 (by decide), -3739983797543951956177),
  (.monom 0 2 3 1 (by decide), 829607879949535110360),
  (.monom 0 2 4 0 (by decide), -37221457667436407550),
  (.monom 0 3 0 3 (by decide), -48335642552574280350),
  (.monom 0 3 1 2 (by decide), -307357215263070020940),
  (.monom 0 3 2 1 (by decide), 273710965912049554125),
  (.monom 0 3 3 0 (by decide), -28615262135880803625),
  (.monom 1 0 0 4 (by decide), 5756720405086107000),
  (.monom 1 0 1 3 (by decide), -10280267118266354960),
  (.monom 1 0 2 2 (by decide), 4487571266635315970),
  (.monom 1 1 0 3 (by decide), -9773358496516056168),
  (.monom 1 1 1 2 (by decide), 7446696401529178386),
  (.monom 2 0 0 2 (by decide), -4692150652940640),
  (.monom 2 0 1 1 (by decide), 4020515948147730),
  (.monom 2 1 0 1 (by decide), 370978755611100),
  (.monom 2 1 1 0 (by decide), -150783321431925),
  (.monom 3 0 0 0 (by decide), 358045795800),
  (.eta 12 (by decide), -47032013644684800),
  (.eta 11 (by decide), 350530546507353600),
  (.eta 10 (by decide), -2788333516877414400),
  (.eta 9 (by decide), 9828829401273945600),
  (.eta 8 (by decide), -23919187689417984000)
]

/-- `denC · M_C ∈ M₁₂(Γ₀(37))`. -/
def MC_scaledF : ModularForm Γ₃₇ 12 := basis12MF cMC

/-- Integral `q`-expansion of `denC · M_C`. -/
def MC_scaledPS : ℤ⟦X⟧ := basis12PS cMC

theorem map_MC_scaled : PowerSeries.map (Int.castRingHom ℂ) MC_scaledPS = qExpansion 1 MC_scaledF :=
  map_basis12 cMC

/-- `η_{11,1} + 3η_{10,2} + 3η_{9,3} + η_{8,4} ∈ M₁₂(Γ₀(37))`. -/
def D3F : ModularForm Γ₃₇ 12 :=
  etaForm 11 1 (by norm_num) + (3 : ℂ) • etaForm 10 2 (by norm_num) +
    (3 : ℂ) • etaForm 9 3 (by norm_num) + etaForm 8 4 (by norm_num)

def D3PS : ℤ⟦X⟧ :=
  etaSeries 11 1 + C 3 * etaSeries 10 2 + C 3 * etaSeries 9 3 + etaSeries 8 4

theorem map_D3 : PowerSeries.map (Int.castRingHom ℂ) D3PS = qExpansion 1 D3F := by
  rw [D3PS, D3F, map_add, map_add, map_add, map_mul, map_mul, map_C,
    qExpansion_add37, qExpansion_add37, qExpansion_add37,
    qExpansion_smul37, qExpansion_smul37,
    map_etaSeries 11 1 rfl, map_etaSeries 10 2 rfl, map_etaSeries 9 3 rfl, map_etaSeries 8 4 rfl]
  simp

private def B69 : ℤ := 2 ^ 240
private def eH69 : ℤ :=
  mulMod B69 69 (pairE_N B69 69 cFb) (pairDE_N B69 69 cGb) -
    mulMod B69 69 (pairE_N B69 69 cGb) (pairDE_N B69 69 cFb)
private def mH69 : ℤ :=
  pairM_N 69 cFb * pairDM_N 69 cGb + pairM_N 69 cGb * pairDM_N 69 cFb
private def eS22 : ℤ :=
  mulMod B69 69 (mulMod B69 69 (mulMod B69 69 (pairE_N B69 69 cFb) (pairE_N B69 69 cFb))
      (ePb_N B69 69)) (basis12E B69 69 cMC) -
    (2 * denC) * mulMod B69 69 eH69
      (evEta B69 69 11 1 + 3 * evEta B69 69 10 2 + 3 * evEta B69 69 9 3 + evEta B69 69 8 4)
private def mS22 : ℤ :=
  ((pairM_N 69 cFb * pairM_N 69 cFb) * mPb_N 69) * basis12M 69 cMC +
    |2 * denC| * (mH69 * (nuEta 69 11 1 + |3| * nuEta 69 10 2 + |3| * nuEta 69 9 3 + nuEta 69 8 4))

set_option maxRecDepth 200000 in
private theorem eS22_mod : eS22 % B69 ^ 70 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem mS22_lt : mS22 < B69 := by decide +kernel

private theorem cert_S22 :
    Cert B69 69 (((Fb * Fb) * phib2) * MC_scaledPS - C (2 * denC) * (hintb * D3PS)) eS22 mS22 := by
  have hF := cert_pairSum37_N B69 (N := 69) (by norm_num) cFb
  have hG := cert_pairSum37_N B69 (N := 69) (by norm_num) cGb
  have hDF := cert_theta_pairSum37_N B69 (N := 69) (by norm_num) cFb
  have hDG := cert_theta_pairSum37_N B69 (N := 69) (by norm_num) cGb
  have hH : Cert B69 69 hintb eH69 mH69 := (cert_mulMod hF hDG).sub (cert_mulMod hG hDF)
  have hMC : Cert B69 69 MC_scaledPS (basis12E B69 69 cMC) (basis12M 69 cMC) :=
    cert_basis12 B69 (by norm_num) cMC (fun _ _ _ _ _ ↦ by omega)
  have hD3 : Cert B69 69 D3PS
      (evEta B69 69 11 1 + 3 * evEta B69 69 10 2 + 3 * evEta B69 69 9 3 + evEta B69 69 8 4)
      (nuEta 69 11 1 + |3| * nuEta 69 10 2 + |3| * nuEta 69 9 3 + nuEta 69 8 4) :=
    (((cert_etaSeries B69 (by norm_num) (by norm_num)).add
      ((cert_etaSeries B69 (by norm_num) (by norm_num)).C_mul 3)).add
      ((cert_etaSeries B69 (by norm_num) (by norm_num)).C_mul 3)).add
      (cert_etaSeries B69 (by norm_num) (by norm_num))
  exact (cert_mulMod (cert_mulMod (cert_mulMod hF hF) (cert_phib2_N B69 (by norm_num))) hMC).sub
    ((cert_mulMod hH hD3).C_mul (2 * denC))

/-- **Weight-22 Sturm identity**:
`FbF² · phibF · MC_scaledF = (2 · denC) · hbF · (η₁₁ + 3η₁₀ + 3η₉ + η₈)` in `M₂₂(Γ₀(37))`. -/
theorem sturm22_MC :
    ModularForm.mcast (b := 22) (by norm_num) (((FbF.mul FbF).mul phibF).mul MC_scaledF) =
      ((2 * denC : ℤ) : ℂ) • ModularForm.mcast (b := 22) (by norm_num) (hbF.mul D3F) := by
  have hw : Γ₃₇.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 37
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₃₇] at hi
  have hi69 : i ≤ 69 := by simpa using hi
  rw [hw, ModularForm.qExpansion_mcast, qExpansion_smul37, ModularForm.qExpansion_mcast,
    qExpansion_mul37, qExpansion_mul37, qExpansion_mul37, qExpansion_mul37,
    ← map_Fb, ← map_phib2, ← map_MC_scaled, ← map_hintb, ← map_D3]
  have h0 := cert_S22.coeff_eq_zero eS22_mod mS22_lt i hi69
  rw [map_sub, sub_eq_zero] at h0
  have hC : C ((2 * denC : ℤ) : ℂ) = PowerSeries.map (Int.castRingHom ℂ) (C (2 * denC)) := by
    rw [map_C]; rfl
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hC, ← map_mul, coeff_map, coeff_map]
  exact congrArg (Int.castRingHom ℂ) h0

/-- Pointwise form of `sturm22_MC` on `ℍ`. -/
theorem apply_MC (τ : ℍ) :
    FbF τ ^ 2 * phibF τ * MC_scaledF τ = ((2 * denC : ℤ) : ℂ) * (hbF τ * D3F τ) := by
  have h := congrArg (fun M : ModularForm Γ₃₇ 22 ↦ M τ) sturm22_MC
  change ((FbF τ * FbF τ) * phibF τ) * MC_scaledF τ = ((2 * denC : ℤ) : ℂ) * (hbF τ * D3F τ) at h
  linear_combination h

/-! ## Certificate 3: Weight-24 relation pinning `x_b(τ_Q)` (Sturm bound 76) -/

private def phi2F : ModularForm Γ₃₇ 4 := ModularForm.mcast (by norm_num) (phiF.mul phiF)
private def phi4F : ModularForm Γ₃₇ 8 := ModularForm.mcast (by norm_num) (phi2F.mul phi2F)
private def g42F : ModularForm Γ₃₇ 8 := ModularForm.mcast (by norm_num) (g4F.mul g4F)
private def g4p2F : ModularForm Γ₃₇ 8 := ModularForm.mcast (by norm_num) (g4F.mul phi2F)

private def rel24DF : ModularForm Γ₃₇ 16 :=
  ModularForm.mcast (b := 16) (by norm_num) (phi2F.mul eta2F) +
    ModularForm.mcast (b := 16) (by norm_num) ((g4F - (4 : ℂ) • phi2F).mul eta1F) +
    ModularForm.mcast (b := 16) (by norm_num) ((g4F - (5 : ℂ) • phi2F).mul eta0F)

private def rel24NF : ModularForm Γ₃₇ 20 :=
  ModularForm.mcast (b := 20) (by norm_num) ((-(g4p2F + (4 : ℂ) • phi4F)).mul eta2F) +
    ModularForm.mcast (b := 20) (by norm_num)
      ((g42F - (28 : ℂ) • g4p2F + (33 : ℂ) • phi4F).mul eta1F) +
    ModularForm.mcast (b := 20) (by norm_num) ((-((8 : ℂ) • g4p2F + (293 : ℂ) • phi4F)).mul eta0F)

/-- Weight-24 form vanishing identically on `ℍ` (expresses `x_b` rationally in `(x_a, t)`). -/
def rel24F : ModularForm Γ₃₇ 24 :=
  ModularForm.mcast (b := 24) (by norm_num) ((GbF.mul phi2F).mul rel24DF) +
    ModularForm.mcast (b := 24) (by norm_num) (FbF.mul rel24NF)

private def rel24PS : ℤ⟦X⟧ :=
  (Gb * (phi2 * phi2)) *
      ((phi2 * phi2) * etaSeries 2 10 + (g4 - C 4 * (phi2 * phi2)) * etaSeries 1 11 +
        (g4 - C 5 * (phi2 * phi2)) * etaSeries 0 12) +
    Fb *
      ((C (-1) * (g4 * (phi2 * phi2) + C 4 * ((phi2 * phi2) * (phi2 * phi2)))) * etaSeries 2 10 +
        (g4 * g4 - C 28 * (g4 * (phi2 * phi2)) + C 33 * ((phi2 * phi2) * (phi2 * phi2))) *
          etaSeries 1 11 +
        (C (-1) * (C 8 * (g4 * (phi2 * phi2)) + C 293 * ((phi2 * phi2) * (phi2 * phi2)))) *
          etaSeries 0 12)

private theorem qExpansion_rel24F :
    PowerSeries.map (Int.castRingHom ℂ) rel24PS = qExpansion 1 rel24F := by
  have hphi2 : qExpansion 1 phi2F = PowerSeries.map (Int.castRingHom ℂ) (phi2 * phi2) := by
    rw [phi2F, ModularForm.qExpansion_mcast, qExpansion_mul37, ← map_phi2F, map_mul]
  have hphi4 : qExpansion 1 phi4F =
      PowerSeries.map (Int.castRingHom ℂ) ((phi2 * phi2) * (phi2 * phi2)) := by
    rw [phi4F, ModularForm.qExpansion_mcast, qExpansion_mul37, hphi2]
    simp only [map_mul]
  have hg42 : qExpansion 1 g42F = PowerSeries.map (Int.castRingHom ℂ) (g4 * g4) := by
    rw [g42F, ModularForm.qExpansion_mcast, qExpansion_mul37, ← map_g4F, map_mul]
  have hg4p2 : qExpansion 1 g4p2F = PowerSeries.map (Int.castRingHom ℂ) (g4 * (phi2 * phi2)) := by
    rw [g4p2F, ModularForm.qExpansion_mcast, qExpansion_mul37, ← map_g4F, hphi2]
    simp only [map_mul]
  have hD : qExpansion 1 rel24DF =
      PowerSeries.map (Int.castRingHom ℂ)
        ((phi2 * phi2) * etaSeries 2 10 + (g4 - C 4 * (phi2 * phi2)) * etaSeries 1 11 +
          (g4 - C 5 * (phi2 * phi2)) * etaSeries 0 12) := by
    rw [rel24DF, qExpansion_add37, qExpansion_add37,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
      qExpansion_mul37, qExpansion_mul37, qExpansion_mul37,
      qExpansion_sub37, qExpansion_sub37, qExpansion_smul37, qExpansion_smul37,
      hphi2, ← map_g4F, eta0F, eta1F, eta2F, ← map_etaSeries, ← map_etaSeries, ← map_etaSeries]
    simp only [map_add, map_sub, map_mul, map_ofNat]
  have hN : qExpansion 1 rel24NF =
      PowerSeries.map (Int.castRingHom ℂ)
        ((C (-1) * (g4 * (phi2 * phi2) + C 4 * ((phi2 * phi2) * (phi2 * phi2)))) * etaSeries 2 10 +
          (g4 * g4 - C 28 * (g4 * (phi2 * phi2)) + C 33 * ((phi2 * phi2) * (phi2 * phi2))) *
            etaSeries 1 11 +
          (C (-1) * (C 8 * (g4 * (phi2 * phi2)) + C 293 * ((phi2 * phi2) * (phi2 * phi2)))) *
            etaSeries 0 12) := by
    rw [rel24NF, qExpansion_add37, qExpansion_add37,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
      qExpansion_mul37, qExpansion_mul37, qExpansion_mul37,
      qExpansion_neg37, qExpansion_neg37, qExpansion_add37, qExpansion_add37, qExpansion_add37,
      qExpansion_sub37, qExpansion_smul37, qExpansion_smul37, qExpansion_smul37, qExpansion_smul37,
      qExpansion_smul37, hg4p2, hphi4, hg42, eta0F, eta1F, eta2F,
      ← map_etaSeries, ← map_etaSeries, ← map_etaSeries]
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
    ring
  rw [rel24F, qExpansion_add37, ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
    qExpansion_mul37, qExpansion_mul37, qExpansion_mul37, hD, hN, hphi2, ← map_Gb, ← map_Fb]
  simp only [rel24PS, map_add, map_mul]

private def B76 : ℤ := 2 ^ 160
private def eP2_76 : ℤ := mulMod B76 76 (ePa_N B76 76) (ePa_N B76 76)
private def mP2_76 : ℤ := mPa_N 76 * mPa_N 76
private def eP4_76 : ℤ := mulMod B76 76 eP2_76 eP2_76
private def mP4_76 : ℤ := mP2_76 * mP2_76
private def eg4_76 : ℤ := pairE_N B76 76 cG4
private def mg4_76 : ℤ := pairM_N 76 cG4
private def eg42_76 : ℤ := mulMod B76 76 eg4_76 eg4_76
private def mg42_76 : ℤ := mg4_76 * mg4_76
private def eg4p2_76 : ℤ := mulMod B76 76 eg4_76 eP2_76
private def mg4p2_76 : ℤ := mg4_76 * mP2_76

private def eS24 : ℤ :=
  mulMod B76 76 (mulMod B76 76 (pairE_N B76 76 cGb) eP2_76)
    (mulMod B76 76 eP2_76 (evEta B76 76 2 10) +
      mulMod B76 76 (eg4_76 - 4 * eP2_76) (evEta B76 76 1 11) +
      mulMod B76 76 (eg4_76 - 5 * eP2_76) (evEta B76 76 0 12)) +
  mulMod B76 76 (pairE_N B76 76 cFb)
    (mulMod B76 76 ((-1) * (eg4p2_76 + 4 * eP4_76)) (evEta B76 76 2 10) +
      mulMod B76 76 (eg42_76 - 28 * eg4p2_76 + 33 * eP4_76) (evEta B76 76 1 11) +
      mulMod B76 76 ((-1) * (8 * eg4p2_76 + 293 * eP4_76)) (evEta B76 76 0 12))

private def mS24 : ℤ :=
  (pairM_N 76 cGb * mP2_76) *
    (mP2_76 * nuEta 76 2 10 + (mg4_76 + |4| * mP2_76) * nuEta 76 1 11 +
      (mg4_76 + |5| * mP2_76) * nuEta 76 0 12) +
  pairM_N 76 cFb *
    ((|(-1 : ℤ)| * (mg4p2_76 + |4| * mP4_76)) * nuEta 76 2 10 +
      (mg42_76 + |28| * mg4p2_76 + |33| * mP4_76) * nuEta 76 1 11 +
      (|(-1 : ℤ)| * (|8| * mg4p2_76 + |293| * mP4_76)) * nuEta 76 0 12)

set_option maxRecDepth 200000 in
private theorem eS24_mod : eS24 % B76 ^ 77 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem mS24_lt : mS24 < B76 := by decide +kernel

private theorem cert_S24 : Cert B76 76 rel24PS eS24 mS24 := by
  have hF := cert_pairSum37_N B76 (N := 76) (by norm_num) cFb
  have hG := cert_pairSum37_N B76 (N := 76) (by norm_num) cGb
  have hg4 : Cert B76 76 g4 eg4_76 mg4_76 := by
    rw [g4_eq_pairSum37]; exact cert_pairSum37_N B76 (N := 76) (by norm_num) cG4
  have hp2 : Cert B76 76 (phi2 * phi2) eP2_76 mP2_76 :=
    cert_mulMod (cert_phi2_N B76 (by norm_num)) (cert_phi2_N B76 (by norm_num))
  have hp4 : Cert B76 76 ((phi2 * phi2) * (phi2 * phi2)) eP4_76 mP4_76 := cert_mulMod hp2 hp2
  have hg42 : Cert B76 76 (g4 * g4) eg42_76 mg42_76 := cert_mulMod hg4 hg4
  have hg4p2 : Cert B76 76 (g4 * (phi2 * phi2)) eg4p2_76 mg4p2_76 := cert_mulMod hg4 hp2
  have he2 := cert_etaSeries B76 (N := 76) (a := 2) (b := 10) (by norm_num) (by norm_num)
  have he1 := cert_etaSeries B76 (N := 76) (a := 1) (b := 11) (by norm_num) (by norm_num)
  have he0 := cert_etaSeries B76 (N := 76) (a := 0) (b := 12) (by norm_num) (by norm_num)
  have hD := ((cert_mulMod hp2 he2).add (cert_mulMod (hg4.sub (hp2.C_mul 4)) he1)).add
    (cert_mulMod (hg4.sub (hp2.C_mul 5)) he0)
  have hN := ((cert_mulMod ((hg4p2.add (hp4.C_mul 4)).C_mul (-1)) he2).add
    (cert_mulMod ((hg42.sub (hg4p2.C_mul 28)).add (hp4.C_mul 33)) he1)).add
    (cert_mulMod (((hg4p2.C_mul 8).add (hp4.C_mul 293)).C_mul (-1)) he0)
  exact (cert_mulMod (cert_mulMod hG hp2) hD).add (cert_mulMod hF hN)

/-- **Weight-24 Sturm identity**: `rel24F = 0` in `M₂₄(Γ₀(37))`. -/
theorem sturm24_tauQ : rel24F = 0 := by
  have hw : Γ₃₇.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 37
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₃₇] at hi
  have hi76 : i ≤ 76 := by simpa using hi
  rw [hw, ← qExpansion_rel24F, qExpansion_eq_qExpansionAt (0 : ModularForm Γ₃₇ 24), map_zero,
    coeff_map, cert_S24.coeff_eq_zero eS24_mod mS24_lt i hi76]
  simp

/-- Pointwise form of `sturm24_tauQ` on `ℍ`. -/
theorem apply_tauQ (τ : ℍ) :
    GbF τ * phiF τ ^ 2 *
        (phiF τ ^ 2 * eta2F τ + (g4F τ - 4 * phiF τ ^ 2) * eta1F τ +
          (g4F τ - 5 * phiF τ ^ 2) * eta0F τ) +
      FbF τ *
        (-(g4F τ * phiF τ ^ 2 + 4 * phiF τ ^ 4) * eta2F τ +
          (g4F τ ^ 2 - 28 * g4F τ * phiF τ ^ 2 + 33 * phiF τ ^ 4) * eta1F τ -
          (8 * g4F τ * phiF τ ^ 2 + 293 * phiF τ ^ 4) * eta0F τ) = 0 := by
  have h := congrArg (fun M : ModularForm Γ₃₇ 24 ↦ M τ) sturm24_tauQ
  have hcast : ∀ {a b : ℤ} (hab : a = b) (f : ModularForm Γ₃₇ a),
      (ModularForm.mcast hab f) τ = f τ := fun hab f ↦ by subst hab; rfl
  have hmul : ∀ {a b : ℤ} (f : ModularForm Γ₃₇ a) (g : ModularForm Γ₃₇ b),
      (f.mul g) τ = f τ * g τ := fun _ _ ↦ rfl
  simp only [rel24F, rel24DF, rel24NF, phi2F, phi4F, g42F, g4p2F,
    _root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply,
    _root_.zero_apply, hcast, hmul, smul_eq_mul] at h
  linear_combination h

end TauTrack.HeegnerDenom
