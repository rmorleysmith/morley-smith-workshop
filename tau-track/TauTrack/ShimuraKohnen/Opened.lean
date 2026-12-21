module

public import TauTrack.ShimuraKohnen.AdjointPosAllD
public import TauTrack.ShimuraKohnen.PosPlusSpace
import all TauTrack.ShimuraKohnen.AdjointPosAllD
import all TauTrack.ShimuraKohnen.PosPlusSpace

/-!
# Private lemmas of `AdjointPosAllD` and `PosPlusSpace`, restated for files that are not modules

`AdjointFourierFour` and `KohnenZagierWeight24Five` used `open private … from` on these two
files. That command does not reach into a module, and both files are modules now. Each theorem
below restates one private theorem with the same statement and is proved by it, under the same
short name in a namespace `Opened`. The two files themselves are unchanged.
-/

public section

open Complex Filter Topology Set MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos.Opened

open TauTrack.ShimuraKohnen
open TauTrack.Siegel.PlusSpace

variable (T : KDatumPos)

theorem norm_twKerDPos_le_kerCv (lam : ℕ) (μ : ℤ) {v₀ : ℝ} (hv₀ : 0 < v₀) {τ : ℂ} {z : ℍ}
    (hτ : v₀ ≤ (τ / T.t).im) (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) :
    ‖T.twKerDPos lam μ τ z‖ ≤ kerCv v₀ lam z.im :=
  KDatumPos.norm_twKerDPos_le_kerCv T lam μ hv₀ hτ hx hy

theorem continuous_kerTermPos (lam : ℕ) (μ : ℤ) (Q : BQF) :
    Continuous fun p : ℍ × ℍ ↦ (T.W μ Q.a Q.b Q.c : ℂ) *
      (qz p.2.re p.2.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp ((p.1 : ℂ) / T.t).re ((p.1 : ℂ) / T.t).im p.2.re p.2.im 0 Q.a Q.b Q.c)) :=
  KDatumPos.continuous_kerTermPos T lam μ Q

end TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos.Opened

namespace TauTrack.ShimuraKohnen.AdjointPosAllD.Opened

open UpperHalfPlane hiding I
open TauCeti TauCeti.Multiquadratic CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open TauTrack.Siegel TauTrack.Siegel.PlusSpace
open TauTrack.ShimuraKohnen TauTrack.ShimuraKohnen.TwistPosAllD

theorem continuous_twKerVDPos_ptUV (T : KDatumPos) (lam : ℕ) (μ : ℤ) {v : ℝ}
    (hv : 0 < v) :
    Continuous fun p : ℝ × ℍ ↦ T.twKerVDPos lam μ (ptUV p.1 hv) p.2 :=
  AdjointPosAllD.continuous_twKerVDPos_ptUV T lam μ hv

theorem continuous_kerTermPos_ptUV (T : KDatumPos) (lam : ℕ) (μ : ℤ) {v : ℝ}
    (hv : 0 < v) (z : ℍ) (Q : BQF) :
    Continuous fun u : ℝ ↦ (T.W μ Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / T.t).re
        (((ptUV u hv : ℍ) : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)) :=
  AdjointPosAllD.continuous_kerTermPos_ptUV T lam μ hv z Q

theorem wPosAllD_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (μ : ℤ) (γ : SL(2, ℤ)) (Q : BQF) :
    (kdDPos D hD hDpos).W μ (γ • Q).a (γ • Q).b (γ • Q).c =
      (kdDPos D hD hDpos).W μ Q.a Q.b Q.c :=
  AdjointPosAllD.wPosAllD_smul hD hDpos μ γ Q

theorem tsum_discrim_sq_eq_pos {D : ℤ} (hDpos : 0 < D) (φ : BQF → ℂ) :
    ∑' Q : BQF, (if Q.discrim = D ^ 2 then φ Q else 0) =
      ∑' p : PSL(2, ℤ) × Fin D.natAbs, φ (orbitAllD D p) :=
  AdjointPosAllD.tsum_discrim_sq_eq_pos hDpos φ

theorem tsum_orbitAllD_le_pos {D : ℤ} (hDpos : 0 < D) (φ : BQF → ENNReal) :
    ∑' p : PSL(2, ℤ) × Fin D.natAbs, φ (orbitAllD D p) ≤ ∑' Q : BQF, φ Q :=
  AdjointPosAllD.tsum_orbitAllD_le_pos hDpos φ

theorem exists_rayFD_bound_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧ ∀ y ∈ Ioi (0 : ℝ),
      ∀ w ∈ Metric.ball w₀ (w₀.im / 2),
        ‖(y : ℂ) ^ n * w ^ (n + 1) * twistFCAllD hD f (y * w)‖ ≤ bound y :=
  AdjointPosAllD.exists_rayFD_bound_pos hD hDpos f hw₀

end TauTrack.ShimuraKohnen.AdjointPosAllD.Opened

namespace TauTrack.ShimuraKohnen.PosPlusSpace.Opened

theorem e2Z_low : e2Z 0 = 1 ∧ e2Z 1 = -24 ∧ e2Z 2 = -72 ∧ e2Z 3 = -96 :=
  PosPlusSpace.e2Z_low

theorem e4Z_low : e4Z 0 = 1 ∧ e4Z 1 = 240 ∧ e4Z 2 = 2160 ∧ e4Z 3 = 6720 :=
  PosPlusSpace.e4Z_low

theorem e6Z_low : e6Z 0 = 1 ∧ e6Z 1 = -504 ∧ e6Z 2 = -16632 ∧ e6Z 3 = -122976 :=
  PosPlusSpace.e6Z_low

theorem theta0Z_low : theta0Z 0 = 1 ∧ theta0Z 1 = 2 ∧ theta0Z 2 = 0 ∧ theta0Z 3 = 0 :=
  PosPlusSpace.theta0Z_low

theorem nat_sqrt_eq_of_bounds {n k : ℕ} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    n.sqrt = k :=
  PosPlusSpace.nat_sqrt_eq_of_bounds h1 h2

end TauTrack.ShimuraKohnen.PosPlusSpace.Opened
